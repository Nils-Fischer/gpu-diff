# Shared by gpu/prep-cds2.sh and gpu/climb-cds2.sh (sourced, not run).
# The link to cds2 drops sometimes, so jobs go through sbatch, and this Mac
# polls for the job's exit code file. A dropped link then loses no work.
host=${CDS2:-cds2}
rdir=gd-mojo
# CDS2_JUMP=mediaserver: reach cds2 through a jump host (some networks block port 22).
jump=(${CDS2_JUMP:+-J$CDS2_JUMP})
export RSYNC_RSH="ssh ${CDS2_JUMP:+-J$CDS2_JUMP}"

rsh() { # ssh with retries; use only for short commands that are safe to repeat
  local i rc
  for i in 1 2 3 4 5 6; do
    ssh "${jump[@]}" -o ConnectTimeout=20 -o BatchMode=yes "$host" "$@" && return 0
    rc=$?
    ((rc == 255)) || return $rc
    sleep 10
  done
  return 255
}

rsy() { # rsync with retries; the link drops sometimes
  local i
  for i in 1 2 3 4 5 6; do rsync "$@" && return 0; sleep 10; done
  return 1
}

job() { # name minutes command -> the job's stdout on stdout, its stderr on stderr; returns its exit code
  local name=$1 min=$2 cmd=$3 id
  id=$(ssh "${jump[@]}" -o ConnectTimeout=20 -o BatchMode=yes "$host" "cd $rdir && mkdir -p runs &&
    sbatch --parsable -p class2 -w a06 --exclusive --cpus-per-task=${JOB_CPUS:-1} --gres=gpu:1 -t $min -J $name \
      -o runs/%j.out -e runs/%j.err --wrap '$cmd; echo \$? > runs/\$SLURM_JOB_ID.rc'") || return 1
  echo "job $id" >&2
  echo "$id" > build/last-job
  collect "$id"
}

collect() { # job id -> as job(); for a job whose poller stopped
  local id=$1 st
  while :; do
    sleep 15
    # Empty while the job runs; the exit code when done; "gone" if Slurm ended it.
    st=$(rsh "cat $rdir/runs/$id.rc 2>/dev/null || squeue -h -j $id 2>/dev/null | grep -q . || echo gone") || continue
    [[ -n $st ]] && break
  done
  rsh "cat $rdir/runs/$id.out"
  rsh "cat $rdir/runs/$id.err" >&2
  [[ $st == gone ]] && return 124
  return "$st"
}
