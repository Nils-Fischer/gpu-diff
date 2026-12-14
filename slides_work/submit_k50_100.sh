cd ~/gpu-diff/cuda
W=ladder/L00100-t01.cases
ALL="1 2 5 10 20 50 100"
sub() { env "$@" sbatch --export=ALL scripts/kgrid.sbatch; }
sub KS="50 100" ONLY="ladder/L00100-*.cases ladder/L00200-*.cases ladder/L00400-*.cases ladder/L00800-*.cases ladder/L01600-*.cases ladder/L03200-*.cases"
sub KS="50 100" WARM=$W ONLY="ladder/L06400-*.cases ladder/L12800-t[0-4]*.cases"
sub KS="50 100" WARM=$W ONLY="ladder/L25600-t[0-2]*.cases"
sub KS="$ALL" WARM=$W ONLY="ladder/L12800-t80.cases"
sub KS="$ALL" WARM=$W ONLY="ladder/L25600-t40.cases"
sub KS="$ALL" WARM=$W ONLY="ladder/L25600-t80.cases" VERSIONS="myers-cpu bp-cpu bp-gpu"
sub KS="$ALL" WARM=$W ONLY="ladder/L25600-t80.cases" VERSIONS="myers-gpu" GIT=0
squeue -u $USER
