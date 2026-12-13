# Re-measure git and Myers CPU with git's own record reduction (gpu/core.c +
# gpu/xprepare-min.h). Same inputs, K values and rules as the campaign of the
# slides; the other versions are not re-run.
cd ~/gpu-diff/cuda
W=ladder/L00100-t01.cases
ALL="1 2 5 10 20 50 100"
sub() { env "$@" sbatch --export=ALL scripts/kgrid.sbatch; }
sub KS="$ALL" VERSIONS="myers-cpu" ONLY="ladder/L00100-*.cases ladder/L00200-*.cases ladder/L00400-*.cases ladder/L00800-*.cases ladder/L01600-*.cases ladder/L03200-*.cases"
sub KS="$ALL" VERSIONS="myers-cpu" WARM=$W ONLY="ladder/L06400-*.cases"
sub KS="$ALL" VERSIONS="myers-cpu" WARM=$W ONLY="ladder/L12800-*.cases"
sub KS="$ALL" VERSIONS="myers-cpu" WARM=$W ONLY="ladder/L25600-t01.cases ladder/L25600-t02.cases ladder/L25600-t05.cases ladder/L25600-t10.cases"
sub KS="$ALL" VERSIONS="myers-cpu" WARM=$W ONLY="ladder/L25600-t20.cases ladder/L25600-t40.cases"
sub KS="$ALL" VERSIONS="myers-cpu" WARM=$W ONLY="ladder/L25600-t80.cases"
sub VERSIONS="myers-cpu myers-cpu-spin" SIZES=$HOME/gd-cuda-data/real/git-log/commits.sizes ONLY="real/git-log/min.cases"
sub KS=100000 VERSIONS="myers-cpu" WARM=$W ONLY="release/*.cases"
squeue -u $USER
