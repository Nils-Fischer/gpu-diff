# GPU diff: making git's minimal diff faster

How can `git diff` be made faster? We try two optimisations, alone or
together. One replaces git's Myers algorithm with a bit-parallel LCS
algorithm, and the other moves the work to the GPU (CUDA). Starting from git's
own code we build five versions, one per combination, and measure them along
the three dimensions of the problem, which are the length of the files, the
share of changed lines and the number K of files in one diff. Every version
computes the exact minimal diff, the same as `git diff --minimal`.

Nils Fischer – Raphaël Mouchonnet, Computing for Data Science 2 (SNU, Fall 2026).
The final report is [report/report.pdf](report/report.pdf) and the deck
presented in class is in [slides/](slides/).

## Check in one minute

```bash
tests/check_cpu.sh     # correctness without a GPU: every version gives git's minimal diff
report/verify.sh       # every number and figure of the report, rebuilt from cuda/results/
```

The first needs `g++` with OpenMP and `python3`, the second `python3` with
`matplotlib` and `numpy`.

## What to run

| Goal | First command | Needs |
|---|---|---|
| Read the results | open [report/report.pdf](report/report.pdf) | nothing |
| Check correctness without a GPU | `tests/check_cpu.sh` | g++ with OpenMP, python3 |
| Check the numbers of the report | `report/verify.sh` | python3, matplotlib, numpy |
| Full correctness on the GPU, with compute-sanitizer | `cd cuda && srun -p class2 -N 1 --gres=gpu:1 -t 30 bash scripts/test.sh` | CUDA (tested with 13.0), an sm_75 GPU |
| Measure one row of the grid | `cd cuda && ONLY="ladder/L00100-*.cases" sbatch scripts/kgrid.sbatch` | the course cluster, inputs in `~/gd-cuda-data` |
| Rebuild the inputs | see [Inputs](#inputs) | a clone of git.git |
| Rebuild the report | `cd report && pdflatex report.tex && pdflatex report.tex` | LaTeX |

Build by hand from `cuda/`: `make` (all tools, needs `nvcc`) or `make cpu`
(CPU tools only), and `gcc -std=c11 -O2 -fopenmp -I ../fuzz ../gpu/core.c -o build/xdiff`
for git's baseline. Each tool reads a `.cases` file, takes the number of files
per diff from `GD_GROUP=K`, prints the changed-line count of every pair on
stdout and its time on stderr. The appendix of the report lists the commands.

## The five versions

| Version | Algorithm | Inside one file | Between the K files | Code |
|---|---|---|---|---|
| git | Myers | 1 thread | one after another | git's `xdiffi.c`, unmodified ([gpu/core.c](gpu/core.c)) |
| Myers CPU | Myers | 1 thread | one CPU thread per file | same code, `OMP_NUM_THREADS` > 1 |
| Myers GPU | Myers | 32 lanes share a round's diagonals | one warp per file | [cuda/gpudiff.cu](cuda/gpudiff.cu) `--myers` |
| BP CPU | bit-parallel | 64-bit words | one CPU thread per file | [cuda/bpcpu.cpp](cuda/bpcpu.cpp) |
| BP GPU | bit-parallel | 32 lanes hold the words of a column | one warp per file | [cuda/gpudiff.cu](cuda/gpudiff.cu) |

The real-commit and release measurements add BP CPU on one thread
(`OMP_NUM_THREADS=1`).

## How to read the results

- A **cell** of the grid is one file length (100 to 25,600 lines) with one
  share of changed lines (1 to 80 %), and holds 200 pairs of files.
- **K** is the number of files in one diff. The 200 pairs of a cell are cut into
  200/K diffs that run one after another, and a time is the time of one diff of
  K files, the median of 5 rounds.
- A **speed-up** of A over B is the time of B divided by the time of A, so a
  value above 1 (green in the maps) means A is faster.

| Report | Comparison | What the measurements show |
|---|---|---|
| Figure 1 | Myers / bit-parallel, same device, K = 1 and 100 | bit-parallel wins in most cells, Myers keeps long files with very few changes |
| Figure 2 | CPU / GPU, same algorithm, K = 1 and 100 | the GPU pays off with many files per diff, Myers GPU never with 5 or fewer |
| Figure 3 | fastest of the five, and its lead | BP CPU with one file per diff, BP GPU with 100 |
| Figure 4 | speed-up over git | files in parallel alone up to 18 times, all together up to hundreds of times |
| Figure 5 | git's last 1,000 commits | most files are short with few changes, BP CPU on one thread is the only one faster than git |
| Figure 6 | three release diffs of git | BP GPU 6 to 8 times faster than git |

[cuda/results/README.md](cuda/results/README.md) says which measurement folder
feeds which figure.

## Limits

One machine (a 2018 TITAN RTX against 32 Xeon cores of the same generation),
a grid built by rewriting real files to fixed lengths and shares of changes,
and a comparison with `git diff --minimal`, not with git's faster default mode.
The start of the GPU (about 0.3 s per process) is not timed.

## Inputs

All inputs are built from a clone of git (`git clone https://github.com/git/git git.git`).

| Set | Commands |
|---|---|
| Real commits | `python3 bench/corpus.py git-log git.git 1000 real` then `python3 bench/prepare.py cases real 1 ~/gd-cuda-data/real/git-log/min.cases` |
| Grid | `cuda/scripts/make_ladder.sh` (on the cluster: `sbatch cuda/scripts/make_ladder.sbatch`), which reads the real commits above |
| Release diffs | `python3 bench/corpus.py bun-edit git.git v2.45.0 v2.46.0 rel-2.45.0-2.46.0` then `python3 bench/prepare.py cases rel-2.45.0-2.46.0 1 rel-2.45.0-2.46.0.cases`, same for 2.46 → 2.47 and 2.47 → 2.48 |

The release inputs rebuilt this way are identical, byte for byte, to the ones
measured.

## Map of the repository

| Path | What it is |
|---|---|
| [cuda/](cuda/) | final code: the GPU versions, BP CPU, the CPU reference and emulator (`cpudiff`), [its own README](cuda/README.md) |
| [cuda/scripts/](cuda/scripts/) | input generators, measurement jobs (`kgrid.sh`), tables (`kgrid_table.py`), slide generator (`build_k.py`) |
| [cuda/results/](cuda/results/) | every measurement job, one folder per job |
| [gpu/core.c](gpu/core.c), [gpu/xprepare-min.h](gpu/xprepare-min.h) | the git baseline and Myers CPU, timing git's own record reduction |
| [fuzz/](fuzz/) | fuzz input generator, git's xdiff sources (`vendor/`) and the oracle |
| [report/](report/) | the report, `figs.py` that makes its figures and numbers, `verify.sh` |
| [slides/](slides/) | the deck presented on December 7 |
| [tests/](tests/) | the one-minute correctness check |
| `*.bend`, [bench/](bench/), [smoke/](smoke/) | first prototype by Nils Fischer, git's xdiff ported to Bend with proved laws and fuzz |
| [gpu/](gpu/) (`*.mojo`, `hist-*`, `lcs-*`) | Mojo GPU prototypes by Nils Fischer (Myers search, histogram diff, bit-parallel LCS) and their measurements, see `gpu/lcs-results.md` and `gpu/histogram-results.md` |
| [HANDOFF.md](HANDOFF.md), [handoff/](handoff/) | Nils Fischer's working notes for the prototypes |
| [slides_work/](slides_work/) | workspace of the slide generator |
| [history/](history/) | older versions of the slides |
