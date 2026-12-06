# Plan: batch-size axis K and five versions (agreed 2026-12-05 evening)

## Why
The 200 pairs of a grid cell are samples (noise), not one diff operation.
Parallelising across them pretended the cell was one 200-file diff. Real git
diffs one file after another on ONE thread (git.git `diff.c`: no threads,
`diff_flush_patch_all_file_pairs` loops over the pairs). Files per commit, last
1,000 commits of git: median 1, p90 5, max 38. Release diffs: 840-1,530 files.

## Design
- Grid unchanged: 9 lengths x 7 shares, 200 pairs per cell (ladder/, same order).
- New axis K = files per diff operation: 1, 2, 5, 10, 20 (>= 10 groups per point).
  The 200 pairs are cut into 200/K consecutive groups, the SAME groups for every
  version; groups run one after another; parallelism only inside a group.
- Five versions:
  | version | inside one operation of K files |
  |---|---|
  | git (reference) | 1 thread, files one after another (measured once per cell: does not depend on K) |
  | Myers CPU optimised (git's xdiff, files in parallel) | K threads, one per file |
  | Myers GPU | K warps (+ 32 lanes inside each file) |
  | bit-parallel CPU | K threads, one per file |
  | bit-parallel GPU | K warps (+ 32 lanes inside each file) |
- Metric: mean time of one operation = total time / (200/K). Medians of 5 rounds,
  warm-up input first. No thread picking anymore.

## To do
1. `--group K` in gpudiff (both modes), bpcpu, the xdiff harness (../gpu/core.c):
   loop over groups inside the timer, K threads (OMP) per group; allocation once
   before... (decide and document: same rule for all tools).
2. Correctness check unchanged (git's minimal counts), memcheck.
3. Jobs on a01: git 1 thread per cell; the 4 others per K, one job per length
   (25,600 split). Cancelled the old best-thread campaign 951386-89 (951380-85 done, unused).
4. Slides follow the same logic: algo (BP vs Myers, same device), gpuwin (GPU vs
   CPU optimised), choose (best of 5, GIF over K), gain over real git, real
   commits at K = 1 (files, lines, changes).

## Real batches (added: user's "typical person" idea)
The grid shows WHAT influences the time (controlled). Reality: run the five
versions on real/git-log grouped by its REAL commit (bench/corpus.py names each
pair "<commit>:<path>"; 1,000 operations of 1 to 38 files, real lengths and
changes; check that min.cases keeps the corpus order and find the names list on
the server). Result: time to diff git's last 1,000 commits commit by commit,
per version. The "real" slide then shows where those files fall on the grid
(why) and this measured total (what).

## Expect / tell the user
At small K the GPU holds only K warps (TITAN RTX: 72 SMs): it will likely lose
except on very large files. That is the honest result for an everyday git diff.
