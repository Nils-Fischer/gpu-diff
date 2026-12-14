# Measurements

One folder per cluster job (`<campaign>-<job id>`), with `times.tsv` (one row
per input, version and K, all rounds in `runs_ms`), `stats.tsv` (size of the
inputs) and the job log `<campaign>-<job id>.out` (node, GPU, correctness
lines). A folder is never overwritten: a new job makes a new folder.

## What feeds the report

`report/figs.py` reads these folders, and `report/verify.sh` checks that the
committed numbers and figures come from them.

| Folders | Content | Used for |
|---|---|---|
| `kgrid-951793` to `951799`, `kgrid-951468` to `951471`, `kgrid-951473` | the grid, all versions, K = 1 to 100 | Figures 1 to 4, except git and Myers CPU |
| `kgrid-974007` to `974012` | the grid again for git and Myers CPU, after the baseline fix | git and Myers CPU in Figures 1 to 4 |
| `kgrid-951467`, `kgrid-951481` | git's last 1,000 commits, all versions and BP CPU on one thread | Figure 5, except git and Myers CPU |
| `kgrid-974013` | the same commits for git and Myers CPU, after the baseline fix | git and Myers CPU in Figure 5 |
| `kgrid-951759`, `kgrid-974014` | the three release diffs, before and after the baseline fix | Figure 6 |
| `real_cells_k.tsv` | where the files of the real commits fall on the grid | Figure 5a |

## Not comparable with the report

- **git and Myers CPU in every folder before `kgrid-974007`.** Until
  December 14 the git baseline skipped git's record reduction
  (`xdl_trim_ends` and `xdl_cleanup_records`) while our versions did theirs
  inside the timer, so git was timed too slow. `gpu/xprepare-min.h` fixed it,
  and `figs.py` drops the old git and Myers CPU rows when newer ones exist. The
  other versions are not affected.
- **`kgrid-951472`, `951474`, `951475`**: first runs of the long-file rows,
  replaced by `951796` to `951799`.
- **Everything else** (`run1-*`, `2x2-*`, `coal-*`, `final-*`, `batch-*`,
  `myers-*`, `split-a01`, `summary.md`): earlier campaigns with other inputs
  and with git measured on 8 to 64 threads. They show how the project evolved
  and are not used by the report.
