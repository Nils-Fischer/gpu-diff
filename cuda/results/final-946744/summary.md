# Final results: Myers / bit-parallel x CPU / GPU

All numbers: node a00 of the course server (NVIDIA TITAN RTX, 2 x Xeon Silver
4216, 64 threads), CUDA 13.0, December 3-4, 2026. Every tool computes the full
minimal diff (the kept lines) of every file pair; times are in ms, from line
ids in memory to the diff on the host (GPU: allocation and copies included).

## The four cells

|              | CPU                                   | GPU                                  |
|--------------|---------------------------------------|--------------------------------------|
| Myers        | `xdiff`: git's xdiffi.c, minimal mode, OpenMP over pairs, best of 8-64 threads | `gpudiff --myers`: git's linear-space Myers (xdl_split), one warp per pair, the diagonals of each round over the 32 lanes |
| bit-parallel | `bpcpu`: 64-bit banded bit-parallel LCS (lcs-cpu) + V kept in the band + traceback, OpenMP over pairs, best of 8-64 threads | `gpudiff`: skewed warp DP, wide-band retries, warp traceback |

Both GPU versions share the same host pipeline (pinned memory, 4 streams x
8 groups, one device arena, warm PCIe link) and the same `k_reduce` kernel
(common ends, lines of one side only). Both CPU versions use OpenMP over pairs
at the best thread count. Extra rows: `xdiff-1` (git on one thread) and
`lcs-cpu` (bit-parallel LCS length only, no traceback: a lower bound of the
CPU bit-parallel time).

## Correctness (job 946744, final code)

- `gpudiff --myers`: 43 / 43 inputs give git's minimal changed-line counts and
  valid diffs (tests, sweeps, the 3 real corpora in minimal and default mode,
  stress without reductions). compute-sanitizer memcheck: exit 0.
- `bpcpu`: 41 / 41 inputs.
- `gpudiff`: unchanged since job 943661 (test.sh: all passed, memcheck and
  racecheck clean).

## Method for the final table

Each job reports the median of 5 runs per input and tool. The final table
(`final_table.tsv`, made by `scripts/combine.py`) takes, per input and tool,
the median over every job that ran the same code on a00:

| tool          | jobs                                   |
|---------------|----------------------------------------|
| xdiff, xdiff-1, gpudiff | 943661, 946675, 946720, 946744 |
| gpudiff-myers | 946675, 946744 (946720 ran a shared-memory variant, rejected) |
| bpcpu         | 946720, 946744                          |
| lcs-cpu       | 943661, 946720, 946744                  |

Why: in job 946744 git on git-log took 65.2 ms (best thread count 32) against
38.3 / 38.6 / 38.6 ms in the three other jobs (8 threads); xdiff-1 and the GPU
tools were stable in the same job, so one disturbed set of runs. The
cross-job median keeps 38.6 ms. GPU results repeat within 1-2 % across jobs
on the real corpora; some small sweeps vary by up to 20 %.

## Real corpora (ms)

| input    | git (xdiff) | Myers GPU | bpcpu | BP GPU | lcs-cpu | git 1 thread |
|----------|------------:|----------:|------:|-------:|--------:|-------------:|
| bun-edit | 4.99        | 1.75      | 1.11  | 0.76   | 1.15    | 4.8          |
| bun-port | 815.3       | 63.4      | 7.03  | 5.77   | 6.84    | 6964.8       |
| git-log  | 38.6        | 42.4      | 35.8  | 15.3   | 33.9    | 106.5        |

## Where the speedup comes from

| input    | algorithm (git / bpcpu) | GPU for Myers (git / Myers GPU) | GPU for bit-parallel (bpcpu / BP GPU) | total (git / BP GPU) |
|----------|------:|------:|------:|------:|
| bun-edit | 4.5x  | 2.9x  | 1.5x  | 6.6x  |
| bun-port | 116x  | 12.9x | 1.2x  | 141x  |
| git-log  | 1.1x  | 0.9x  | 2.3x  | 2.5x  |

Sweeps (algorithm / GPU-Myers / GPU-bit-parallel):

| input       | git   | Myers GPU | bpcpu | BP GPU | algo | GPU Myers | GPU BP |
|-------------|------:|----------:|------:|-------:|-----:|----------:|-------:|
| density 0.1 % | 3.86 | 5.68  | 4.39  | 3.70  | 0.88 | 0.68 | 1.19 |
| density 1 %   | 5.72 | 12.31 | 7.97  | 10.83 | 0.72 | 0.46 | 0.74 |
| density 5 %   | 12.44 | 17.09 | 12.38 | 12.05 | 1.01 | 0.73 | 1.03 |
| density 20 %  | 78.77 | 26.79 | 16.55 | 14.07 | 4.76 | 2.94 | 1.18 |
| density 50 %  | 200.75 | 55.44 | 26.19 | 21.03 | 7.66 | 3.62 | 1.25 |
| size 100      | 0.65 | 0.32 | 0.46 | 0.37 | 1.42 | 2.01 | 1.25 |
| size 1,000    | 1.55 | 1.14 | 1.26 | 1.02 | 1.23 | 1.36 | 1.23 |
| size 10,000   | 12.71 | 17.08 | 12.63 | 11.96 | 1.01 | 0.74 | 1.06 |
| size 50,000   | 111.36 | 89.84 | 74.91 | 57.52 | 1.49 | 1.24 | 1.30 |
| batch 1       | 0.55 | 0.85 | 0.18 | 0.40 | 3.03 | 0.64 | 0.45 |
| batch 8       | 1.06 | 1.98 | 0.76 | 0.78 | 1.39 | 0.53 | 0.98 |
| batch 64      | 2.86 | 2.40 | 2.33 | 2.53 | 1.23 | 1.19 | 0.92 |
| batch 512     | 8.49 | 3.38 | 7.78 | 5.08 | 1.09 | 2.51 | 1.53 |
| batch 4,096   | 40.75 | 10.99 | 30.48 | 22.79 | 1.34 | 3.71 | 1.34 |

## Reading

- The algorithm brings most of the gain, and the gain grows with the number
  of changes: Myers costs O((N+M) D), the bit-parallel DP the same work at any
  D. On bun-port (a rewrite) git needs 815 ms on 32 threads, bpcpu 7 ms.
- The GPU helps Myers more (up to 12.9x on bun-port, 3.7x on batch-4096)
  than the bit-parallel DP (1.2-2.3x on the real corpora), because Myers on
  the CPU has more work to parallelize. With few changes (density <= 5 %,
  git-log) Myers on the GPU is slower than git: early rounds have few
  diagonals, and the lanes of a warp wait for the longest snake.
- Best of the four: the bit-parallel GPU on the three real corpora and from
  5 % density up; Myers on the GPU on large batches of small, lightly edited
  pairs (batch-512, batch-4096); git on very few changes (density 1 %) and on
  single small pairs (batch-1, where the GPU's fixed ~0.35 ms dominates).
- Tried and rejected: keeping the Myers diagonals of small boxes in shared
  memory (job 946720) was 1-11 % slower everywhere; the global arrays are
  already cached in L1.
- Known limit of both GPU versions: one warp per pair, so one very large pair
  uses one warp of the GPU (size-50,000: BP GPU only 1.3x over bpcpu).
  Splitting a pair over several warps needs a carry chain between warps (the
  long-stream addition of the PACT 2014 paper) for the bit-parallel DP.

## Files

- `myers-946744.out`, `times_myers.tsv`: the final job (scripts/bench_myers.sh).
- `final_table.tsv`: the cross-job medians above (scripts/combine.py).
- Earlier jobs: `../times.tsv` (943661, run 2), `../myers-946675/`,
  `../2x2-946720/`.
