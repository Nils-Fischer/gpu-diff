# Benchmark results (job 943661, 3 Dec 2026)

Node a00: NVIDIA TITAN RTX (driver 580.65.06, CUDA 13.0), 2 × Intel Xeon Silver 4216
(64 hardware threads), gcc 13.3. Same hardware as run 1 (job 942869, node a01,
`run1-942869/`). Median of 5 runs (3 for xdiff-1), in ms. Each time covers only
the diff, from the parsed ids to the result on the host; for gpudiff it includes
the device allocation and every transfer. Raw data: `times.tsv`, `breakdown.tsv`.

Correctness: the job first ran `scripts/test.sh`: 45/45 inputs (fuzz, stress,
sweeps, real corpora, stream and reduction variants) give git's minimal
changed-line counts, `--check` accepts every diff, compute-sanitizer memcheck
and racecheck exit 0. In the timing table, gpudiff, cpudiff and lcs-cpu match
the oracle on all 20 inputs.

Change since run 1: `k_trace` runs one warp per pair instead of one thread.
A warp vote takes up to 32 diagonal (or 32 left) steps at once, and a run of
1 bits in one V word removes several rows in one step.

Tools: gpudiff = this program (full diff); cpudiff = our CPU version of the same
algorithm (same reductions, band and traceback, 32-bit words, OpenMP over pairs,
full diff); lcs-cpu = bit-parallel LCS on 64-bit words, OpenMP, **length only**;
xdiff = git's xdiffi.c (Myers), OpenMP over pairs; xdiff-1 = one thread. For the
OpenMP tools, the best of 8/16/32/64 threads (in brackets).

## Times

| Input | gpudiff run 1 | gpudiff | cold | cpudiff | lcs-cpu | xdiff | xdiff-1 |
|---|---|---|---|---|---|---|---|
| real/bun-edit/min | 1.62 | 0.76 | 0.77 | 6.86 (16) | 1.16 | 4.9 (8) | 4.8 |
| real/bun-port/min | 8.79 | 5.76 | 5.69 | 41.04 (16) | 6.29 | 822.5 (32) | 6964.9 |
| real/git-log/min | 41.45 | 15.25 | 15.17 | 99.90 (32) | 33.90 | 38.3 (8) | 106.5 |
| real/bun-edit/def | 1.61 | 0.77 | 0.77 | 9.16 (16) | 1.11 | 5.2 (8) | 4.9 |
| real/bun-port/def | 8.80 | 5.76 | 5.74 | 41.13 (16) | 4.85 | 125.1 (32) | 1278.1 |
| real/git-log/def | 41.51 | 15.25 | 15.22 | 101.27 (16) | 33.64 | 29.2 (16) | 82.6 |
| sweep/size-100 | 0.39 | 0.37 | 0.35 | 0.81 (8) | 0.36 | 0.6 (8) | 0.1 |
| sweep/size-1000 | 1.88 | 1.03 | 1.00 | 7.30 (32) | 0.71 | 1.4 (8) | 2.3 |
| sweep/size-10000 | 25.77 | 11.90 | 12.01 | 65.94 (32) | 12.12 | 12.8 (32) | 61.7 |
| sweep/size-50000 | 94.72 | 58.54 | 57.84 | 223.80 (64) | 86.19 | 110.8 (64) | 1212.3 |
| sweep/density-0.1 | 9.45 | 3.72 | 3.70 | 40.36 (32) | 5.08 | 3.9 (16) | 9.1 |
| sweep/density-1 | 23.83 | 10.77 | 13.82 | 64.00 (32) | 8.85 | 5.7 (16) | 16.4 |
| sweep/density-5 | 25.89 | 12.38 | 11.96 | 66.50 (32) | 14.39 | 12.5 (32) | 61.5 |
| sweep/density-20 | 26.48 | 14.94 | 12.41 | 64.30 (32) | 13.88 | 79.1 (64) | 626.8 |
| sweep/density-50 | 33.62 | 20.89 | 20.87 | 112.00 (32) | 24.04 | 201.0 (32) | 3178.1 |
| sweep/batch-1 | 0.79 | 0.40 | 0.41 | 3.31 (8) | 0.17 | 0.5 (8) | 0.1 |
| sweep/batch-8 | 1.64 | 0.78 | 0.76 | 6.68 (8) | 0.53 | 1.1 (8) | 1.0 |
| sweep/batch-64 | 4.76 | 2.56 | 2.58 | 14.04 (32) | 1.77 | 2.8 (8) | 5.2 |
| sweep/batch-512 | 10.05 | 4.96 | 5.10 | 79.30 (32) | 6.36 | 8.5 (32) | 42.3 |
| sweep/batch-4096 | 28.69 | 22.23 | 21.96 | 380.02 (64) | 23.81 | 40.7 (64) | 342.0 |

Sweeps are in minimal mode. size-N: 64 pairs of N lines at 5% edits; density-p:
64 pairs of 10k lines with p% edits; batch-B: B pairs of 2k lines at 5% edits.

## Speedup of gpudiff (baseline time / gpudiff time; > 1: the GPU is faster)

| Input | vs run 1 | vs cpudiff | vs lcs-cpu | vs xdiff | vs xdiff-1 |
|---|---|---|---|---|---|
| real/bun-edit/min | 2.12 | 8.99 | 1.53 | 6.47 | 6.3 |
| real/bun-port/min | 1.53 | 7.12 | 1.09 | 142.80 | 1209.2 |
| real/git-log/min | 2.72 | 6.55 | 2.22 | 2.51 | 7.0 |
| real/bun-edit/def | 2.09 | 11.89 | 1.44 | 6.70 | 6.3 |
| real/bun-port/def | 1.53 | 7.14 | 0.84 | 21.71 | 221.9 |
| real/git-log/def | 2.72 | 6.64 | 2.21 | 1.92 | 5.4 |
| sweep/size-100 | 1.06 | 2.19 | 0.97 | 1.73 | 0.4 |
| sweep/size-1000 | 1.82 | 7.06 | 0.69 | 1.34 | 2.2 |
| sweep/size-10000 | 2.17 | 5.54 | 1.02 | 1.08 | 5.2 |
| sweep/size-50000 | 1.62 | 3.82 | 1.47 | 1.89 | 20.7 |
| sweep/density-0.1 | 2.54 | 10.85 | 1.37 | 1.05 | 2.4 |
| sweep/density-1 | 2.21 | 5.94 | 0.82 | 0.53 | 1.5 |
| sweep/density-5 | 2.09 | 5.37 | 1.16 | 1.01 | 5.0 |
| sweep/density-20 | 1.77 | 4.30 | 0.93 | 5.30 | 42.0 |
| sweep/density-50 | 1.61 | 5.36 | 1.15 | 9.62 | 152.1 |
| sweep/batch-1 | 1.99 | 8.29 | 0.42 | 1.20 | 0.4 |
| sweep/batch-8 | 2.10 | 8.56 | 0.67 | 1.38 | 1.2 |
| sweep/batch-64 | 1.86 | 5.49 | 0.69 | 1.11 | 2.0 |
| sweep/batch-512 | 2.03 | 15.99 | 1.28 | 1.71 | 8.5 |
| sweep/batch-4096 | 1.29 | 17.10 | 1.07 | 1.83 | 15.4 |

## Where the GPU time goes (nsys, timed part only)

GPU time of each kernel summed over all launches and the 4 streams; the
streams overlap, so the sum can exceed the wall time. Copies: host to device
plus device to host, pinned memory.

| Input | kernels (ms) | k_reduce | k_eq | k_dp | k_trace | copies (ms) |
|---|---|---|---|---|---|---|
| real/bun-edit/min | 1.10 | 20% | 13% | 48% | 19% | 0.25 |
| real/bun-port/min | 8.92 | 12% | 6% | 39% | 43% | 0.85 |
| real/git-log/min | 21.92 | 13% | 5% | 69% | 13% | 4.83 |
| real/bun-edit/def | 1.10 | 21% | 12% | 47% | 20% | 0.23 |
| real/bun-port/def | 8.35 | 5% | 10% | 42% | 44% | 0.82 |
| real/git-log/def | 22.13 | 13% | 5% | 69% | 13% | 4.82 |
| sweep/size-100 | 0.13 | 36% | 27% | 20% | 17% | 0.03 |
| sweep/size-1000 | 2.59 | 5% | 6% | 78% | 11% | 0.12 |
| sweep/size-10000 | 42.23 | 3% | 7% | 79% | 11% | 0.94 |
| sweep/size-50000 | 212.79 | 5% | 3% | 83% | 10% | 4.64 |
| sweep/density-0.1 | 10.53 | 9% | 6% | 64% | 21% | 0.96 |
| sweep/density-1 | 36.55 | 4% | 7% | 80% | 9% | 0.93 |
| sweep/density-5 | 42.35 | 3% | 7% | 80% | 10% | 1.03 |
| sweep/density-20 | 48.63 | 11% | 7% | 67% | 15% | 0.92 |
| sweep/density-50 | 42.40 | 4% | 7% | 86% | 3% | 1.24 |
| sweep/batch-1 | 0.21 | 13% | 10% | 50% | 26% | 0.01 |
| sweep/batch-8 | 1.82 | 12% | 9% | 51% | 28% | 0.05 |
| sweep/batch-64 | 6.65 | 3% | 3% | 82% | 12% | 0.21 |
| sweep/batch-512 | 12.29 | 11% | 27% | 50% | 12% | 1.45 |
| sweep/batch-4096 | 46.61 | 26% | 19% | 45% | 10% | 12.23 |

On git-log, k_trace went from 43.4 ms (69% of the kernel time, run 1) to
2.9 ms (13%).

## Reading

- The warp traceback made gpudiff 1.3–2.7× faster on every input but size-100;
  the DP kernel is now the main cost (65–86% on the sweeps of 1000 lines or
  more). On bun-port the traceback still takes 43%: its 11 pairs that need a
  wide band have long paths.
- Against git's Myers (xdiff, best thread count) the GPU wins on all three real
  corpora (2.5× on git-log, 6.5× on bun-edit, 143× on bun-port in minimal mode)
  and on 17 of the 20 inputs. It ties at 0.1% and 5% edits (1.05×, 1.01×) and
  loses only at 1% edits (0.53×): Myers costs O((N+M)·D) and is cheap when D is
  small, while the bit-parallel DP always does about N·M/32 word steps. With
  many edits the gap grows: 5.3× at 20%, 9.6× at 50%.
- Against our own CPU version (cpudiff, same algorithm, full diff) the GPU is
  2.2–17× faster, more with more pairs (17× at 4096 pairs).
- lcs-cpu does less work (length only, no traceback, 64-bit words). The GPU,
  which also outputs the diff, is still faster on 12 of the 20 inputs (2.2× on
  git-log, 1.5× on size-50000). lcs-cpu stays ahead on small batches (1 to 64
  pairs: 0.4–0.7×), size-100 and size-1000, density-1 and density-20, and
  bun-port/def (0.84×).
- A single small pair does not pay: batch-1 and size-100 take about 0.4 ms on
  the GPU, against 0.1 ms for one xdiff thread (launches, copies, allocation).
- Warm and cold PCIe give the same time, and the copies are small next to the
  kernels (2–26% of the kernel time) and overlap them across streams.
