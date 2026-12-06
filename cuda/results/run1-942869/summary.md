# Benchmark results (job 942869, 3 Dec 2026)

Node a01: NVIDIA TITAN RTX (driver 580.65.06, CUDA 13.0), 2 × Intel Xeon Silver 4216
(64 hardware threads), gcc 13.3. Median of 5 runs (3 for xdiff-1), in ms. Each time
covers only the diff, from the parsed ids to the result on the host; for gpudiff it
includes the device allocation and every transfer. Raw data: `times.tsv`.

Every gpudiff output equals git's minimal changed-line counts (oracle), and
`--check` accepts every diff (column `check` = ok on all 20 inputs).

Tools: gpudiff = this program (full diff with traceback); lcs-cpu = the same
bit-parallel LCS on 64-bit words with OpenMP, **length only**; xdiff = git's
xdiffi.c (Myers), OpenMP over pairs, best of 8/16/32/64 threads; xdiff-1 = one thread.

| Input | gpudiff | cold | lcs-cpu | xdiff (threads) | xdiff-1 | vs xdiff | vs xdiff-1 | vs lcs-cpu |
|---|---|---|---|---|---|---|---|---|
| real/bun-edit/min | 1.62 | 1.61 | 1.05 | 4.9 (8) | 4.8 | 3.05 | 3.0 | 0.65 |
| real/bun-port/min | 8.79 | 8.76 | 6.20 | 818.1 (32) | 6952.4 | 93.13 | 791.4 | 0.71 |
| real/git-log/min | 41.45 | 41.44 | 33.64 | 38.5 (8) | 106.2 | 0.93 | 2.6 | 0.81 |
| real/bun-edit/def | 1.61 | 1.60 | 0.96 | 5.1 (8) | 4.8 | 3.17 | 3.0 | 0.59 |
| real/bun-port/def | 8.80 | 8.72 | 7.20 | 123.0 (32) | 1274.8 | 13.98 | 144.8 | 0.82 |
| real/git-log/def | 41.51 | 41.50 | 33.63 | 29.1 (32) | 82.9 | 0.70 | 2.0 | 0.81 |
| sweep/size-100 | 0.39 | 0.38 | 0.45 | 0.9 (8) | 0.2 | 2.21 | 0.5 | 1.14 |
| sweep/size-1000 | 1.88 | 1.89 | 0.82 | 1.5 (8) | 2.3 | 0.82 | 1.2 | 0.44 |
| sweep/size-10000 | 25.77 | 26.33 | 12.89 | 12.6 (32) | 61.6 | 0.49 | 2.4 | 0.50 |
| sweep/size-50000 | 94.72 | 94.34 | 72.49 | 111.5 (64) | 1197.7 | 1.18 | 12.6 | 0.77 |
| sweep/density-0.1 | 9.45 | 9.37 | 4.94 | 3.8 (16) | 9.1 | 0.40 | 1.0 | 0.52 |
| sweep/density-1 | 23.83 | 23.60 | 7.87 | 5.5 (16) | 16.5 | 0.23 | 0.7 | 0.33 |
| sweep/density-5 | 25.89 | 25.97 | 10.54 | 12.1 (32) | 61.7 | 0.47 | 2.4 | 0.41 |
| sweep/density-20 | 26.48 | 26.51 | 14.22 | 78.6 (64) | 626.8 | 2.97 | 23.7 | 0.54 |
| sweep/density-50 | 33.62 | 33.76 | 23.26 | 200.8 (32) | 3176.9 | 5.97 | 94.5 | 0.69 |
| sweep/batch-1 | 0.79 | 0.79 | 0.17 | 0.6 (8) | 0.1 | 0.75 | 0.1 | 0.22 |
| sweep/batch-8 | 1.64 | 1.63 | 0.72 | 1.1 (8) | 1.0 | 0.70 | 0.6 | 0.44 |
| sweep/batch-64 | 4.76 | 4.56 | 1.88 | 2.9 (16) | 5.0 | 0.60 | 1.1 | 0.39 |
| sweep/batch-512 | 10.05 | 9.67 | 6.16 | 8.5 (32) | 42.3 | 0.85 | 4.2 | 0.61 |
| sweep/batch-4096 | 28.69 | 29.23 | 24.54 | 40.5 (64) | 342.9 | 1.41 | 11.9 | 0.86 |

Speedup columns = baseline time / gpudiff time (> 1: the GPU is faster).
Sweeps are in minimal mode. size-N: 64 pairs of N lines at 5% edits; density-p:
64 pairs of 10k lines with p% edits; batch-B: B pairs of 2k lines at 5% edits.

## Where the GPU time goes (nsys, real/git-log/min, 2336 pairs)

| Kernel | GPU time (ms, summed over 8 groups) | Share |
|---|---|---|
| k_trace (one thread per pair) | 43.4 | 69.2% |
| k_dp<1,32> | 15.3 | 24.4% |
| k_reduce | 2.7 | 4.3% |
| k_eq | 1.3 | 2.1% |

Transfers (pinned): 7.8 ms host to device and 4.5 ms device to host, of which
3.9 + 3.6 ms are the untimed 32 MB warm-up copies; they overlap the kernels
of other streams. Wall time of the timed part: 41.5 ms, 0 wide rounds.

## Reading

- The GPU wins where Myers is slow, that is when there are many changes
  (Myers costs O((N+M)·D)): bun-port 93× faster than 32-thread xdiff
  (791× than one thread), density-50 6.0×, density-20 3.0×, size-50000 1.2×.
- Myers wins when the changes are few (density 0.1–5%, git-log): its cost
  falls with D, while the bit-parallel DP always does about N·M/32 work.
- lcs-cpu is faster everywhere except size-100 (1.14×), but it computes only
  the LCS length. On git-log the DP kernel alone (15.3 ms) is about 2× faster
  than lcs-cpu (33.6 ms); the serial traceback (69% of the GPU time) is the
  bottleneck.
- Warm and cold PCIe give the same time: the transfers are small and overlap.
