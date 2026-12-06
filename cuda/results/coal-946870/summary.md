# Final results (v2): Myers / bit-parallel x CPU / GPU

Replaces `../final-946744/summary.md`. Change since then: the Eq/V area of
the bit-parallel GPU kernels has a coalesced layout (below). Nothing else
changed; the Myers GPU, bpcpu, git and lcs-cpu code is the same.

All numbers: node a00 of the course server (NVIDIA TITAN RTX, 2 x Xeon Silver
4216, 64 threads), CUDA 13.0, December 3-4, 2026. Every tool computes the full
minimal diff (the kept lines) of every file pair; times in ms, from line ids
in memory to the diff on the host (GPU: allocation and copies included).

## The four cells

|              | CPU                                   | GPU                                  |
|--------------|---------------------------------------|--------------------------------------|
| Myers        | `xdiff`: git's xdiffi.c, minimal mode, OpenMP over pairs, best of 8-64 threads | `gpudiff --myers`: git's linear-space Myers (xdl_split), one warp per pair, the diagonals of each round over the 32 lanes |
| bit-parallel | `bpcpu`: 64-bit banded bit-parallel LCS + V kept in the band + traceback, OpenMP over pairs, best of 8-64 threads | `gpudiff`: skewed warp DP, wide-band retries, warp traceback |

Both GPU versions share the host pipeline (pinned memory, 4 streams x 8
groups, one device arena) and `k_reduce`. In both, the per-step global
accesses of a warp are coalesced: Myers reads and writes the diagonals d-1,
d, d+1 of 32 consecutive diagonals; the bit-parallel DP (since this version)
reads Eq and writes V of 32 consecutive slots.

## The optimization: coalesced Eq/V layout (course weeks 8-9)

Nsight Compute (job 946808) showed k_dp stalled on `lg_throttle` (the L1
queue of global memory instructions): 18.2 of 29.3 cycles per issued
instruction on size-50,000. Cause: in the skewed DP, lane l runs column
t - l at step t, and the area was column-major (column c at c * 32R), so the
32 addresses of one Eq load or V store were 32R - 1 ints apart: 32
transactions per warp instruction. New layout: (column c, slot s) at row
c + s, `eidx()` in core.h. At one step the lanes of a slot touch one row:
one 128-byte transaction. k_eq builds the area row by row (coalesced too).
Cost: min(nw, 32R) extra rows per case.

| k_dp (ncu)      | before: duration, cycles/instr | after (job 946871) |
|-----------------|-------------------|--------------------|
| git-log         | 3.80 ms, 9.4      | 1.46 ms, 4.2       |
| size-50,000     | 21.5 ms, 29.3     | 3.44 ms, 4.6       |

The remaining top stall is `short_scoreboard` (the shuffle of the carry),
inherent to the step. k_trace and k_myers are bound by dependent global
loads (`long_scoreboard`: walking back cell by cell; comparing lines along
a snake), which a layout cannot remove.

## Correctness (new code)

- `gpudiff`: test.sh, job 946888: 45 / 45 inputs (git's counts, valid diffs,
  stress, --noreduce, 1 stream, cold link, 8 streams); compute-sanitizer
  memcheck and racecheck exit 0.
- `gpudiff --myers`: 43 / 43, memcheck exit 0; `bpcpu`: 41 / 41 (jobs 946870,
  946890, 946907).

## Method

Each job: median of 5 runs per input and tool. Final table (`final_table.tsv`,
`scripts/combine.py`): per input and tool, the median over the jobs that ran
the same code on a00.

| tool          | jobs |
|---------------|------|
| gpudiff       | 946870, 946890, 946907 (new layout) |
| gpudiff-myers | 946675, 946744, 946870, 946890, 946907 |
| xdiff, xdiff-1| 943661, 946675, 946720, 946744, 946870, 946890, 946907 |
| bpcpu         | 946720, 946744, 946870, 946890, 946907 |
| lcs-cpu       | 943661, 946720, 946744, 946870, 946890, 946907 |

Job 946889 ran on node a01 and is left out. The new gpudiff times agree
within 1 % across the three jobs (git-log 7.05 / 7.11 / 7.07 ms).

## Real corpora (ms)

| input    | git (xdiff) | Myers GPU | bpcpu | BP GPU | lcs-cpu | git 1 thread |
|----------|------------:|----------:|------:|-------:|--------:|-------------:|
| bun-edit | 4.94        | 1.75      | 1.18  | 0.75   | 1.16    | 4.78         |
| bun-port | 815.3       | 63.4      | 7.03  | 4.27   | 6.57    | 6965         |
| git-log  | 38.3        | 42.3      | 37.9  | 7.07   | 33.8    | 106.5        |

## Where the speedup comes from

| input    | algorithm (git / bpcpu) | GPU for Myers (git / Myers GPU) | GPU for bit-parallel (bpcpu / BP GPU) | total (git / BP GPU) |
|----------|------:|------:|------:|------:|
| bun-edit | 4.2x  | 2.8x  | 1.6x  | 6.6x  |
| bun-port | 116x  | 12.9x | 1.6x  | 191x  |
| git-log  | 1.0x  | 0.9x  | 5.4x  | 5.4x  |

Sweeps:

| input       | git   | Myers GPU | bpcpu | BP GPU | algo | GPU Myers | GPU BP | total |
|-------------|------:|----------:|------:|-------:|-----:|----------:|-------:|------:|
| density 0.1 % | 3.89 | 5.66 | 4.36 | 2.66 | 0.89 | 0.69 | 1.64 | 1.47 |
| density 1 %   | 5.67 | 12.29 | 8.01 | 3.67 | 0.71 | 0.46 | 2.18 | 1.55 |
| density 5 %   | 12.38 | 17.07 | 12.66 | 3.98 | 0.98 | 0.73 | 3.18 | 3.11 |
| density 20 %  | 78.91 | 26.77 | 16.69 | 4.47 | 4.73 | 2.95 | 3.73 | 17.65 |
| density 50 %  | 200.34 | 55.44 | 26.03 | 7.79 | 7.70 | 3.61 | 3.34 | 25.72 |
| size 100      | 0.56 | 0.32 | 0.43 | 0.38 | 1.31 | 1.74 | 1.15 | 1.50 |
| size 1,000    | 1.54 | 1.14 | 1.23 | 0.61 | 1.25 | 1.35 | 2.00 | 2.50 |
| size 10,000   | 12.67 | 17.09 | 12.60 | 3.94 | 1.01 | 0.74 | 3.20 | 3.21 |
| size 50,000   | 111.50 | 90.24 | 75.82 | 19.57 | 1.47 | 1.24 | 3.87 | 5.70 |
| batch 1       | 0.48 | 0.85 | 0.18 | 0.40 | 2.65 | 0.56 | 0.45 | 1.20 |
| batch 8       | 1.02 | 1.98 | 0.82 | 0.77 | 1.24 | 0.51 | 1.06 | 1.32 |
| batch 64      | 2.87 | 2.39 | 2.22 | 0.97 | 1.29 | 1.20 | 2.29 | 2.95 |
| batch 512     | 8.50 | 3.39 | 8.12 | 2.34 | 1.05 | 2.51 | 3.46 | 3.62 |
| batch 4,096   | 40.73 | 11.65 | 31.81 | 18.87 | 1.28 | 3.50 | 1.69 | 2.16 |

## Reading

- Two independent gains. The algorithm (bit-parallel instead of Myers)
  removes the dependence on the number of changes D: 116x on bun-port (a
  rewrite), nothing on git-log (few changes). The GPU then gives the
  bit-parallel DP 1.6-5.4x on the real corpora and 2-4x on most sweeps.
- The GPU alone does not rescue Myers when D is small: Myers GPU is slower
  than git on git-log, density <= 5 % and size 10,000 (early rounds have few
  diagonals; the lanes wait for the longest snake). It helps when D is large
  (bun-port 12.9x) or on many small pairs (batch-4,096 3.5x).
- Best of the four: the bit-parallel GPU on every real corpus and every sweep
  except batch-1 (one small pair: the GPU's fixed ~0.35 ms; bpcpu or git on 1
  thread win) and batch-4,096 (4,096 tiny pairs: Myers GPU 11.6 ms, BP GPU
  18.9 ms; the bit-parallel pipeline launches 3 kernels per group and builds
  the Eq masks, where Myers needs one kernel).
- Tried and rejected: Myers diagonals of small boxes in shared memory (job
  946720), 1-11 % slower; the global arrays are already coalesced and cached.

## Limits (not implemented, with the reason)

- One warp per pair: on size-50,000 one pair still runs on one warp.
  Splitting the DP of one pair over several warps needs a carry chain
  between warps (PACT 2014 long-stream addition); with R = 2-4 words per lane
  in practice, one block barrier per step would cost about what it saves.
- Kernel fusion (BitGen): k_eq + k_dp + k_trace could be one kernel, which
  would help batch-4,096 most; not done, to keep the Myers / bit-parallel
  pipelines comparable.
- SIMD / AVX on the CPU: the carry chain inside one pair is sequential, and
  vectorizing across pairs needs gathers of the Eq masks; bpcpu already
  matches lcs-cpu.

## Files

- `myers-946870.out`, `myers-946890.out`, `myers-946907.out` (+ `times-*.tsv`):
  the three a00 bench jobs on the new code (`times_myers.tsv` = 946870).
- `myers-946889.out`: same bench on a01, not used.
- `test-946888.out`: gpudiff correctness. `ncu-946871.out`: the new profile.
- `final_table.tsv`: the cross-job medians above.
