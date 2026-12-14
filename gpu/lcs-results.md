# GPU LCS length: go/no-go for a GPU line diff

Step 1 of the plan: compute the LCS length (in lines) of every case on the GPU,
and find out if the GPU is fast enough to make a full diff worth building.
The minimal change count is `n + m − 2·LCS`.

All numbers come from cds2 node a06: TITAN RTX (sm_75) and 2x Xeon Silver 4216
(64 threads). Each number is the median of 5 runs.

## Design (gpu/lcs.mojo, gpu/lcs-bridge.c)

The previous designs ran the bit-parallel DP over the whole table (or a wide
band) of every case. The DP is a serial chain of column steps, so the largest
case set the time. The new design first makes the tables small, then runs the
DP in a band that is just wide enough.

1. **Trim the common prefix and suffix** (`k_trim`, one thread per line,
   warp vote, atomic min per case).
2. **Drop the lines that occur on one side only** (`k_insert`, `k_keep`).
   A per-case hash table holds the ids of the longer side. A line that has no
   partner on the other side can never be in the LCS. This is exact.
3. **Pack the remaining lines** (`k_pack`). The host computes the prefix sums
   of the keep masks (one small round trip).
4. **Trim again** (`k_trim2`): after the drop, new common ends appear.
5. **Eq words of a diagonal band** (`k_eq1`): for each column and each of the
   32 words of the band window, the bit mask of rows that equal the column's
   line. A lane holds the 32 row ids of its word and compares.
6. **Bit-parallel DP** (Crochemore et al.: `V = (V + (V & Eq)) | (V & ~Eq)`),
   one warp per case. A lane holds one 32-bit word of V (R words in the wide
   passes). **The lanes are skewed in time**: word w runs column c at step
   c + w. So the carry of word w−1 comes from the lane below, one step
   earlier: one `shuffle` per step, no ballot, no barrier, no global memory.
   The Eq words of the next batch of steps are loaded while the current batch
   computes (double buffering).
7. **Certified band.** The window holds 32·R words (1024·R rows) and slides
   with the column. Matches outside the window are ignored, so the band result
   is a lower bound of the LCS. If the number of inserted lines
   `m − LCS_band` is within the band's reach, no optimal path can leave the
   band, and the result is exact. Otherwise the case runs again with a wider
   window (R = 2 … 64), sized from the bound that the failed pass gives.
   A window that covers all rows is always exact.

Each step of 1–4 is exact for the LCS length, so the gate holds by
construction; the gate run checks it on every case.

Steps 3 and 7 changed during the climb: the prefix sums of step 3 now run on
the GPU (`k_bcount`, `k_scan`, `k_meta3`), and the host only reads back the
size of the Eq buffer. The wide passes of step 7 run all widths in one
`k_eqw` and one `k_dpw` launch per round.

The timer starts with the parsed line ids in a pinned host buffer, laid out
with each side aligned to 32 lines (a parser can write this layout directly).
It includes all device allocation, the uploads, all kernels, the host plan
steps between kernels, and the downloads. GPU context creation, kernel
compilation and module load are outside the timer.

**PCIe warm-up.** When idle, the TITAN's PCIe link drops to gen 1
(nvidia-smi: `pcie.link.gen.current = 1`). The first timed upload then runs
at ~5 GB/s, with ~1 ms stalls. One untimed 32 MB copy through separate
buffers, just before the timer, brings the link up, as it would be in a busy
diff server. This is the largest single gain of the climb (bun-edit
1.43 → 0.48 ms). Both numbers are below: "warm" (default) and "cold"
(`LCS_COLD=1`). For a fair match, the C reference also starts its OpenMP
thread pool before its timer.

## C reference (gpu/lcs-cpu.c)

The same algorithm on the CPU: 64-bit words, OpenMP over cases (dynamic
schedule). `LCS_REDUCE=1` does the same reductions as the GPU (trim, drop
one-side lines, trim again), then a certified band that doubles until it is
exact. The reductions and the warm thread pool made the C reference 1.0–3x faster
than the previous agent's best C numbers. All scores below use the new,
faster reference. The best mode and thread count per corpus is in
gpu/lcs-cpu-a06.tsv ("reduce": the reduced band; "hybrid": the full table
with sparse masks).

## Results (job 852860; C: job 852805)

Gate: **PASS.** In both the warm and the cold run, all 5 runs of every corpus
and of fuzz gave the exact minimal change count of every case
(`cmp` with `~/gd-data/*/*.lcs-ref`, from gpu/lcs-oracle.c).

Times in ms, median of 5 runs. GPU split: alloc / upload / kernels (with the
host plan steps) / download. "C LCS" is the best mode and thread count of
gpu/lcs-cpu.c. "xdiff" is git's C xdiff (gpu/core-a06.tsv).

### Warm link (score)

| corpus | GPU total | split | C LCS (threads, mode) | xdiff | GPU/C | GPU/xdiff |
|---|---|---|---|---|---|---|
| bun-edit/def | 0.498 | 0.017 / 0.176 / 0.288 / 0.018 | 0.869 (8, reduce) | 2.700 | 0.57 | 0.18 |
| bun-edit/min | 0.495 | 0.007 / 0.184 / 0.286 / 0.018 | 0.828 (8, reduce) | 2.639 | 0.60 | 0.19 |
| bun-port/def | 2.155 | 0.019 / 0.670 / 1.437 / 0.029 | 2.776 (16, hybrid) | 65.68 | 0.78 | 0.03 |
| bun-port/min | 2.156 | 0.009 / 0.681 / 1.437 / 0.029 | 3.275 (32, hybrid) | 641.8 | 0.66 | 0.003 |
| git-log/def | 12.43 | 0.191 / 5.003 / 7.179 / 0.053 | 17.89 (32, reduce) | 15.29 | 0.69 | 0.81 |
| git-log/min | 12.41 | 0.211 / 5.011 / 7.137 / 0.052 | 17.40 (16, reduce) | 28.98 | 0.71 | 0.43 |
| fuzz/all (not scored) | 40.34 | 0.427 / 20.81 / 19.00 / 0.098 | 27.61 (32, reduce) | 175.9 | 1.46 | 0.23 |

**Main score (geomean GPU / C LCS): 0.665** — the GPU is 1.50x faster.
**Second score (GPU / xdiff): 0.105.**

### Cold link (`LCS_COLD=1`)

| corpus | GPU total | split | GPU/C | GPU/xdiff |
|---|---|---|---|---|
| bun-edit/def | 1.365 | 0.006 / 1.045 / 0.292 / 0.022 | 1.57 | 0.51 |
| bun-edit/min | 1.361 | 0.006 / 1.044 / 0.290 / 0.021 | 1.64 | 0.52 |
| bun-port/def | 3.236 | 0.007 / 1.748 / 1.448 / 0.033 | 1.17 | 0.05 |
| bun-port/min | 3.298 | 0.009 / 1.794 / 1.462 / 0.033 | 1.01 | 0.005 |
| git-log/def | 14.16 | 0.186 / 6.748 / 7.166 / 0.056 | 0.79 | 0.93 |
| git-log/min | 14.16 | 0.207 / 6.743 / 7.154 / 0.058 | 0.81 | 0.49 |
| fuzz/all | 41.38 | 1.296 / 20.77 / 19.22 / 0.100 | 1.50 | 0.24 |

Cold-link score: **1.118** (the GPU is slower than C). Second score: 0.176.

Previous best GPU ("rolling", 1d13ac0): bun-edit 13.5, bun-port 18.7,
git-log 201–210, fuzz 2068 ms. The new design is 25–50x faster.

### Where the git-log time goes (warm, phase trace; each phase waits)

upload 4.75 · trim 0.36 · hash insert 0.46 · keep 0.32 · second plan 0.05 ·
Eq alloc 0.19 · pack 0.16 · trim 2 0.22 · Eq build 0.89 · DP pass 1 1.73 ·
wide Eq 0.17 · wide DP (R = 2, two cases) 2.70.
The upload (36 MB at ~7.6 GB/s) is 40% of the total. The two DP passes are the
serial chains of three cases with 30–33K columns each.

## ns per column (single-case probes, gpu/lcs-trace-node.sh)

| case | columns in the DP | DP kernel | ns / column |
|---|---|---|---|
| bun-edit largest (12401 x 12425), `LCS_NOREDUCE=1` | 12,401 | 0.691 ms | **56** |
| bun-edit largest, reduced | 0 (only one-side lines differ) | 0.01 ms | — |
| git-log largest (33659 x 33661), reduced | ~33,350 | 1.50 ms | **45** |
| git-log largest, `LCS_NOREDUCE=1` | 33,659 | 1.86 ms | 55 |
| git-log case 0 (D = 2487), reduced, R = 1 | ~32,150 | 1.75 ms | 54 |

The previous design took ~1,993 ns per column on the bun-edit case. The target
was below 100 ns. The bare step (gpu/lcs-probe.mojo, no loads) costs 30 ns on
this card. The rest is the Eq loads and the window logic.
Wide windows cost more per step: R = 2 ≈ 90 ns. A full-table case without
reductions (bun-port case 320, 7968 x 10362, D = 16642) needs R = 16 and takes
21.8 ms; with the reductions it takes 0.47 ms.

## Hill climb (gpu/lcs-log-cds2.tsv)

| attempt | change | score | status |
|---|---|---|---|
| v2 | GPU reductions + skewed band DP (scored against the new C reference) | 1.429 | baseline |
| a1 | one device arena, one upload copy | 1.220 | keep |
| a2 | Eq build: shuffle instead of runtime SIMD index | 1.115 | keep |
| a3 | double-buffered Eq loads in the DP | 1.084 | keep |
| a4 | wide batches R·B = 64 | 1.215 | drop |
| a5 | native atomic min in the trims | 1.210 | drop (upload noise; kernels faster) |
| a6 | second plan on the GPU | 1.051 | keep (contains a4, a5) |
| a7 | a6 without a4 | 0.969 | keep |
| a8 | untimed PCIe warm-up | 0.558 | keep |
| a9 | one wide launch for all widths; lists before the timer | 0.536 | keep |
| a10 | R = 1 batches of 64 steps | — | fail (wrong counts: step masks are 32-bit) |
| a11 | starting width from the size difference (up to R = 8) | 0.547 | drop |
| a12 | as a11, up to R = 2 | 0.532 | drop (< 2%) |
| final | a9, C reference with a warm thread pool | 0.665 | baseline |

The climb stopped after a10–a12 brought no gain of more than 2%, and the
user asked to wrap up. Untried: overlap of the upload with the first kernels
(streams work in this Mojo version, but it needs a chunk-major layout; at
most ~1.3 ms on git-log) and a multi-warp DP for the wide cases.

## Verdict for step 2: **no-go** (for "the GPU beats a good CPU")

- On the same algorithm, with the same reductions, the GPU is **1.50x faster
  than 64 CPU threads with a warm link, and 0.89x (slower) with a cold link**.
  That is too small and too fragile a margin to justify a GPU diff.
- The GPU time is bounded by things the GPU cannot change: the upload (40% of
  git-log), ~15 launches and waits (~0.3 ms, half of bun-edit), and the serial
  column chain of the largest case (30–33K columns at ≥ 45 ns).
- The large win against git's xdiff (score 0.105) comes from the algorithm,
  not from the GPU: the C bit-parallel LCS with the same reductions beats
  xdiff by a similar factor (bun-port 2.8 vs 65.7 ms; bun-edit 0.87 vs 2.7 ms).
  The one exception is git-log/def, where xdiff's default heuristics (15.3 ms)
  beat both.
- **Recommendation:** build step 2 (path recovery, compaction) on the CPU,
  with the bit-parallel band DP and the reductions. The GPU becomes worth it
  only if the line ids are already on the GPU (for example, if the GPU also
  hashes the lines). Then the kernel time alone, 7.2 ms against 17.9 ms on
  git-log, gives about 2.5x.

## What path recovery would add (estimate, not measured)

- **Store the band.** The DP writes its window words per column: 128 B per
  column at R = 1. git-log: 1.37M columns, 175 MB of writes, ~0.4 ms of
  bandwidth. The writes do not lie on the step chain.
- **Traceback.** Serial per case, about n′ + m′ steps. With the 32 columns of
  a step block fetched into shared memory as one coalesced load (~1 µs), then
  ~20–30 ns per step, the largest git-log case takes ~1.5–2.5 ms. Cases run in
  parallel, so the cost is about the largest case plus the wide cases: about
  +2–3 ms on git-log, +0.5 ms on bun-port, +0.1 ms on bun-edit.
- **Map back and download.** Dropped and trimmed lines go back into the
  change map (one scan), and (n + m) change bits go down: 1 MB for git-log,
  ~0.3 ms.
- **Compaction** (git's `xdl_change_compact`) is serial per file and cheap.
  On the CPU it overlaps with the next batch.

In total, about +25–35% on the GPU (git-log ~12.4 → ~16 ms). The CPU's
traceback runs from cache at a few ns per step and costs it about +15–25%.
So the expected full-diff margin falls to about 1.2–1.3x with a warm link and
below 1x with a cold one. This supports the no-go.
