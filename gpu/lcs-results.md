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

The timer starts with the parsed line ids in a pinned host buffer, laid out
with each side aligned to 32 lines (a parser can write this layout directly).
It includes all device allocation, the uploads, all kernels, the host plan
steps between kernels, and the downloads. GPU context creation, kernel
compilation and module load are outside the timer.

## C reference (gpu/lcs-cpu.c)

The same algorithm on the CPU: 64-bit words, OpenMP over cases (dynamic
schedule). `LCS_REDUCE=1` does the same reductions as the GPU (trim, drop
one-side lines, trim again), then a certified band that doubles until it is
exact. The reductions made the C reference 1.0–2.5x faster than the previous
agent's best C numbers, so all scores below use the new, faster reference.
The best mode and thread count per corpus is in gpu/lcs-cpu-a06.tsv.
