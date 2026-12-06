# gpudiff: minimal line diff of many file pairs on the GPU (CUDA)

`gpudiff` computes, for a batch of file pairs, a **minimal** edit script: the
fewest inserted plus deleted lines, the same cost as `git diff --minimal`. It
uses the bit-parallel LCS formulation (Crochemore et al., in the family of
Myers' 1999 bit-vector algorithm), which maps well to GPU warps.

The Mojo version in `../gpu/lcs.mojo` was the prototype. It computed only
the LCS length. This CUDA version keeps its design and adds the traceback,
so it outputs the diff itself.

## Pipeline

Input: prepared files, one integer id per line (equal ids = equal lines),
as git's `xprepare.c` makes them. The longer file of a pair gives the rows (bits of a
word), the shorter one the columns (the DP walks them one by one).

| Step | Kernel | Parallelism | What it does |
|---|---|---|---|
| 1 | `k_reduce` | one block per pair | trims the common prefix and suffix; drops the lines whose id is not in the other file (hash table in global memory); packs the kept lines with a block scan; trims again. Each step keeps the LCS exact. |
| 2 | `k_eq` | one warp per 32 columns | Eq bit masks of the band: bit i of word w is 1 when row 32w+i equals the column. |
| 3 | `k_dp<R>` | one warp per pair | the DP `V = (V + (V & Eq)) \| (V & ~Eq)` on 32·R words per column. Lane l holds words l, l+32, …; word w runs column c at step c+w, so the carry from word w−1 comes from the lane below one step earlier: one `__shfl_sync` per step, no barrier. Eq loads of the next 32 steps are in flight during the current ones. V of every column is written back over its Eq word. |
| 4 | `k_trace` | one warp per pair | walks back from the end of both files. A match in the band is taken; otherwise one bit of the stored V says whether the row or the column is the changed line. A warp vote tests 32 diagonal (or 32 left) steps at once, and a run of 1 bits in one V word removes several rows in one step. |

The band: a column updates only a window of 32·R words around the diagonal.
The result is exact when the number of inserted lines it finds is within the
band (`ins_limit` in `core.h`); otherwise the pair runs again with a wider
band (R = 2 … 64), and all such pairs of a round run together.

Host side: the pairs are sorted largest first and split into groups of
equal size. Each group runs on its own CUDA stream (upload, 4 kernels,
download), so the upload of one group overlaps the kernels of the previous
one. Input and output buffers are pinned. All device memory is one arena,
with sizes known from the input, so there is no host round trip before the
DP.

## Files

| File | Content |
|---|---|
| `core.h` | code shared by GPU and CPU: band, Eq build, the per-lane DP (`Lane`), traceback |
| `host.h` | input, memory layout, CPU reductions, wide-pass rule, output, checker |
| `gpudiff.cu` | the GPU program |
| `cpudiff.cpp` | CPU reference of the same algorithm, and `--emu`: the kernel's lane code in a simulated warp |
| `scripts/test.sh` | correctness on a GPU node (all inputs against git, sanitizers) |
| `scripts/bench.sh` | timing against `cpudiff`, lcs-cpu and git's xdiff; GPU time per kernel and copy (nsys) |
| `bpcpu.cpp` | optimized CPU bit-parallel full diff (lcs-cpu's 64-bit banded DP, plus V kept in the band and the traceback), the CPU cell of the 2 x 2 comparison |
| `scripts/bench_myers.sh` | the 2 x 2 comparison in one job: Myers / bit-parallel x CPU / GPU (xdiff, `gpudiff --myers`, `bpcpu`, `gpudiff`), all full minimal diffs checked against git |
| `scripts/breakdown.py` | reads `nsys stats` CSV output into one line per input |
| `scripts/gen_sweep.py` | synthetic inputs: file size, edit density, batch size |
| `scripts/stress.py` | large random pairs that make the band slide |

## Build and run

```sh
make            # build/gpudiff (needs nvcc, sm_75 by default: ARCH=sm_80 make ...)
make cpu        # build/cpudiff and build/oracle only (no CUDA needed)

build/gpudiff --check CASES > counts.txt      # one changed-line count per pair
build/gpudiff --script hunks.txt CASES        # also the hunks of every pair
build/oracle CASES > ref.txt && cmp counts.txt ref.txt   # same as git --minimal
```

Options: `--check` verifies that every diff is valid and has the printed
cost; `--noreduce` skips step 1's reductions; `--cold` skips the untimed
PCIe warm-up; `--streams S --chunks C` set the overlap (default 4 and 8).
stderr gives the time from the parsed ids in pinned memory to the marks on
the host, device allocation included.

`--script` writes per pair: the cost, then `i,n,j,m` hunks (n lines from
line i of file a replaced by m lines from line j of file b, 0-based).

On the course server (class2, TITAN RTX):

```sh
srun -p class2 -N 1 --gres=gpu:1 -t 30 bash scripts/test.sh
```

## Checks done without a GPU

`cpudiff` gives the same counts as git's xdiff in minimal mode on all fuzz
profiles of `../fuzz/gen.py`, on 60 large random pairs, and on the sweeps,
with and without reductions, and its diffs pass `--check`. `cpudiff --emu`
runs the GPU kernel's lane code (`Lane` in `core.h`) in a simulated warp
and gives the same results, so the skew, slide and gate logic is checked
before any GPU run.
