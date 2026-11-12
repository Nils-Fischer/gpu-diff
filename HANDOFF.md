# Handoff: git xdiff in Bend 2

Purpose: port git's `xdiff/xdiffi.c` and `xdiff.h` to Bend 2, verify it with
Bend proofs and a differential fuzz, and run it on the GPU. Moved from a
MacBook Air (Apple Silicon, Metal) to `mediaserver` on 2026-11-09.

## Owner's standing rules

From the owner's global `AGENTS.md`:

- Output tokens are precious. Be succinct. Use ASD-STE100 Simplified Technical
  English and Orwell's six rules of writing.
- Prefer integration tests over unit tests. Never write change-detection tests
  or regression tests.
- Always run Python through `uv` (for example `uv run python ...`).
- Use Vite+ (`vp`) instead of `node`, `npm`, `pnpm`, or `bun`. To run
  TypeScript files directly, use `vp node file.ts` or `bun run file.ts`.

The owner's workflow for this project, verbatim:

> Work on this project in Bend 2. Before writing code, run `bend version` and
> `bend guide`, and read the complete output. Read `bend guide shaders` too
> before any parallel or graphical work. If Bend is missing, use the
> installation instructions at
> https://bend2.dev/notes/install-bend2-from-source/.
>
> Read the project's instructions and existing Bend files. Use
> https://bend2.dev/llms.txt to find examples for this task; each article is
> also available as Markdown.
>
> Write the laws before the code. State each requirement I describe below as a
> law in LAWS.bend, show me the law diff, and wait for my review before proving
> anything. An accepted law is never deleted or weakened to make a proof pass.
> Then implement the behavior, prove every law in PROOF.bend, and run
> `bend PROOF.bend` before claiming the requirements hold.
>
> Lay the project out like Bend's demos. main.bend holds the program under a
> header comment that gives its purpose, its expected output, and its run
> command; LAWS.bend imports it under a short alias and states the laws;
> PROOF.bend imports both and proves each law in a def of the same name. Keep
> decisions in pure functions over Data and the IO in a thin shell, so the laws
> can pin the pure part. Match every Result, close every handle on every
> branch, bound loops with Nat fuel, and keep `@unsafe` out of anything a law
> depends on.
>
> Write for the checker's rules. Define a def above its first caller. Put the
> shrinking argument first and recurse only on a pattern's smaller part. Match
> parameters and pattern-bound variables only, and pass a computed value to a
> helper that matches it. Annotate every operator as `(a + b : U32)` and every
> `<-` bind with its type. Write `+` for a second use of a Data value and
> nothing for a single use. Check with `bend file.bend --check-only` after each
> def.
>
> The checker accepts a slow program, so write for the runtime. A fork is
> `a b = f(x) g(y)` over two halves of equal work: split on a Nat depth with
> the midpoint at `i + (1 << p)`, and stop forking at leaves that run a tail
> loop over 8 to 64 items with scalar accumulators. A head-and-tail recursion
> over a list runs on one core, so use it only as a leaf's flat loop. Use Array
> for data you index or update in place, a tree for data a fork splits, and a
> list for data a leaf walks once. Write `+` only where a value needs a second
> use and Array.clone only where you need a second array; one second use makes
> every node of that datatype carry reference counts, shared or not, with an
> atomic per read on the GPU. Emit C with `bend file.bend -o file.c` and count
> `term_keep`, `ctr_take`, and `rfc_seal` inside your own defs; a new one is a
> regression to remove or explain.
>
> Build the target I will use. Run the native binary with
> `+RTS --threads 1 --gpu off` and with every core, confirm the same output,
> and report the ratio. Run `bend PROOF.bend --verdict` as the last check.
> Report the compiler version, commands, outputs, and any open holes. If a
> requirement is ambiguous or cannot be proved, explain it.

## Decisions the owner made

- Scope is `xdiffi.c` only: Myers split and `xdl_recs_cmp`, compaction with the
  indent heuristic, `xdl_build_script`, `get_indent`. Input is prepared records
  (`Rec{id, indent}`, equal ids mean equal lines). Out: `xprepare.c`, patience,
  histogram, `xemit.c`, regex, blank-line ignore. The goal is GPU execution.
- `minimal` stays in the law set "for now", although its proof is expected to
  be very hard. Prove the other laws first. Report it as open if it does not
  close.
- Law changes went through an adversarial reviewer (`gpt-6.1-sol`, high).
- The owner wants the fuzzing done by the agent itself.
- Real-git benchmark: Bun PR `oven-sh/bun#30412` ("Rewrite Bun in Rust"),
  provided it does not fill the disk.

## Current state

| Item | State |
|---|---|
| `LAWS.bend`, `SPEC.bend` | 14 laws, all type-check, all open. Two review rounds done. |
| `main.bend` | Full port, no `@unsafe`. `bend main.bend --check-only` prints `ALL PROOFS CHECK`. |
| `PROOF.bend` | 13 of 14 laws proved. Only `minimal` is open, so `bend PROOF.bend` prints `SOME PROOFS FAIL` with 1 TODO. The 13 pass `--verdict` in a scratch copy of `LAWS.bend` without `minimal`. |
| Fuzz | Runs against git's unmodified `xdiffi.c`. No mismatch so far. The larger fuzz was not run: the owner stopped the fuzzing on 2026-11-09. |
| Benchmarks, CPU ratio, GPU | Done on `cds2` 2026-11-10. See "Benchmark". |

Round 2 ended with `CHANGES REQUIRED` for two wording and redundancy edits. Both
are applied word for word, and no further review round ran.

The owner accepted the 14 laws on 2026-11-09. An accepted law is never deleted
or weakened.

## Design notes for the next worker

- `(a, b) = call(...)` is rejected: a destructuring let takes only a parameter
  or a field. Each `Array.get` would need its own continuation def. So the port
  uses no `Array`: read-only tables are perfect trees (`Tree`, `tree_get`),
  and K vectors are lists of scalars, highest diagonal first.
- Mutual recursion is refused. Loops with several stages are one def with a
  phase argument (`split_go` and `Phase`) or a phase `Nat` after the fuel
  (`go`, where `depth` passes unchanged and `ph` shrinks).
- Scrutinees must follow binder order, and no `let` may precede a match.
- Points in K vectors are biased by `bb`, and a diagonal `D` is `d + z` with
  `z = m + 1`, so C's negative values stay natural numbers.
- `Nat` compares natively in O(1) (`spin_Nat_is_eq` is a scalar compare), with
  a 2^48-1 native limit. Everything is `Nat`, so `minimal` stays true for
  all inputs. Do not add `U32` indexes without rechecking that.
- `compact` keeps changed runs as a list of groups. The other file is a table
  with one entry per boundary between unchanged lines, addressed by `k`.
- Planned proof route: `compare_aligned` needs only the split guard.
  `compare_fuel_enough` is arithmetic on box size. `compact_preserves` needs a
  local lemma per slide. `replays` and `well_formed` then follow.
  `block_added` and `block_removed` follow from the two trims. Bounds alone do
  not give cost equalities, so see `handoff/review1/REVIEW.md` finding 4.
- `bad_split` is not proved false. The fuzz checks that it stays 0, because the
  oracle prints `0 0` for both status flags.
- `get_indent` is not in the differential: the fuzz passes indents directly.
  Its four laws pin it, and review round 1 checked those laws against C.

## Proof notes

- `depth_of` used a fuel of 48, so a file over 2^48 lines lost table entries and
  `compact_preserves` was false. The fuel is now `n`. Behaviour on real inputs
  does not change, because the loop stops at `cap >= n`.
- Closures are affine, so a fact that a loop needs at each step must be `Data`.
  The table fact is one equality of a `TW` record (`W`, `TabW`), and the slide
  invariant is `J`.
- A `+` on a pattern inside a pair fails. Bind plainly and pass to a helper with
  `+` parameters.
- `%e : P` turns `P[b]` into `P[a]` for `e : {a == b}`. A match on a neutral
  argument may need every constructor listed.

### Minimal proof progress, 2026-11-10

`minimal` remains open. No changes to `main.bend`, `LAWS.bend` or `SPEC.bend`.
The added lemmas type-check; both `bend PROOF.bend` and `--verdict` still report
the one missing law. No explicit holes or unsafe definitions were added.

- `sf_acc`, `sf_bound`, `sf_matches` and `sf_greatest` characterize the forward
  snake. `sf_path` connects the real `slide_f` loop to a valid zero-cost path
  through bounded file segments, using `W` and `lookup`.
- `sf_monotone` proves that starting farther along the same diagonal cannot
  finish behind an earlier start with the same end boundary.
- `kf_choice` identifies the predecessor choice as `max(lo + 1, hi)`.
  `kf_values_width` and `kf_scan_order` prove the forward scan's width and its
  highest-diagonal-first recurrence, including a general accumulator.
- `kf_value_unbias` decodes the biased recurrence. `kf_extension` supplies
  the exact stored value, endpoint bounds and a valid snake witness when the
  chosen start is in the box. `sf_extend_path` appends that witness to a path
  reaching its start without changing the cost.
- `split_min_children` proves both child flags are always True in minimal
  mode. This includes fuel-out; it does not prove termination or split safety.

Forward dominance is now proved (`dom`, uncommitted on top of `42adb6d`). The
forward iterates are pure functions `fL`, `fhi`, `flo` of the edit count j,
because closures are affine and the invariant is needed twice per iteration.
`dom` says: every prefix path `q` (`ppv`, may pass a file end only on edits)
of exact cost j inside the box ends on diagonal `D` of window j, with
`D + 2i = fhi j`, `flo j + 2k = D`, and `bb + ex q <= gn(fL j, i)`. It needs
`z = m + 1`, `bb >= 1` and unequal heads (from the strip). Edge turn-back on
both sides is handled (`top_d`, `top_i`, `bot_d`, `bot_i`). Not yet linked to
`split_go`: `fstart_ok` relates `fstart` to `fnew`, but no lemma yet states
that the `PFwd` vector equals `fL j`.

Still open for `minimal`: forward soundness (each stored entry has a witness
path of cost at most j), the backward mirror (dominance and soundness), the
overlap check and parity lower bound, exclusion of virtual hits, fuel, and
assembly through `go`/`prep`/`compare`.

#### How to resume `minimal`

Tools in `handoff/proof/`:

- `expand.py` expands the macros used while writing proofs: `LN`, `LB`, `LS`,
  `LR`, `LH`, `LT`, `LG` (list types), `LEN(`, `APP(`, `APPS(`, `REV(`, and
  `CXP`/`CX` (the eight split parameters `ta, ha, tb, hb, n, m, z, bb`, with
  and without `+` and types). Write a batch in macro form, then
  `uv run python handoff/proof/expand.py < batch.bend >> PROOF.bend`.
- `check.sh` runs `--verdict` on a copy without the `minimal` law. It must
  print `ALL PROOFS CHECK`. `bend PROOF.bend --check-only` in the repo must
  report only `1 TODO found` (that TODO is `minimal`).

Bend lessons that cost time: `%e : P` with `e : {a == b}` turns goal `P[b]`
into `P[a]`, so use `sy` often. A matched parameter reused in a branch needs
`+` on the parameter. Pattern variables inside pairs cannot take `+`: pass
them to a helper with `+` parameters. Closures are affine, so a fact needed
twice must be a top-level lemma or a Data equality.

Plan for the open steps (all costs are exact edit counts, `pc`):

1. Forward soundness. For each index i of `fL j`, the stored value `v`
   satisfies: there is a `ppv` path `q` with `pc q <= j`, `bb + ex q == v` and
   the diagonal equation. Virtual points (past a file end) are allowed. Use
   `kf_extension` and `sf_extend_path` for the snake part.
2. Link to `split_go`: the vector in `PFwd` at edit count `ec` equals
   `fL ec` (use `fstart_ok`), and `fmin`/`fmax` equal `flo`/`fhi`.
3. Backward mirror of `dom` and soundness, for `bstart`/`bscan`.
4. Lower bound. A path of cost C splits after exactly j = ceil(C/2) edits
   (use `pdec`, `ppv_split`). By `dom` both halves land in the windows of
   iteration j, so the overlap check hits at iteration <= j. If no hit occurred
   before iteration ec, then `PLB(2ec - 1)` (odd box, forward check) or
   `PLB(2ec)` (even box, backward check). Parity: cost is congruent to n + m
   mod 2.
5. At the hit: the forward point (x, y) has cost <= ec by soundness. The
   backward point u <= x lies on the same diagonal. A path from (x, y) to the
   end exists with cost no greater than from u (backward distance does not
   grow forward along a diagonal; see `hdp`). Join with `lb_split`.
6. Exclude virtual hits: a virtual forward entry on a diagonal in the
   backward window gives a real path of cost <= 2ec - 3, against step 4.
   Corners: (0, 0) needs ec >= 1; (n, m) needs ec = 1, D = 1, which the
   head/tail strip excludes.
7. Fuel: the hit comes by iteration ceil((n + m) / 2); six phases per
   iteration fit `8(n + m + 4)`; `overlap` fuel `2ec + 6` covers the windows.
8. Assemble through `go`/`prep`/`compare`, define `minimal` in PROOF.bend,
   and run `bend PROOF.bend --verdict` in the repo.

Former obstacle: the global forward K dominance/reachability invariant over edit
count and the changing diagonal window. It must allow virtual points outside
the box. A checked scratch trace using the real edge, scan and overlap helpers
has A=[0,1], B=[2,1,3,4,5,6,7,8], n=2, m=8, z=9, bb=15. Its first three forward
vectors, highest diagonal first, are [16,15] (high 10), [17,17,15] (high 11),
[18,17,15] (high 10). All three backward overlap checks return FNone. The third
vector's first entry is (3,2), outside n=2. The eventual split is (2,4), with
both flags True. This refutes an invariant claiming every stored entry is a
valid in-box edit path; it is not a counterexample to the law. Backward K
correctness, shortest overlap, fuel/split safety and assembly remain open.

## Benchmark

`bench/` runs `main.bend` over real file pairs against git. Done 2026-11-10 on
`cds2` (`ssh cds2`, a university Slurm cluster lent for this project; partition
`class2`, 1 h job limit; node `a06`: 2x Xeon Silver 4216, 64 threads, TITAN
RTX 24 GB, CUDA 13.0). User-space tools there: Bend 2.0.40 (`~/.bend`), clang
21.1.8 (`~/opt/llvm`), git 2.54.0 (`~/opt/git`), uv. Data in `~/gd-data`.

- `bench/corpus.py`: pairs. `bun-port` (910 old `foo.zig` -> new `foo.rs` of
  Bun PR #30412), `bun-edit` (148 files changed in place), `git-log` (2,858
  files changed by git.git's last 1,000 non-merge commits).
- `bench/prepare.py`: cases (full files, equal lines get equal ids, git's
  `get_indent`, indent heuristic on), fork-tree order balanced by `core`
  times, and the cost check against `git diff --no-index --numstat`.
- `bench/bench.bend`: the batch driver. A perfect fork tree over the cases;
  `gpu` makes the diff one `!` call. Times the diff only (`IO.now`).
- `bench/core.c`: git's unmodified `xdiffi.c` on the same cases (OpenMP).
- `bench/build.sh`, `prep.sh`, `run.sh`, `job.sh`: build, case files, one
  corpus run, Slurm job (`sbatch bench/job.sh ~/gd-data build bun-edit:min`).

Every Bend output (1 thread, 64 threads, GPU) equals `core`'s output, and in
minimal mode every pair's cost equals `git diff --minimal` 2.54.0. git 2.43
(the cluster's) is not minimal on 2 `bun-edit` pairs: its `xprepare.c` can
discard lines with many matches; newer git guards that with `need_min`.

Diff time, median ms (GPU and 1-thread Bend: one run after a warm-up):

| corpus/mode | git e2e | core 1 | core 64 | Bend 1 | Bend 64 | Bend GPU |
|---|---|---|---|---|---|---|
| bun-edit min | 574 | 21 | 16 | 580 | 106 | 7,773 |
| bun-port min | 5,686 | 6,782 | 738 | 412,340 | 34,090 | >1,200,000 |
| bun-port def | 4,224 | 1,285 | 74 | 57,657 | 2,575 | 247,903 |
| git-log min | 10,701 | 586 | 86 | 29,540 | 2,766 | 104,965 |
| git-log def | 11,306 | 523 | 76 | 24,846 | 2,389 | 74,159 |

Bend on 1 thread is 28-61x slower than C. 64 threads give 6-22x. The GPU is
3-13x slower than 1 CPU thread: one lane runs one whole serial diff.

GPU lane stack: the runtime gives each of the 16,384 lanes 2^11 words
(`STAK_LEN`). `main.bend`'s non-tail recursion overflows it on cases of about
1,500 lines or more ("memory fault (machine stack overflow?)").
`bench/build.sh` builds `xgpu` from the emitted C with `STAK_LEN` 2^17
(16 GiB of the GPU heap) and runs with `+RTS --gpu 22GB`.

## GPU direction (decided 2026-11-10)

The Bend experiment is done: a proved, git-exact port, 28-61x slower than C
on one thread, and slower on the GPU than one CPU thread. Bend cannot express
the fast GPU shape: no block barriers, no shared memory control, one kernel
launch per round, an atomic per read of a `+` value. The owner chose Mojo for
the GPU version because it targets NVIDIA, AMD and Apple GPUs from one source.

The fast shape, in any language: Myers by rounds of edit cost D. In one round
every diagonal updates in parallel from the last round, so one thread block
takes one box, threads take diagonals, the K vectors live in shared memory,
and a barrier ends each round. Sub-boxes after a split are independent
blocks. Small pairs pack into one launch. Compaction and the script stay on
the host. The output can stay git-exact: the furthest-reaching values are
fixed by the last round, and a reduction in xdl_split's scan order picks the
same split and the same heuristic exits.

Gate for every change: output byte-equal to `bench/core.c` (git's
`xdiffi.c`) on the corpora and the fuzz. `main.bend` and `PROOF.bend` stay as
the proved specification. Benchmark target: beat `core` on 64 threads
(16, 738, 74, 86 ms; see "Benchmark").

Smoke test, `smoke/wave.cu` and `smoke/wave.mojo`: the same Myers-like round
kernel (snake over ids in global memory, shared K vector, barrier, warp max,
warp vote, block max; 288 blocks x 4096 rounds). Results on `a06`:

- Checksums equal: 10739682917345485952. Small variant (8 blocks x 64
  rounds): 8820936654735281453.
- CUDA 13.0 `nvcc -O3 -arch=sm_75`: 4.93 ms. Mojo 1.2.0 with max 26.7.0:
  5.19-5.42 ms.
- `compute-sanitizer` racecheck and memcheck: 0 hazards, 0 errors on both
  (small variant). They instrument Mojo kernels.

Mojo notes: the GPU library is in the `max` package, not in `mojo`
(`uv add mojo max`, 1.1 GB). Imports: `max.gpu`, `max.gpu.sync.barrier`,
`max.gpu.memory.AddressSpace`, `max.gpu.primitives.warp`,
`max.gpu.host.DeviceContext`, `std.memory.stack_allocation`,
`std.bit.pop_count`. `out` is a keyword. `warp.vote[DType.uint32](pred)`
needs its return type. `UnsafePointer` and positional `p[i]` are deprecated
(use `Pointer`, `p[unsafe_offset=i]`). A build without a GPU needs
`--target-accelerator nvidia:sm_75`. On `cds2`, build on the login node
(`~/mojo-smoke`, `nvcc` at `/usr/local/cuda/bin`) and run with `sbatch`
or `srun` on `a06`.

Portable warp width: use `WARP_SIZE` from `max.gpu`, never 32. It is 32 on
NVIDIA, Apple and AMD RDNA, and 64 on AMD CDNA (gfx942). A warp vote mask
must have one bit per lane: `warp.vote[DType.uint32]` on gfx942 crashes
LLVM ("Cannot select AMDGPUISD::SETCC"). `wave.mojo` takes the mask type
from `WARP_SIZE`. Module-level `comptime` values that use `WARP_SIZE` take
the device's value inside a kernel. On the Mac, `--target-accelerator`
`nvidia:sm_75`, `amdgpu:gfx942` and `amdgpu:gfx1100` all build; only Apple
ran.

Apple GPUs: Mojo compiles kernels to AIR for Metal. It needs macOS 15+ and
Xcode 16+ with the Metal toolchain. Xcode does not include the toolchain:
`xcodebuild -downloadComponent MetalToolchain` (839 MB). Without it, the
build stops with "Please make sure Xcode metal toolchain is installed". No
`compute-sanitizer` on macOS: race checks stay on `cds2`.

Apple result, 2026-11-10: Apple M3 (8 GPU cores), macOS 27.2, Xcode 27.0
(27A5218g), Metal toolchain 27A5218h (metal 32023.918), mojo 1.2.0, max
26.7.0 (same as Linux). `uv init --bare` wrote no `.python-version`, so uv
took Python 3.13; it does not matter. The program runs without changes to
the Metal path: shared memory, `barrier`, `warp.max` and `warp.vote` work.
Both checksums equal Linux. Kernel time: 41.2-43.0 ms (full), 0.25 ms
(small). The M3 is about 8x slower than the TITAN RTX here.

### Mojo xdiff and the hill-climbing loop (this Mac, 2026-11-10)

`gpu/xdiff.mojo` is the GPU version. It reads the case format of
`bench/core.c` and prints the same output. The Myers split runs on the GPU:
one block of 256 threads per box, threads on diagonals, K vectors in global
memory, block reductions in xdl_split's scan order. The recursion runs level
by level, with one launch for all boxes of a level. Compaction and the script
run on the host, one case per CPU task.

The owner's rule: output byte-equal to git's `xdiffi.c` makes a result valid.
Nothing else is a gate.

- `gpu/prep.sh` (once): builds `build/core_fair` from `gpu/core.c`
  (OpenMP through Homebrew libomp) and `build/oracle`, writes
  `<corpus>/<mode>.ref`, makes
  `~/gd-data/fuzz/all.cases` (11,090 cases: `fuzz/run.sh`'s profiles for seeds
  1-10, plus 200 `hx` cases for seeds 11-12), and writes core's median ms to
  `~/gd-data/core.tsv`. The corpus `.cases` files are copies from
  `cds2:~/gd-data`.
- `gpu/climb.sh "<note>"`: one attempt. It builds, runs the fuzz set once
  and each corpus 5 times, and compares every output with `cmp`. Score: the
  geometric mean over the six corpora of Mojo median ms / core median ms.
  Status `keep` means it is more than 2% better than the best kept score.
  Every attempt adds a row to `gpu/log.tsv`, also `drop` and `fail` rows.
  After `keep`, commit. After `drop` or `fail`, revert `gpu/xdiff.mojo`.
- stderr of `build/xdiff_mojo` has a stats line (levels, boxes, GPU, copy and
  host ms) to show where the time goes.

Fair baseline: `bench/core.c` also times one malloc per line to build fake
records (`xdl_prepare_env`), which is harness cost, not git's algorithm. On
git-log that was 72 of 72 ms on 8 threads. `gpu/core.c` is the same program
with the records built before the timer and ms with three decimals. Its
medians on 8 threads: bun-edit 0.93/0.91 ms, bun-port 68.9/402, git-log
9.5/14.1, fuzz 224. `gpu/log-v1.tsv` holds the round-1 scores against the
old baseline. Do not compare them with `gpu/log.tsv`.

Round 1 (a subagent, 9 attempts, old score 3.96 to 0.249): the program now
runs every case on the CPU, on 8 pthreads. The GPU path is still in the file
behind `gpu_pick()`, which returns False. Against `core_fair` the score is
0.680: bun-edit 0.61/0.56 ms, bun-port 56.5/287, git-log 6.4/8.8. Findings:
- CPU reads of `enqueue_create_host_buffer` memory are uncached: about 5.5
  ns per byte read. Copy to `alloc` memory, or read 16 bytes or more at once.
- `parallelize` runs at most 4 tasks at once (the 4 performance cores).
  `external_call["pthread_create"]` uses all 8.
- On the GPU, each level costs about 250 µs of launch and sync, and a box's
  work is serial along the edit cost. The CPU port won on every corpus.
- Compaction time was the loop over each line. A SIMD skip over unchanged
  runs cut it from 64 to 1.6 ms (git-log, one thread).

The owner's rule from round 2 on (2026-11-10): the GPU must do the work, or
we conclude that it is unusable for this. The Myers search
(`xdl_recs_cmp`: box trimming, `xdl_split` rounds, recursion) runs in GPU
kernels for every case. The CPU may parse, launch, manage queues and box
lists, copy, and run compaction and the script. It computes no K value,
snake or split decision. The program prints `gpu_cases <n> of <m>` on
stderr, and `climb.sh` fails an attempt unless n equals m. The CPU-only best
is tag `cpu-best` (1401134, score 0.680), logged in `gpu/log-cpu.tsv`. The
GPU rounds log to a new `gpu/log.tsv`.

Round 2 (GPU search required, 2026-11-10; 12 scored attempts, 5e5ab14): the
score went from 6.10 (old level-by-level path) to 1.91. Design: one persistent
kernel with a box ring in device memory (atomics). Warps take small boxes,
and their snakes compare ids across lanes. Boxes past 128 rounds or 1,024
diagonals go to 10 group workers of 256 threads. K vectors are in
threadgroup memory when they fit. Compaction runs on 8 CPU threads.

| Corpus | GPU ms | C 8 threads | CPU-only Mojo |
|---|---|---|---|
| bun-edit def / min | 2.8 / 2.8 | 0.93 / 0.91 | 0.61 / 0.56 |
| bun-port def / min | 113 / 303 | 68.9 / 402 | 56.5 / 287 |
| git-log def / min | 24.8 / 22.2 | 9.5 / 14.1 | 6.4 / 8.8 |

- The GPU wins only on bun-port min (0.75x of C), where very wide boxes keep
  256 threads busy. It about equals the CPU-only Mojo there.
- The limit is the chain of D dependent rounds per box. One `xdl_split`
  round costs 2-5 µs on a warp, against tens of ns on a CPU core.
  Throughput stops rising at about 128 warps. Most default-mode boxes are a
  few diagonals wide, so most lanes idle. Packing several boxes in one warp
  did not help.
- Fixed cost is about 1 ms per run (allocate, upload, launch, sync).
- Before t0 the program runs 10 ms of busy work with no input (`SPIN=0`
  turns it off) to raise the GPU clock. Without it, git-log min takes 38 ms
  (not 22) and bun-edit min 4.8 ms (not 2.8). The other corpora do not change.
- Commits 98ed802 to 590dda7 can deadlock when the box ring is full. This is
  fixed in 5e5ab14.
- Run-to-run noise is about ±10%.

TITAN RTX round (cds2 node a06, 2026-11-11; `gpu/climb-cds2.sh`,
`gpu/log-cds2.tsv`, baseline `gpu/core-a06.tsv`: C at its best thread
count). One scored attempt, then the owner stopped the round: score 6.32
(M3-tuned 3c15692) to 1.354 (1fa070d). The id upload is inside the timer.

| Corpus | GPU ms | C ms (threads) | GPU / C |
|---|---|---|---|
| bun-edit def / min | 5.54 / 5.57 | 2.70 / 2.64 (8) | 2.05 / 2.11 |
| bun-port def / min | 111.4 / 275.8 | 65.7 / 641.8 (32) | 1.70 / 0.43 |
| git-log def / min | 26.8 / 32.2 | 15.3 / 29.0 (32) | 1.75 / 1.11 |

- Cause of the slow start: the queue. 3c15692 took about 5 µs per box on
  every corpus, with 9 workers or 2,300. On the TITAN an atomic
  (`fetch_add`, `Atomic.store`) has 1.4 to 2.6 µs latency, but many run at
  once. A compare-exchange loop on one word gives one success per 2.5 to
  4.6 µs for the whole device. The old queue did one such loop per box.
- A volatile plain load (`p.load[volatile=True]()`) takes about 50 ns and
  sees the writes of other SMs. One word polled by all warps gives 1.3 G
  loads/s in total.
- Now: a warp takes cases with `fetch_add` and keeps the recursion on its
  own stack (the larger child waits, so 48 entries are enough). An idle
  worker takes a ticket (`fetch_add` on the ring head) and polls its own
  slot. A warp gives a child to the ring only while tickets wait. Group
  workers keep wide children and give narrow ones to the ring. No
  compare-exchange is left.
- Other measured costs: one `run_step` (128 ids) 1.5 µs on cold memory; one
  pass over the diagonals 0.25 µs on a warp and 0.55 µs on a group of 256
  threads; one dependent ALU step 2.5 ns; an SM is full at about 16 to 24
  warps of ALU work. Launch, sync and download: 0.05 ms. Starting 32 host
  threads cost 1.8 ms after the kernel; they now start while the GPU works.
- Not tried (next steps): `NTG`/`NBIG` tuning (144/48 is a first guess; 32 KB
  of threadgroup memory limits an SM to 2 threadgroups), the escalation
  limits (`ESC`, `EWIN`, `ESCD`, `EWIND`, `BLMAX`), a wider `run_step`,
  groups of 1,024 threads for the widest boxes, fewer host threads for small
  inputs, the three atomics of `push1` in parallel lanes.
- Verdict so far: the GPU beats C on bun-port min (0.43x), where wide boxes
  keep many threads busy, and is near C on git-log min. On narrow boxes one
  round costs a warp about 0.5 to 1 µs, against tens of ns on a Xeon core,
  so default mode needs more than 1,000 busy warps to equal 32 cores. The
  round stopped before this limit was measured.
- Never run the GPU binary on the Mac (it crashed the Mac three times).
  Diagnosis jobs: `. gpu/cds2-lib.sh; job <name> <minutes> "<command>"`.

### TITAN RTX follow-up (2026-11-12)

Three scored tuning attempts passed the byte-for-byte gate; none was kept.
Best score stays 1.3536, with the earlier per-corpus times above.

| Change | Score | Result |
|---|---|---|
| 288 groups, 24 wide workers | 1.5448 | DROP |
| 144 groups, 96 wide workers | 1.3664 | DROP |
| Eight host compaction threads | 1.3652 | DROP |

More narrow workers raised bun-port def/min from 111/276 to 157/384 ms.
More wide workers gave 102/312 ms. Eight host threads gave 107/302 ms;
bun-edit stayed near 5.4 ms. These results do not show a useful gain from
worker balance or fewer host threads. Stop after three drops. The GPU still
wins on bun-port minimal, but loses on the aggregate score. This does not
prove that another GPU design cannot win. Rounds per box, busy warps over
time, and idle lanes remain unmeasured; the earlier narrow-round estimate
is still an estimate.

Two copy failures preceded the first completed run; both are in the log.
Use /opt/homebrew/bin/bash for climb-cds2.sh on this Mac: /bin/bash fails
on its final uppercase status expansion, after it writes the score row.
No GPU program ran on the Mac. No code change was kept or pushed.

## Fuzz

```sh
clang -std=c11 -O2 -w -I fuzz fuzz/oracle.c -o fuzz/oracle
bend main.bend -o xdiff
fuzz/run.sh <first_seed> <seed_count> <cases_per_file>
```

Profiles: `small`, `edit`, `slide`, `snake`, `heur`, `big`, `hx`, `score`,
`bigslide`, `wide`. `big` has more than
65,535 total lines, because the cost cutoff `mxcost` is 256 below that, and it
fires before the long-snake exits can run.

Results on the Mac:

- `fuzz/run.sh 1 3 100`: 939 cases, 0 mismatches.
- `fuzz/run.sh 1 8 200`, before the `big` profile existed: 4,976 cases, 0
  mismatches.
- LLVM coverage: all in-scope lines of `xdiffi.c` ran. The unrun lines are
  `BUG()` calls, allocation failures, and out-of-scope algorithm branches.

**Coverage is not enough.** `handoff/mutation/mutate.py` injected 24 bugs into
`main.bend`. The corpus was 3 seeds of each profile. It caught 11, and 13
survived:

- snake limit 20->21
- `heur_min` 256->257
- `snake_down` length
- `snake_up` length
- `fheur` guard
- `bheur` guard
- `fcut` tie
- outdent penalty 24
- dedent penalty 23
- with-blank penalty 17
- indent weight 60
- slide limit 100
- diagonal edge

Classification on `mediaserver` (2026-11-09), with the new profiles `hx`,
`score`, `bigslide`, and `wide` in `fuzz/gen.py`:

- Killed (8): snake limit, `heur_min`, `snake_down`, `snake_up`, outdent 24,
  with-blank 17, indent weight, slide limit 100. `snake_down` needed 200 `hx`
  cases, more than `run.sh` makes by default.
- Equivalent by argument, not proved (4). `fheur guard` and `bheur guard`:
  `v = 2*min(p, q) > 4*ec >= 1028` forces both distances past 20. `fcut tie`:
  all sums on one scan have the same parity, so this off-by-one changes nothing;
  the mutant `fcut real tie` is the real tie, and it is killed. `diagonal edge`:
  the mutant changes only points with `i2 >= lim2`, which the heuristics and
  the cutoff ignore. An overlap there needs a box with no common line.
- Real gap (1): `dedent 23`. A C oracle with the penalty at 22 differs from git
  on some random sliders, but `score` does not reach those inputs.
- `blank weight` and `cut side tie` survived the baseline here and not on the
  Mac, so they depend on the corpus. `cut side tie` is killed by `hx`.
  `blank weight` was not re-run on the new corpus.

On NixOS run `fuzz/run.sh` through its `env` shebang.

Usage: `uv run python handoff/mutation/mutate.py <corpus_dir> <work_dir> [name_regex] [jobs]`.
The corpus directory holds files named `c.<seed>.<profile>.txt` from
`fuzz/gen.py`.

## Next steps, in order

1. Prove `minimal` in `PROOF.bend`. Stages 1 and 2 are done: edit paths (`pv`,
   `pc`), `PLB` lower bounds, `min_lb`, `lb_wrap`, `lb_split`, `lb_nil_l`,
   `lb_nil_r`. `min_lb` reduces the law to one obligation:
   `PLB(ch(Xd.compare(True{}, a, b)), Spec.ids(a), Spec.ids(b))`.
   Left: the furthest-reaching K invariant (forward and backward), overlap
   gives a point on a shortest path (`lb_split` needs `pf`, `pg`, and `lbt`),
   the split loop ends within its fuel and never returns a corner, and the
   assembly through `go`. Report it as open if it does not close.
2. Optional: close the `dedent 23` gap and run the larger fuzz.
3. `mediaserver` has no NVIDIA GPU or CUDA. Use `cds2` (see "Benchmark").
4. Performance: emit C, count `term_keep`, `ctr_take`, and `rfc_seal` in our
   defs, add a batch fork over file pairs, and measure 1 thread against all
   cores. Use `!` for the GPU.
5. Bun benchmark: shallow-fetch only the two commits of PR #30412 (1,009,257
   additions, 4,024 deletions, 2,188 files). Almost all of it is new files,
   which skip Myers. So pair each old `foo.zig` with its new `foo.rs`, and add
   the files changed in place. Compare cost against
   `git diff --no-index --minimal`; only minimal-mode cost is comparable,
   because real git also runs `xprepare.c`.
6. Last: `bend PROOF.bend --verdict`. Report the compiler version, commands,
   outputs, and open holes.

`bend2-fuzzer` (github.com/nicolas-abril/bend2-fuzzer) tests the Bend compiler
backends, not this program. With `--metal` or `--cuda` it can validate the
compiler on the GPU in use. It needs a compiler source checkout.

## Files

- `handoff/review1/REVIEW.md`, `handoff/review2/REVIEW.md`: both review reports
  with experiments and their C shim.
- `fuzz/vendor/`: unmodified `xdiffi.c` and `xdiff.h` from git master
  (LGPL-2.1), fetched 2026-11-09.

### Histogram preparation (2026-11-12)

CPU gate complete. See `gpu/histogram-results.md`, `gpu/hist-times-a06.tsv`,
`gpu/hist-measure-a06.tsv`, and `gpu/hist-levels-a06.tsv`. Reproduce with
`gpu/hist-prep-cds2.sh`. Git 2.54.0 passed 146 real-file/special numstat
checks. Oracle, baseline and instrumented output agree for all six inputs
and 11,090 fuzz cases. C medians of five, best of 8/16/32/64 threads:
bun-edit def/min 2.968/3.080 ms (8), bun-port 26.721/28.527 ms (32),
git-log 29.232/29.640 ms (32), fuzz 125.479 ms (32).

Correction: v2.54.0's XDF_DIFF_ALGORITHM_MASK includes NEED_MINIMAL.
Histogram fallback clears it. Minimal and histogram are exclusive CLI
algorithms; the last option wins. The histogram harness reads the case's
minimal field as metadata and models `--minimal --histogram`. Def/min
therefore have identical trees, with timing noise between runs. OR-ing
both bits would accidentally run Myers. The previous claim that histogram
keeps minimal was wrong. No Myers file or gate was changed.

Tree depth: bun-edit 13, bun-port 49, git-log 22. Search/compaction fallback
calls: 0/0, 21/195, 1/5 per label. The fuzz set covers real fallbacks,
no-common regions and >64 equal lines, so no new profiles were needed.
The pre-GPU estimate is 1.7–3.4 / 24.6–50.0 / 19.5–39.1 ms.
Decision: GO, since the lower estimates can beat C on several inputs.
The upper estimates lose; ordered index construction and dependent splits
must be measured. CPU job 806755 completed. No GPU program ran on the Mac.
GPU implementation and measured hill-climb results follow in the next commit.
