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
| `PROOF.bend` | Does not exist. Nothing is proved. |
| Fuzz | Runs against git's unmodified `xdiffi.c`. No mismatch so far, but see the mutation result. |
| Benchmarks, CPU ratio, GPU | Not started. |

Round 2 ended with `CHANGES REQUIRED` for two wording and redundancy edits. Both
are applied word for word, and no further review round ran.

The owner has not yet seen the final law diff. The previous thread promised to
show it before any proof. **Show the final `LAWS.bend` and `SPEC.bend` and get
the owner's OK before you write `PROOF.bend`.**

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

## Fuzz

```sh
clang -std=c11 -O2 -w -I fuzz fuzz/oracle.c -o fuzz/oracle
bend main.bend -o xdiff
fuzz/run.sh <first_seed> <seed_count> <cases_per_file>
```

Profiles: `small`, `edit`, `slide`, `snake`, `heur`, `big`. `big` has more than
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

The survivors are unclassified. For each one, decide whether it is an
equivalent mutant or a corpus gap, and extend `fuzz/gen.py` for the gaps. The
penalty survivors probably need a corpus with richer indentation.

Usage: `uv run python handoff/mutation/mutate.py <corpus_dir> <work_dir>`.
The corpus directory holds files named `c.<seed>.<profile>.txt` from
`fuzz/gen.py`.

## Next steps, in order

1. Finish the mutation work above and run a larger fuzz.
2. Show the owner the final law diff and wait for the OK.
3. Write `PROOF.bend`, one def per law, with `minimal` last.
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
