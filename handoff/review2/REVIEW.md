# Round 2 review

No project file was changed. SHA-256 checks match for `LAWS.bend`, `SPEC.bend`, and `main.bend`. No mathematical law failed the finite C checks. Two edits remain before acceptance.

## Findings, highest severity first

1. **MISSTATED — `main.bend:33–35`, split and fuel status contract.** “A corner” includes two valid split points. For `[0] -> [1]`, the unchanged C splitter returns `(1,0)` in **both** minimal modes, inside the box `(0,0)..(1,1)`. Rejecting every corner sets `bad_split` on valid C behavior. Only the two diagonal corners prevent progress. Also, an empty box can have zero fuel without exhaustion: `compare([],[])` starts with size/fuel zero and must succeed through the empty-side case.

   Replace that comment with this exact text; keep the `Run` declaration:

   ```bend
   # the result of xdl_recs_cmp. ran_out: after trimming and handling
   # empty sides, a box needed a split but had zero fuel.
   # bad_split: xdl_split returned a point outside the trimmed box, or
   # either diagonal corner: (off1, off2) or (lim1, lim2).
   # Off-diagonal corners are valid. Either failure marks the residual
   # box changed, so the marks stay aligned.
   ```

   This is a contract wording defect, not a counterexample to `compare_fuel_enough`. Evidence: `extra-results.log`, `fuel-examples.log`.

2. **REDUNDANT — `LAWS.bend:26–30`, `same_is_empty`.** Instantiate `block_added` with `p=a`, `q=Nil{}`, `r=Nil{}`. It forces `cost(diff(f,a,a))=0` for every flag. `well_formed` requires each hunk to have positive cost; therefore the script is `Nil{}`. `block_removed` gives the same derivation.

   Concrete check: for `a=[Rec{0n,Col{0n}}]`, replacing the line by itself costs 2 and fails the block laws. Inserting a zero-size hunk costs zero but fails `well_formed`. There is no wrong implementation that this law alone excludes once those laws hold.

   Replace the entire `same_is_empty` comment/declaration with:

   ```bend
   # DERIVED: same_is_empty follows from block_added with an empty block
   # and well_formed, which requires every hunk to have positive cost.
   ```

   Keep both block laws unchanged. This leaves 14 laws, rather than adding a filler law to retain 15.

## Objections A–E

- **A — ACCEPT.** `compare_fuel_enough` need not prove that C always returns a proper split. After trimming, let box size be `s`. With initial depth fuel `|a|+|b|`, the caller maintains `fuel >= s`. A guarded split gives each child size at most `s-1`; pass `fuel-1` separately to both children. A rejected split stops immediately and sets only `bad_split`. Empty-side cases precede the fuel check. This argument needs no K-vector invariant. Proper C splits, including heuristic exits, remain a differential-fuzz assertion as requested.

  The C-split harness passed 9,101 inputs/modes: 95,757 splits, 200,615 box visits, maximum depth 123, zero exhaustion, zero invalid splits. Its initial masks exactly matched the original shim in every case. Forced invalid splits on `[0] -> [1]` gave `ran_out=False`, `bad_split=True`, aligned all-changed masks in both minimal modes. Empty/empty gave both flags false. A shared per-call budget failed on `[0,0] -> [1,1,1,0,1]`: seven visits exhausted size-seven fuel before the last required split; depth fuel succeeded with nine visits. Thus the named bad fuel policy is actually rejected. These are finite checks, not a proof of all C split exits.

- **B — ACCEPT.** In pure Bend, returning only file a's mask removes any result channel through which `compact` could change file b's mask. The caller retains `mb`. An additional unchanged-other law would restate this interface. This depends on keeping the implementation within Bend's safe pure code.

- **C — ACCEPT.** Prefix trimming consumes at least `p`. The shorter file's remainder is then a suffix of `q`, which suffix trimming exhausts. This holds with repeated IDs and an empty block. No split is needed, so neither flag changes the argument. C passed 30,768 insertion calls and 30,768 deletion calls, with **7,692 of each in each flag mode**, without failure. All-mode quantification avoids making the minimal-mode guarantee depend on the unfinished `minimal` proof.

- **D — ACCEPT.** Deriving fuel internally removes an irrelevant caller choice. The sum of input lengths suffices with the ordering/guard above. `build_script` needs only masks: their lengths give both file lengths, and their zero entries pair the unchanged records. The hypothesis supplies content alignment. Direct C construction was checked before any compaction, not just after it.

- **E — ACCEPT; round 1 runtime claim corrected.** Base defines Nat operations structurally for checking, but Bend 2.0.40 emits native scalar comparisons. In `nat-probe.c:1279`, generic `spin_Nat_is_eq` computes `(_a_0 > _b_0) + (_a_0 >= _b_0)` and tests the resulting comparison tag. It does not walk either Nat. A compiled loop with varying operands from 200,000 upward made 1,000,000 equality checks and returned the expected `500000n`; total process wall time was 0.26 s, including startup. A constant-operand timing alone could permit compiler hoisting, but the generic emitted function settles this issue. There is no unary-comparison reason to replace Nat IDs with U32. The native representation has a checked `2^48-1` limit (`NAT_IMM`); mathematical Nat remains unbounded. This check establishes no GPU throughput claim.

## New contracts and predicates

- **`compact_preserves` — sound as stated.** `marks_ok(Marks{ma,mb},a,b)` is symmetric under swapping both files and masks. It exchanges the two length checks and reverses a symmetric elementwise ID equality. `symmetry.bend` proves the general Boolean equality and transports the live hypothesis; the Bend checker reports `ALL PROOFS CHECK`. The second pass therefore preserves alignment and b's change count. Returning only a's mask makes a's count the only count that this pass can change. No extra law is needed. Identity compaction remains allowed here; placement parity belongs to the differential fuzz.

- **`build_faithful` — sound as stated.** Every pair of aligned masks has the same number of zero entries. Pair these zeros in order; collect the changed runs between them into one hunk. This gives separated, nonempty hunks, correct bounds and replay, and exactly the supplied masks. It also handles all-changed, all-unchanged, and empty files. File contents are unnecessary to construct the hunks. `Valid` and `script_marks` are both needed: coverage alone permits adjacent hunks, empty hunks, or overruns.

- **SPEC additions — no defect found.** `ran_out` selects the second Run field, independently of the third; `marks_of` selects the first. `same_ids` checks equal lengths and ordered IDs. `unmarked` truncates mismatched lists, but `marks_ok` first requires exact mask lengths, so truncation cannot admit a malformed mask. `changed` counts true entries. `pick` uses True for file 1 consistently. `covered` uses half-open intervals, so a zero count covers nothing. `mask_go` generates exactly the requested number of entries, starting at zero; `script_marks` selects the correct sides. The unchanged `wf` rejects zero hunks and overruns; `apply` is a replay function, with bounds supplied separately by `wf`.

- **Quantities/hypotheses — no remaining error found.** The five implementation stubs plus 15 law bodies give exactly 20 TODOs and no declaration error. The corrected premises are live affine binders. Reused data has `+`; the competitor script in `minimal` does not need `+` merely because it occurs in several types. An affine equality can supply both components of a conjunction through one rewrite; `duplicate` in `symmetry.bend` checks this explicitly. The four indent laws now cover arbitrary suffixes, mixed whitespace, and early saturation. U32 values above 255 retain the stated non-space extension; the C shim casts them to bytes, so those values were not used as C counterexamples.

No **FALSE**, **TOO WEAK**, or qualifying **MISSING** law was found. In particular, always setting `bad_split=True` survives these laws but fails the explicitly required fuzz assertion; it does not justify another law under the requested rule. A pipeline-equality law would restate the intended composed definition.

## Wrong implementations rejected

Examples show IDs; unused indent metadata can be zero.

| Law | Named wrong implementation / witness |
|---|---|
| `replays` | Emit no hunks for `[0] -> [1]`. |
| `well_formed` | Emit an overrun replacement `Hunk{0,0,2,2}` for one-line files; clipped replay alone can accept it. |
| `same_is_empty` | Redundant; no separate mutant, as shown above. |
| `block_added` | Fast whole-file replacement for `[0,2] -> [0,1,2]`: cost 5 instead of 1. |
| `block_removed` | Fast whole-file replacement for the reverse case: cost 5 instead of 1. |
| `indent_keeps_cost` | In fast mode, use cost 2 for `[0,1] -> [1,0]` without indent and full replacement cost 4 with indent. |
| `minimal` | Greedy first match for `[0,1,2] -> [1,2,0]`: cost 4 instead of 2. |
| `compare_fuel_enough` | Shared per-call fuel; the size-seven witness above exhausts it. |
| `compare_aligned` | Mark every line unchanged for `[0] -> [1]`. |
| `compact_preserves` | Clear a's only change for `[0] -> []`; or slide `[False,True]` to `[True,False]` for `[0,1] -> [0]`, crossing unequal IDs. |
| `build_faithful` | Replace both files despite all-false masks; or append two deletion hunks across a parallel join with no unchanged gap. |
| `indent_spaces` | Always return column zero for nonblank lines: `[SPACE,X]` needs column 1. |
| `indent_blank` | Always return Blank for whitespace: 200 spaces needs column 200. |
| `indent_tab` | Handle only one tab: `[TAB,TAB,X]` must equal 16 spaces followed by X. |
| `indent_line_end` | Treat CR as end of input: `[CR,X]` must have the same column as `[X]`. |

## Commands and results

Run from this directory unless an absolute path is shown. File creation, reads, searches, and hashes are omitted below. All Python commands used `uv`.

```sh
export PATH="$HOME/.bend/bin:$PATH" BEND_NO_TELEMETRY=1
bend --help
bend /Users/nilsfischer/Code/gpu-diff/LAWS.bend --check-only
# SOME PROOFS FAIL; exactly 20 TODOs, expected.

clang -std=c11 -O2 -Wall -Wextra -Werror -shared -fPIC \
  -I ../review ../review/shim.c -o libreview.dylib
clang -std=c11 -O2 -Wall -Wextra -Werror -shared -fPIC \
  -I ../review probes.c -o libprobes.dylib
# Both pass. Rebuilt probes after adding first-split inspection.
uv run python check2.py
uv run python extra2.py
uv run python fuel-examples.py
# No property failure. See results.json and the matching logs.

bend symmetry.bend --check-only
bend spec-examples.bend --check-only
# Both: ALL PROOFS CHECK.
bend symmetry.bend --verdict
# NOT VERIFIED by kernel: Lean executable absent.
# Requires Lean v4.34.0 or a built kernel in BENDTT.

bend nat-probe.bend -o nat-probe.c
bend nat-loop.bend -o nat-loop
/usr/bin/time -p ./nat-loop +RTS --threads 1 --gpu off
# 500000n; real 0.26, user 0.00, sys 0.00.
```

`probes.c` includes the unchanged round 1 shim, which includes the unchanged supplied `xdiffi.c`. It adds a depth-fuel caller around the real splitter, a direct build wrapper, and split inspection. The fuel caller is an experiment, not a claim that C has fuel. It checks its masks against the original shim. The direct builder receives the original arbitrary masks before compaction; its output is checked against the actual test IDs independently.

New results: 61,536 block pipeline calls; 6,007 direct arbitrary-mask builds; 24,028 compaction passes, including the swapped second pass, both indent modes, and per-occurrence metadata; 9,101 fuel inputs/modes; and 11,050 strengthened tab checks. Block cases include exhaustive binary triples through length 3, exhaustive ternary triples through length 2, 2,000 random triples, and 120 large triples. Fuel cases include exhaustive binary pairs through length 5, random inputs, cutoff-scale inputs, and the round 1 large-snake/cutoff shapes. No property failed. The expected shared-fuel mutant failed, and the forced invalid split exercised only `bad_split`.

Not verified: full project proofs, kernel certification (Lean missing), all possible C inputs or heuristic exits, new coverage or sanitizer runs, general minimal-cost DP checks in this round, a Bend port or its fuel implementation, GPU compilation/execution/ownership/performance, native Nat overflow behavior beyond source inspection, allocation failure, or out-of-scope preparation/emission. The project hash check covers the three requested inputs; all experiment outputs are under `review2/`.

VERDICT: CHANGES REQUIRED
