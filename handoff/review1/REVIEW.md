Review of LAWS.bend, SPEC.bend, and main.bend

No project file was changed. All files below are in this review directory. The three project files have the same SHA-256 hashes before and after review.

1. **minimal, indent_spaces, indent_tab, indent_line_end — MISSTATED.** Their proof premises are erased. In Bend 2.0.40, an erased proof cannot supply live proof evidence. Both returning an erased equality and rewriting with it fail with `expected: -e; observed: e`. The same function with a live equality checks. This is a proof blocker beyond the known difficulty of minimality.

   Exact binder replacements:

   ```bend
   # minimal
   for v: Spec.Valid(s, a, b)
   # indent_spaces and the existing indent_tab
   for e: {Spec.is_space(h) == False{} : Bool}
   # indent_line_end
   for e: {Spec.is_line_end(c) == True{} : Bool}
   ```

   Keep `+` on reusable data. Erased numeric indices are different: they can remain erased when used only in types. The corrected full law file is [corrected-LAWS.bend](corrected-LAWS.bend). Its only changes are these binders and the stronger tab law below. It still has 13 open laws and two stub bodies. The checker accepts its declarations and reports the expected 15 TODOs; no proof has been supplied.

2. **indent_tab / get_indent coverage — TOO WEAK.** A function can remove all CR/LF bytes, count initial spaces, handle one tab only when the next byte is non-space, and return Blank for other tab cases. This meets all four original indent laws. It returns Blank for `[9,9,88]`, `[9,32,88]`, and TAB followed by 192 spaces. C returns Col{16}, Col{9}, and Col{200}. This mutant also handles the early 200-column clamp. Its sampled original-law checks pass in [mutants.log](mutants.log).

   Replace indent_tab with this law, which expands a tab before *any* suffix:

   ```bend
   law indent_tab:
     for +k: Nat
     for +t: List<&2, U32>
     {Xd.get_indent(List.append(&2, U32, Spec.spaces(k), 9 <> t)) == Xd.get_indent(List.append(&2, U32, Spec.spaces(Spec.tab_stop(k)), t)) : Xd.Indent}
   ```

   With the live premises in the other laws, this covers mixed spaces/tabs, trailing whitespace, and saturation during whitespace. C passed 6,630 mixed-tab checks.

3. **need_min=false — MISSING.** Even after fixing the quantities, all current diff statements admit this implementation: in minimal mode use an optimal script; otherwise return no hunks for equal IDs and replace both whole files for every unequal pair. Ignore the indent flag. Every current law holds. For `[0,2] -> [0,1,2]`, it costs 5 instead of C's 1.

   Add `one_block` in [proposed-laws.bend](proposed-laws.bend): inserting or deleting an arbitrary contiguous block inside shared context costs exactly the block length, also in fast mode. This is a real fast-mode guarantee from the initial prefix/suffix trimming. C passed 8,000 block insertion/deletion checks.

   Do not strengthen this to global minimality in fast mode: C produced cost 1068 versus optimum 1060 for the reproducible input in [nonminimal-example.json](nonminimal-example.json), seed 50401, first pair of 700-line inputs over 50 IDs.

4. **The planned “bounds alone prove twelve laws” argument — FALSE.** Bounds and strict progress can establish script validity, with matched-boundary trimming, correct base cases, compaction preservation, and faithful script construction. They do not imply shared_head/shared_tail. A bounded, progressive splitter can produce cost 2 for `[0,1] -> [1,0]` and cost 4 after adding common ID 2 at either end. The executable witness is in [mutants.py](mutants.py). All splits pass the bounds and progress guard, and depth fuel is total size.

   Shared-boundary cost equality needs optimality or a separate theorem about context and fuel invariance. indent_keeps_cost needs split decisions independent of the indent flag and per-pass change-count preservation. The four get_indent laws need their own scan argument.

   A useful split guard permits edge points but excludes both whole-box corners. Its exact progress condition, in addition to coordinate bounds, is:

   ```bend
   Nat.is_lt(Nat.add(off1, off2), Nat.add(p1, p2))
     && Nat.is_lt(Nat.add(p1, p2), Nat.add(lim1, lim2))
   ```

   Depth fuel `n1+n2`, decremented once and passed separately to both children, is enough under this condition. Handle empty boxes before fuel exhaustion. A single shared call budget is different: even a one-line mismatch can need three calls for total size two. The total-size depth argument does not bound all iterations of compaction's nested slide/merge loops. Those need separate progress measures and fuel bounds.

5. **compare, compact, build_script contracts — MISSING.** The public diff laws hide the phase invariants. Exact proposed declarations, with no implementations, are in [review-api.bend](review-api.bend); exact laws are in [proposed-laws.bend](proposed-laws.bend), with independent predicates in [review-spec.bend](review-spec.bend).

   | Proposed law | Requirement | Named wrong implementation rejected |
   |---|---|---|
   | compare_complete | Total-size depth fuel completes without a fuel/invalid-split fallback | Spend a shared fuel unit per visited call |
   | compare_aligned | Mask lengths match files; unmarked ID sequences are equal | Mark every record unchanged |
   | compact_preserves | Preserve aligned unmarked sequences and each file's changed-line count | Clear all marks; slide across unequal IDs |
   | compact_other_unchanged | One pass leaves the other file's flags intact | Apply the slide to both masks |
   | build_faithful | Produce a Valid script with exactly the supplied masks | Replace both files regardless of flags; split one run into adjacent hunks |

   These are contracts for the actual implementation phases, not disconnected alternative functions. No pipeline-equality law is proposed: it would merely restate a composed definition. For compaction, identity passes these invariants. Placement, alignment preferences, and scores remain covered by the agreed C differential fuzz. No extra placement law is required here.

   The C experiments checked mask alignment after comparison and both passes, per-file count preservation, and exact script-to-mask correspondence. Another 10,000 calls used arbitrary aligned masks, including nonminimal masks, rather than only masks produced by Myers. All passed.

6. **all_added, all_removed, shared_head, shared_tail — REDUNDANT.** Cut them before accepting the laws if each retained law must reject an implementation that the others admit. well_formed alone forces the two empty-file results: there can be only one hunk, at zero, with the full opposite length. shared_head/shared_tail follow from replays, well_formed, and minimal, plus the common-boundary property of edit distance. They can remain derived lemmas but add no implementation constraint. No replacement law is needed.

7. **main signatures / GPU execution — OK, with design limits.** None of the current signatures blocks a pure proof or GPU compilation. List is a valid flat-scan representation; it is not an efficient random-access table for repeated Myers index lookups. Partition the work, then give each branch its own mutable workspace or owned array subtree. Base's shared Array.fork/Array.join are @unsafe, so they cannot be used in a dependency of these laws. A single sequential C-style K-vector workspace cannot be reused concurrently by both branches.

   Nat IDs are exact, but Base's Nat comparisons and arithmetic recurse structurally. U32 IDs can reduce hot-path work only with an injective mapping or a stated size bound; truncation would equate distinct IDs. Keep proof fuel in Nat. Borrowing matters more than merely adding `+`: inspect emitted code for shared-list reference counts, as SHADERS.md directs. The present records and signatures are far below 247 words. The risk arises only if later continuations carry wide records/workspaces.

   Output equality cannot require parallel execution: a serial implementation returns the same value. `diff!(...) == diff(...)` would not reject one. Use the mask/build contracts to prove branch-join correctness, and inspect fork structure and benchmark on the device to establish GPU execution. In particular, build the script from joined masks, or merge adjacent boundary hunks; simply appending child scripts can violate well_formed.

   U32 “bytes” need a boundary policy. C accepts 0..255; Bend accepts more. Treating all other U32 values as non-space is a consistent total extension of the present laws. Casting first is not: 265 becomes TAB and contradicts indent_spaces with k=0 and h=265. This is outside C's byte input domain, not a C counterexample. Similarly, Col values above 200 and inconsistent metadata for equal IDs are outside actual prepared-record inputs. No current law requires the C heuristic's placement on those extra values.

Every existing law, separately

C verdicts below refer to byte inputs and successful computation, without allocation failure. “True” is supported by source analysis and finite experiments, not a completed formal proof.

| Law | Verdict | C evidence / wrong implementation rejected |
|---|---|---|
| replays | OK; true | Prefix/suffix trimming preserves equal IDs; slides preserve the unmarked sequence. Rejects always-empty script on `[0] -> [1]`. |
| well_formed | OK; true | build_script consumes maximal changed runs and one equal unchanged record between them. Rejects unchecked overrun replacement, e.g. Hunk{0,0,100,100} for one-line files; apply alone clips it. |
| same_is_empty | OK; true | Entire input trims away, in both modes. Rejects replacing identical nonempty files in fast mode. |
| all_added | REDUNDANT; true | One insertion run at zero; follows from well_formed. |
| all_removed | REDUNDANT; true | One deletion run at zero; follows from well_formed. |
| shared_head | REDUNDANT; true | Common-prefix edit-distance property in minimal mode. Bounds-only countermodel: cost 2 becomes 4. |
| shared_tail | REDUNDANT; true | Common-suffix edit-distance property in minimal mode. Same countermodel. |
| indent_keeps_cost | OK; true | Initial comparison ignores indent flag; each slide exchanges one changed and one unchanged flag. Merges absorb existing changed runs. Both passes preserve each count. Rejects flag-dependent full replacement versus optimal matching in fast mode. |
| minimal | MISSTATED premise; mathematical claim true | With nreff=nrec and identity references, exact Myers finds minimum insert/delete cost. Both compaction passes preserve it. Rejects first-match greedy alignment: `[0,1,2] -> [1,2,0]` can cost 4 instead of 2. |
| indent_spaces | MISSTATED premise; byte claim true | Stops on non-space or at early clamp. Rejects constant zero indentation at `[32,88]`. |
| indent_blank | OK; true | 199 spaces is Blank; 200 spaces reaches the clamp before end-of-line. Rejects always-Blank whitespace handling. |
| indent_tab | MISSTATED premise and TOO WEAK; byte claim true | Original tests only a tab followed immediately by non-space. Replace as above. |
| indent_line_end | MISSTATED premise; byte claim true | CR/LF add zero columns and scanning continues. Rejects treating CR as a column or a terminating byte: `[13,88]` must equal `[88]`. |

Every spec helper

| Helper | Verdict | Reason |
|---|---|---|
| ids | OK | Keeps line order and ignores indent, as record equality requires. |
| cost | OK | Counts insertions plus deletions, not hunk count or replacement-as-one. |
| apply | OK with wf | Nat.sub saturates, and take/drop clip. It is deliberately not a validator. Malformed overrun hunks can replay correctly; wf excludes them. |
| wf | OK | Monotone endpoints and the final bounds imply every earlier hunk is in range. Nonnegative counts cannot recover from an overrun. Subtraction is exact under these inequalities. Positive inter-hunk gaps in file 1 imply positive equal gaps in file 2. Tail lengths are checked. |
| Valid | OK | Combines shape and replay. Restricting competitors to normalized, nonempty, separated hunks does not exclude a minimum script. Removing empty hunks and merging adjacent ones preserves cost. Its hypothesis must be live when used as evidence. |
| is_space | OK for bytes | Git's sane_ctype classifies exactly TAB, LF, CR, SPACE. VT and FF are non-space here; using libc isspace would be wrong. Verified against git's ctype.c and sane-ctype.h. |
| is_line_end | OK | Exactly CR/LF, the whitespace bytes that add no columns. |
| spaces | OK | Exactly n copies of byte 32, in order; structural recursion terminates. |
| tab_stop | OK | k + (8 - k%8); the remainder is below 8, so truncated subtraction is exact. At a multiple of 8 it advances by 8. |
| blank_or_cap | OK | True maps to Blank; False to Col{200}. indent_blank passes n<200, matching C's early return. |

Primary upstream sources used only to check the shim's missing headers/utilities: [xtypes.h](https://github.com/git/git/blob/master/xdiff/xtypes.h), [xdiffi.h](https://github.com/git/git/blob/master/xdiff/xdiffi.h), [xmacros.h](https://github.com/git/git/blob/master/xdiff/xmacros.h), [xutils.c](https://github.com/git/git/blob/master/xdiff/xutils.c), [ctype.c](https://github.com/git/git/blob/master/ctype.c), [sane-ctype.h](https://github.com/git/git/blob/master/sane-ctype.h). The reviewed algorithm is the supplied local xdiffi.c.

Commands and results

Run from this directory unless the command uses an absolute path. Read/search/hash commands are omitted.

```sh
export PATH="$HOME/.bend/bin:$PATH" BEND_NO_TELEMETRY=1
bend /Users/nilsfischer/Code/gpu-diff/LAWS.bend --check-only
# Expected: SOME PROOFS FAIL, 15 TODOs.
bend live-hypothesis.bend --check-only
# ALL PROOFS CHECK.
bend erased.bend --check-only
bend erased-rewrite.bend --check-only
# Both reject erased evidence: expected -e, observed e.
bend corrected-LAWS.bend --check-only
# Only the expected 15 TODOs.
bend proposed-laws.bend --check-only
# Only 11 TODOs: six new laws and five stub bodies, no declaration errors.

clang -std=c11 -O2 -Wall -Wextra -Werror -shared -fPIC -I . shim.c -o libreview.dylib
uv run python check.py
uv run python extra.py
uv run python arbitrary-marks.py
uv run python mutants.py
uv run python nonminimal.py

clang -std=c11 -O1 -fprofile-instr-generate -fcoverage-mapping -shared -fPIC -I . shim.c -o libcoverage.dylib
LLVM_PROFILE_FILE="$PWD/coverage.profraw" uv run python coverage.py
LLVM_PROFILE_FILE="$PWD/coverage-extra.profraw" uv run python coverage-extra.py
xcrun llvm-profdata merge -sparse coverage.profraw coverage-extra.profraw -o coverage.profdata
xcrun llvm-cov show libcoverage.dylib -instr-profile=coverage.profdata ../src/xdiffi.c
xcrun llvm-cov report libcoverage.dylib -instr-profile=coverage.profdata ../src/xdiffi.c

clang -std=c11 -O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer -I . sanitize.c -o sanitize
./sanitize
# 12,400 C pipeline calls: ASan/UBSan clean.
```

The shim includes the unmodified supplied xdiffi.c, uses nreff=nrec, identity reference_index, hash=id, and false sentinels at -1 and nrec. It supplies Git's four-byte whitespace predicate and the upstream bogosqrt. Each record has bytes that reproduce its input indent. The wrapper calls xdl_do_diff, compact(a,b), compact(b,a), then build_script in xdl_diff's order. Out-of-scope algorithm/emission/regex stubs abort if called. No real xprepare or xemit is used.

Property experiments made 379,909 C pipeline calls, plus 10,000 arbitrary-mask compact/build calls. Exhaustive input sets were binary IDs at lengths 0..6 (16,129 pairs) and ternary IDs at lengths 0..4 (14,641 pairs), in all four flag modes. Added 10,000 random small pairs, 160 pairs at lengths 520..899, 1,200 coverage pairs, existing-ID common boundaries, and four large/slide cases. Exact dynamic programming checked minimal cost 84,260 times. Original indent claims passed 225,199 checks over every byte value, spaces 0..220, and selected suffixes. No existing mathematical law failed in these checks. See results.json, extra-results.json, coverage.log, arbitrary-marks.log, and sanitize.log.

Source coverage confirms both long-snake heuristic exits above 256, both cutoff choices, merge restarts, slide-to-other alignment, indent scoring, blank-scan caps, and the 100-line sliding limit. Coverage was 77.95% of lines and 71.66% of branches of the whole supplied file, which includes excluded emission/regex code. This is not full branch coverage.

Not verified: any complete Bend proof; middle-snake optimality in Bend; GPU compilation/execution, scheduling, borrow code, or speed; every fuel bound inside split/compaction; allocation failure and integer-overflow-scale C inputs; all possible bytes/metadata sequences; upstream preparation or excluded algorithms/emission. The extra U32/Indent domain policy remains a design choice, not a demonstrated C bug.
