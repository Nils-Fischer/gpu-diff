# Histogram CPU gate, a06, 2026-11-12

Decision before the GPU implementation: **GO**. Wide scans and few search
fallbacks give a real chance of a win on several inputs. This is a model,
not a measured GPU result. The upper estimates lose on every input.

## Git behavior and checks

Git 2.54.0 passed 146 numstat comparisons (24 selected real pairs per
corpus, both input labels, plus three special pairs; selections overlap).
The exact command and assertions are in `hist-integration.py`.

Correction to the earlier handoff: Git v2.54.0 includes NEED_MINIMAL in
XDF_DIFF_ALGORITHM_MASK. Both histogram fallback and compaction fallback
clear it. `diff.c:set_diff_algorithm` makes minimal and histogram exclusive;
the last option wins. The harness models `--minimal --histogram`, so the
case's minimal field is read as metadata. Def and min run the same algorithm.
This uses the unmodified vendor header, histogram and xdiffi sources.
Do not OR histogram and minimal: xdl_do_diff would select Myers instead.

Fallback reclassifies the supplied identities and calls Git's exact record
trim/cleanup and Myers search. This replaces Git's byte parsing, since the
harness bytes encode indentation only. All fallback allocations, counts,
cleanup and search are timed. Main prepared records are outside the timer,
as in the Myers baseline. Both compactions and script creation are timed.

The original 11,090 fuzz cases cover all requested special paths: 1,806
cases have a line repeated more than 64 times, 116 nonempty pairs are
identical, and 145 nonempty pairs have disjoint identities. The largest
repeat is 398. Instrumentation counts real fallback calls. No new profile
is needed. Instrumented output is checked byte for byte against the oracle.
The benchmark is checked against the oracle on all five runs at each thread
count, for all six inputs and fuzz. Main Myers files remain unchanged.

## CPU measurements and pre-GPU estimate

| Input | C 1 thread ms | C best ms (threads) | Largest case ms, 1 thread | Myers best ms | Estimated GPU ms |
|---|---:|---:|---:|---:|---:|
| bun-edit def | 4.852 | 2.968 (8) | 0.462 | 2.700 | 1.70–3.35 |
| bun-edit min | 4.705 | 3.080 (8) | 0.473 | 2.639 | 1.72–3.39 |
| bun-port def | 124.232 | 26.721 (32) | 3.392 | 65.682 | 24.57–49.40 |
| bun-port min | 124.616 | 28.527 (32) | 3.108 | 641.761 | 24.91–50.04 |
| git-log def | 153.299 | 29.232 (32) | 4.981 | 15.293 | 19.50–38.95 |
| git-log min | 148.484 | 29.640 (32) | 5.147 | 28.983 | 19.58–39.11 |

C times are medians of five runs, at 1, 8, 16, 32 and 64 threads.
The best is chosen from 8/16/32/64. OMP_PROC_BIND=spread, OMP_PLACES=threads.
The largest case column is the maximum case time in the third 1-thread run.
Thread startup and allocator contention remain inside the batch timer.
The large difference between single-case and batch times at 32 threads
shows that these costs matter. The old Myers times used no explicit binding.

Def and min trees are identical. Depth is zero at the root; nodes include
empty leaves. Scan A/B count actual visits; comparisons include extension
and index lookup comparisons. Compaction calls are separate from tree nodes.

| Corpus (each label) | Depth | Nodes | Region lines, all levels | A / B visits | Comparisons | Search / compact fallbacks | Fallback lines / A+B visits |
|---|---:|---:|---:|---:|---:|---:|---:|
| bun-edit | 13 | 1,872 | 416,801 | 200,406 / 24,621 | 291,364 | 0 / 0 | 0% |
| bun-port | 49 | 85,684 | 9,528,894 | 3,902,193 / 5,460,310 | 6,433,152 | 21 / 195 | 0.57% |
| git-log | 22 | 38,142 | 16,900,353 | 8,346,442 / 475,885 | 12,203,183 | 1 / 5 | 0.0055% |

Full per-level node counts, region sum/median/max, scans and comparisons are
in hist-levels-a06.tsv. Full medians and five raw times at each thread count
are in hist-times-a06.tsv. hist-measure-a06.tsv also includes fuzz and actual
fallback time from the instrumented CPU run; that time is not the C baseline.
Raw per-node profiles and per-case times are under build/hist-results, and
can be made again by hist-prep-node.sh. References are under
cds2:~/gd-data/histogram/<corpus>/<label>.ref.

## Model assumptions

hist-analyze.py records the model before GPU code. It uses 1.5 us per 128
cold ID reads, 128 active warps, two reads per comparison, and two 2.6 us
atomics per tree node. It also computes the longest root-to-leaf path,
with 4 us per node plus its reads. Throughput work and the critical path
run concurrently, so the larger term wins. Input/output use 10 GB/s;
launch/sync/download add 0.05 ms. Host compaction/script reserve is 20% of
best C time. Each compact fallback reserves a separate 0.05 ms GPU callback.
Fallback CPU time is divided by 32 (low) or 8 (high), an explicit throughput
assumption. The high model doubles scans, queue, transfer and host reserves.

Risks: index building needs ordered occurrence lists; exact anchor ties and
B-scan skips must match Git. It is not enough to do one flat parallel scan.
Depth 49 and tiny regions may expose device latency. The GPU prototype must
measure these costs and must also do Myers calls requested by compaction.
