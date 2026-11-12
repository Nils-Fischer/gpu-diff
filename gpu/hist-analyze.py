"""Summarize the CPU run and the pre-GPU estimate. All times are ms."""
import csv
from collections import defaultdict
from pathlib import Path

root = Path(__file__).resolve().parent.parent
work = root / 'build/hist-results'
times = list(csv.DictReader((work / 'times.tsv').open(), delimiter='\t'))
fields = 'corpus cases nodes depth region_lines scan_a scan_b comparisons search_fallbacks compact_fallbacks fallback_lines fallback_scan_fraction fallback_profile_ms no_common c1_ms cbest_ms threads largest_case_ms gpu_low_ms gpu_high_ms'.split()
summary = []
levels = []
best = []
for corpus in dict.fromkeys(r['corpus'] for r in times):
    rows = [r for r in times if r['corpus'] == corpus]
    if len(rows) != 5:
        continue
    name = corpus.replace('/', '-')
    nr = list(csv.DictReader((work / f'{name}.nodes.tsv').open(), delimiter='\t'))
    nums = [{k: int(v) for k, v in r.items()} for r in nr]
    search = [r for r in nums if r['depth'] >= 0]
    grouped = defaultdict(list)
    for r in search:
        grouped[r['depth']].append(r)
    for depth, rs in sorted(grouped.items()):
        sizes = sorted(r['a'] + r['b'] for r in rs)
        levels.append([corpus, depth, len(rs), sum(sizes), sizes[len(sizes)//2], max(sizes),
                       sum(r['scan_a'] for r in rs), sum(r['scan_b'] for r in rs),
                       sum(r['comparisons'] for r in rs), sum(r['fallbacks'] for r in rs)])
    totals = {k: sum(r[k] for r in nums) for k in nums[0]}
    one = next(r for r in rows if r['threads'] == '1')
    win = min((r for r in rows if r['threads'] != '1'), key=lambda r: float(r['median_ms']))
    best.append([corpus, win['median_ms'], win['threads']])
    # Wide cooperative scans: 128 IDs per cold read at 1.5 us, 128 warps
    # in flight. Two ID reads per comparison. Tree-path latency is separate.
    units = totals['scan_a'] + totals['scan_b'] + 2 * totals['comparisons']
    scan_ms = units / 128 / 128 * .0015
    paths = []
    critical_ms = 0
    for r in search:
        depth = r['depth']
        if depth == 0:
            paths = []
        paths = paths[:depth]
        parent = paths[-1] if paths else 0
        cost = (r['a'] + r['b'] + 2*r['comparisons']) / 128 * .0015 + .004
        paths.append(parent + cost)
        critical_ms = max(critical_ms, paths[-1])
    queue_ms = len(search) * 2 * .0026 / 128
    # PCIe payload: ids + output bits/bytes, optimistic sustained 10 GB/s.
    input_lines = sum(r['a']+r['b'] for r in search if r['depth'] == 0)
    transfer_ms = input_lines * 5 / 10e6
    # Host compaction/script reserve. This is an assumption, not a measurement.
    host_ms = float(win['median_ms']) * .2
    # Actual compact fallback calls need GPU callbacks: >=0.05 ms per batch.
    compact_fb = sum(r['fallbacks'] for r in nums if r['depth'] == -1)
    callback_ms = compact_fb * .05
    low = .05 + transfer_ms + max(scan_ms+queue_ms, critical_ms) + host_ms + callback_ms
    high = .05 + transfer_ms*2 + max(2*(scan_ms+queue_ms), 2*critical_ms) + host_ms*2 + callback_ms*2
    # Fallback times are instrumented CPU times; no GPU speedup assumed here.
    fallback_ms = totals['fallback_ns']/1e6
    low += fallback_ms / 32
    high += fallback_ms / 8
    summary.append([corpus, sum(r['depth']==0 for r in search),len(search),max(grouped),
                    sum(r['a']+r['b'] for r in search),totals['scan_a'],totals['scan_b'],totals['comparisons'],
                    sum(r['fallbacks'] for r in search),compact_fb,totals['fallback_lines'],
                    totals['fallback_lines']/max(1,totals['scan_a']+totals['scan_b']),round(fallback_ms,4),
                    totals['no_common'],one['median_ms'],win['median_ms'],win['threads'],
                    one['largest_case_ms'],round(low,3),round(high,3)])
with (root/'gpu/hist-measure-a06.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n');w.writerow(fields);w.writerows(summary)
with (root/'gpu/hist-levels-a06.tsv').open('w') as f:
    w=csv.writer(f,delimiter='\t',lineterminator='\n')
    w.writerow('corpus depth nodes region_lines median_region max_region scan_a scan_b comparisons fallbacks'.split());w.writerows(levels)
with (root/'gpu/hist-core-a06.tsv').open('w') as f:
    csv.writer(f,delimiter='\t',lineterminator='\n').writerows(best)
(root/'gpu/hist-times-a06.tsv').write_text((work/'times.tsv').read_text())
for row in summary:
    print(dict(zip(fields,row)))
