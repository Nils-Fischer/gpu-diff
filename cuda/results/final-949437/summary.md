# Final campaign (job 949437): Myers / bit-parallel x CPU / GPU

Supersedes `../coal-946870/summary.md` and `../final-946744/summary.md`: every
number here comes from ONE job (node a00, NVIDIA TITAN RTX, 2 x Xeon Silver
4216, CUDA 13.0, December 5, 2026), final code, `scripts/final.sh`.

Method: per input, each CPU tool picks its thread count (8/16/32/64, best of
2 runs); then 5 rounds, each round runs every tool once in turn (git on one
thread: 3 rounds). Reported: median of the rounds; all rounds in `times.tsv`.

Correctness (same job): gpudiff, gpudiff --myers and bpcpu each 41/41 inputs
(git's minimal counts, valid diffs); compute-sanitizer memcheck exit 0 on both
GPU versions.

## The data (`stats.tsv`)

| corpus   | pairs | lines  | changed | main feature |
|----------|------:|-------:|--------:|--------------|
| bun-edit | 148   | 0.28 M | 2.4 %   | small job, few changes |
| bun-port | 910   | 1.07 M | 80 %    | many changes (rewrite) |
| git-log  | 2,336 | 6.7 M  | 0.8 %   | large job, very few changes |

Sweep names are generator parameters: density-1/5/20/50 have 0.5 / 2.5 /
9.5 / 22 % changed lines.

## Real corpora (ms)

| input    | git  | Myers GPU | bpcpu | BP GPU | git 1 thread |
|----------|-----:|----------:|------:|-------:|-------------:|
| bun-edit | 5.16 | 1.74      | 1.23  | 0.754  | 4.80         |
| bun-port | 824  | 63.4      | 8.34  | 4.25   | 6945         |
| git-log  | 38.2 | 42.3      | 37.4  | 7.06   | 106.8        |

| input    | algorithm (git/bpcpu) | GPU for Myers | GPU for bit-parallel | total |
|----------|------:|------:|------:|------:|
| bun-edit | 4.2x  | 3.0x  | 1.6x  | 6.8x  |
| bun-port | 99x   | 13.0x | 2.0x  | 194x  |
| git-log  | 1.0x  | 0.9x  | 5.3x  | 5.4x  |

Best tool per input: BP GPU everywhere except batch-1 and size-100 (git on one
thread) and batch-4096 (Myers GPU 11.0 ms against BP GPU 17.0 ms).

## Notes

- bpcpu on bun-port varies between rounds (6.7 - 9.4 ms; median 8.34).
- Myers GPU on size-50000: 124 ms here against 90 ms in earlier jobs, stable
  across the 5 rounds (118 - 125). Not on a slide; to check if it is used.
- Few changes no longer favour git: at 0.5 % changed lines (density-1) BP GPU
  takes 3.67 ms against 5.73 ms for git.
