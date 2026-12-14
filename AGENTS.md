# Notes for an agent or a newcomer

- Never overwrite a folder of `cuda/results/`. A new measurement is a new job
  and a new folder, listed in `cuda/results/README.md`.
- The numbers and figures of the report come only from `report/figs.py`. Run
  `report/verify.sh` after any change to the results or to `figs.py`, and
  commit `numbers.tex` and the figures together.
- Run `tests/check_cpu.sh` after any change to `cuda/`, `gpu/core.c` or
  `fuzz/`. A change to the GPU code also needs `cuda/scripts/test.sh` on a GPU
  node.
- The git baseline (`gpu/core.c`) must time git's record reduction
  (`gpu/xprepare-min.h`), as our versions time theirs. Do not remove it.
- On the course cluster, compute only through `srun` or `sbatch`
  (`-p class2`), never on the login node.
- Keep `LAWS.bend` and `SPEC.bend` unchanged (Nils Fischer's prototype rule).
- Inputs and generated files stay out of Git (see `.gitignore`). The README
  explains how to rebuild them.
