#!/usr/bin/env bash
# Build the benchmark binaries into build/. Run on the GPU node.
#   build/core   git's xdiffi.c baseline (gcc -O2, OpenMP)
#   build/xbench bench.bend, built by bend (CPU runs)
#   build/xgpu   bench.bend with a GPU lane stack of 2^STAK words (GPU runs)
# The runtime's default lane stack is 2^11 words. A case of about 1,500
# lines or more overflows it ("memory fault (machine stack overflow?)").
# xgpu is bend's own build (clang -O3, then --gpu-build) of the emitted C
# with only that constant changed. The stack takes 16384 * 2^STAK * 8 bytes
# of the GPU heap (2^17: 16 GiB).
set -euo pipefail
cd "$(dirname "$0")/.."
stak=${STAK:-17}
cuda=${CUDA_HOME:-/usr/local/cuda}
mkdir -p build
gcc -std=c11 -O2 -fopenmp -w -I fuzz bench/core.c -o build/core
bend bench/bench.bend -o build/xbench
bend bench/bench.bend -o build/xgpu.c
sed -i "s/^#define STAK_LEN  (1ull << 11)$/#define STAK_LEN  (1ull << $stak)/" build/xgpu.c
grep -q "^#define STAK_LEN  (1ull << $stak)$" build/xgpu.c
clang -DBEND_CUDA=1 -I"$cuda/include" -L"$cuda/lib64" -L"$cuda/lib" -std=c11 -O3 \
  build/xgpu.c -lpthread -lm -o build/xgpu -lcuda -lnvrtc
BENDRTS= build/xgpu +RTS --gpu-build
ls -la build
