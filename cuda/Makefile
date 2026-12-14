# Build: make (GPU binary needs nvcc; `make cpu` builds only the CPU tools).
NVCC ?= nvcc
ARCH ?= sm_75
CXX ?= g++
B := build

all: $(B)/gpudiff cpu
cpu: $(B)/cpudiff $(B)/bpcpu $(B)/oracle

$(B)/gpudiff: gpudiff.cu core.h host.h | $(B)
	$(NVCC) -std=c++17 -O3 -arch=$(ARCH) -lineinfo -o $@ gpudiff.cu

$(B)/cpudiff: cpudiff.cpp core.h host.h | $(B)
	$(CXX) -std=c++17 -O2 -fopenmp -Wall -Wextra -o $@ cpudiff.cpp

$(B)/bpcpu: bpcpu.cpp core.h host.h | $(B)
	$(CXX) -std=c++17 -O3 -march=native -fopenmp -Wall -Wextra -Wno-unused-function -o $@ bpcpu.cpp

# git's xdiff in minimal mode: the exact changed-line count of every case.
$(B)/oracle: ../gpu/lcs-oracle.c | $(B)
	$(CC) -std=c11 -O2 -w -I ../fuzz -o $@ ../gpu/lcs-oracle.c

$(B):
	mkdir -p $(B)

clean:
	rm -rf $(B)

.PHONY: all cpu clean
