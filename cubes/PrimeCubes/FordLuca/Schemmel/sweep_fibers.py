"""Sweep: complete fibers of Phi_k(x) for every x <= X; prints singleton values. Usage: python -B sweep_fibers.py k X"""
import sys
from even_shift_singletons import fiber, phi_k, factor
k = int(sys.argv[1]); X = int(sys.argv[2])
seen = {}
for x in range(1, X + 1):
    m = phi_k(x, k)
    if m == 0 or m in seen:
        continue
    f = fiber(m, k)
    seen[m] = len(f)
    if len(f) == 1:
        print(f"k={k}: singleton m={m} x={x} = {factor(x)}", flush=True)
print(f"k={k}: checked {len(seen)} distinct values from x <= {X}; singletons above (if any)", flush=True)
