"""Margin statistics for search.py: longest run of (g-1)-smooth integers inside any prime gap."""
import sys
import numpy as np
from search import largest_prime_factor

N = int(float(sys.argv[1]))
lpf, prime = largest_prime_factor(N)
prime[:2] = False
print("checks:", int(lpf[99991]), int(lpf[2 * 3 * 5 * 7 * 11 * 13]), int(lpf[N - 1]), int(lpf[N]))
ps = np.flatnonzero(prime)
best = (0, None)
hist = {}
for p, q in zip(ps[:-1], ps[1:]):
    g = int(q - p)
    run = cur = 0
    for n in range(int(p) + 1, int(q)):
        cur = cur + 1 if lpf[n] < g else 0
        run = max(run, cur)
    hist[run] = hist.get(run, 0) + 1
    if run > best[0]:
        best = (run, (int(p), int(q)))
print("longest smooth run in a gap:", best)
print("histogram of longest runs:", dict(sorted(hist.items())))
