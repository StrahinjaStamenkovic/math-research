"""Erdős 931 (prime-between-blocks variant): exhaustive search below N.

A counterexample has k1 >= k2 >= 3, n1 + k1 <= n2, the same prime support for
(n1+1)...(n1+k1) and (n2+1)...(n2+k2), and no prime in [n1, n2]. A prime in block 2 would have to
divide a smaller entry of block 1, so block 2 is prime-free too. Hence n1 > p and n2 + k2 < p'
for consecutive primes p < p'. Every common prime divides a difference of entries, which is less
than g = p' - p. So every entry of both blocks is (g-1)-smooth.

The search sieves the largest prime factor P(n) up to N. In each prime gap it marks the entries n
with P(n) < g, keeps the runs of at least 3 marked integers, and tests every block pair inside the
marked runs exactly.
"""
import sys

import numpy as np

N = int(float(sys.argv[1])) if len(sys.argv) > 1 else 10**7


def largest_prime_factor(n):
    lpf = np.zeros(n + 1, dtype=np.int32)
    is_comp = np.zeros(n + 1, dtype=bool)
    for p in range(2, n + 1):
        if not is_comp[p]:
            is_comp[p * p :: p] = True
            lpf[p::p] = p
    return lpf, ~is_comp


def factor_set(lpf, m):
    s = set()
    while m > 1:
        p = int(lpf[m])
        s.add(p)
        while m % p == 0:
            m //= p
    return s


def main():
    lpf, prime = largest_prime_factor(N)
    prime[:2] = False
    ps = np.flatnonzero(prime)
    candidates = solutions = 0
    max_run_gap = (0, None)
    for p, q in zip(ps[:-1], ps[1:]):
        g = int(q - p)
        if g < 7:  # need k1 + k2 >= 6 composites plus n1 itself inside the gap
            continue
        ns = range(int(p) + 1, int(q))
        smooth = [lpf[n] < g for n in ns]
        # runs of >= 3 smooth integers
        runs, i = [], 0
        while i < len(smooth):
            if smooth[i]:
                j = i
                while j < len(smooth) and smooth[j]:
                    j += 1
                if j - i >= 3:
                    runs.append((int(p) + 1 + i, int(p) + j))  # inclusive integer range
                i = j
            else:
                i += 1
        total = sum(b - a + 1 for a, b in runs)
        if total < 6:
            continue
        candidates += 1
        if total > max_run_gap[0]:
            max_run_gap = (total, (int(p), int(q)))
        fs = {n: factor_set(lpf, n) for a, b in runs for n in range(a, b + 1)}
        for a1, b1 in runs:
            for s1 in range(max(a1, int(p) + 2), b1 + 1):  # s1 = n1 + 1, and n1 > p
                acc1 = set()
                for e1 in range(s1, b1 + 1):      # e1 = n1 + k1
                    acc1 |= fs[e1]
                    k1 = e1 - s1 + 1
                    if k1 < 3:
                        continue
                    for a2, b2 in runs:
                        for s2 in range(max(a2, e1 + 1), b2 + 1):  # s2 = n2 + 1 > n1 + k1
                            acc2 = set()
                            for e2 in range(s2, min(b2, s2 + k1 - 1) + 1):
                                acc2 |= fs[e2]
                                if e2 - s2 + 1 >= 3 and acc2 == acc1:
                                    solutions += 1
                                    print("COUNTEREXAMPLE", dict(n1=s1 - 1, k1=k1, n2=s2 - 1, k2=e2 - s2 + 1))
    print(f"N = {N:.3g}: prime gaps with >= 6 smooth entries in runs of >= 3: {candidates}; "
          f"counterexamples: {solutions}; largest smooth mass {max_run_gap}")


if __name__ == "__main__":
    main()
