"""Bounded-gap theorem for MathOverflow 139058 by exhausting residue classes.

f(p, p + D) depends only on D and on r = p^{-1} mod D. So for each gap D <= B and each unit r mod D,
compute the image pair (two least primes = r mod D) and follow its orbit to a repetition. If
all of them repeat, every pair of primes at distance <= B has a repeating orbit, however large p is.
Reports, per gap bound, the largest number that occurs and the longest transient.
"""
import sys
from math import gcd

from orbits import is_prime, orbit

B = int(sys.argv[1]) if len(sys.argv) > 1 else 100
CAP = 10**30  # report orbits leaving this range


def image(D, r):
    """Two least primes = r (mod D)."""
    out = []
    s = r if r >= 2 else r + D
    while len(out) < 2:
        if is_prime(s):
            out.append(s)
        s += D
    return tuple(out)


def main():
    worst_val, worst_len, big = (0, None), (0, None), []
    starts = 0
    for D in range(1, B + 1):
        units = [r for r in range(D) if gcd(r, D) == 1] if D > 1 else [0]
        for r in units:
            starts += 1
            pq = image(D, r) if D > 1 else (2, 3)
            res = orbit(*pq)
            assert res is not None, (D, r)
            seq, start, _ = res
            m = max(b for _, b in seq)
            if m > worst_val[0]:
                worst_val = (m, (D, r, pq))
            if start > worst_len[0]:
                worst_len = (start, (D, r, pq))
            if m > CAP:
                big.append((D, r, len(str(m))))
    print(f"gaps D <= {B}: {starts} residue starts, all repeat")
    print(f"largest value: {len(str(worst_val[0]))} digits at {worst_val[1]}")
    print(f"longest transient after the first image: {worst_len}")
    print(f"starts whose orbit exceeds 10^30: {len(big)}; first few: {big[:8]}")


if __name__ == "__main__":
    main()
