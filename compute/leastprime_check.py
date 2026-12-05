"""Independent Python reference for leastprime.c on a small range.

Prints, for k = 1, 2, the number of primes p <= N checked, failures, the maximal j with
least prime k + j p, and the maximal j/p, in the same format as leastprime.c.
"""
import sys
from math import isqrt


def sieve(n):
    s = bytearray(b"\x01") * (n + 1)
    s[:2] = b"\x00\x00"
    for d in range(2, isqrt(n) + 1):
        if s[d]:
            s[d * d::d] = bytes((n - d * d) // d + 1)
    return s


def is_prime(n):
    if n < 2:
        return False
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for b in bases:
        if n % b == 0:
            return n == b
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in bases:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def main(N):
    pr = sieve(N)
    for k in (1, 2):
        checked = fails = maxj = maxj_p = 0
        ratio, ratio_p = 0.0, 0
        for p in range(2, N + 1):
            if not pr[p] or p <= k:
                continue
            j, js = (1, 1) if p == 2 else ((2 if k == 1 else 1), 2)
            while not is_prime(k + j * p):
                j += js
            checked += 1
            if j % p == 0:
                fails += 1
            if j > maxj:
                maxj, maxj_p = j, p
            if j / p > ratio:
                ratio, ratio_p = j / p, p
        print(f"k={k} N={N} primes={checked} failures={fails} maxj={maxj} (p={maxj_p}) "
              f"max j/p={ratio:.6f} (p={ratio_p})")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 100000)
