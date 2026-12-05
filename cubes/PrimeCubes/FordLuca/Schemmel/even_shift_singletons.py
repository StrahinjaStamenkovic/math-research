"""Singleton fibers of the Schemmel totient Phi_k at even shifts k in the Subbarao-Yip section 7
family (k+1 and 2k+1 both prime).

For each such k <= LIMIT we test the two candidate values m = (k+1)^2 (2k+1) (preimage
((k+1)(2k+1))^2) and m = (k+1) (preimage (k+1)^2), enumerating the complete fiber with the
support method (any preimage has support inside A_k(m) = {k+d : d | m, k+d prime}).
Prints every k for which a singleton fiber was found and the k without one.
"""
import sys
from itertools import combinations

LIMIT = int(sys.argv[1]) if len(sys.argv) > 1 else 2000


def is_prime(n):
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True  # deterministic for n < 3.3e24


def factor(n):
    f, d = {}, 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors(n):
    ds = [1]
    for p, e in factor(n).items():
        ds = [d * p ** i for d in ds for i in range(e + 1)]
    return ds


def phi_k(x, k):
    r = 1
    for p, e in factor(x).items():
        if p <= k:
            return 0
        r *= p ** (e - 1) * (p - k)
    return r


def fiber(m, k):
    """All x > 0 with Phi_k(x) = m (m > 0), by Newton's support enumeration."""
    A = sorted(k + d for d in divisors(m) if is_prime(k + d))
    out = []
    for size in range(len(A) + 1):
        for U in combinations(A, size):
            B = 1
            for p in U:
                B *= p - k
            if m % B:
                continue
            rest = m // B
            # rest must be a product of primes in U: x = rest * prod(U)
            r = rest
            for p in U:
                while r % p == 0:
                    r //= p
            if r != 1:
                continue
            x = rest
            for p in U:
                x *= p
            assert phi_k(x, k) == m
            out.append(x)
    return sorted(out)


def main():
    found, none = [], []
    for k in range(4, LIMIT + 1, 2):
        u, v = k + 1, 2 * k + 1
        if not (is_prime(u) and is_prime(v)):
            continue
        hit = None
        for m, x in ((u * u * v, (u * v) ** 2), (u, u * u)):
            f = fiber(m, k)
            assert x in f
            if f == [x]:
                hit = (m, x)
                break
        (found if hit else none).append((k, hit))
    for k, (m, x) in found:
        print(f"k={k}: Phi_k(x)={m} has the unique solution x={x}")
    print("section-7 shifts without a singleton among the two tested values:",
          [k for k, _ in none])


if __name__ == "__main__":
    main()
