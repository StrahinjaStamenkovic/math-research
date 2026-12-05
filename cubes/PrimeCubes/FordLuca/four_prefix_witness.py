"""Check the Ford–Luca prefix extension experiment for every cutoff from 2 to 1000."""
from functools import cache
from itertools import combinations
from math import gcd, prod


@cache
def factor(n):
    factors = {}
    p = 2
    while p*p <= n:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
        p = 3 if p == 2 else p+2
    if n > 1:
        factors[n] = 1
    return factors


@cache
def tree_max(p):
    return max([1] + [r**e if e > 1 else tree_max(r)
                      for r, e in factor(p-1).items()])


def candidates(odd, count):
    full = prod(odd)
    for omitted in combinations(odd, count):
        part = full // prod(omitted)
        for twos in (2, 1):
            yield (2**twos * part + 1, twos, omitted)


def certify(n, factors):
    """Complete n-1 factorization and Lucas order test, with small proven primes."""
    if any(factor(p) != {p: 1} for p in factors) or prod(p**e for p, e in factors.items()) != n-1:
        raise ValueError("invalid prime factorization")
    pending = set(factors)
    for a in range(2, min(65, n)):
        if gcd(a, n) != 1 or pow(a, n-1, n) != 1:
            return False
        pending = {p for p in pending if gcd(pow(a, (n-1)//p, n)-1, n) != 1}
        if not pending:
            return True
    return False


def extension(odd, cutoff):
    for count in range(3):
        for n, twos, omitted in candidates(odd, count):
            if n <= cutoff:
                continue
            factors = {p: 1 for p in odd if p not in omitted}
            factors[2] = twos
            if certify(n, factors):
                return n, twos, omitted
    raise ValueError(f"no certified candidate for cutoff {cutoff}")


def main():
    limit = 1000
    primes = [p for p in range(2, limit+1) if factor(p) == {p: 1} and tree_max(p) <= 4]
    for i in range(1, len(primes)+1):
        odd = primes[1:i]
        # The prefix stays fixed through this endpoint, so one witness covers the interval.
        endpoint = primes[i]-1 if i < len(primes) else limit
        q, twos, omitted = extension(odd, endpoint)
        if primes[i-1] == 787:
            restricted = [n for j in (0, 1) for n, _, _ in candidates(odd, j)]
            if not all(pow(2, n-1, n) != 1 for n in restricted):
                raise ValueError("missing compositeness certificate")
            print(f"Y=787: {len(restricted)} base-2 Fermat witnesses; extension {q=} {twos=} {omitted=}")
    print(f"verified {len(primes)} prefix intervals covering 2 through {limit}")
    print(f"Y={limit}: {q=} {twos=} {omitted=}")


if __name__ == "__main__":
    main()
