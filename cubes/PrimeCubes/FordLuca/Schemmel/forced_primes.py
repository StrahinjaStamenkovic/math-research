"""Enumerate the forced primes of Subbarao–Yip (5.1) through an inclusive cutoff."""
from argparse import ArgumentParser
from array import array
from math import isqrt, prod


def forced_primes(limit):
    if not 3 <= limit < 2**32:
        raise ValueError("expected a cutoff from 3 through 2^32 - 1")
    # Slot n//2 describes odd n. Every composite has a prime divisor <= sqrt(n).
    divisor = array("H", [0]) * ((limit + 1) // 2)
    for p in range(3, isqrt(limit) + 1, 2):
        if not divisor[p // 2]:
            start = p*p // 2
            count = 1 + (len(divisor) - 1 - start) // p
            divisor[start::p] = array("H", [p]) * count
    forced = set()
    for q in range(3, limit + 1, 2):
        if divisor[q // 2]:
            continue
        n = q - 2
        while n > 1:
            p = divisor[n // 2] or n
            n //= p
            if p not in forced or n % p == 0:
                break
        else:
            forced.add(q)
    return sorted(forced)


def product_tree(values):
    if len(values) < 64:
        return prod(values)
    mid = len(values) // 2
    return product_tree(values[:mid]) * product_tree(values[mid:])


def decimal_exponent(n):
    # Only the starting guess is approximate. Both endpoints are checked exactly.
    k = int((n.bit_length() - 1) * 0.3010299956639812)
    while 10**k > n:
        k -= 1
    while 10**(k+1) <= n:
        k += 1
    return k


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=50_000_000)
    terms = forced_primes(parser.parse_args().limit)
    print(f"terms={len(terms)} largest={terms[-1]}")
    print(f"floor(log10(product of squares))={decimal_exponent(product_tree(terms)**2)}")
