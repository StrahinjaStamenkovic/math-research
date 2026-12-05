"""Shift-1 analogue of search_squares.py (Pomerance's ordered conjecture).

For every prime p up to the limit, find the least prime s ≡ 1 (mod p) and check that no prime
r ≡ 1 (mod p^2) with r ≤ s exists, i.e. the least prime in the class is not ≡ 1 (mod p^2).
By ShiftCriterion.pomerance_criterion only bases p ≥ 8192 can matter.
"""
import argparse
from math import isqrt


def sieve(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = b"\x00\x00"
    for d in range(2, isqrt(limit) + 1):
        if prime[d]:
            prime[d*d::d] = bytes((limit - d*d) // d + 1)
    return prime


def search(limit):
    prime = sieve(max(limit, 3))
    checked = failures = 0
    for p in range(2, limit + 1):
        if not prime[p]:
            continue
        checked += 1
        step = p if p == 2 else 2 * p
        s = 1 + step
        while True:
            if s >= len(prime):
                prime = sieve(max(s, 2 * len(prime)))
            if prime[s]:
                break
            s += step
        if (s - 1) % (p * p) == 0:
            failures += 1
            print(f"counterexample: {p=} least prime 1 mod p is {s}, also 1 mod p^2")
    print(f"{limit=} {checked=} {failures=}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=1_000_000)
    search(parser.parse_args().limit)
