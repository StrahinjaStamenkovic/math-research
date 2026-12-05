"""Search exact-square obstructions for every odd prime p up to the given limit."""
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
    checked = candidates = failures = 0
    for p in range(3, limit + 1, 2):
        if not prime[p]:
            continue
        checked += 1
        s = p + 2
        while True:
            if s >= len(prime):
                prime = sieve(max(s, 2 * len(prime)))
            if prime[s]:
                break
            s += 2 * p
        # r = k*p^2 + 2 must be odd, and exactness requires p not dividing k.
        for k in range(1, (s - 2) // (p*p) + 1, 2):
            if k % p:
                candidates += 1
                r = k*p*p + 2
                if prime[r]:
                    failures += 1
                    print(f"counterexample: {p=} {r=} least witness {s=}")
    print(f"{limit=} {checked=} {candidates=} {failures=}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=1_000_000)
    search(parser.parse_args().limit)
