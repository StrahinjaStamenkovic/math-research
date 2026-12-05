"""Lower bound the index of a possible solution n = 2 denom(B_n)."""
from argparse import ArgumentParser
from math import isqrt, prod


def level_four(limit):
    if limit < 2:
        return []
    # Index i represents 2*i+1. First sieve primality, then enforce the tree rule.
    prime = bytearray([1]) * ((limit+1)//2)
    prime[0] = 0
    for p in range(3, isqrt(limit)+1, 2):
        if prime[p//2]:
            start = p*p//2
            prime[start::p] = bytes(1+(len(prime)-1-start)//p)
    eligible = prime.copy()
    eligible[4::4] = bytes(len(eligible[4::4]))  # 8 divides q-1.
    for i in range(1, len(prime)):
        if prime[i]:
            p = 2*i+1
            d = p*p if eligible[i] else p
            if d < len(eligible):
                # First odd q with d | q-1 and q > 1 is 2*d+1.
                eligible[d::d] = bytes((len(eligible)-1)//d)
    return [2] + [2*i+1 for i, accepted in enumerate(eligible) if accepted]


def product_tree(values):
    if len(values) < 64:
        return prod(values)
    mid = len(values)//2
    return product_tree(values[:mid]) * product_tree(values[mid:])


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("limit", nargs="?", type=int, default=50_000_000)
    limit = parser.parse_args().limit
    primes = level_four(limit)
    divisor = 2 * product_tree(primes)
    exponent = int((divisor.bit_length()-1)*0.3010299956639812)
    while 10**exponent > divisor:
        exponent -= 1
    while 10**(exponent+1) <= divisor:
        exponent += 1
    print(f"cutoff={limit} primes={len(primes)} floor(log10(required divisor))={exponent}")


if __name__ == "__main__":
    main()
