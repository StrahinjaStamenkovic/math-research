"""Bound composite survivors in batches using the product of the candidates."""
from bisect import bisect_right
from math import gcd, isqrt, prod

from four_pair_obstructions import early_generations, even_divisors, check_prime, factor


def primes_to(limit):
    marks = bytearray([1]) * (limit+1)
    for p in range(2, isqrt(limit)+1):
        if marks[p]:
            marks[p*p::p] = bytes(1+(limit-p*p)//p)
    return [i for i in range(2, limit+1) if marks[i]]


def tail_budget(values, primes, cutoff):
    remaining = sorted(values)
    budget = 0
    while remaining:
        limit = isqrt(remaining[-1])
        if limit <= cutoff:
            break
        # Keep the square-root cutoff close to the one for each member.
        split = bisect_right(remaining, remaining[-1]//2)
        chunk = remaining[split:]
        remaining = remaining[:split]
        aggregate = prod(chunk)
        i = bisect_right(primes, cutoff)
        end = bisect_right(primes, limit)
        while i < end:
            lower = primes[i]
            j = min(bisect_right(primes, 2*lower), end, i+1024)
            common = gcd(aggregate, prod(primes[i:j]))
            # Extract every occurrence, including a prime shared by several
            # candidates. Each occurrence contributes a factor >= lower.
            mass = 1
            while common > 1:
                aggregate //= common
                mass *= common
                common = gcd(aggregate, common)
            while mass >= lower:
                mass //= lower
                budget += 1
            i = j
    return budget


def main():
    birth = early_generations()
    grouped = {}
    for p, rank in birth.items():
        if rank == 3:
            grouped[p] = [p*d+1 for d in even_divisors(set(factor(p-1)) | {5})]
    candidates = [q for row in grouped.values() for q in row]
    assert len(set(candidates)) == len(candidates)
    cutoff = 997
    primes = primes_to(max(cutoff, isqrt(max(candidates))))
    small = primes[:bisect_right(primes, cutoff)]
    survivors = [q for q in candidates if all(q == ell or q % ell for ell in small)]
    budget = tail_budget(survivors, primes, cutoff)
    counts = []
    fourth = {}
    for p, row in grouped.items():
        count = 0
        for q in row:
            factors = {**factor((q-1)//p), p: 1}
            if check_prime(q, factors):
                fourth[q] = set(factors)
                count += 1
        counts.append(count)
    assert len(survivors)-budget <= sum(counts) <= len(survivors)
    assert min(counts) >= 1
    p = 1367
    divisors = even_divisors(fourth[p] | {5})
    blockers = (5, 3, 3, 19, 3, 5, 31, 3)
    assert all((p*d+1) % ell == 0 and ell < p*d+1
               for d, ell in zip(divisors, blockers, strict=True))
    assert check_prime(2*7*p+1, {2: 1, 7: 1, p: 1})
    print(f"{len(candidates)} candidates, {len(survivors)} survivors, tail at most {budget}, "
          f"at least {len(survivors)-budget} primes; exact {sum(counts)}, "
          f"{len(counts)} parents, minimum {min(counts)} prime children per parent")
    continued = 0
    for q, support in fourth.items():
        for d in even_divisors(support | {5}):
            # d can contain the previous (large) parent. Reuse its known
            # support instead of trial-dividing d.
            fs = {t: 1 for t in support | {5} if d % t == 0}
            fs[2] = 2 if d % 4 == 0 else 1
            if check_prime(d*q+1, {**fs, q: 1}):
                continued += 1
                break
    print(f"{continued} of these {len(fourth)} fourth-generation children extend again")


if __name__ == "__main__":
    main()
