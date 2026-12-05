"""Check earlier-partner obstructions in the Ford–Luca iteration starting at 4."""
from math import gcd, prod

from four_closure_steps import check_prime, even_divisors
from four_prefix_witness import factor


def early_generations():
    earlier = {2}
    birth = {2: 0}
    for j in range(1, 4):
        frontier = {d + 1 for d in even_divisors(earlier)
                    if factor(d + 1) == {d + 1: 1}} - earlier
        children = 0
        stranded = 0
        for p in frontier:
            count = 0
            for r in earlier:
                factors = {2: 2, p: 1} if r == 2 else {2: 1, p: 1, r: 1}
                count += check_prime(2*p*r + 1, factors)
            children += count
            stranded += (count == 0)
        print(f"generation {j}: {children} primes in {len(frontier)*len(earlier)} pairs, "
              f"{stranded} of {len(frontier)} parents have no earlier partner")
        earlier.update(frontier)
        birth.update(dict.fromkeys(frontier, j))
    return birth


def covers(partners, primes):
    # Each bit is one partner. A row lists the masks eliminated by the
    # possible nonzero parent residues modulo a single sieve prime.
    rows = [[sum(1 << i for i, r in enumerate(partners) if (2*t*r + 1) % ell == 0)
             for t in range(1, ell)] for ell in primes]

    def visit(j, left, residues):
        if j == len(rows):
            if left == 0:
                yield residues
            return
        # Even disjoint maximal masks could cover at most this many partners.
        capacity = sum(max((mask & left).bit_count() for mask in row) for row in rows[j:])
        if capacity < left.bit_count():
            return
        for t, mask in enumerate(rows[j], 1):
            yield from visit(j + 1, left & ~mask, residues + (t,))

    return list(visit(0, (1 << len(partners)) - 1, ()))


def verify_fourth(p, factors, birth):
    assert check_prime(p, factors)
    assert 1 <= factors[2] <= 2
    assert all(e == 1 for r, e in factors.items() if r != 2)
    assert max(birth[r] for r in factors) == 3


def main():
    birth = early_generations()
    partners = sorted(birth)
    assert len(partners) == 86
    primes = (3, 5, 7, 11, 13, 17, 19, 23)
    assert not covers(partners, primes[:-1])
    patterns = covers(partners, primes)
    print(f"{len(patterns)} covering classes among {prod(ell-1 for ell in primes)} unit classes")
    assert len(patterns) == 66
    for r, expected in ((47, 8), (59, 1), (269, 0)):
        verify_fourth(r, factor(r-1), birth)
        patterns = [ts for ts in patterns if any((2*t*r + 1) % ell == 0
                                                  for t, ell in zip(ts, primes))]
        print(f"adding {r} leaves {len(patterns)} covering classes")
        assert len(patterns) == expected

    p = 544844558692122626437
    verify_fourth(p, {2: 2, 3: 1, 157: 1, 211: 1, 373: 1,
                      2731: 1, 28183: 1, 47741: 1}, birth)
    modulus = prod(primes)
    assert p % modulus == 85367782
    assert all(1 < gcd(2*p*r + 1, modulus) < 2*p*r + 1 for r in partners)
    r = 22367
    verify_fourth(r, factor(r-1), birth)
    assert check_prime(2*p*r + 1, {2: 1, p: 1, r: 1})
    assert check_prime(283, {2: 1, 3: 1, 47: 1})
    print(f"parent {p} has no earlier partner; same-generation partner {r} gives {2*p*r+1}")


if __name__ == "__main__":
    main()
