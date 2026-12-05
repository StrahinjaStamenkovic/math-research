"""Certify 19 pairwise coprime admissible candidates for every later parent."""
from functools import cache
from itertools import combinations
from math import gcd, prod

from four_prefix_witness import factor, tree_max


@cache
def birth(p):
    if p == 2:
        return 0
    return 1 + max((birth(r) for r in factor(p-1) if r != 2), default=0)


def certified_multipliers():
    denominators = (157, 211, 277, 286, 301, 317, 331, 341, 346, 349,
                    367, 373, 421, 427, 661, 853, 295, 805, 159)
    excluded = {17, 19, 73, 127, 251}
    for ell in excluded:
        assert factor(ell) == {ell: 1} and tree_max(ell) > 4

    differences = [abs(u-v) for u, v in combinations(denominators, 2)]
    support = {t for n in (*denominators, *differences) for t in factor(n)}
    support -= excluded | {2}
    # These extra factors set the multiplier residues at the excluded primes.
    extra = {263, 269, 461, 733, 743, 859, 911, 967, 1013, 1093, 1303,
             1367, 1381, 1493}
    assert support.isdisjoint(extra)
    support |= extra
    assert all(factor(t) == {t: 1} and tree_max(t) <= 4 for t in support)
    assert max(birth(t) for t in support) == 5
    common = 4 * prod(support)
    assert all(common % (2*r) == 0 for r in denominators)
    multipliers = [common//r for r in denominators]

    for a, b in combinations(multipliers, 2):
        remaining = abs(a-b)
        # A prime dividing both children divides a-b and cannot divide a.
        while (divisor := gcd(remaining, a)) > 1:
            remaining //= divisor
        for ell in excluded:
            if remaining % ell == 0:
                assert a % ell == ell-1
                while remaining % ell == 0:
                    remaining //= ell
        assert remaining == 1
    return denominators, common, support


if __name__ == "__main__":
    denominators, _, _ = certified_multipliers()
    print(f"{len(denominators)} distinct multipliers; all 171 pair certificates pass")
