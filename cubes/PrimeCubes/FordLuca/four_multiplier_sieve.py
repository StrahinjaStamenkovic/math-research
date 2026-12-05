"""Certify a uniform lower bound for admissible multipliers surviving a sieve."""
from math import isqrt
from struct import iter_unpack

from four_fixed_bound import level_four
from four_prefix_witness import factor
from four_pair_obstructions import early_generations


def largest_residue_count(ell, optional):
    # Write residues as powers of a primitive root. Multiplication by an
    # optional prime rotates the histogram of exponents modulo ell-1.
    order = ell - 1
    g = next(a for a in range(2, ell)
             if all(pow(a, order//t, ell) != 1 for t in factor(order)))
    logs = [0] * ell
    x = 1
    for j in range(order):
        logs[x] = j
        x = x*g % ell
    # Pack counts as 64-bit digits. Every count is at most 2^40.
    width = 64 * order
    mask = (1 << width) - 1
    histogram = 1
    for r in optional:
        shift = 64 * logs[r % ell]
        histogram += ((histogram << shift) & mask) | (histogram >> (width-shift))
    counts = [v for (v,) in iter_unpack("<Q", histogram.to_bytes(8*order, "little"))]
    assert sum(counts) == 1 << len(optional)
    return max(counts)


def certify(cutoff, mandatory, optional, birth):
    assert len(set(optional)) == len(optional) == 40
    assert mandatory.isdisjoint(optional) and 2 not in mandatory.union(optional)
    last = max(birth[p] for p in mandatory.union(optional))
    blocked = 0
    for ell in range(3, cutoff+1, 2):
        if ell in mandatory or any(ell % d == 0 for d in range(3, isqrt(ell)+1, 2)):
            continue
        # Subsets containing ell are automatically safe at ell.
        units = [r for r in optional if r != ell]
        capacity = largest_residue_count(ell, units)
        if ell < 100:
            counts = [0]*ell
            counts[1] = 1
            for r in units:
                previous = counts.copy()
                for i, count in enumerate(previous):
                    counts[i*r % ell] += count
            assert capacity == max(counts)
        blocked += capacity
    total = 1 << len(optional)
    print(f"{len(mandatory)} mandatory factors, {len(optional)} optional, latest birth {last}")
    print(f"at least {total-blocked} of {total} candidates survive through {cutoff}")
    assert blocked < total


def main():
    cutoff = 10000
    early = early_generations()
    odd = sorted(set(early) - {2})
    certify(cutoff, set(odd[:8]), odd[8:48], early)
    eligible = level_four(15000)
    birth = {2: 0}
    for p in eligible[1:]:
        birth[p] = 1 + max((birth[t] for t in factor(p-1) if t != 2), default=0)
    certify(cutoff, {p for p in eligible if 2 < p <= cutoff},
            [p for p in eligible if p > cutoff][:40], birth)


if __name__ == "__main__":
    main()
