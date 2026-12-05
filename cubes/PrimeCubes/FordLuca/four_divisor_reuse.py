"""Find all prime divisors reused in a bounded slice of generation six."""
from collections import Counter
from itertools import combinations
from math import gcd, prod

from four_closure_steps import check_prime
from four_coprime_children import birth, certified_multipliers
from four_fixed_bound import level_four
from four_prefix_witness import factor, tree_max
from four_divisor_budget import primes_to
from four_pair_obstructions import early_generations


def is_power(n, exponent):
    low, high = 1, 1 << ((n.bit_length()+exponent-1)//exponent)
    while low <= high:
        mid = (low+high)//2
        value = mid**exponent
        if value == n:
            return True
        if value < n:
            low = mid+1
        else:
            high = mid-1
    return False


def complete_generation():
    births = early_generations()
    full = prod(births)
    parents = sorted(p for p in births if births[p] == 3)
    single = {23, 71, 157, 2003, 2731, 4621, 4759, 20021, 28183, 53197, 1861861}
    values = []
    for p in parents:
        for k in (1, 2):
            n = k*full//p+1
            fs = dict.fromkeys(set(births)-{p}, 1)
            fs[2] = k
            assert not check_prime(n, fs)
            if k == (1 if p in single else 2):
                assert gcd(n, full) == 1
                values.append(n)
    assert len(values) == 78 and all(gcd(a, b) == 1 for a, b in combinations(values, 2))
    exponents = primes_to(max(values).bit_length())
    assert all(not is_power(n, e) for n in values for e in exponents)
    # One additional omission suffices for this independently certified prime.
    witness = full//(5*463)+1
    assert check_prime(witness, dict.fromkeys(set(births)-{5, 463}, 1))
    print("78 pairwise coprime composites, none a prime power; two omissions give a prime")


def shared_parts(values):
    # At each leaf recover (product of all other leaves) modulo that leaf.
    levels = [values]
    while len(levels[-1]) > 1:
        row = levels[-1]
        levels.append([row[i]*row[i+1] if i+1 < len(row) else row[i]
                       for i in range(0, len(row), 2)])
    residues = levels[-1]
    for row in reversed(levels[:-1]):
        residues = [residues[i//2] % (n*n) for i, n in enumerate(row)]
    return [gcd(n, r//n) for n, r in zip(values, residues, strict=True)]


def main():
    rs, common, support = certified_multipliers()
    ds = [common//r for r in rs]
    assert Counter(d % 17 for d in ds) == {i: (4 if i == 16 else 1) for i in range(1, 17)}
    parents = [p for p in level_four(100000) if birth(p) == 6]
    values = [d*p+1 for p in parents for d in ds]
    assert len(values) == len(set(values))
    # A shared prime divides the nonzero integer s*p-r*u unless it divides
    # common. In that exceptional case it belongs to the known support.
    bound = max(max(rs)*max(parents), max(support))
    parts = shared_parts(values)
    hits = Counter()
    private = prime = 0
    for i, (n, part) in enumerate(zip(values, parts, strict=True)):
        p, r = parents[i//len(rs)], rs[i % len(rs)]
        shared = factor(part)
        assert all(ell <= bound for ell in shared)
        hits.update(shared.keys())
        residual = n
        for ell in shared:
            while residual % ell == 0:
                residual //= ell
        private += residual > 1
        d = common//r
        fs = {t: 1 for t in support if d % t == 0}
        fs.update({2: 2 if d % 4 == 0 else 1, p: 1})
        prime += check_prime(n, fs)
    assert hits[17] == len(parents) and max(hits.values()) <= len(parents)
    next_generation = sorted(ell for ell in hits if tree_max(ell) <= 4 and birth(ell) == 7)
    print(f"{len(parents)} parents, {len(values)} candidates, {prime} prime children")
    print(f"{len(hits)} reused primes, largest {max(hits)}, most frequent {hits.most_common(4)}")
    print(f"{private} candidates with a private prime factor; "
          f"at least {private + len(hits)} distinct prime divisors")
    print(f"shared divisors born in generation seven: {next_generation}")


if __name__ == "__main__":
    complete_generation()
    main()
