"""Advance bounded frontiers with weighted differences, checking predecessor support."""
from collections import defaultdict
from itertools import permutations

from four_closure_steps import check_prime
from four_coprime_children import birth, certified_multipliers
from four_fixed_bound import level_four
from four_prefix_witness import factor


def witness(products, ell):
    seen = {}
    for value, p, s in products:
        residue = value % ell
        if residue in seen:
            u, r = seen[residue]
            assert p != u and s*p != r*u
            return p, s, u, r
        seen[residue] = p, s
    return None


def record_children(parents, earlier):
    maximum = max(parents)
    current = set(parents)
    available = current | earlier
    children = set()
    for p, u in permutations(parents, 2):
        q = 3*p-2*u
        if q <= 2*maximum or q in children:
            continue
        factors = factor(q-1)
        admissible = factors[2] <= 2 and all(t == 2 or e == 1 for t, e in factors.items())
        if admissible and current.intersection(factors) and factors.keys() <= available:
            if check_prime(q, factors):
                children.add(q)
    return children


def main():
    weights, common, _ = certified_multipliers()
    by_rank = defaultdict(list)
    for p in level_four(5000000):
        by_rank[birth(p)].append(p)
    support = {p for j in range(6) for p in by_rank[j]}
    parents = [p for p in by_rank[6] if p <= 100000]
    # The first allowable weights for beating twice the current maximum.
    records = record_children(parents, support)
    large_child = 3*71039 - 2*6317
    assert {71039, 6317, 1699} <= set(parents)
    assert large_child in records and len(records) == 9
    assert birth(59) < 6 and check_prime(large_child, {2: 1, 59: 1, 1699: 1})
    j = 6
    while len(parents) >= 2:
        support.update(parents)
        products = [(s*p, p, s) for s in weights for p in parents]
        children, shared = [], []
        for ell in by_rank[j+1]:
            if not factor(ell-1).keys() <= support:
                continue
            # At this size a residue collision cannot come from the same parent:
            # the distinct weights are smaller than ell, and p != ell.
            assert ell > max(weights)
            if witness(products, ell) is None:
                continue
            children.append(ell)
            if sum((-common*p) % ell in weights for p in parents) >= 2:
                shared.append(ell)
        print(f"generation {j}: {len(parents)} parents -> {len(children)} children; "
              f"genuine shared divisors {shared}")
        parents = children
        j += 1
    assert j == 10 and parents == [1794229]


if __name__ == "__main__":
    main()
