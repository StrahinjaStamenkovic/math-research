"""Count distinct two-parent children by exact birth generation."""
from itertools import combinations, product, chain
from math import isqrt

from four_pair_obstructions import early_generations, check_prime, factor
from four_fixed_bound import level_four


def survey(birth, j, divisors, cutoffs):
    new = sorted(p for p in birth if birth[p] == j)
    old = sorted(p for p in birth if birth[p] < j)
    counts = [0] * len(cutoffs)
    reached = set()
    exact = 0
    for p, r in chain(product(new, old), combinations(new, 2)):
        q = 2*p*r + 1
        first = next((d for d in divisors if q != d and q % d == 0), cutoffs[-1]+1)
        for i, z in enumerate(cutoffs):
            counts[i] += first > z
        if first > cutoffs[-1]:
            factors = {2: 2, p: 1} if r == 2 else {2: 1, r: 1, p: 1}
            if check_prime(q, factors):
                exact += 1
                reached.update((p, r))
    print(j, len(new), counts, exact, len(reached.intersection(new)))
    return set(new) - reached


if __name__ == "__main__":
    cutoffs = (1, 23, 97, 997)
    divisors = [d for d in range(3, 998, 2) if all(d % k for k in range(2, isqrt(d)+1))]
    birth = early_generations()
    print("generation, parents, survivors at", cutoffs, "prime children, parents with a child")
    for j in range(1, 4):
        stranded = survey(birth, j, divisors, cutoffs)
        if j == 3:
            assert stranded == {11357347}
            p, = stranded
            assert check_prime(84*p+1, {2: 2, 3: 1, 7: 1, p: 1})
    # From generation four onward both partners are explicitly size-limited.
    bounded = {2: 0}
    for p in level_four(100000)[1:]:
        bounded[p] = 1 + max((bounded[r] for r in factor(p-1) if r != 2), default=0)
    print("both partners <= 100000")
    for j in range(4, max(bounded.values())+1):
        survey(bounded, j, divisors, cutoffs)
