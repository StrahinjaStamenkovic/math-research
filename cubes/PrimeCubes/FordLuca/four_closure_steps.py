"""Trace births in the Ford–Luca iteration N[0]=4, N[j+1]=2 denom(B_N[j])."""
from math import gcd, prod
from four_fixed_bound import level_four
from four_prefix_witness import factor


def even_divisors(support):
    """The input represents 4 times the product of the odd primes in support."""
    divisors = [2, 4]
    for p in sorted(support - {2}):
        divisors += [p*d for d in divisors]
    return sorted(divisors)


def full_steps():
    support = {2}
    for j in range(1, 4):
        new = {2}
        for d in even_divisors(support):
            q = d + 1
            if factor(q) == {q: 1}:
                new.add(q)
        assert support <= new
        print(f"step {j}: {len(new)} primes; first new {min(new-support)}; largest {max(new)}")
        support = new
    return support


def check_prime(q, known_factors):
    """The supplied complete factorization of q-1 has inductively proven primes."""
    if prod(p**e for p, e in known_factors.items()) != q-1:
        raise ValueError(f"incomplete factorization for {q}")
    pending = set(known_factors)
    for a in range(2, min(257, q)):
        if pow(a, q-1, q) != 1:
            return False
        pending = {p for p in pending if gcd(pow(a, (q-1)//p, q)-1, q) != 1}
        if not pending:
            return True
    raise ArithmeticError(f"no decisive certificate for {q}")


def restricted_steps():
    core = {2, 3, 5}
    divisors = even_divisors(core)
    frontier = {d+1 for d in divisors if factor(d+1) == {d+1: 1}} - core
    born = {2: 0, 3: 1, 5: 1}
    born.update(dict.fromkeys(frontier, 2))
    generation = 2
    while frontier:
        children = set()
        for p in frontier:
            for d in divisors:
                q = d*p + 1
                factors = dict(factor(d))
                factors[p] = 1  # p is outside the core and cannot divide d.
                if check_prime(q, factors):
                    if q in born or q in children:
                        raise ValueError("unexpected second predecessor")
                    children.add(q)
        if not children:
            print(f"one outside factor: {len(born)} total, last generation {generation}, "
                  f"last frontier {sorted(frontier)}, largest {max(born)}")
            return born, min(frontier)
        generation += 1
        born.update(dict.fromkeys(children, generation))
        frontier = children


def unrestricted_births(limit):
    birth = {2: 0}
    first = {}
    for q in level_four(limit)[1:]:
        factors = factor(q-1)
        # The input contains 4 at generation zero. Every odd factor must
        # have appeared in the input one step before q can first appear.
        j = 1 + max((birth[p] for p in factors if p != 2), default=0)
        birth[q] = j
        first.setdefault(j, (q, factors))
    for j, (q, factors) in sorted(first.items()):
        print(f"generation {j}: least prime {q}; factorization of predecessor {factors}")
    return birth


def extend_with_partners(born, p, target):
    """Build q=2pr+1 using distinct proven primes; the later parent's rank increases by one."""
    partners = sorted(set(born) - {2, 3, 5})
    initial = born[p]
    for j in range(initial+1, target+1):
        for r in partners:
            if r != p and check_prime(2*p*r+1, {2: 1, p: 1, r: 1}):
                p = 2*p*r+1
                if j == initial+1:
                    print(f"first two-parent extension: generation {j}, partner {r}, prime {p}")
                break
        else:
            raise ValueError(f"no partner extends this branch to generation {j}")
    print(f"certified through generation {target}: {len(str(p))}-digit prime {p}")


if __name__ == "__main__":
    third = full_steps()
    birth = unrestricted_births(50_000_000)
    assert third == {p for p, j in birth.items() if j <= 3}
    born, last = restricted_steps()
    # Independently classify the bounded primes in ascending numerical order.
    bounded = {2, 3, 5}
    for q in sorted(birth):
        outside = set(factor(q-1)) - {2, 3, 5}
        if len(outside) <= 1 and outside <= bounded:
            bounded.add(q)
    assert bounded == {q for q in born if q <= 50_000_000}
    assert all(birth[q] == born[q] for q in bounded)
    escaped = min(set(birth) - set(born))
    print(f"first unrestricted prime outside the restricted set: {escaped}; "
          f"factorization of predecessor {factor(escaped-1)}")
    extend_with_partners(born, last, 100)
