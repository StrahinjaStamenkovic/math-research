"""Lower-bound three consecutive prime births from the generation-two support."""
from itertools import combinations
from math import gcd, isqrt, prod

from four_divisor_budget import primes_to
from four_closure_steps import check_prime, even_divisors
from four_prefix_witness import factor, tree_max


def possible_hits(forms, parameters, rough, wheel):
    """Count possible tail hits over the interval spanned by the survivors."""
    lo, hi = min(parameters), max(parameters)
    # Every parameter lies in this progression, even after relaxing to its hull.
    stride = 0
    for t in parameters:
        stride = gcd(stride, t-lo)
    stride = max(1, stride)
    hits = 0
    for slope, offset in forms:
        # Write t = lo + stride*k. Solve m | A*k+B for the possible
        # least factor m of a composite value. m itself need not be prime.
        a, b = slope*stride, slope*lo+offset
        top = (hi-lo)//stride
        for m in rough:
            if m*m > a*top+b:
                break
            g = gcd(m, a)
            if b % g:
                continue
            modulus = m//g
            root = -(b//g)*pow(a//g, -1, modulus) % modulus
            low = max(0, (m*m-b+a-1)//a)
            k = low+(root-low) % modulus
            while k <= top:
                # Both factors of a surviving composite are rough.
                if gcd((a*k+b)//m, wheel) == 1:
                    hits += 1
                    if hits >= len(parameters):
                        return hits
                k += modulus
    return hits


def verify_branch():
    seed = 2848949
    assert check_prime(seed, factor(seed-1)) and tree_max(seed) == 4
    p = seed
    for _ in range(5):
        previous = p
        p = 2*p+1
        assert check_prime(p, {2: 1, previous: 1})
    assert p == 91166399
    blockers = (11, 3, 3, 83, 3, 5, 586349, 3)
    for d, ell in zip(even_divisors({2, 5, previous}), blockers, strict=True):
        assert 1 < ell < d*p+1 and (d*p+1) % ell == 0
    hard = 10*previous*p+1
    assert hard == 586349*70873423639
    assert not any(hard % ell == 0 for ell in primes_to(586348))
    assert tree_max(547) <= 4 and check_prime(547, factor(546))
    assert check_prime(2*547*p+1, {2: 1, 547: 1, p: 1})


def main():
    cutoff = 31
    small = primes_to(cutoff)
    wheel = prod(small)
    second = (7, 11, 13, 31, 61)
    parameters = (1, 2, 3, 5, 6, 10, 15, 30)
    limit = isqrt(2*(60*(1+2*prod(second)*max(parameters))+1)+1)
    rough = [m for m in range(cutoff+1, limit+1) if gcd(m, wheel) == 1]
    survivors = guaranteed = exact = 0
    for size in range(1, len(second)+1):
        for subset in combinations(second, size):
            a = 2*prod(subset)
            for d in even_divisors(set(subset) | {2, 5}):
                if d > 60:
                    break
                forms = ((a, 1), (a*d, d+1), (2*a*d, 2*d+3))
                # The parent too must lie beyond the small sieve's square.
                pool = [t for t in parameters if a*t+1 > cutoff**2 and
                        all(gcd(s*t+b, wheel) == 1 for s, b in forms)]
                if not pool:
                    continue
                survivors += len(pool)
                guaranteed += max(0, len(pool)-possible_hits(forms, pool, rough, wheel))
                for t in pool:
                    p, q, w = [s*t+b for s, b in forms]
                    if (check_prime(p, factor(p-1)) and
                            check_prime(q, {**factor(d), p: 1}) and
                            check_prime(w, {2: 1, q: 1})):
                        exact += 1
    assert 0 < guaranteed <= exact <= survivors
    print(f"{survivors} rough triples, at least {guaranteed} prime triples, "
          f"independent exact count {exact}")
    verify_branch()


if __name__ == "__main__":
    main()
