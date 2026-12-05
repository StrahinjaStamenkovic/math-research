"""Exhaust exact births under p <= C * 2^j and certify permanent escape."""
from argparse import ArgumentParser

from four_closure_steps import check_prime
from four_coprime_children import birth
from four_fixed_bound import level_four


def cofactors(limit):
    odd = level_four(limit//2)[1:]
    rows = []
    def extend(d, f, latest, start):
        rows.append((d, f, latest))
        for i in range(start, len(odd)):
            t = odd[i]
            if t*d > limit:
                break
            extend(t*d, {**f, t: 1}, max(latest, birth(t)), i+1)

    for e in (1, 2):
        if 2**e <= limit:
            extend(2**e, {2: e}, 0, 0)
    return sorted(rows, key=lambda row: row[0])


def envelope(scale):
    # At rank one p/2^j >= 3/2. This ratio strictly increases along
    # a chain following a predecessor of the immediately previous rank.
    rows = cofactors(4*scale//3)
    j = 1
    parents = {p for p in (3, 5) if p <= 2*scale}
    crosscheck_limit = min(2*scale, 100000)
    small = set(level_four(crosscheck_limit)) - {2}
    seen = set()
    while parents:
        seen.update(p for p in parents if p <= crosscheck_limit)
        children = set()
        cutoff = scale << (j+1)
        for p in parents:
            for d, f, latest in rows:
                q = d*p+1
                if q > cutoff:
                    break
                if latest > j or p in f:
                    continue
                if check_prime(q, {**f, p: 1}):
                    children.add(q)
        if not children:
            assert seen == small
            return j, sorted(parents)
        parents = children
        j += 1
    assert not small
    return 0, []


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("scale", type=int, nargs="?", default=10000)
    args = parser.parse_args()
    if args.scale < 1:
        parser.error("scale must be positive")
    last, parents = envelope(args.scale)
    print(f"C={args.scale}; last nonempty generation {last}; last primes {parents}")
