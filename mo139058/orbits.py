"""MathOverflow 139058: iterate f(p, q) = first two primes in {s : s*p = 1 (mod q - p)}.

For p < q put D = q - p. A(p, q) is the residue class r = p^{-1} (mod D) (all integers if D = 1).
f(p, q) = the two least primes in that class (least prime >= 2 in the class, then the next one).
Reports, for all pairs of primes p < q < LIMIT: the number of steps to the first repetition,
the kind of repetition (fixed point or 2-cycle), the largest gap reached, and the terminal cycles.
"""
import sys
from collections import Counter

SMALL = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]


def is_prime(n):
    if n < 2:
        return False
    for p in SMALL:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL:  # deterministic for n < 3.3e24
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def f(p, q):
    if p > q:
        p, q = q, p
    D = q - p
    if D == 1:
        return 2, 3
    r = pow(p, -1, D)
    out = []
    s = r if r >= 2 else r + D
    while len(out) < 2:
        if is_prime(s):
            out.append(s)
        s += D
    return out[0], out[1]


def orbit(p, q, cap=10_000):
    seen = {}
    cur = (min(p, q), max(p, q))
    seq = []
    while cur not in seen and len(seq) < cap:
        seen[cur] = len(seq)
        seq.append(cur)
        cur = f(*cur)
    if cur not in seen:
        return None
    start = seen[cur]
    return seq, start, len(seq) - start


def main():
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    primes = [n for n in range(2, limit) if is_prime(n)]
    cycles = Counter()
    worst_steps = (0, None)
    worst_gap = (0, None)
    unresolved = []
    for i, p in enumerate(primes):
        for q in primes[i + 1:]:
            res = orbit(p, q)
            if res is None:
                unresolved.append((p, q))
                continue
            seq, start, length = res
            cyc = tuple(sorted(seq[start:]))
            cycles[cyc] += 1
            if start > worst_steps[0]:
                worst_steps = (start, (p, q))
            g = max(b - a for a, b in seq)
            if g > worst_gap[0]:
                worst_gap = (g, (p, q))
    print(f"pairs below {limit}: {sum(cycles.values())} resolved, {len(unresolved)} unresolved")
    print("longest transient:", worst_steps)
    print("largest gap on an orbit:", worst_gap)
    print("distinct terminal cycles:", len(cycles))
    for cyc, n in cycles.most_common(15):
        print(f"  {n:7d}  {cyc}")


if __name__ == "__main__":
    main()
