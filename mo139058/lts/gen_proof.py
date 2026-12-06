"""Generate the Left to Solve proof of mo-139058.R1.H2.R1.H1 (pairs of primes at distance <= 58).

States: every pair reached from the images of all (D, r), D <= 58, r a unit mod D, iterated to a
repetition. Each step (state -> image) carries Lucas certificates for the two image primes and a
proper divisor for every other member of the class below the second prime. The Lean file checks
everything with `decide +kernel` and closes by pigeonhole on the finite closed set of states.
"""
import sys
from math import gcd
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE.parents[1] / "cubes" / "PrimeCubes" / "FordLuca" / "Schemmel"))

from orbits import f, is_prime  # noqa: E402
from generate_witnesses import lean_certificate  # noqa: E402

BOUND = 58


def least_factor(n):
    if n % 2 == 0:
        return 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    raise ValueError(f"{n} is prime")


def step(D, r):
    """Image of the class {s : s r = 1 mod D}: (c, d, divisors of the other members below d)."""
    out, facs = [], []
    inv = 0 if D == 1 else pow(r, -1, D)
    y = inv % D
    while len(out) < 2:
        if y >= 2 and is_prime(y):
            out.append(y)
        y += D
    c, d = out
    y = c % D
    while y < d:
        if y != c and y >= 2:
            facs.append(least_factor(y))
        y += D
    return c, d, facs


def lean_step(D, r, c, d, facs, index):
    return (f"⟨{D}, {r}, {lean_certificate(c)}, {lean_certificate(d)}, "
            f"[{', '.join(map(str, facs))}], {index[(c, d)]}⟩")


def main():
    starts = []
    for D in range(1, BOUND + 1):
        for r in range(D):
            if gcd(r, D) == 1:
                starts.append((D, r) + step(D, r))
    states, order = {}, []
    todo = [(c, d) for _, _, c, d, _ in starts]
    while todo:
        ab = todo.pop()
        if ab in states:
            continue
        a, b = ab
        D = b - a
        st = (D, a % D) + step(D, a % D)
        assert (st[2], st[3]) == f(a, b), (ab, st[:4])
        states[ab] = st
        order.append(ab)
        todo.append((st[2], st[3]))
    order.sort()
    index = {ab: i for i, ab in enumerate(order)}
    n_fac = sum(len(states[ab][4]) for ab in order) + sum(len(s[4]) for s in starts)
    print(f"{len(starts)} starts, {len(order)} states, {n_fac} divisor certificates, "
          f"largest {max(max(ab) for ab in order)}", file=sys.stderr)
    tmpl = (HERE / "proof_template.lean").read_text(encoding="utf-8")
    S = ",\n    ".join(f"({a}, {b})" for a, b in order)
    T = ",\n    ".join(lean_step(*states[ab], index) for ab in order)
    U = ",\n    ".join(lean_step(*s, index) for s in starts)
    out = tmpl.replace("@@STATES@@", S).replace("@@STEPS@@", T).replace("@@STARTS@@", U)
    out = out.replace("@@NSTATES@@", str(len(order))).replace("@@NSTARTS@@", str(len(starts)))
    (HERE / "mo-139058.R1.H2.R1.H1.lean").write_text(out, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
