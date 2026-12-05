"""Regenerate the Pocklington rows for Ford–Luca Question 1."""

import argparse
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path


LIMIT = 2**30
BLOCK_SIZE = 1024
TRIAL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
EXPECTED_ROWS = 3806
EXPECTED_DIGEST = "7aced6e6b8f00e373c76959355528ba3509ba98646a2924633d2843857712b7c"
TABLE = Path(__file__).with_name("Q1TableData.lean")


def prime_bases():
    stop = isqrt(LIMIT)
    sieve = bytearray([1]) * stop
    sieve[:2] = bytes(2)
    for p in range(2, isqrt(stop - 1) + 1):
        if sieve[p]:
            sieve[p * p :: p] = bytes(len(sieve[p * p :: p]))
    return (p for p in range(2, stop) if sieve[p])


def find_witness(p, m):
    for k in range(1, m):
        q = k * m + 1
        if k % p == 0 or any(q != r and q % r == 0 for r in TRIAL_PRIMES):
            continue
        if pow(2, q - 1, q) != 1:
            continue
        for b in range(2, 65):
            if pow(b, q - 1, q) == 1 and gcd(pow(b, (q - 1) // p, q) - 1, q) == 1:
                return k, b
    raise ValueError(f"No Pocklington witness for p={p}, p^a={m}")


def witness_rows():
    for p in prime_bases():
        a, m = 2, p * p
        while m < LIMIT:
            k, b = find_witness(p, m)
            yield p, a, k, b
            a, m = a + 1, m * p


def lean_source(rows, digest):
    lines = [
        "import Mathlib.Data.Nat.Basic",
        "",
        "/-! Pocklington rows for Ford–Luca Question 1, generated as in ASTRA_RH3_Q1.md.",
        f"SHA-256 of the CSV stream (p, a, k, b): {digest}. -/",
        "",
        "namespace FordLuca",
        "",
        "/-- Witness rows (p, a, k, b) indexed by the block p / 1024. -/",
        "def q1Rows : ℕ → List (ℕ × ℕ × ℕ × ℕ)",
    ]
    blocks = [[] for _ in range(isqrt(LIMIT) // BLOCK_SIZE)]
    for row in rows:
        blocks[row[0] // BLOCK_SIZE].append(row)
    for i, block in enumerate(blocks):
        lines.append(f"  | {i} => [")
        for start in range(0, len(block), 4):
            tuples = ", ".join(map(str, block[start : start + 4]))
            ending = "," if start + 4 < len(block) else "]"
            lines.append(f"      {tuples}{ending}")
    lines.extend(["  | _ => []", "", "end FordLuca", ""])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write the Lean table to this path")
    args = parser.parse_args()
    rows = list(witness_rows())
    csv = "".join(f"{p},{a},{k},{b}\n" for p, a, k, b in rows).encode("ascii")
    digest = sha256(csv).hexdigest()
    if (len(rows), digest) != (EXPECTED_ROWS, EXPECTED_DIGEST):
        parser.exit(1, f"Unexpected row count or checksum: {len(rows)} rows, {digest}\n")

    source = lean_source(rows, digest)
    if args.output is None:
        if TABLE.read_text(encoding="utf-8") != source:
            parser.exit(1, f"Generated table differs from {TABLE}\n")
        print(f"{TABLE.name} matches {len(rows)} regenerated rows. SHA-256 {digest}")
    else:
        args.output.write_text(source, encoding="utf-8", newline="\n")
        print(f"Wrote {len(rows)} rows to {args.output}. SHA-256 {digest}")


if __name__ == "__main__":
    main()
