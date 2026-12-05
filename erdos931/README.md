# Erdős 931, prime-between-blocks variant: computations

Source: [erdosproblems.com/931](https://www.erdosproblems.com/931). Formal statement: formal-conjectures `Erdos931.erdos_931.variants.exists_prime`.

**Problem.** Let `k₁ ≥ k₂ ≥ 3` and `n₁ + k₁ ≤ n₂`. Suppose `(n₁+1)⋯(n₁+k₁)` and `(n₂+1)⋯(n₂+k₂)` have the same prime factors. Must `[n₁, n₂]` contain a prime?

## Reduction to smooth runs inside one prime gap

Suppose a counterexample has no prime in `[n₁, n₂]`.

1. A prime in block 2 would have to divide an entry of block 1, and those entries are all smaller. So block 2 is prime-free as well.
2. Hence everything lies in one prime gap `p < n₁`, `n₂ + k₂ < p'`.
3. Every common prime divides a difference of two entries. Such a difference is less than `g = p' − p`.
4. So every entry of both blocks is `(g−1)`-smooth, and each block is a run of at least 3 consecutive such integers inside the gap.

## Results (2026-12-05)

- `search.py N` sieves the largest prime factor up to `N`. In every prime gap it marks the `(g−1)`-smooth entries and tests every block pair inside runs of length at least 3.
  - Up to `N = 10⁸` it finds no candidates and no counterexamples.
  - A brute-force search with no smoothness filter found nothing below 20,000, in agreement.
- `stats.py N` gives the longest run of consecutive `(g−1)`-smooth integers inside a single prime gap. Up to `10⁸`:
  - 5,662,478 gaps have no such integer;
  - 98,782 gaps have a longest run of 1;
  - 194 gaps have a longest run of 2, the first being the gap `(7, 11)`;
  - no gap has a run of 3.

  A counterexample needs two runs of length at least 3, so the margin is wide.

## Status

**Settled:**
- every case with `n₂ + k₂ < 10⁸` (computation above);
- under RH, every case with `n₁ ≥ 4096` and `n₂ − n₁ + k₂ ≥ 3n₁^{2/3}`. This uses the project's short-interval prime theorem `PrimeCubes.prime_short_interval_large`, applied to the whole of block 2.

**Open:** large `n₁` with the blocks closer than `3n₁^{2/3}`. Excluding that range would need three consecutive `(g−1)`-smooth integers to be impossible inside a prime gap of length `g`. This is a smooth-numbers-in-short-intervals question, and no proof is known.

Partial notes and literature, including Laishram–Shorey, are in [ASTRA_ERDOS931.md](../ASTRA_ERDOS931.md).
