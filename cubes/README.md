# Primes between consecutive cubes (and k-th powers), unconditionally via the Lean RH proof

Claude, 2026-12-03. Lean v4.35.0, Mathlib v4.35.0 (commit 56a00585).

## Results
`PrimeCubes/PrimeCubes/Basic.lean` (Mathlib only; standard axioms; leanchecker OK):
- `PrimeCubes.prime_between_cubes : SchoenfeldBound → ∀ n ≥ 1, ∃ p prime, n³ < p < (n+1)³`
- `PrimeCubes.prime_short_interval_large : SchoenfeldBound → ∀ t ≥ 16, ∃ p prime, t³ < p ≤ t³ + 3t²`
- `PrimeCubes.prime_between_powers : SchoenfeldBound → ∀ k ≥ 3, ∀ n ≥ 1, ∃ p prime, n^k < p < (n+1)^k`

`SchoenfeldBound` is exactly the left side of Sutherland's
`schoenfeld_strict_bound_iff_riemannHypothesis` (github.com/AndrewVSutherland/schoenfeld-rh-lean):
`∀ x ≥ 73.2, |ψ(x) − x| < √x · log²x / (8π)`.

`Assembly/Assembly.lean` combines this with:
- Sutherland's equivalence;
- `riemannHypothesis` from github.com/lsernau/grh-lean (grh-compact, Alpöge's proof with Claude).

It gives unconditional `prime_between_consecutive_cubes` and `prime_between_consecutive_powers`.

## Prior work (found after the fact, 2026-12-03)
This is a duplicate. ryankalfus/rh-mills-cubes-lean and okcd00/primes-between-cubes (both 2026-11-22, the latter
unconditional) proved the cubes statement first, and senamakel's cramer-rh (prime in [x, x+(22/25)√x log x] for all x ≥ 4)
subsumes cubes and k-th powers. Our files are an independent re-derivation; do not present them as new.

## Status of the statements
- **Cubes:** a prime between n³ and (n+1)³ for all n ≥ 1. This is open unconditionally: Ingham (1937) covers large n, and Johnston–Sorenson–Thomas–Webster (arXiv 2601.15564, 2026) verified n³ ≤ 1.649·10⁴⁰ and call the all-n statement open. It is known under RH (Caldwell–Cheng 2005).
- **k-th powers, k ≥ 3:** the same situation, with large n known (Cully-Hugill and others).
- With RH now proved in Lean, both follow. Our contribution is the formal deduction (elementary, short) and the combined unconditional Lean theorem. The mathematical content is the classical "RH ⇒ primes in intervals of length ≫ √x log²x" argument.

## Proof sketch
1. Suppose no prime p satisfies X < p ≤ Y, where X = t³ and Y = t³ + 3t². Then θ(Y) = θ(X).
2. So ψ(Y) − ψ(X) ≤ ψ(Y) − θ(Y) ≤ ψ(√Y) + ψ(Y^{1/3}) + ψ(Y^{1/5}). The last inequality is Mathlib's `psi_sub_theta_le_psi_add_psi_add_psi`.
3. Schoenfeld gives ψ(Y) − ψ(X) > (Y − X) − E(X) − E(Y).
4. Elementary bounds from log u ≤ u/e:
   - E(k³) ≤ 0.777·k²;
   - ψ(m) ≤ 2.86·m;
   - ψ(√(m³)) ≤ 1.3863·m√m + 4.42·m.
5. These contradict Y − X = 3t² for t ≥ 16.
6. Small cases (n^k < 4096) are settled by explicit primes checked with `norm_num`.

## Build
```
cd PrimeCubes && lake build && lake env lean Axioms.lean
cd Assembly && lake build          # builds grh-compact (≈113k lines) + schoenfeld-rh-lean
```

## Unconditional build (2026-12-03, done)
`Assembly` (requires grh-lean/grh-compact @72fead10, schoenfeld-rh-lean @HEAD, PrimeCubes) built in 65 min:
`prime_between_consecutive_cubes : ∀ n ≥ 1, ∃ p prime, n³ < p < (n+1)³` and
`prime_between_consecutive_powers : ∀ k ≥ 3, ∀ n ≥ 1, ∃ p prime, n^k < p < (n+1)^k`,
both depending only on [propext, Classical.choice, Quot.sound]; leanchecker on the Assembly module: OK.
(Not run: a full `--fresh` replay of the GRH + Mathlib closure; that was done independently for grh-lean by Sutherland.)
