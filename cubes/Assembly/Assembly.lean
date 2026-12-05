import Main
import SchoenfeldRH.Main
import PrimeCubes.Basic

/-!
# Unconditional: a prime between any two consecutive cubes

`riemannHypothesis` is Alpöge's proof (with Claude), compact Lean version `lsernau/grh-lean` (grh-compact).
`SchoenfeldRH.schoenfeldBoundStrict_iff_riemannHypothesis` is Sutherland's `schoenfeld-rh-lean`.
`PrimeCubes.prime_between_cubes` is our deduction (Mathlib only).
-/

theorem prime_between_consecutive_cubes (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p < (n + 1) ^ 3 :=
  PrimeCubes.prime_between_cubes
    (SchoenfeldRH.schoenfeldBoundStrict_iff_riemannHypothesis.mpr riemannHypothesis) n hn

/-- Unconditional: for every `k ≥ 3` and `n ≥ 1` there is a prime strictly between `n^k` and `(n+1)^k`. -/
theorem prime_between_consecutive_powers (k n : ℕ) (hk : 3 ≤ k) (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ k < p ∧ p < (n + 1) ^ k :=
  PrimeCubes.prime_between_powers
    (SchoenfeldRH.schoenfeldBoundStrict_iff_riemannHypothesis.mpr riemannHypothesis) k n hk hn
