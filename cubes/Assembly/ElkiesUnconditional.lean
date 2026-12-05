import Main
import Elkies.Main

/-!
# Unconditional: the least Elkies prime is below `(2 log 4q)²` (Lippmann–McGown's journal constant)

GRH for Dirichlet L-functions is `LFunction_ne_zero_of_half_lt_re` from grh-lean (Alpöge's proof, compact version).
`Elkies.elkies_trace` is our deduction (Astra's derivation of the journal constant) on top of vendored explicit
weighted prime sums (senamakel/erdos-985, ankeny-grh, bach-sorenson-grh; GPL-3.0; ported to Lean 4.35).
-/

/-- For `q ≥ 10⁹` and an integer `t` with `t² < 4q` (e.g. the Frobenius trace of an elliptic curve over `𝔽_q`), and any
`p` (the characteristic), there is an odd prime `ℓ ≠ p` with `(t² − 4q | ℓ) = 1` and `ℓ < (2 log 4q)²`. -/
theorem least_elkies_prime (q : ℕ) (t : ℤ) (p : ℕ) (hq : 10 ^ 9 ≤ q) (ht : t ^ 2 < 4 * q) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ≠ p ∧ jacobiSym (t ^ 2 - 4 * q) ℓ = 1 ∧
      (ℓ : ℝ) < (2 * Real.log (4 * (q : ℝ))) ^ 2 :=
  Elkies.elkies_trace (fun N _ χ s h1 h2 => LFunction_ne_zero_of_half_lt_re N χ s h1 h2) q t p hq ht
