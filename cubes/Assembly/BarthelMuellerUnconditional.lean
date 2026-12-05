import Main
import FordLuca.BarthelMueller.Main
import FordLuca.BarthelMueller.Count

/-!
# Barthel–Müller, Conjecture 2 for exponents `t ≥ 2`, with Dirichlet GRH discharged by `grh-compact`

Every reduced residue class modulo `q ≥ 2` contains a prime in `(X, qX)` for every real `X ≥ q²`;
in particular a prime `q^t < p < q^(t+1)` for every real (and every integer) `t ≥ 2`.
-/

/-- Barthel–Müller, Conjecture 2, for integer `t ≥ 2` (strict at both ends). -/
theorem barthel_mueller_conjecture_two {q t a : ℕ} (hq : 2 ≤ q) (ht : 2 ≤ t) (ha : a.Coprime q) :
    ∃ p, p.Prime ∧ q ^ t < p ∧ p < q ^ (t + 1) ∧ p ≡ a [MOD q] :=
  BarthelMueller.conjecture_two (fun N _ χ s h1 h2 => LFunction_ne_zero_of_half_lt_re N χ s h1 h2) hq ht ha

/-- The same for every real exponent `t ≥ 2`. -/
theorem barthel_mueller_conjecture_two_rpow {q a : ℕ} {t : ℝ} (hq : 2 ≤ q) (ht : 2 ≤ t)
    (ha : a.Coprime q) :
    ∃ p : ℕ, p.Prime ∧ (q : ℝ) ^ t < p ∧ (p : ℝ) < (q : ℝ) ^ (t + 1) ∧ p ≡ a [MOD q] :=
  BarthelMueller.conjecture_two_rpow (fun N _ χ s h1 h2 => LFunction_ne_zero_of_half_lt_re N χ s h1 h2)
    hq ht ha

/-- Real windows: a prime `X < p < qX` in every reduced class, for every real `X ≥ q²`. -/
theorem barthel_mueller_window {q : ℕ} (a : ZMod q) (X : ℝ) (hq : 2 ≤ q) (hX : (q : ℝ) ^ 2 ≤ X)
    (ha : IsUnit a) : ∃ p : ℕ, p.Prime ∧ X < p ∧ (p : ℝ) < q * X ∧ (p : ZMod q) = a :=
  BarthelMueller.real_window (fun N _ χ s h1 h2 => LFunction_ne_zero_of_half_lt_re N χ s h1 h2)
    a X hq hX ha

/-- Koch's count (Theorem 1): for `q ≥ 45000` and real `t ≥ 2`, every reduced class mod `q` has more
than `q^((t+1)/2)` primes strictly between `q^t` and `q^(t+1)`. -/
theorem barthel_mueller_koch_count {q a : ℕ} {t : ℝ} (hq : 45000 ≤ q) (ht : 2 ≤ t) (ha : a.Coprime q) :
    (q : ℝ) ^ ((t + 1) / 2) < ((Finset.range (⌈(q : ℝ) ^ (t + 1)⌉₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ t < p ∧ (p : ℝ) < (q : ℝ) ^ (t + 1) ∧ p ≡ a [MOD q])).card :=
  BarthelMueller.koch_count (fun N _ χ s h1 h2 => LFunction_ne_zero_of_half_lt_re N χ s h1 h2) hq ht ha
