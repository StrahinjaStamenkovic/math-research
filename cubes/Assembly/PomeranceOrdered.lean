import Main
import PomeranceUnconditional
import ShiftDensity
import FordLuca.ProgressionCount

/-!
# Pomerance's ordered divisibility conjecture

Pomerance (1974, p. 298) conjectured `p - 1 ∣ ∏_{r < p} r (r - 1)` for every prime `p`
(Barthel–Müller, Conjecture 10). In `ShiftedProduct` notation this is
`p - 1 ∣ priorProduct 1 p`. Koch (Zenodo 10.5281/zenodo.24560310, Nov 2026) reduced it under
Dirichlet GRH to: no prime `q > 45000` has its least prime `≡ 1 (mod q)` congruent to `1 (mod q²)`.

Here:
* `pomerance_ordered_exceptions_card_le`: at most `⌊√X⌋ + ⌊log₂ X⌋` primes `p ≤ X` fail (elementary);
* `pomerance_ordered_density_zero`: the failures have relative density zero (elementary);
* `pomerance_ordered_arbitrarily_large`: the divisibility holds at arbitrarily large primes (GRH);
* `pomerance_square_cutoff`: a prime `≡ 1 (mod p)` below `(8p⌊log₂ p⌋)²` for `p ≥ 8192` (GRH).
-/

open Finset

theorem pomerance_ordered_exceptions_card_le (X : ℕ) :
    (ShiftedProduct.exceptions 1 X).card ≤ X.sqrt + Nat.log 2 X := by
  simpa using ShiftedProduct.exceptions_card_le (k := 1) le_rfl X

theorem pomerance_ordered_density_zero :
    Filter.Tendsto (fun n : ℕ => ((ShiftedProduct.exceptions 1 n).card : ℝ) / n.primeCounting)
      Filter.atTop (nhds 0) :=
  ShiftedProduct.exceptions_relative_density_zero le_rfl

private lemma totient_prod_prime_squares (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    (∏ p ∈ s, p ^ 2).totient = ∏ p ∈ s, p * (p - 1) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self p s)
    have hrest : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime (p ^ 2) (∏ q ∈ s, q ^ 2) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact Nat.coprime_pow_primes _ _ hprime (hrest q hq) (fun he => hp (he ▸ hq))
    rw [prod_insert hp, prod_insert hp, Nat.totient_mul hcop, ih hrest,
      Nat.totient_prime_pow hprime (by decide)]
    simp

/-- Arbitrarily large primes satisfy Pomerance's ordered divisibility. -/
theorem pomerance_ordered_arbitrarily_large (X : ℕ) :
    ∃ r : ℕ, X ≤ r ∧ r.Prime ∧ r - 1 ∣ ShiftedProduct.priorProduct 1 r := by
  let s := (range X).filter (fun p => Nat.Prime p ∧ 1 < p)
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2.1
  have hpos : 0 < ∏ p ∈ s, p ^ 2 := prod_pos fun p hp => pow_pos (hs p hp).pos _
  obtain ⟨r, hr, hd, hsq⟩ := pomerance_condition_never_holds _ hpos
  have hX : X ≤ r := by
    by_contra! h
    exact hsq (dvd_prod_of_mem (fun p : ℕ => p ^ 2)
      (mem_filter.mpr ⟨mem_range.mpr h, hr, hr.one_lt⟩ : r ∈ s))
  rw [totient_prod_prime_squares s hs] at hd
  refine ⟨r, hX, hr, hd.trans (prod_dvd_prod_of_subset _ _ _ ?_)⟩
  intro p hp
  obtain ⟨hpX, hprime⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hpX).trans_le hX), hprime⟩

/-- For every prime `p ≥ 8192` some prime `s ≡ 1 (mod p)` lies below `(8p⌊log₂ p⌋)²`. -/
theorem pomerance_square_cutoff {p : ℕ} (hp : p.Prime) (hmin : 8192 ≤ p) :
    ∃ s : ℕ, s.Prime ∧ p ∣ s - 1 ∧ s < (p * (8 * Nat.log 2 p)) ^ 2 := by
  classical
  let b := Nat.log 2 p
  let h := 8 * b
  let x := (p * h) ^ 2
  have hb : 13 ≤ b := Nat.le_log_of_pow_le Nat.one_lt_two (show 2 ^ 13 ≤ p from hmin)
  have hbR : (13 : ℝ) ≤ b := by exact_mod_cast hb
  have hh : 0 < h := by dsimp [h]; omega
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hpR : (8192 : ℝ) ≤ p := by exact_mod_cast hmin
  have hp0 : (0 : ℝ) < p := by linarith
  have hhr : (h : ℝ) = 8 * (b : ℝ) := by simp [h]
  have hx : 65536 ≤ x := by
    exact (by decide : 65536 ≤ 8192 ^ 2).trans
      (Nat.pow_le_pow_left (hmin.trans (Nat.le_mul_of_pos_right p hh)) 2)
  have hu : Real.log p ≤ 0.75 * (b : ℝ) := by
    have hpow : (p : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two p).le
    have hl := Real.log_le_log hp0 hpow
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hl
    have hm := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show 0 ≤ (b : ℝ) + 1 by positivity)
    linarith
  have hL : Real.log x ≤ 18 * (b : ℝ) := by
    dsimp only [x]
    push_cast
    rw [Real.log_pow, Real.log_mul hp0.ne' hhR.ne']
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hhR]
  have hf : (8.06 + 4 / 3 * (2 * Real.log p)) / (h : ℝ) ≤ 0.34 := by
    rw [div_le_iff₀ hhR, hhr]
    linarith
  have hs : (15.87 + 3 * Real.log x + 4 * (2 * Real.log p)) /
      ((p : ℝ) * (h : ℝ) ^ 2) ≤ 0.1 := by
    rw [div_le_iff₀ (by positivity), hhr]
    have hd := mul_le_mul_of_nonneg_right hpR (sq_nonneg (8 * (b : ℝ)))
    nlinarith [mul_nonneg (sub_nonneg.mpr hbR) (show (0 : ℝ) ≤ b by positivity)]
  have hB : Real.log ((p ^ (1 + 1) : ℕ) : ℝ) ≤ 2 * Real.log p := by
    push_cast
    rw [Real.log_pow]
    norm_num
  have hc := FordLuca.exact_progression_card_ge (a := 1) (r := 1) (h := h)
    (fun N _ χ z h1 h2 => LFunction_ne_zero_of_half_lt_re N χ z h1 h2) hp (by decide) hh
    (by simpa using hx) (by simp; omega) (Nat.coprime_one_left p) hB
  simp only [pow_one] at hc
  let P := FordLuca.exactProgression p (p ^ (1 + 1)) x 1
  have hn : P.Nonempty := by
    by_contra he
    have hz := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp he)
    change (p : ℝ) * (h : ℝ)^2 / 2 - (p : ℝ) * (h : ℝ)^2 *
      FordLuca.progressionLoss p h (2 * Real.log p) ≤ (P.card : ℝ) * Real.log x at hc
    rw [hz, Nat.cast_zero, zero_mul] at hc
    have hlt : FordLuca.progressionLoss p h (2 * Real.log p) < 1/2 := by
      unfold FordLuca.progressionLoss
      change _ + (15.87 + 3 * Real.log x + _) / _ < _
      linarith
    linarith only [hc, mul_lt_mul_of_pos_left hlt (show 0 < (p : ℝ) * (h : ℝ)^2 by positivity)]
  obtain ⟨s, hmem⟩ := hn
  obtain ⟨hlt, hsp, hd, hnot⟩ := Finset.mem_filter.mp hmem
  exact ⟨s, hsp, hd, Finset.mem_range.mp hlt⟩
