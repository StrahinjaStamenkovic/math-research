import Main
import FordLuca.Schemmel.Main

/-! # Subbarao–Yip's sufficient condition for a singleton second Schemmel totient fiber -/

theorem subbarao_yip_condition_never_holds (n : ℕ) (hn : 0 < n) :
    ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ r - 2 ∣ Schemmel.totientTwo n ∧ ¬ r ^ 2 ∣ n :=
  Schemmel.subbarao_yip_of_GRH (fun N _ χ s h1 h2 => LFunction_ne_zero_of_half_lt_re N χ s h1 h2) n hn

open Finset

private lemma totientTwo_prod_prime_squares (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    Schemmel.totientTwo (∏ p ∈ s, p ^ 2) = ∏ p ∈ s, p * (p - 2) := by
  induction s using Finset.induction_on with
  | empty => simp [Schemmel.totientTwo]
  | @insert p s hp ih =>
    have hprime := hs p (mem_insert_self p s)
    have hrest : ∀ q ∈ s, Nat.Prime q := fun q hq => hs q (mem_insert_of_mem hq)
    have hpos : 0 < ∏ q ∈ s, q ^ 2 := prod_pos fun q hq => pow_pos (hrest q hq).pos _
    have hcop : Nat.Coprime (p ^ 2) (∏ q ∈ s, q ^ 2) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact Nat.coprime_pow_primes _ _ hprime (hrest q hq) (fun he => hp (he ▸ hq))
    rw [prod_insert hp, prod_insert hp, Schemmel.totientTwo_mul (pow_ne_zero _ hprime.ne_zero)
      hpos.ne' hcop, ih hrest, Schemmel.totientTwo_prime_pow hprime (by decide)]
    simp

/-- Arbitrarily large odd primes satisfy the divisibility in Subbarao–Yip Conjecture 5.9. -/
theorem subbarao_yip_59_arbitrarily_large (X : ℕ) :
    ∃ r : ℕ, X ≤ r ∧ r.Prime ∧ 3 ≤ r ∧
      r - 2 ∣ ∏ p ∈ (range r).filter (fun p => Nat.Prime p ∧ 3 ≤ p), p * (p - 2) := by
  let s := (range X).filter (fun p => Nat.Prime p ∧ 3 ≤ p)
  have hs : ∀ p ∈ s, Nat.Prime p := fun _ hp => (mem_filter.mp hp).2.1
  have hpos : 0 < ∏ p ∈ s, p ^ 2 := prod_pos fun p hp => pow_pos (hs p hp).pos _
  obtain ⟨r, hr, hr₃, hd, hsq⟩ := subbarao_yip_condition_never_holds _ hpos
  have hX : X ≤ r := by
    by_contra! h
    exact hsq (dvd_prod_of_mem (fun p : ℕ => p ^ 2) (mem_filter.mpr ⟨mem_range.mpr h, hr, hr₃⟩ : r ∈ s))
  rw [totientTwo_prod_prime_squares s hs] at hd
  refine ⟨r, hX, hr, hr₃, hd.trans (prod_dvd_prod_of_subset _ _ _ ?_)⟩
  intro p hp
  obtain ⟨hpX, hprime⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hpX).trans_le hX), hprime⟩

/-- A second factor of an odd prime p is available from a shifted prime below the cutoff. -/
theorem subbarao_yip_square_cutoff {p : ℕ} (hp : p.Prime) (hmin : 8192 ≤ p) :
    ∃ s : ℕ, s.Prime ∧ 2 < s ∧ p ∣ s - 2 ∧ s < (p * (8 * Nat.log 2 p)) ^ 2 := by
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
  have hc := FordLuca.exact_progression_card_ge (a := 1) (r := 2) (h := h)
    (fun N _ χ z h1 h2 => LFunction_ne_zero_of_half_lt_re N χ z h1 h2) hp (by decide) hh
    (by simpa using hx) (by simp; omega) (hp.odd_of_ne_two (by omega)).coprime_two_left hB
  simp only [pow_one] at hc
  let P := FordLuca.exactProgression p (p ^ (1 + 1)) x 2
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
  refine ⟨s, hsp, ?_, hd, Finset.mem_range.mp hlt⟩
  by_contra! h
  exact hnot (by rw [Nat.sub_eq_zero_of_le h]; exact dvd_zero _)
