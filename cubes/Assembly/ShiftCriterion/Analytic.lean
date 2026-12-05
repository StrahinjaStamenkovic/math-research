import Main
import FordLuca.ProgressionCount
import ShiftCriterion.Table

/-! # Analytic supply of earlier primes in the class `k (mod p)` (shifts 1 and 2)

Both lemmas apply `FordLuca.exact_progression_card_ge` once, with modulus `p`, residue `k` and
`x = (p h)² ≤ p^e` (blueprint: ASTRA_KOCH_SHIFT.md, Lemmas 3 and 5). -/

open Real

namespace ShiftCriterion

lemma coprime_shift {k p : ℕ} (hk : k = 1 ∨ k = 2) (hp : p.Prime) (hkp : k < p) : k.Coprime p := by
  rcases hk with rfl | rfl
  · exact Nat.coprime_one_left p
  · exact (hp.odd_of_ne_two (by omega)).coprime_two_left

/-- Turn the progression count into a finset of at least `e - 1` suitable primes. -/
private lemma supply_of_count {k p e x : ℕ} {T L : ℝ}
    (hxe : x ≤ p ^ e) (hL : 0 < L)
    (hcount : T * (1 / 20) ≤ ((FordLuca.exactProgression p (p ^ 2) x k).card : ℝ) * L)
    (hbig : (e : ℝ) * L < T * (1 / 20)) :
    ∃ S : Finset ℕ, e - 1 ≤ S.card ∧ ∀ s ∈ S, s.Prime ∧ k < s ∧ p ∣ s - k ∧ s < p ^ e + k := by
  refine ⟨FordLuca.exactProgression p (p ^ 2) x k, ?_, ?_⟩
  · by_contra! hlt
    have hle : ((FordLuca.exactProgression p (p ^ 2) x k).card : ℝ) ≤ e := by
      exact_mod_cast (by omega : (FordLuca.exactProgression p (p ^ 2) x k).card ≤ e)
    nlinarith [mul_le_mul_of_nonneg_right hle hL.le]
  · intro s hs
    obtain ⟨hlt, hsp, hd, hnot⟩ := Finset.mem_filter.mp hs
    have hsk : k < s := by
      by_contra! h
      exact hnot (by rw [Nat.sub_eq_zero_of_le h]; exact dvd_zero _)
    exact ⟨hsp, hsk, hd, by have := Finset.mem_range.mp hlt; omega⟩

private lemma thirty_six_le {b : ℕ} (hb : 13 ≤ b) : 36 * b ^ 2 ≤ 2 ^ b := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h1 : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
    calc 36 * (n + 1) ^ 2 ≤ 36 * (2 * n ^ 2) := Nat.mul_le_mul_left _ h1
      _ = 2 * (36 * n ^ 2) := by ring
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ ih
      _ = 2 ^ (n + 1) := by ring

/-- Large bases: for `p ≥ 8192` and `e ≥ 3` there are `e - 1` primes `k < s < p^e + k`
with `p ∣ s - k`. -/
theorem supply_large {k p e : ℕ} (hk : k = 1 ∨ k = 2) (hp : p.Prime) (hmin : 8192 ≤ p)
    (he : 3 ≤ e) :
    ∃ S : Finset ℕ, e - 1 ≤ S.card ∧ ∀ s ∈ S, s.Prime ∧ k < s ∧ p ∣ s - k ∧ s < p ^ e + k := by
  classical
  let b := Nat.log 2 p
  let h := 2 * b * e
  let x := (p * h) ^ 2
  have hb : 13 ≤ b := Nat.le_log_of_pow_le Nat.one_lt_two (show 2 ^ 13 ≤ p from hmin)
  have h2b : 2 ^ b ≤ p := Nat.pow_log_le_self 2 (by omega)
  have h36 : 36 * b ^ 2 ≤ p := (thirty_six_le hb).trans h2b
  have hh : 0 < h := by dsimp [h]; positivity
  -- x ≤ p^e
  have hhe : ∀ n, 3 ≤ n → (2 * b * n) ^ 2 ≤ p ^ (n - 2) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp only [show 3 - 2 = 1 by rfl, pow_one]; nlinarith
    | succ n hn ih =>
      rw [show n + 1 - 2 = (n - 2) + 1 by omega, pow_succ]
      have h2 : (2 * b * (n + 1)) ^ 2 ≤ 2 * (2 * b * n) ^ 2 := by nlinarith
      have hp2 : 2 ≤ p := hp.two_le
      calc (2 * b * (n + 1)) ^ 2 ≤ 2 * (2 * b * n) ^ 2 := h2
        _ ≤ p * (2 * b * n) ^ 2 := Nat.mul_le_mul_right _ hp2
        _ ≤ p * p ^ (n - 2) := Nat.mul_le_mul_left _ ih
        _ = p ^ (n - 2) * p := by ring
  have hxe : x ≤ p ^ e := by
    have := hhe e he
    calc x = p ^ 2 * h ^ 2 := by dsimp [x]; ring
      _ ≤ p ^ 2 * p ^ (e - 2) := Nat.mul_le_mul_left _ this
      _ = p ^ e := by rw [← pow_add]; congr 1; omega
  have hx : 65536 ≤ x := by
    exact (by decide : 65536 ≤ 8192 ^ 2).trans
      (Nat.pow_le_pow_left (hmin.trans (Nat.le_mul_of_pos_right p hh)) 2)
  -- real estimates
  have hbR : (13 : ℝ) ≤ b := by exact_mod_cast hb
  have heR : (3 : ℝ) ≤ e := by exact_mod_cast he
  have hpR : (8192 : ℝ) ≤ p := by exact_mod_cast hmin
  have hp0 : (0 : ℝ) < p := by linarith
  have hhR : (h : ℝ) = 2 * b * e := by simp [h]
  have hu : Real.log p ≤ 0.75 * (b : ℝ) := by
    have hpow : (p : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two p).le
    have hl := Real.log_le_log hp0 hpow
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hl
    have hm := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show 0 ≤ (b : ℝ) + 1 by positivity)
    linarith
  have hlogp : 0 < Real.log p := Real.log_pos (by linarith)
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hL0 : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hLe : Real.log x ≤ e * Real.log p := by
    have h1 : (x : ℝ) ≤ (p : ℝ) ^ e := by exact_mod_cast hxe
    have := Real.log_le_log hxpos h1
    rwa [Real.log_pow] at this
  have hB : Real.log ((p ^ (1 + 1) : ℕ) : ℝ) ≤ 2 * Real.log p := by
    push_cast; rw [Real.log_pow]; norm_num
  have hc := FordLuca.exact_progression_card_ge (a := 1) (r := k) (h := h)
    (fun N _ χ z h1 h2 => LFunction_ne_zero_of_half_lt_re N χ z h1 h2) hp le_rfl hh
    (by simpa using hx) (by simp; rcases hk with rfl | rfl <;> omega)
    (coprime_shift hk hp (by rcases hk with rfl | rfl <;> omega)) hB
  simp only [pow_one] at hc
  have hT : (0 : ℝ) < (p : ℝ) * (h : ℝ) ^ 2 := by positivity
  have hf : (8.06 + 4 / 3 * (2 * Real.log p)) / (h : ℝ) ≤ 0.44 := by
    rw [div_le_iff₀ (by positivity), hhR]
    nlinarith
  have hs : (15.87 + 3 * Real.log x + 4 * (2 * Real.log p)) / ((p : ℝ) * (h : ℝ) ^ 2) ≤ 0.01 := by
    rw [div_le_iff₀ hT, hhR]
    have hd := mul_le_mul_of_nonneg_right hpR (sq_nonneg (2 * (b : ℝ) * e))
    nlinarith [mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ e by positivity),
      mul_nonneg (sub_nonneg.mpr hbR) (sub_nonneg.mpr heR)]
  apply supply_of_count (T := (p : ℝ) * (h : ℝ) ^ 2) (L := Real.log x) hxe hL0
  · unfold FordLuca.progressionLoss at hc
    change (p : ℝ) * (h : ℝ) ^ 2 / 2 - (p : ℝ) * (h : ℝ) ^ 2 *
      ((8.06 + 4 / 3 * (2 * Real.log p)) / (h : ℝ) +
        (15.87 + 3 * Real.log x + 4 * (2 * Real.log p)) / ((p : ℝ) * (h : ℝ) ^ 2)) ≤ _ at hc
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hf hs) hT.le]
  · rw [hhR]
    have hLb : Real.log x ≤ 0.75 * b * e := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hLb (show (0 : ℝ) ≤ e by positivity),
      mul_le_mul_of_nonneg_right hpR (show (0 : ℝ) ≤ (2 * b * e) ^ 2 by positivity)]

/-- Small bases in the analytic range: `k < p < 8192`, `(64e)² ≤ p^(e-2)`. -/
theorem supply_small {k p e : ℕ} (hk : k = 1 ∨ k = 2) (hp : p.Prime) (hkp : k < p)
    (hcap : p < 8192) (he2 : 2 ≤ e) (han : analytic p e) :
    ∃ S : Finset ℕ, e - 1 ≤ S.card ∧ ∀ s ∈ S, s.Prime ∧ k < s ∧ p ∣ s - k ∧ s < p ^ e + k := by
  classical
  unfold analytic at han
  have he : 3 ≤ e := by
    by_contra! h
    interval_cases e; simp at han
  let h := 64 * e
  let x := (p * h) ^ 2
  have hh : 0 < h := by dsimp [h]; omega
  have hp2 := hp.two_le
  have hxe : x ≤ p ^ e := by
    calc x = p ^ 2 * h ^ 2 := by dsimp [x]; ring
      _ ≤ p ^ 2 * p ^ (e - 2) := Nat.mul_le_mul_left _ han
      _ = p ^ e := by rw [← pow_add]; congr 1; omega
  have hx : 65536 ≤ x := by
    have : 384 ≤ p * h := by dsimp [h]; nlinarith
    exact (by decide : 65536 ≤ 384 ^ 2).trans (Nat.pow_le_pow_left this 2)
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) < p := by linarith
  have heR : (3 : ℝ) ≤ e := by exact_mod_cast he
  have hhR : (h : ℝ) = 64 * e := by simp [h]
  have hu : Real.log p ≤ 9.02 := by
    have h1 : (p : ℝ) ≤ (2 : ℝ) ^ 13 := by exact_mod_cast (show p ≤ 2 ^ 13 by omega)
    have hl := Real.log_le_log hp0 h1
    rw [Real.log_pow] at hl
    norm_num at hl
    linarith [Real.log_two_lt_d9]
  have hlogp : 0 < Real.log p := Real.log_pos (by linarith)
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hL0 : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hLe : Real.log x ≤ e * Real.log p := by
    have h1 : (x : ℝ) ≤ (p : ℝ) ^ e := by exact_mod_cast hxe
    have := Real.log_le_log hxpos h1
    rwa [Real.log_pow] at this
  have hB : Real.log ((p ^ (1 + 1) : ℕ) : ℝ) ≤ 2 * Real.log p := by
    push_cast; rw [Real.log_pow]; norm_num
  have hc := FordLuca.exact_progression_card_ge (a := 1) (r := k) (h := h)
    (fun N _ χ z h1 h2 => LFunction_ne_zero_of_half_lt_re N χ z h1 h2) hp le_rfl hh
    (by simpa using hx) (by simpa using hkp) (coprime_shift hk hp hkp) hB
  simp only [pow_one] at hc
  have hT : (0 : ℝ) < (p : ℝ) * (h : ℝ) ^ 2 := by positivity
  have hf : (8.06 + 4 / 3 * (2 * Real.log p)) / (h : ℝ) ≤ 0.2 := by
    rw [div_le_iff₀ (by positivity), hhR]
    nlinarith
  have hs : (15.87 + 3 * Real.log x + 4 * (2 * Real.log p)) / ((p : ℝ) * (h : ℝ) ^ 2) ≤ 0.01 := by
    rw [div_le_iff₀ hT, hhR]
    have hd := mul_le_mul_of_nonneg_right hpR (sq_nonneg (64 * (e : ℝ)))
    nlinarith [mul_le_mul_of_nonneg_left hu (show (0 : ℝ) ≤ e by positivity)]
  apply supply_of_count (T := (p : ℝ) * (h : ℝ) ^ 2) (L := Real.log x) hxe hL0
  · unfold FordLuca.progressionLoss at hc
    change (p : ℝ) * (h : ℝ) ^ 2 / 2 - (p : ℝ) * (h : ℝ) ^ 2 *
      ((8.06 + 4 / 3 * (2 * Real.log p)) / (h : ℝ) +
        (15.87 + 3 * Real.log x + 4 * (2 * Real.log p)) / ((p : ℝ) * (h : ℝ) ^ 2)) ≤ _ at hc
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hf hs) hT.le]
  · rw [hhR]
    have hLb : Real.log x ≤ 9.02 * e := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hLb (show (0 : ℝ) ≤ e by positivity),
      mul_le_mul_of_nonneg_right hpR (show (0 : ℝ) ≤ (64 * (e : ℝ)) ^ 2 by positivity)]

end ShiftCriterion
