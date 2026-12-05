import FordLuca.ProgressionCount

/-! # Explicit bounds for the shifted progression -/

open Real

namespace Schemmel6

/-- Normalized bound for exact progression primes whose shifted trees are too large. -/
noncomputable def shiftedLoss (p M h : ℕ) : ℝ :=
  12 / √((p : ℝ) * M) + 2400 / 11 * (h : ℝ) ^ 2 / √((p : ℝ) ^ 3 * M)

private lemma log_le_from_log_two {M : ℕ} (hM : 0 < M) :
    Real.log M ≤ 0.694 * ((Nat.log 2 M : ℝ) + 1) := by
  have hpow : (M : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 M + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two M).le
  have hlog := Real.log_le_log (by exact_mod_cast hM) hpow
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have hmul := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show 0 ≤ (Nat.log 2 M : ℝ) + 1 by positivity)
  linarith

private lemma log_eight_mul_le {b : ℕ} (hb : 15 ≤ b) : Real.log ((8 * b : ℕ) : ℝ) ≤ 0.35 * b := by
  have hbR : (15 : ℝ) ≤ b := by exact_mod_cast hb
  have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (b : ℝ) / 15 by positivity)
  have h120 : Real.log 120 ≤ (4.9 : ℝ) := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 120)
      (by norm_num : (120 : ℝ) ≤ 2 ^ (7 : ℕ))
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  push_cast
  rw [show (8 : ℝ) * b = 120 * ((b : ℝ) / 15) by ring, Real.log_mul (by norm_num) (by positivity)]
  linarith

private lemma big_chain_bound (k : ℕ) (hk : 37 ≤ k) :
    31000 * (2 * (k : ℝ) + 1) ^ 3 ≤ (2 : ℝ) ^ k / 8 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkr : (37 : ℝ) ≤ k := by exact_mod_cast hk
    have hratio : 2 * ((k : ℝ) + 1) + 1 ≤ (21 / 20) * (2 * (k : ℝ) + 1) := by linarith
    have hratio3 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ((k : ℝ) + 1) + 1) hratio 3
    have hc : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 3 := by positivity
    rw [Nat.cast_succ, pow_succ (2 : ℝ) k]
    rw [mul_pow] at hratio3
    norm_num at hratio3
    linarith

private lemma exponent_one_chain_bound (b : ℕ) (hb : 15 ≤ b) :
    (26.4 * (b : ℝ) / (2 : ℝ) ^ b + 30720 * (b : ℝ) ^ 3 / ((2 : ℝ) ^ b) ^ 2) ≤ 1 / 8 := by
  induction b, hb using Nat.le_induction with
  | base => norm_num
  | succ b hb ih =>
    have hbR : (15 : ℝ) ≤ b := by exact_mod_cast hb
    have hratio : (b : ℝ) + 1 ≤ (6 / 5) * b := by linarith
    have hcube := pow_le_pow_left₀ (by positivity : 0 ≤ (b : ℝ) + 1) hratio 3
    rw [mul_pow] at hcube
    norm_num at hcube
    have hone : 26.4 * ((b : ℝ) + 1) / ((2 : ℝ) ^ b * 2) ≤ 26.4 * (b : ℝ) / (2 : ℝ) ^ b := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_nonneg (show 0 ≤ (b : ℝ) - 1 by linarith) (show 0 ≤ (2 : ℝ) ^ b by positivity)]
    have hthree : (30720 * ((b : ℝ) + 1) ^ 3) / ((2 : ℝ) ^ b * 2) ^ 2 ≤
        30720 * (b : ℝ) ^ 3 / ((2 : ℝ) ^ b) ^ 2 := by
      have hpos : (0 : ℝ) ≤ (b : ℝ) ^ 3 := by positivity
      have h4 : ((b : ℝ) + 1) ^ 3 ≤ 4 * (b : ℝ) ^ 3 := by linarith
      calc
        _ ≤ (30720 * (4 * (b : ℝ) ^ 3)) / ((2 : ℝ) ^ b * 2) ^ 2 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        _ = _ := by ring
    rw [Nat.cast_succ, pow_succ (2 : ℝ) b]
    linarith

set_option maxHeartbeats 1500000 in
theorem shifted_analytic_bounds {p a : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) (ha : 1 ≤ a)
    (hlarge : 2 ^ 74 ≤ p ^ a ∨ 2 ^ 75 ≤ p ^ (a + 3) ∨ (a = 1 ∧ 2 ^ 15 ≤ p)) :
    let M := p ^ a
    let b := Nat.log 2 M
    let h := 8 * b
    let x := (M * h) ^ 2
    0 < h ∧ 65536 ≤ x ∧ Real.log ((p ^ (a + 1) : ℕ) : ℝ) ≤ 2 * Real.log M ∧
      FordLuca.progressionLoss M h (2 * Real.log M) + Real.log x * shiftedLoss p M h ≤ 0.455 ∧
      Real.log x < 0.045 * ((M : ℝ) * (h : ℝ) ^ 2) := by
  dsimp only
  let M := p ^ a
  let b := Nat.log 2 M
  let h := 8 * b
  let x := (M * h) ^ 2
  let L := Real.log x
  let u := Real.log M
  have hM : 0 < M := pow_pos hp.pos _
  have hpM : p ≤ M := Nat.le_self_pow (by omega) _
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hpM' : (p : ℝ) ≤ M := by exact_mod_cast hpM
  have h72 : 2 ^ 75 ≤ p ^ (a + 3) → 2 ^ 18 ≤ M := by
    intro hm
    have hle : p ^ (a + 3) ≤ M ^ 4 := calc
      _ = M * p ^ 3 := pow_add p a 3
      _ ≤ M * M ^ 3 := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hpM 3)
      _ = _ := by ring
    have hpow : (2 ^ 18 : ℕ) ^ 4 ≤ M ^ 4 := by
      rw [← pow_mul]
      exact (by norm_num : (2 : ℕ) ^ (18 * 4) ≤ 2 ^ 75).trans (hm.trans hle)
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)).not_ge hpow
  have hMmin : 2 ^ 15 ≤ M := by
    rcases hlarge with h | h | ⟨ha1, hpmin⟩
    · exact (by norm_num : (2 : ℕ) ^ 15 ≤ 2 ^ 74).trans h
    · exact (by norm_num : (2 : ℕ) ^ 15 ≤ 2 ^ 18).trans (h72 h)
    · simpa only [M, ha1, pow_one] using hpmin
  have hb : 15 ≤ b := Nat.le_log_of_pow_le Nat.one_lt_two hMmin
  have hbR : (15 : ℝ) ≤ b := by exact_mod_cast hb
  have hh : 0 < h := by dsimp [h]; omega
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  have hhr : (h : ℝ) = 8 * (b : ℝ) := by dsimp [h]; push_cast; rfl
  have hx : 65536 ≤ x := by
    have hMh : M ≤ M * h := Nat.le_mul_of_pos_right M hh
    have hx0 := Nat.pow_le_pow_left (hMmin.trans hMh) 2
    exact (by norm_num : 65536 ≤ ((2 : ℕ) ^ 15) ^ 2).trans hx0
  have hlogM : u ≤ 0.694 * ((b : ℝ) + 1) := log_le_from_log_two hM
  have hL : L ≤ 2.2 * (b : ℝ) := by
    have hlh := log_eight_mul_le hb
    change Real.log ((x : ℕ) : ℝ) ≤ _
    dsimp only [x]
    push_cast
    rw [Real.log_pow, Real.log_mul hMr.ne' hhR.ne']
    change 2 * (u + Real.log (h : ℝ)) ≤ _
    linarith [show Real.log (h : ℝ) ≤ 0.35 * (b : ℝ) from hlh]
  have hL₀ : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have hu₀ : 0 ≤ u := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have hB : Real.log ((p ^ (a + 1) : ℕ) : ℝ) ≤ 2 * u := by
    have hcoef : ((a : ℝ) + 1) ≤ 2 * (a : ℝ) := by exact_mod_cast (by omega : a + 1 ≤ 2 * a)
    change _ ≤ 2 * Real.log ((p ^ a : ℕ) : ℝ)
    push_cast
    rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p)))
  have hfirst : (8.06 + 4 / 3 * (2 * u)) / (h : ℝ) ≤ 0.32 := by
    rw [div_le_iff₀ hhR, hhr]
    linarith
  have hsecond : (15.87 + 3 * L + 4 * (2 * u)) / ((M : ℝ) * (h : ℝ) ^ 2) ≤ 0.01 := by
    have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
    rw [div_le_iff₀ (by positivity), hhr]
    have hden := mul_le_mul_of_nonneg_right hM2 (show (0 : ℝ) ≤ (8 * (b : ℝ)) ^ 2 by positivity)
    nlinarith [mul_nonneg (sub_nonneg.mpr hbR) (show (0 : ℝ) ≤ b by positivity)]
  have hchain : L * shiftedLoss p M h ≤ 1 / 8 := by
    have hlog : (2 : ℝ) ^ b ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 hM.ne'
    have hpos₁ : 0 < √((p : ℝ) * M) := Real.sqrt_pos.2 (by positivity)
    have hpos₃ : 0 < √((p : ℝ) ^ 3 * M) := Real.sqrt_pos.2 (by positivity)
    have hs₁ : √(M : ℝ) ≤ √((p : ℝ) * M) := Real.sqrt_le_sqrt
      (le_mul_of_one_le_left hMr.le (by linarith [show (5 : ℝ) ≤ p by exact_mod_cast hp₅]))
    have hs₃ : √(M : ℝ) ≤ √((p : ℝ) ^ 3 * M) := Real.sqrt_le_sqrt
      (le_mul_of_one_le_left hMr.le (one_le_pow₀ (by linarith [show (5 : ℝ) ≤ p by exact_mod_cast hp₅])))
    have hcap (S₁ S₃ : ℝ) (h₁ : 0 < S₁) (h₃ : 0 < S₃)
        (hs₁ : S₁ ≤ √((p : ℝ) * M)) (hs₃ : S₃ ≤ √((p : ℝ) ^ 3 * M)) :
        L * shiftedLoss p M h ≤ 26.4 * (b : ℝ) / S₁ + 30720 * (b : ℝ) ^ 3 / S₃ := by
      unfold shiftedLoss
      have hc₁ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 12) h₁ hs₁
      have hc₃ := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2400 / 11 * (h : ℝ) ^ 2) h₃ hs₃
      calc
        _ ≤ (2.2 * (b : ℝ)) * (12 / S₁ + 2400 / 11 * (h : ℝ) ^ 2 / S₃) :=
          mul_le_mul hL (add_le_add hc₁ hc₃) (by positivity) (by positivity)
        _ = _ := by rw [hhr]; ring
    by_cases hb' : 74 ≤ b
    · let k := b / 2
      have hk : 37 ≤ k := by dsimp [k]; omega
      have hs : (2 : ℝ) ^ k ≤ √(M : ℝ) := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity)]
        apply Real.sqrt_le_sqrt
        rw [← pow_mul]
        exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by dsimp [k]; omega)).trans hlog
      refine (hcap ((2 : ℝ) ^ k) ((2 : ℝ) ^ k) (by positivity) (by positivity) (hs.trans hs₁) (hs.trans hs₃)).trans ?_
      have hbk : (b : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (by dsimp [k]; omega : b ≤ 2 * k + 1)
      have hc := pow_le_pow_left₀ (show (0 : ℝ) ≤ b by positivity) hbk 3
      have hb3 : (b : ℝ) ≤ (b : ℝ) ^ 3 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hbR) (sq_nonneg (b : ℝ))]
      rw [← add_div, div_le_iff₀ (by positivity)]
      linarith [big_chain_bound k hk]
    · have hcases := hlarge.resolve_left (fun h => hb' (Nat.le_log_of_pow_le Nat.one_lt_two h))
      rcases hcases with hmid | ⟨hone, _⟩
      · have hmid' : (2 : ℝ) ^ 75 ≤ (p : ℝ) ^ 3 * M := by
          have hm : 2 ^ 75 ≤ p ^ 3 * M := by simpa only [M, ← pow_add, add_comm 3 a] using hmid
          exact_mod_cast hm
        have hsq : (p : ℝ) ^ 3 * M ≤ ((p : ℝ) * M) ^ 2 := by
          nlinarith [mul_nonneg (sub_nonneg.mpr hpM') (show 0 ≤ (p : ℝ) ^ 2 * M by positivity)]
        have hs₃' : (2 : ℝ) ^ 37 ≤ √((p : ℝ) ^ 3 * M) := by
          rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (2 : ℝ) ^ 37 by positivity)]
          apply Real.sqrt_le_sqrt
          rw [← pow_mul]
          exact le_trans (by norm_num) hmid'
        have hpm36 : (2 : ℝ) ^ 37 ≤ (p : ℝ) * M := by
          rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (p : ℝ) * M by positivity)]
          exact hs₃'.trans (Real.sqrt_le_sqrt hsq)
        have hs₁' : (2 : ℝ) ^ 18 ≤ √((p : ℝ) * M) := by
          rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (2 : ℝ) ^ 18 by positivity)]
          apply Real.sqrt_le_sqrt
          rw [← pow_mul]
          exact le_trans (by norm_num) hpm36
        refine (hcap ((2 : ℝ) ^ 18) ((2 : ℝ) ^ 37) (by positivity) (by positivity) hs₁' hs₃').trans ?_
        have hb77 : (b : ℝ) ≤ 73 := by exact_mod_cast (by omega : b ≤ 73)
        have hc := pow_le_pow_left₀ (show (0 : ℝ) ≤ b by positivity) hb77 3
        norm_num at hc ⊢
        linarith
      · have heq : (M : ℝ) = p := by simp [M, hone]
        have hs₁' : (2 : ℝ) ^ b ≤ √((p : ℝ) * M) := by
          rw [heq, ← pow_two, Real.sqrt_sq hpR.le]
          simpa only [heq] using hlog
        have hs₃' : ((2 : ℝ) ^ b) ^ 2 ≤ √((p : ℝ) ^ 3 * M) := by
          rw [heq, show (p : ℝ) ^ 3 * p = ((p : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
          exact pow_le_pow_left₀ (by positivity) (by simpa only [heq] using hlog) 2
        exact (hcap _ _ (by positivity) (by positivity) hs₁' hs₃').trans (exponent_one_chain_bound b hb)
  refine ⟨hh, hx, hB, ?_, ?_⟩
  · unfold FordLuca.progressionLoss
    change (8.06 + 4 / 3 * (2 * u)) / (h : ℝ) +
      (15.87 + 3 * L + 4 * (2 * u)) / ((M : ℝ) * (h : ℝ) ^ 2) + L * shiftedLoss p M h ≤ 0.455
    linarith
  · have hMR : (32768 : ℝ) ≤ M := by exact_mod_cast (show 2 ^ 15 ≤ M from hMmin)
    change L < _
    rw [hhr]
    nlinarith [mul_le_mul_of_nonneg_right hMR (show (0 : ℝ) ≤ (8 * (b : ℝ)) ^ 2 by positivity)]

end Schemmel6
