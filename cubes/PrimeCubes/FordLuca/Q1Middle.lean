import FordLuca.Q1Analytic
import FordLuca.Q1ChainBounds
import FordLuca.Q1Powers

/-! # Ford–Luca Question 1 between the finite table and the inverse-square estimate -/

open Real Finset
open scoped Classical

namespace FordLuca

set_option maxHeartbeats 1000000 in
private theorem q1_on_interval (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    {p a i j h c : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hh : 0 < h) (hh' : h ≤ 512)
    (hlo : 2 ^ (2 * i) ≤ p ^ a) (hmin : 2 ^ 30 ≤ p ^ a) (hhi : p ^ a < 2 ^ j)
    (hchain : ∀ {Y T : ℕ}, 2 ≤ Y → T / Y ≤ h ^ 2 →
      (∑ n ∈ PP Y T, (1 : ℝ) / n) +
        (∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r), (1 : ℝ) / r) ≤
          (c : ℝ) * ∑ n ∈ PP Y T, (1 : ℝ) / n)
    (hnum : (8.06 + 1.4 * (j : ℝ)) / h +
      (15.87 + 3 * (1.4 * (j : ℝ) + 12.6) + 4.2 * (j : ℝ)) / ((2 : ℝ) ^ (2 * i) * (h : ℝ) ^ 2) +
      (1.4 * (j : ℝ) + 12.6) * ((c : ℝ) * 0.362 / (2 : ℝ) ^ i) < 1 / 2) :
    ∃ q, q.Prime ∧ p ^ a ∣ q - 1 ∧ ¬ p ^ (a + 1) ∣ q - 1 ∧ F q = p ^ a := by
  let M := p ^ a
  let x := (M * h) ^ 2
  let Y := M + 1
  let T := x / M
  let D := (c : ℝ) * 0.362 / √(M : ℝ)
  let u := Real.log M
  let L := Real.log x
  have hM : 0 < M := pow_pos hp.pos a
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hmin' : 2 ^ 30 ≤ M := hmin
  have hx : 65536 ≤ x := by
    have hxM : M ≤ M * h := by nlinarith
    have hx2 : M * h ≤ x := Nat.le_self_pow (by decide : 2 ≠ 0) (M * h)
    exact (by norm_num : 65536 ≤ 2 ^ 30).trans (hmin'.trans (hxM.trans hx2))
  have hT : T = M * h ^ 2 := by
    dsimp [T, x]
    rw [mul_pow, pow_two M, mul_assoc, Nat.mul_div_cancel_left _ hM]
  have hTr : (x : ℝ) / (M : ℝ) = (M : ℝ) * (h : ℝ) ^ 2 := by
    dsimp [x]
    push_cast
    field_simp
  have hY : 2 ≤ Y := by dsimp [Y]; omega
  have hbudget : T / Y ≤ h ^ 2 := by
    rw [hT]
    change (M * h ^ 2) / (M + 1) ≤ h ^ 2
    apply Nat.div_le_of_le_mul
    nlinarith
  have hA := bad_card_le_sums (p := p) (a := a) (x := x) (Y := Y) hp (by omega)
    (by change M < M + 1; omega)
  have hcount : ((badPrimes p a x Y).card : ℝ) ≤ (M : ℝ) * (h : ℝ) ^ 2 * D := by
    change _ ≤ (x : ℝ) / (M : ℝ) * ((∑ n ∈ PP Y T, (1 : ℝ) / n) +
      ∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r), (1 : ℝ) / r) at hA
    rw [hTr] at hA
    refine hA.trans (mul_le_mul_of_nonneg_left ((hchain hY hbudget).trans ?_) (by positivity))
    dsimp [D, Y]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (PP_sum_inv_le_q1 M T hmin') (by positivity)
  have hu : u ≤ 0.7 * (j : ℝ) := by
    have h := Real.log_le_log hMr (show (M : ℝ) ≤ (2 : ℝ) ^ j by exact_mod_cast hhi.le)
    rw [Real.log_pow] at h
    have htwo := Real.log_two_lt_d9
    have hmul := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 0.7 by linarith) (Nat.cast_nonneg j)
    linarith [show u = Real.log M by rfl]
  have hlogh : Real.log h ≤ 6.3 := by
    have hh2 : (h : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num; exact_mod_cast hh'
    have hb := Real.log_le_log (by exact_mod_cast hh) hh2
    rw [Real.log_pow] at hb
    norm_num at hb
    linarith [Real.log_two_lt_d9]
  have hL : L ≤ 1.4 * (j : ℝ) + 12.6 := by
    change Real.log ((x : ℕ) : ℝ) ≤ _
    dsimp [x]
    push_cast
    rw [Real.log_pow, Real.log_mul hMr.ne' (by positivity)]
    norm_num
    linarith [show u = Real.log M by rfl]
  have hlr : (2 : ℝ) ^ (2 * i) ≤ M := by exact_mod_cast hlo
  have hsqrt : (2 : ℝ) ^ i ≤ √(M : ℝ) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (2 : ℝ) ^ i by positivity)]
    apply Real.sqrt_le_sqrt
    rw [← pow_mul, mul_comm i 2]
    exact hlr
  have hD : D ≤ (c : ℝ) * 0.362 / (2 : ℝ) ^ i :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have hu0 : 0 ≤ u := Real.log_nonneg (by exact_mod_cast hM)
  have hsecond : (15.87 + 3 * L + 6 * u) / ((M : ℝ) * (h : ℝ) ^ 2) ≤
      (15.87 + 3 * (1.4 * (j : ℝ) + 12.6) + 4.2 * (j : ℝ)) / ((2 : ℝ) ^ (2 * i) * (h : ℝ) ^ 2) := by
    have hn : 15.87 + 3 * L + 6 * u ≤ 15.87 + 3 * (1.4 * (j : ℝ) + 12.6) + 4.2 * (j : ℝ) := by linarith
    apply (div_le_div_of_nonneg_right hn (by positivity : 0 ≤ (M : ℝ) * (h : ℝ) ^ 2)).trans
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right hlr (by positivity)
  have hfirst : (8.06 + 2 * u) / h ≤ (8.06 + 1.4 * (j : ℝ)) / h :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hlast := mul_le_mul hL hD (show 0 ≤ D by positivity)
    (show 0 ≤ 1.4 * (j : ℝ) + 12.6 by positivity)
  have hgood : q1Loss M h + L * D < 1 / 2 := by unfold q1Loss; linarith
  apply q1_of_count (h := h) (D := D) hGRH hp ha hh hx
  · simpa only [x, Y, M, Nat.cast_pow] using hcount
  · exact hgood

theorem q1_of_middle (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hmin : 2 ^ 30 ≤ p ^ a) (hmax : p ^ a < 2 ^ 78) :
    ∃ q, q.Prime ∧ p ^ a ∣ q - 1 ∧ ¬ p ^ (a + 1) ∣ q - 1 ∧ F q = p ^ a := by
  by_cases h32 : p ^ a < 2 ^ 32
  · exact q1_on_interval (i := 15) (j := 32) (h := 256) (c := 440) hGRH hp ha (by decide) (by decide)
      hmin hmin h32 bad_inv_sum_256 (by norm_num)
  by_cases h40 : p ^ a < 2 ^ 40
  · exact q1_on_interval (i := 16) (j := 40) (h := 256) (c := 440) hGRH hp ha (by decide) (by decide)
      (by omega) hmin h40 bad_inv_sum_256 (by norm_num)
  · exact q1_on_interval (i := 20) (j := 78) (h := 256) (c := 440) hGRH hp ha (by decide) (by decide)
      (by omega) hmin hmax bad_inv_sum_256 (by norm_num)

end FordLuca
