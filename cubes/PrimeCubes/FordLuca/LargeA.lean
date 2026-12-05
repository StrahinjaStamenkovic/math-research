import FordLuca.Numerics

/-!
# The criterion for all `a ≥ 120` (`d = ⌊a/3⌋`, every `p ≥ 2`)

Work over `ℚ` at `v = 109/100 ≤ 2^{1/8}`, with `w = 10291/10000`, `w³ ≤ v`. Each term of `Gq(a, ⌊a/3⌋, v)` is at
most `(A + B n)/w^{γ n + E}` (`n = a − 120`), hence at most `A / w^E` (`geom_linear`); the six values sum to `< 1/2`
(kernel `decide`).
-/

open Real

namespace FordLuca

lemma geom_linear {A B w : ℚ} {γ E : ℕ} (hA : 0 < A) (hB : 0 ≤ B) (hw : 1 ≤ w) (hγ : 1 + B / A ≤ w ^ γ) :
    ∀ n : ℕ, (A + B * n) / w ^ (γ * n + E) ≤ A / w ^ E := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hw0 : 0 < w := by linarith
    have hwE : 0 < w ^ (γ * n + E) := by positivity
    have hn0 : (0 : ℚ) ≤ n := Nat.cast_nonneg n
    have hstep : (A + B * ((n : ℚ) + 1)) / w ^ (γ * (n + 1) + E) ≤ (A + B * n) / w ^ (γ * n + E) := by
      rw [show γ * (n + 1) + E = (γ * n + E) + γ by ring, pow_add, div_le_div_iff₀ (by positivity) hwE]
      have h1 : A + B * ((n : ℚ) + 1) ≤ (A + B * n) * (1 + B / A) := by
        have : B ≤ (A + B * n) * (B / A) := by
          rw [mul_div_assoc', le_div_iff₀ hA]
          nlinarith [mul_nonneg (mul_nonneg hB hB) hn0]
        nlinarith
      have h2 : (A + B * n) * (1 + B / A) ≤ (A + B * n) * w ^ γ :=
        mul_le_mul_of_nonneg_left hγ (by positivity)
      calc (A + B * ((n : ℚ) + 1)) * w ^ (γ * n + E) ≤ ((A + B * n) * w ^ γ) * w ^ (γ * n + E) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) hwE.le
        _ = (A + B * n) * (w ^ (γ * n + E) * w ^ γ) := by ring
    push_cast at hstep ⊢
    linarith

lemma term_le {c v w : ℚ} {m k : ℕ} (hc : 0 ≤ c) (hw : 1 ≤ w) (hv : w ^ 3 ≤ v) (hk : k ≤ 3 * m) :
    c / v ^ m ≤ c / w ^ k := by
  have hw0 : 0 < w := by linarith
  apply div_le_div_of_nonneg_left hc (by positivity)
  calc w ^ k ≤ w ^ (3 * m) := pow_le_pow_right₀ hw hk
    _ = (w ^ 3) ^ m := by rw [pow_mul]
    _ ≤ v ^ m := pow_le_pow_left₀ (by positivity) hv m

lemma t6_coeff {K a d n : ℚ} (hK0 : 0 ≤ K) (han : a = 120 + n) (h2ad : 2 * a + d ≤ 7 / 3 * (120 + n)) :
    (3 * K) * (2 * a + d) + (4 * K) * (a + 1) ≤ (11 * K * 120 + 4 * K) + 11 * K * n := by
  subst han
  nlinarith [mul_le_mul_of_nonneg_left h2ad (show 0 ≤ 3 * K by linarith)]

theorem Gq_large {a : ℕ} (ha : 120 ≤ a) : Gq a (a / 3) (109 / 100) < 1 / 2 := by
  unfold Gq
  set w : ℚ := 10291 / 10000 with hw
  set v : ℚ := 109 / 100 with hv
  have hw1 : 1 ≤ w := by rw [hw]; norm_num
  have hw3 : w ^ 3 ≤ v := by rw [hw, hv]; norm_num
  set d := a / 3 with hd
  have h3d : 3 * d ≤ a := by rw [hd]; omega
  set n := a - 120 with hn
  have han : (a : ℚ) = 120 + n := by rw [hn]; push_cast [Nat.cast_sub ha]; ring
  have hdR : (d : ℚ) ≤ a / 3 := by
    have : (3 * d : ℚ) ≤ a := by exact_mod_cast h3d
    linarith
  set K : ℚ := 29431 / 10000 with hK
  have hK0 : 0 ≤ K := by rw [hK]; norm_num
  have h2ad : 2 * (a : ℚ) + d ≤ 7 / 3 * (120 + n) := by rw [← han]; linarith
  have hv0 : 0 < v := by rw [hv]; norm_num
  clear_value n d w v K
  -- term 1
  have t1 : (806 / 100 : ℚ) / v ^ (4 * d) ≤ (806 / 100) / w ^ 472 := by
    refine (term_le (by norm_num) hw1 hw3 (show 4 * n + 472 ≤ 3 * (4 * d) by omega)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hw1 (by omega))
  -- term 2
  have t2 : (4 / 3 * K) * ((a : ℚ) + 1) / v ^ (4 * d - 1) ≤ (4 / 3 * K) * 121 / w ^ 469 := by
    have e : (4 / 3 * K) * ((a : ℚ) + 1) = (4 / 3 * K) * 121 + (4 / 3 * K) * n := by rw [han]; ring
    rw [e]
    refine (term_le (by positivity) hw1 hw3 (show 4 * n + 469 ≤ 3 * (4 * d - 1) by omega)).trans ?_
    exact geom_linear (by rw [hK]; norm_num) (by rw [hK]; norm_num) hw1 (by rw [hK, hw]; decide +kernel) n
  -- term 3
  have t3 : (24 * K) * (2 * (a : ℚ) + d) / v ^ (4 * a + 3) ≤ (24 * K) * (7 / 3) * 120 / w ^ 1449 := by
    have hc : (24 * K) * (2 * (a : ℚ) + d) ≤ (24 * K) * (7 / 3) * 120 + (24 * K) * (7 / 3) * n := by
      have := mul_le_mul_of_nonneg_left h2ad (show 0 ≤ 24 * K by positivity)
      linarith
    refine (div_le_div_of_nonneg_right hc (by positivity)).trans ?_
    refine (term_le (by positivity) hw1 hw3 (show 12 * n + 1449 ≤ 3 * (4 * a + 3) by omega)).trans ?_
    exact geom_linear (by rw [hK]; norm_num) (by rw [hK]; norm_num) hw1 (by rw [hK, hw]; decide +kernel) n
  -- term 4
  have t4 : (96 * K) * (2 * (a : ℚ) + d) / v ^ (4 * a + 11 - 8 * d) ≤ (96 * K) * (7 / 3) * 120 / w ^ 513 := by
    have hc : (96 * K) * (2 * (a : ℚ) + d) ≤ (96 * K) * (7 / 3) * 120 + (96 * K) * (7 / 3) * n := by
      have := mul_le_mul_of_nonneg_left h2ad (show 0 ≤ 96 * K by positivity)
      linarith
    refine (div_le_div_of_nonneg_right hc (by positivity)).trans ?_
    refine (term_le (by positivity) hw1 hw3 (show 4 * n + 513 ≤ 3 * (4 * a + 11 - 8 * d) by omega)).trans ?_
    exact geom_linear (by rw [hK]; norm_num) (by rw [hK]; norm_num) hw1 (by rw [hK, hw]; decide +kernel) n
  -- term 5
  have t5 : (1587 / 100 : ℚ) / v ^ (8 * (a + d)) ≤ (1587 / 100) / w ^ 2880 := by
    refine (term_le (by norm_num) hw1 hw3 (show 24 * n + 2880 ≤ 3 * (8 * (a + d)) by omega)).trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀ hw1 (by omega))
  -- term 6
  have t6 : ((3 * K) * (2 * (a : ℚ) + d) + (4 * K) * ((a : ℚ) + 1)) / v ^ (8 * (a + d) - 1) ≤
      (11 * K * 120 + 4 * K) / w ^ 2877 := by
    have hc : (3 * K) * (2 * (a : ℚ) + d) + (4 * K) * ((a : ℚ) + 1) ≤ (11 * K * 120 + 4 * K) + 11 * K * n :=
      t6_coeff hK0 han h2ad
    refine (div_le_div_of_nonneg_right hc (by positivity)).trans ?_
    refine (term_le (by positivity) hw1 hw3 (show 24 * n + 2877 ≤ 3 * (8 * (a + d) - 1) by omega)).trans ?_
    exact geom_linear (by rw [hK]; norm_num) (by rw [hK]; norm_num) hw1 (by rw [hK, hw]; decide +kernel) n
  have hsum : (806 / 100 : ℚ) / w ^ 472 + (4 / 3 * K) * 121 / w ^ 469 + (24 * K) * (7 / 3) * 120 / w ^ 1449
      + (96 * K) * (7 / 3) * 120 / w ^ 513 + (1587 / 100) / w ^ 2880 + (11 * K * 120 + 4 * K) / w ^ 2877 < 1 / 2 := by
    rw [hK, hw]; decide +kernel
  linarith

/-- The real criterion for `a ≥ 120`, every prime `p`. -/
theorem G_large_real {a p : ℕ} (ha : 120 ≤ a) (hp : 2 ≤ p) : G a (a / 3) ((p : ℝ) ^ ((1 : ℝ) / 8)) < 1 / 2 := by
  have hc : ((109 / 100 : ℚ) : ℝ) = 109 / 100 := by push_cast; ring
  have hv0 : (0 : ℝ) < 109 / 100 := by norm_num
  have hvp : (109 / 100 : ℝ) ≤ (p : ℝ) ^ ((1 : ℝ) / 8) := by
    have h8 : (109 / 100 : ℝ) ^ 8 ≤ (p : ℝ) :=
      le_trans (by norm_num) (show (2 : ℝ) ≤ p by exact_mod_cast hp)
    calc (109 / 100 : ℝ) = ((109 / 100 : ℝ) ^ 8) ^ ((1 : ℝ) / 8) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hv0.le]; norm_num
      _ ≤ (p : ℝ) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow (by positivity) h8 (by norm_num)
  calc G a (a / 3) ((p : ℝ) ^ ((1 : ℝ) / 8)) ≤ G a (a / 3) (109 / 100) := G_antitone hv0 hvp
    _ = G a (a / 3) ((109 / 100 : ℚ) : ℝ) := by rw [hc]
    _ = ((Gq a (a / 3) (109 / 100) : ℚ) : ℝ) := G_cast _ _ _
    _ < 1 / 2 := by
        have h : ((Gq a (a / 3) (109 / 100) : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr (Gq_large ha)
        simpa using h

end FordLuca
