import FordLuca.BarthelMueller.Window
import FordLuca.BarthelMueller.Table

/-!
# Barthel–Müller: when the window estimate is positive

`window_nonempty_of_lt`: the estimate of `window_bound` forces a prime once
`U √Y + 2 V √Z < (q-2)²/(2q) n`. This holds when `2q (U √q + 3V) < (q-2)² √n`
(`cond_of_sqrt`), which in turn holds for `q ≥ 1024`, `n ≥ q²` (`large_cond`, Lemma 5) and
for `3 ≤ q`, `n ≥ cutoff q k r` (`small_cond`, Lemma 6).
-/

open Finset

namespace BarthelMueller

lemma U_nonneg (q : ℕ) (hq : 1 ≤ q) : 0 ≤ U q := by
  have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  unfold U; positivity

lemma V_nonneg (q : ℕ) (hq : 1 ≤ q) : 0 ≤ V q := by
  have : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  unfold V; positivity

theorem window_nonempty_of_lt (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) {q n : ℕ}
    (hq : 3 ≤ q) (hn : 32768 ≤ n) {a : ZMod q} (ha : IsUnit a)
    (h : U q * √((q * n : ℕ) : ℝ) + 2 * V q * √((2 * n : ℕ) : ℝ) < ((q : ℝ) - 2) ^ 2 / (2 * q) * n) :
    (window q n a).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro he
  have hb := window_bound hGRH hq hn ha
  rw [he, Finset.card_empty] at hb
  simp only [Nat.cast_zero, mul_zero, zero_mul] at hb
  linarith

lemma cond_of_sqrt {q n : ℕ} (hq : 3 ≤ q) (hn : 0 < n)
    (h : 2 * q * (U q * √(q : ℝ) + 3 * V q) < ((q : ℝ) - 2) ^ 2 * √(n : ℝ)) :
    U q * √((q * n : ℕ) : ℝ) + 2 * V q * √((2 * n : ℕ) : ℝ) < ((q : ℝ) - 2) ^ 2 / (2 * q) * n := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hy : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hV := V_nonneg q (by omega)
  have hY : √((q * n : ℕ) : ℝ) = √(q : ℝ) * √(n : ℝ) := by
    push_cast; exact Real.sqrt_mul (by positivity) _
  have hZ : √((2 * n : ℕ) : ℝ) = √2 * √(n : ℝ) := by
    push_cast; exact Real.sqrt_mul (by norm_num) _
  have hn2 : (n : ℝ) = √(n : ℝ) ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hs2 : √(2 : ℝ) < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h' : U q * √(q : ℝ) + 3 * V q < ((q : ℝ) - 2) ^ 2 * √(n : ℝ) / (2 * q) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have h2 := mul_lt_mul_of_pos_right h' hy
  have h3 : 2 * V q * (√2 * √(n : ℝ)) ≤ 3 * V q * √(n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hs2.le (mul_nonneg hV hy.le)
    nlinarith
  have hss : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt (by positivity)
  have e : ((q : ℝ) - 2) ^ 2 * √(n : ℝ) / (2 * q) * √(n : ℝ) = ((q : ℝ) - 2) ^ 2 / (2 * q) * n := by
    linear_combination ((q : ℝ) - 2) ^ 2 / (2 * q) * hss
  rw [hY, hZ]
  linarith

/-- **Lemma 5**, the core inequality for `q ≥ 1024`. -/
lemma large_core {q : ℕ} (hq : 1024 ≤ q) : 2 * (U q * √(q : ℝ) + 3 * V q) < ((q : ℝ) - 2) ^ 2 := by
  set r := √(q : ℝ) with hr_def
  have hqr : (q : ℝ) = r ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hr : 32 ≤ r := by
    rw [hr_def, Real.le_sqrt (by norm_num) (by positivity)]
    have : (1024 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hlogr : Real.log r ≤ 5 * Real.log 2 + r / 32 - 1 := by
    have h1 : Real.log (r / 32) ≤ r / 32 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (r / 32) = Real.log r - Real.log 32 := Real.log_div (by positivity) (by norm_num)
    have h3 : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
    linarith
  have hL : Real.log q = 2 * Real.log r := by rw [hqr, Real.log_pow]; norm_num
  have hl2 := Real.log_two_lt_d9
  have hL0 : 0 ≤ Real.log q := Real.log_nonneg (by
    have : (1024 : ℝ) ≤ q := by exact_mod_cast hq
    linarith)
  set ℓ := 3 / 4 * Real.log q with hℓ_def
  have hℓ : ℓ ≤ 3.7 + 3 * r / 64 := by rw [hℓ_def, hL]; linarith
  have hℓ0 : 0 ≤ ℓ := by positivity
  have hf : (q.totient : ℝ) ≤ r ^ 2 := by rw [← hqr]; exact_mod_cast Nat.totient_le q
  have hU : U q ≤ (ℓ + 7) * r ^ 2 + r ^ 2 / 8 := by
    unfold U; rw [← hℓ_def]
    have := mul_le_mul_of_nonneg_left hf (by linarith : (0 : ℝ) ≤ ℓ + 7)
    linarith
  have hV : V q ≤ (ℓ + 3 / 2) * r ^ 2 := by
    unfold V; rw [← hℓ_def]
    exact mul_le_mul_of_nonneg_left hf (by linarith)
  have hr0 : 0 ≤ r := by linarith
  have h1 := mul_le_mul_of_nonneg_right hU hr0
  have h2 := mul_le_mul_of_nonneg_right hℓ (by positivity : (0 : ℝ) ≤ r ^ 3)
  have h3 := mul_le_mul_of_nonneg_right hℓ (by positivity : (0 : ℝ) ≤ r ^ 2)
  have h4 := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ r ^ 3)
  have h5 := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ r ^ 2)
  rw [hqr]
  nlinarith

lemma large_cond {q n : ℕ} (hq : 1024 ≤ q) (hn : q ^ 2 ≤ n) :
    2 * q * (U q * √(q : ℝ) + 3 * V q) < ((q : ℝ) - 2) ^ 2 * √(n : ℝ) := by
  have hqR : (1024 : ℝ) ≤ q := by exact_mod_cast hq
  have hsq : (q : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; exact_mod_cast hn
  have h := large_core hq
  have h1 := mul_lt_mul_of_pos_left h (by positivity : (0 : ℝ) < q)
  have h2 := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ ((q : ℝ) - 2) ^ 2)
  nlinarith

/-- **Lemma 6**, the tail at a fixed modulus. -/
lemma small_cond {q k r n : ℕ} (hq : 3 ≤ q) (hk : q < 2 ^ k) (hr : q ≤ r * r)
    (hn : cutoff q k r ≤ n) :
    2 * q * (U q * √(q : ℝ) + 3 * V q) < ((q : ℝ) - 2) ^ 2 * √(n : ℝ) := by
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  set w := cutNum q k r / cutDen q + 1 with hw
  have hv : 0 < cutDen q := by
    unfold cutDen; have : 0 < q - 2 := by omega
    positivity
  have huw : cutNum q k r < cutDen q * w := Nat.lt_mul_div_succ _ hv
  have hwn : w ^ 2 ≤ n := le_trans (le_max_right _ _) hn
  have hsw : (w : ℝ) ≤ √(n : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]; exact_mod_cast hwn
  have hden : ((cutDen q : ℕ) : ℝ) = 20 * ((q : ℝ) - 2) ^ 2 := by
    unfold cutDen; push_cast [Nat.cast_sub (by omega : 2 ≤ q)]; ring
  have hf : ((cop q : ℕ) : ℝ) = q.totient := by rw [cop_eq_totient]
  have hnum : ((cutNum q k r : ℕ) : ℝ) = q * (((21 * k + 280) * q.totient + 5 * q) * r
      + 3 * (21 * k + 60) * q.totient) := by
    unfold cutNum; push_cast; rw [hf]
  have huwR : ((cutNum q k r : ℕ) : ℝ) < 20 * ((q : ℝ) - 2) ^ 2 * w := by
    rw [← hden]; exact_mod_cast huw
  -- `log q ≤ 0.7 k`
  have hlog : Real.log q ≤ 7 / 10 * k := by
    have h1 : Real.log q ≤ Real.log ((2 : ℝ) ^ k) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hk.le)
    rw [Real.log_pow] at h1
    have := Real.log_two_lt_d9
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith
  have hsq : √(q : ℝ) ≤ r := by
    rw [Real.sqrt_le_left (by positivity)]; exact_mod_cast (by nlinarith : q ≤ r ^ 2)
  have hf0 : (0 : ℝ) ≤ q.totient := by positivity
  have hU : 40 * U q ≤ (21 * k + 280) * q.totient + 5 * q := by
    unfold U; nlinarith
  have hV : 40 * V q ≤ (21 * k + 60) * q.totient := by
    unfold V; nlinarith
  have hU0 := U_nonneg q (by omega)
  have hUr := mul_le_mul_of_nonneg_left hsq hU0
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hUr2 := mul_le_mul_of_nonneg_right hU hr0
  have hmain : 2 * q * (U q * √(q : ℝ) + 3 * V q) ≤ ((cutNum q k r : ℕ) : ℝ) / 20 := by
    rw [hnum]
    have h := mul_le_mul_of_nonneg_left
      (show 40 * (U q * √(q : ℝ) + 3 * V q) ≤ ((21 * k + 280) * q.totient + 5 * q) * r
        + 3 * (21 * k + 60) * q.totient by nlinarith) (by positivity : (0 : ℝ) ≤ q)
    nlinarith
  have hq2 : (0 : ℝ) < ((q : ℝ) - 2) ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_left hsw hq2.le
  nlinarith

end BarthelMueller
