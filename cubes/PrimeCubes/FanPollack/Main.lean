import FanPollack.Basic

/-!
# Fan–Pollack golden-ratio theorem: the main deduction

`FanPollack.fan_pollack : ProgressionBound → ∀ c < log φ, ∀ N, ∃ n ≥ N, c·log n / log log n < log (w n)`.
-/

open Real Finset Chebyshev

namespace FanPollack

lemma golden_bounds : (1.618 : ℝ) < goldenRatio ∧ goldenRatio < 1.6185 := by
  have h1 : (2.236 : ℝ) < √5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2 : √5 < (2.237 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> simp only [goldenRatio] <;> linarith

lemma log_golden_bounds : 0.38 < Real.log goldenRatio ∧ Real.log goldenRatio < 0.62 := by
  obtain ⟨hg1, hg2⟩ := golden_bounds
  have hgpos : 0 < goldenRatio := goldenRatio_pos
  constructor
  · have hl := Real.one_sub_inv_le_log_of_pos hgpos
    have hinv : goldenRatio⁻¹ < 0.62 := by
      rw [inv_lt_comm₀ hgpos (by norm_num)]
      linarith
    linarith
  · have := Real.log_le_sub_one_of_pos hgpos
    linarith

lemma log_bounds {y : ℝ} (hy : 1 ≤ y) :
    Real.log y ^ 2 ≤ 2.17 * Real.sqrt y ∧ Real.log y ≤ 0.74 * Real.sqrt y := by
  have he := PrimeCubes.e_gt
  have ht0 : 0 ≤ Real.sqrt y := Real.sqrt_nonneg y
  constructor
  · have h := PrimeCubes.log_sq_le hy
    have he2 : (7.38 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
    have : 16 * Real.sqrt y / Real.exp 1 ^ 2 ≤ 2.17 * Real.sqrt y := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · have h := PrimeCubes.log_le_sqrt (show 0 < y by linarith)
    have : 2 * Real.sqrt y / Real.exp 1 ≤ 0.74 * Real.sqrt y := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith

/-- The final real inequality, isolated from the construction. -/
lemma final_ineq {c lg L t y s l2 : ℝ} (hc0 : 0 ≤ c) (hδ : c < lg) (hlg1 : 0.38 < lg) (hlg2 : lg < 0.62)
    (hLpos : 0 < L) (ht58 : 58 ≤ t) (htt : t ^ 2 = y) (hL2 : L ^ 2 ≤ 2.17 * t) (hL1 : L ≤ 0.74 * t)
    (hδL : 1 ≤ (lg - c) * L) (hte : 4 * (9 + 9 * c) / (lg - c) + 1 ≤ t) (hs0 : 0 ≤ s)
    (hsL : y / 2 ≤ s * L) (hl2a : 0.6931471803 < l2) (hl2b : l2 < 0.6931471808) :
    0 < s * lg - 4 * L ∧ c * ((s + 12) * L) < (s * lg - 4 * L) * (L - l2) := by
  have hδpos : 0 < lg - c := by linarith
  constructor
  · have h1 : 0.19 * t ^ 2 ≤ s * L * lg := by
      have : y / 2 * 0.38 ≤ s * L * lg := by
        apply mul_le_mul hsL hlg1.le (by norm_num) (by positivity)
      rw [htt]; linarith
    have h2 : 4 * L ^ 2 < 0.19 * t ^ 2 := by nlinarith
    have : 0 < (s * lg - 4 * L) * L := by nlinarith
    exact pos_of_mul_pos_left this hLpos.le
  · have hδt : 4 * (9 + 9 * c) + (lg - c) ≤ (lg - c) * t := by
      have := mul_le_mul_of_nonneg_left hte hδpos.le
      rw [mul_add, mul_div_cancel₀ _ hδpos.ne'] at this
      linarith
    have hA : s * lg * l2 ≤ 0.43 * (s * ((lg - c) * L)) := by
      have h1 : lg * l2 ≤ 0.43 := by nlinarith
      have h2 : lg * l2 ≤ 0.43 * ((lg - c) * L) := by nlinarith
      have := mul_le_mul_of_nonneg_left h2 hs0
      nlinarith
    have hBt : 0.28 * (lg - c) * t ^ 2 ≤ 0.57 * (s * ((lg - c) * L)) := by
      have : y / 2 * (lg - c) ≤ s * L * (lg - c) := mul_le_mul_of_nonneg_right hsL hδpos.le
      rw [← htt] at this
      nlinarith
    have hcL : 12 * c * L ≤ 9 * c * t := by nlinarith
    have hfin : 4 * (2.17 * t) + 9 * c * t < 0.28 * (lg - c) * t ^ 2 := by nlinarith
    have h4 : 0 ≤ 4 * L * l2 := by nlinarith
    nlinarith

lemma den_le {y : ℝ} (hy : 3364 ≤ y) : (y + 2) * (8 * y ^ 2) ≤ y ^ 4 := by
  have q1 : 0 ≤ y ^ 2 - 8 * y - 16 := by nlinarith
  have q : 0 ≤ y ^ 2 * (y ^ 2 - 8 * y - 16) := mul_nonneg (sq_nonneg _) q1
  nlinarith [q]

/-- For each `d ∈ D`: at least `H/(8y²)` multipliers `h ≤ H` with `h d + 1` prime. -/
lemma per_d {C : ℝ} (hB : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (hC : 0 < C) (y j d : ℕ) (hy16 : 16 ≤ y) (hyC : 32 * C + 18 ≤ (y : ℝ)) (hj : j ≤ y + 1)
    (hdle : d ≤ y ^ j) (hd1 : 1 ≤ d) :
    ((y ^ (j + 12) : ℕ) : ℝ) / (8 * (y : ℝ) ^ 2) ≤ (A d (y ^ (j + 12))).card := by
  set H := y ^ (j + 12) with hH
  have hypos : (0 : ℝ) < y := by exact_mod_cast (show 0 < y by omega)
  have hyR16 : (16 : ℝ) ≤ y := by exact_mod_cast hy16
  set L := Real.log (y : ℝ) with hL
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hLle : L ≤ (y : ℝ) := by have := Real.log_le_sub_one_of_pos hypos; linarith
  clear_value L
  have hH2 : 2 ≤ H := le_trans (by omega : 2 ≤ y) (Nat.le_self_pow (by omega) y)
  have hX2 : 2 ≤ d * H := le_trans hH2 (Nat.le_mul_of_pos_left H (by omega))
  have key := card_A_ge hB d H (d * H) hd1 rfl hX2
  set P : ℝ := (y : ℝ) ^ (j + 6) with hPdef
  have hPpos : 0 < P := by positivity
  have hHP : (H : ℝ) = P * (y : ℝ) ^ 6 := by
    rw [hH, hPdef]; push_cast; ring
  have hdR : (d : ℝ) ≤ (y : ℝ) ^ j := by exact_mod_cast hdle
  have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  -- √X ≤ P
  have hsqrt : Real.sqrt ((d * H : ℕ) : ℝ) ≤ P := by
    have hX : ((d * H : ℕ) : ℝ) ≤ P ^ 2 := by
      push_cast
      rw [hHP, hPdef]
      calc (d : ℝ) * ((y : ℝ) ^ (j + 6) * (y : ℝ) ^ 6) ≤ (y : ℝ) ^ j * ((y : ℝ) ^ (j + 6) * (y : ℝ) ^ 6) := by
            gcongr
        _ = ((y : ℝ) ^ (j + 6)) ^ 2 := by ring
    calc Real.sqrt ((d * H : ℕ) : ℝ) ≤ Real.sqrt (P ^ 2) := Real.sqrt_le_sqrt hX
      _ = P := Real.sqrt_sq hPpos.le
  -- log (2 d X) ≤ 4 y²
  have hLg : Real.log (2 * (d : ℝ) * ((d * H : ℕ) : ℝ)) ≤ 4 * (y : ℝ) ^ 2 := by
    have hbound : 2 * (d : ℝ) * ((d * H : ℕ) : ℝ) ≤ (y : ℝ) ^ (3 * j + 13) := by
      push_cast
      rw [hH]
      push_cast
      have h2y : (2 : ℝ) ≤ y := by linarith
      calc 2 * (d : ℝ) * ((d : ℝ) * (y : ℝ) ^ (j + 12))
          ≤ (y : ℝ) * (y : ℝ) ^ j * ((y : ℝ) ^ j * (y : ℝ) ^ (j + 12)) := by gcongr
        _ = (y : ℝ) ^ (3 * j + 13) := by ring
    have hpos : 0 < 2 * (d : ℝ) * ((d * H : ℕ) : ℝ) := by
      have : (0 : ℝ) < ((d * H : ℕ) : ℝ) := by exact_mod_cast (show 0 < d * H by omega)
      positivity
    calc Real.log (2 * (d : ℝ) * ((d * H : ℕ) : ℝ)) ≤ Real.log ((y : ℝ) ^ (3 * j + 13)) :=
          Real.log_le_log hpos hbound
      _ = (3 * j + 13 : ℕ) * L := by rw [Real.log_pow, hL]
      _ ≤ (3 * (y + 1) + 13 : ℕ) * L := by gcongr
      _ ≤ (3 * (y + 1) + 13 : ℕ) * (y : ℝ) := by gcongr
      _ ≤ 4 * (y : ℝ) ^ 2 := by push_cast; nlinarith
  have hLg0 : 0 ≤ Real.log (2 * (d : ℝ) * ((d * H : ℕ) : ℝ)) := by
    apply Real.log_nonneg
    have : (1 : ℝ) ≤ ((d * H : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ d * H by omega)
    nlinarith
  have hlogX : Real.log ((d * H : ℕ) : ℝ) ≤ 4 * (y : ℝ) ^ 2 := by
    refine le_trans (Real.log_le_log (by exact_mod_cast (show 0 < d * H by omega)) ?_) hLg
    have : (0 : ℝ) ≤ ((d * H : ℕ) : ℝ) := by positivity
    nlinarith
  have hlogXpos : 0 < Real.log ((d * H : ℕ) : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < d * H by omega))
  -- error ≤ H/2
  have hy4 : (1 : ℝ) ≤ (y : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have hy2 : (y : ℝ) ≤ (y : ℝ) ^ 2 := by nlinarith
  have herr : C * Real.sqrt ((d * H : ℕ) : ℝ) * (Real.log (2 * (d : ℝ) * ((d * H : ℕ) : ℝ))) ^ 2 +
      9 * Real.sqrt ((d * H : ℕ) : ℝ) ≤ (H : ℝ) / 2 := by
    have hsq0 : 0 ≤ Real.sqrt ((d * H : ℕ) : ℝ) := Real.sqrt_nonneg _
    have hLgsq : (Real.log (2 * (d : ℝ) * ((d * H : ℕ) : ℝ))) ^ 2 ≤ 16 * (y : ℝ) ^ 4 := by
      have := pow_le_pow_left₀ hLg0 hLg 2
      nlinarith
    have h1 : C * Real.sqrt ((d * H : ℕ) : ℝ) * (Real.log (2 * (d : ℝ) * ((d * H : ℕ) : ℝ))) ^ 2 ≤
        C * P * (16 * (y : ℝ) ^ 4) := by
      have := mul_le_mul hsqrt hLgsq (sq_nonneg _) hPpos.le
      nlinarith
    have h6 : 2 * (C * (16 * (y : ℝ) ^ 4) + 9) ≤ (y : ℝ) ^ 6 := by
      have : (y : ℝ) ^ 6 = (y : ℝ) ^ 2 * (y : ℝ) ^ 4 := by ring
      rw [this]
      nlinarith
    rw [hHP]
    nlinarith
  have hmain : (H : ℝ) / 2 ≤ Real.log ((d * H : ℕ) : ℝ) * (A d H).card := by linarith
  have hA0 : (0 : ℝ) ≤ (A d H).card := by positivity
  rw [div_le_iff₀ (by positivity)]
  nlinarith

set_option maxHeartbeats 1000000 in
theorem main_nonneg (hP : ProgressionBound) (c : ℝ) (hc0 : 0 ≤ c) (hc : c < Real.log goldenRatio)
    (N : ℕ) : ∃ n : ℕ, N ≤ n ∧ 16 ≤ n ∧
      c * Real.log n / Real.log (Real.log n) < Real.log (w n) := by
  obtain ⟨C, hC, hB⟩ := hP
  obtain ⟨hlg1, hlg2⟩ := log_golden_bounds
  set lg := Real.log goldenRatio with hlg
  set δ := lg - c with hδ
  have hδpos : 0 < δ := by linarith
  set Y0 : ℝ := max (max (32 * C + 18) (Real.exp (1 / δ))) ((4 * (9 + 9 * c) / δ + 1) ^ 2) with hY0
  set y : ℕ := ⌈Y0⌉₊ + 2 * N + 3364 with hy
  clear_value y
  have hyY : Y0 ≤ y := by
    have h1 := Nat.le_ceil Y0
    have h2 : (⌈Y0⌉₊ : ℝ) ≤ y := by exact_mod_cast (show ⌈Y0⌉₊ ≤ y by omega)
    linarith
  have hy3364 : 3364 ≤ y := by omega
  have hyR : (3364 : ℝ) ≤ y := by exact_mod_cast hy3364
  have hyC : 32 * C + 18 ≤ (y : ℝ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hyY
  have hyE : Real.exp (1 / δ) ≤ (y : ℝ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hyY
  have hyT : (4 * (9 + 9 * c) / δ + 1) ^ 2 ≤ (y : ℝ) := le_trans (le_max_right _ _) hyY
  clear_value Y0 δ lg
  have hyN : 2 * (N : ℝ) + 32 ≤ y := by
    have : 2 * N + 32 ≤ y := by omega
    exact_mod_cast this
  have hypos : (0 : ℝ) < y := by linarith
  set L := Real.log (y : ℝ) with hL
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hLle : L ≤ (y : ℝ) := by have := Real.log_le_sub_one_of_pos hypos; linarith
  -- sqrt facts
  set t := Real.sqrt (y : ℝ) with ht
  have htt : t ^ 2 = y := Real.sq_sqrt hypos.le
  have ht58 : 58 ≤ t := by
    rw [ht, show (58 : ℝ) = Real.sqrt (58 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have hte : 4 * (9 + 9 * c) / δ + 1 ≤ t := by
    rw [ht, ← Real.sqrt_sq (show (0 : ℝ) ≤ 4 * (9 + 9 * c) / δ + 1 by positivity)]
    exact Real.sqrt_le_sqrt hyT
  obtain ⟨hL2, hL1⟩ := log_bounds (show (1 : ℝ) ≤ y by linarith)
  rw [← hL, ← ht] at hL2 hL1
  have hδL : 1 ≤ δ * L := by
    have h := Real.log_le_log (Real.exp_pos _) hyE
    rw [Real.log_exp] at h
    rw [div_le_iff₀ hδpos] at h
    linarith
  clear_value L t
  -- primes up to y
  set R := (Nat.primesLE y).card with hR
  have hRle : R ≤ y + 1 := by
    rw [hR, Nat.primesLE, Nat.primesBelow]
    exact (card_filter_le _ _).trans (by simp)
  obtain ⟨j, hjR, hchoose⟩ := exists_choose_ge R
  set D := fam y j with hD
  set H := y ^ (j + 12) with hH
  set k := primorial y with hk
  have hθk : θ (y : ℝ) = Real.log k := by rw [theta_eq_log_primorial, Nat.floor_natCast]
  have hθlow := theta_ge_half y hy3364
  have hθup : θ (y : ℝ) ≤ R * L := by rw [hR, hL]; exact theta_le_card_mul_log y
  have hH2 : 2 ≤ H := le_trans (by omega : 2 ≤ y) (Nat.le_self_pow (by omega) y)
  -- each d has many good multipliers
  have hm : ∀ d ∈ D, (H : ℝ) / (8 * (y : ℝ) ^ 2) ≤ (A d H).card := by
    intro d hd
    obtain ⟨_, hdle, hd1⟩ := fam_props hd
    exact per_d hB hC y j d (by omega) hyC (by omega) hdle hd1
  -- averaging
  obtain ⟨h, hhI, hhgood⟩ := exists_good_h D H (by omega) _ hm
  have hh1 : 1 ≤ h := (mem_Icc.mp hhI).1
  have hhH : h ≤ H := (mem_Icc.mp hhI).2
  have hk0 : k ≠ 0 := primorial_ne_zero y
  have hw := w_ge h k hh1 hk0 D (fun d hd => (fam_props hd).1)
  set n := h * k with hn
  have hcardD : (D.card : ℝ) = (R.choose j : ℝ) := by rw [hD, card_fam]
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hwR : goldenRatio ^ (R + j) / ((R + 1) * (8 * (y : ℝ) ^ 2)) ≤ (w n : ℝ) := by
    have e1 : (D.card : ℝ) * ((H : ℝ) / (8 * (y : ℝ) ^ 2)) / H = D.card / (8 * (y : ℝ) ^ 2) := by
      field_simp
    rw [e1] at hhgood
    have hw' : ((D.filter (fun d => (h * d + 1).Prime)).card : ℝ) ≤ (w n : ℝ) := by exact_mod_cast hw
    calc goldenRatio ^ (R + j) / ((R + 1) * (8 * (y : ℝ) ^ 2))
        = goldenRatio ^ (R + j) / (R + 1) / (8 * (y : ℝ) ^ 2) := by rw [div_div]
      _ ≤ (R.choose j : ℝ) / (8 * (y : ℝ) ^ 2) := by gcongr
      _ = D.card / (8 * (y : ℝ) ^ 2) := by rw [hcardD]
      _ ≤ _ := hhgood
      _ ≤ _ := hw'
  -- sizes of n
  have hkpos : (0 : ℝ) < k := by exact_mod_cast primorial_pos y
  have hh1R : (1 : ℝ) ≤ h := by exact_mod_cast hh1
  have hnR : (n : ℝ) = h * k := by rw [hn]; push_cast; ring
  have hnpos : (0 : ℝ) < n := by rw [hnR]; positivity
  have hlogn_low : (y : ℝ) / 2 ≤ Real.log n := by
    have : Real.log k ≤ Real.log n := Real.log_le_log hkpos (by rw [hnR]; nlinarith)
    linarith
  set s : ℝ := (R : ℝ) + j with hs
  have hlogn_up : Real.log n ≤ (s + 12) * L := by
    have hhHR : (h : ℝ) ≤ (y : ℝ) ^ (j + 12) := by exact_mod_cast hhH
    rw [hnR, Real.log_mul (by positivity) hkpos.ne']
    have h1 : Real.log h ≤ (j + 12 : ℕ) * L := by
      rw [hL, ← Real.log_pow]; exact Real.log_le_log (by positivity) hhHR
    push_cast at h1
    rw [hs]
    linarith
  have hsL : (y : ℝ) / 2 ≤ s * L := by
    have : (R : ℝ) * L ≤ s * L := by
      rw [hs]; have := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hLpos.le; linarith
    linarith
  -- log w
  have hRy : (R : ℝ) + 1 ≤ y + 2 := by exact_mod_cast (show R + 1 ≤ y + 2 by omega)
  have hden : (R + 1 : ℝ) * (8 * (y : ℝ) ^ 2) ≤ (y : ℝ) ^ 4 := by
    have h1 : ((R : ℝ) + 1) * (8 * (y : ℝ) ^ 2) ≤ (y + 2) * (8 * (y : ℝ) ^ 2) := by gcongr
    have h2 : ((y : ℝ) + 2) * (8 * (y : ℝ) ^ 2) ≤ (y : ℝ) ^ 4 := den_le hyR
    linarith
  have hgpos : 0 < goldenRatio := goldenRatio_pos
  have hlogw : s * lg - 4 * L ≤ Real.log (w n) := by
    have hnum : 0 < goldenRatio ^ (R + j) / ((R + 1) * (8 * (y : ℝ) ^ 2)) := by positivity
    have h1 := Real.log_le_log hnum hwR
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at h1
    have h2 : Real.log ((R + 1 : ℝ) * (8 * (y : ℝ) ^ 2)) ≤ 4 * L := by
      rw [show 4 * L = Real.log ((y : ℝ) ^ 4) by rw [Real.log_pow, hL]; push_cast; ring]
      exact Real.log_le_log (by positivity) hden
    rw [hs, hlg]
    push_cast at h1
    linarith
  -- the final inequality
  have hB0 : L - Real.log 2 ≤ Real.log (Real.log n) := by
    have := Real.log_le_log (by positivity) hlogn_low
    rw [Real.log_div hypos.ne' (by norm_num)] at this
    linarith
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hLbig : 1 ≤ L - Real.log 2 := by
    have he := Real.exp_one_lt_d9
    have h1 : Real.log (2 * Real.exp 1) ≤ L := by
      rw [hL]; exact Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at h1
    linarith only [h1]
  have hBpos : 0 < Real.log (Real.log n) := by linarith only [hLbig, hB0]
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  obtain ⟨hpos1, hgoal⟩ := final_ineq hc0 (by linarith) hlg1 hlg2 hLpos ht58 htt hL2 hL1
    (by rw [hδ] at hδL; exact hδL) (by rw [hδ] at hte; exact hte) hs0 hsL hl2' hl2
  refine ⟨n, ?_, ?_, ?_⟩
  · -- N ≤ n
    have h1 : (y : ℝ) / 2 + 1 ≤ n := by
      have := Real.add_one_le_exp ((y : ℝ) / 2)
      have h2 : Real.exp ((y : ℝ) / 2) ≤ n := by
        calc Real.exp ((y : ℝ) / 2) ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr hlogn_low
          _ = n := Real.exp_log hnpos
      linarith
    have : (N : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · have h1 : (y : ℝ) / 2 + 1 ≤ n := by
      have := Real.add_one_le_exp ((y : ℝ) / 2)
      have h2 : Real.exp ((y : ℝ) / 2) ≤ n := by
        calc Real.exp ((y : ℝ) / 2) ≤ Real.exp (Real.log n) := Real.exp_le_exp.mpr hlogn_low
          _ = n := Real.exp_log hnpos
      linarith
    have : (16 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  · rw [div_lt_iff₀ hBpos]
    calc c * Real.log n ≤ c * ((s + 12) * L) := mul_le_mul_of_nonneg_left hlogn_up hc0
      _ < (s * lg - 4 * L) * (L - Real.log 2) := hgoal
      _ ≤ Real.log (w n) * Real.log (Real.log n) :=
          mul_le_mul hlogw hB0 (by linarith) (by linarith)

/-- **Fan–Pollack (golden ratio), from the GRH progression bound.** For every `c < log φ` there are
arbitrarily large `n` with `log ω*(n) > c · log n / log log n`. -/
theorem fan_pollack (hP : ProgressionBound) (c : ℝ) (hc : c < Real.log goldenRatio) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 16 ≤ n ∧ c * Real.log n / Real.log (Real.log n) < Real.log (w n) := by
  obtain ⟨n, hN, h16, hlt⟩ := main_nonneg hP (max c 0) (le_max_right _ _)
    (max_lt hc (Real.log_pos one_lt_goldenRatio)) N
  refine ⟨n, hN, h16, lt_of_le_of_lt ?_ hlt⟩
  have hn16 : (16 : ℝ) ≤ n := by exact_mod_cast h16
  have h1 : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hlog1 : 1 ≤ Real.log n := by
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ n by
      have := Real.exp_one_lt_d9; linarith)
    rwa [Real.log_exp] at this
  have h2 : 0 ≤ Real.log (Real.log n) := Real.log_nonneg hlog1
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg h1 h2)

end FanPollack
