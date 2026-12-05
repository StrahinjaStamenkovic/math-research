import Mathlib
import PrimeCubes.Basic

/-!
# Fan–Pollack: the golden-ratio lower bound for the shifted-prime divisor function

`w n = #{d ∣ n : d + 1 prime}` (Prachar's `ω*(n)`). Fan and Pollack (arXiv 2510.14167, Theorem 1.1) proved under GRH
for Dirichlet L-functions that `w n > exp((log φ + o(1)) log n / log log n)` for infinitely many `n`, where
`φ = (1 + √5)/2`. Without GRH they obtain the constant `0.6736 · log 2 < log φ`.

Here we deduce, using only Mathlib, the exact statement

  `∀ c < log φ, ∀ N, ∃ n ≥ N, c · log n / log log n < log (w n)`

from `ProgressionBound`, which is verbatim the conclusion of `Conjectures.Goldbach.GrhProgressionError`
(vendored in `FanPollack.GrhProgressionError`, which derives it from GRH for Dirichlet L-functions). The deduction
follows Astra's blueprint (a weighted binomial choice in place of Fan–Pollack's optimisation):

* `P` = primes `≤ y`, `R = #P`, `k = y#`; choose `j` with `C(R,j) ≥ φ^(R+j)/(R+1)` (since `Σ C(R,j) φ^{-j} = φ^R`);
* `D` = products of `j`-subsets of `P` (`C(R,j)` distinct divisors of `k`, each `≤ y^j`);
* for each `d ∈ D`, the progression bound with `X = d H`, `H = y^(j+12)`, gives `≥ H/(8y²)` multipliers
  `h ≤ H` with `h d + 1` prime; averaging over `h` gives one `h` working for `≥ #D/(8y²)` of the `d`;
* `n = h k` then has `w n ≥ φ^(R+j)/(8y²(R+1))` and `log n ≤ (R+j+12) log y`, `log n ≥ θ(y) ≥ y/2`.
-/

open Real Finset Chebyshev

namespace FanPollack

/-- The shifted-prime divisor function `ω*(n) = #{d ∣ n : d + 1 prime}`. -/
def w (n : ℕ) : ℕ := ((Nat.divisors n).filter (fun d => (d + 1).Prime)).card

/-- Verbatim the conclusion of `Conjectures.Goldbach.GrhProgressionError` (GRH for Dirichlet L-functions ⇒ this). -/
def ProgressionBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
    |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
      (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
      C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2

/-- Multipliers `h ∈ [1, H]` with `h d + 1` prime. -/
def A (d H : ℕ) : Finset ℕ := (Icc 1 H).filter (fun h => (h * d + 1).Prime)

/-! ### Prime powers -/

lemma psi_sub_theta_le_nine {X : ℝ} (hX : 1 ≤ X) : ψ X - θ X ≤ 9 * Real.sqrt X := by
  have h := psi_sub_theta_le_psi_add_psi_add_psi X
  have hs : X ^ (2:ℝ)⁻¹ = Real.sqrt X := by rw [Real.sqrt_eq_rpow]; norm_num
  have h3 : X ^ (3:ℝ)⁻¹ ≤ X ^ (2:ℝ)⁻¹ := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have h5 : X ^ (5:ℝ)⁻¹ ≤ X ^ (2:ℝ)⁻¹ := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hsq : 1 ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX
  have hp := PrimeCubes.psi_le_lin hsq
  have m3 := psi_mono h3
  have m5 := psi_mono h5
  rw [hs] at h m3 m5
  linarith

lemma sum_range_filter_eq_Ioc (X : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ∑ k ∈ (range (X + 1)).filter P, (ArithmeticFunction.vonMangoldt k : ℝ) =
      ∑ k ∈ (Ioc 0 X).filter P, (ArithmeticFunction.vonMangoldt k : ℝ) := by
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [mem_filter, mem_Ioc, mem_range] at hk ⊢
    exact ⟨by omega, hk.2⟩
  · intro k hk hk'
    simp only [mem_filter, mem_Ioc, mem_range] at hk hk'
    have : k = 0 := by
      by_contra h0
      exact hk' ⟨⟨Nat.pos_of_ne_zero h0, by omega⟩, hk.2⟩
    subst this
    simp

/-! ### Many primes `≡ 1 (mod d)` up to `d H` -/

lemma card_A_ge {C : ℝ}
    (hB : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(Finset.sum ((Finset.range (X + 1)).filter (fun k => k % q = a % q))
        (fun k => ArithmeticFunction.vonMangoldt k)) - (X : ℝ) / (Nat.totient q : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    (d H X : ℕ) (hd : 1 ≤ d) (hXdef : X = d * H) (hX : 2 ≤ X) :
    (H : ℝ) - C * Real.sqrt X * (Real.log (2 * (d : ℝ) * X)) ^ 2 - 9 * Real.sqrt X ≤
      Real.log X * (A d H).card := by
  set Q : ℕ → Prop := fun k => k % d = 1 % d with hQ
  have hb := hB d 1 X (by omega) (Nat.coprime_one_left d) hX
  set S := ∑ k ∈ (range (X + 1)).filter Q, (ArithmeticFunction.vonMangoldt k : ℝ) with hS
  have hlow : (X : ℝ) / (Nat.totient d : ℝ) - C * Real.sqrt X * (Real.log (2 * (d : ℝ) * X)) ^ 2 ≤ S := by
    have := (abs_le.mp hb).1
    linarith
  -- X / φ(d) ≥ H
  have htot_pos : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  have htot_le : (Nat.totient d : ℝ) ≤ d := by exact_mod_cast Nat.totient_le d
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hXH : (H : ℝ) ≤ (X : ℝ) / (Nat.totient d : ℝ) := by
    rw [le_div_iff₀ htot_pos, hXdef]
    push_cast
    have : (0 : ℝ) ≤ H := by positivity
    nlinarith
  -- split S into primes and non-primes
  rw [hS, sum_range_filter_eq_Ioc] at hlow
  rw [← sum_filter_add_sum_filter_not ((Ioc 0 X).filter Q) Nat.Prime] at hlow
  -- non-prime part ≤ ψ X − θ X ≤ 9 √X
  have hnp : ∑ k ∈ ((Ioc 0 X).filter Q).filter (fun k => ¬ k.Prime),
      (ArithmeticFunction.vonMangoldt k : ℝ) ≤ 9 * Real.sqrt X := by
    have h1 : ∑ k ∈ ((Ioc 0 X).filter Q).filter (fun k => ¬ k.Prime),
        (ArithmeticFunction.vonMangoldt k : ℝ) ≤
        ∑ k ∈ (Ioc 0 X).filter (fun k => ¬ k.Prime), (ArithmeticFunction.vonMangoldt k : ℝ) := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro k hk
        simp only [mem_filter] at hk ⊢
        exact ⟨hk.1.1, hk.2⟩
      · intro k _ _
        exact ArithmeticFunction.vonMangoldt_nonneg
    have h2 := psi_sub_theta_eq_sum_not_prime (X : ℝ)
    rw [Nat.floor_natCast] at h2
    have h3 := psi_sub_theta_le_nine (show (1 : ℝ) ≤ X by exact_mod_cast (show 1 ≤ X by omega))
    linarith
  -- prime part ≤ log X · #A
  have hp : ∑ k ∈ ((Ioc 0 X).filter Q).filter Nat.Prime, (ArithmeticFunction.vonMangoldt k : ℝ) ≤
      Real.log X * (A d H).card := by
    have hcard : (((Ioc 0 X).filter Q).filter Nat.Prime).card ≤ (A d H).card := by
      have hsub : ((Ioc 0 X).filter Q).filter Nat.Prime ⊆ (A d H).image (fun h => h * d + 1) := by
        intro k hk
        simp only [mem_filter, mem_Ioc, hQ] at hk
        obtain ⟨⟨⟨hk0, hkX⟩, hkmod⟩, hkp⟩ := hk
        have hk2 := hkp.two_le
        have hmod : 1 ≡ k [MOD d] := hkmod.symm
        obtain ⟨h, hh⟩ := (Nat.modEq_iff_dvd' (by omega : 1 ≤ k)).mp hmod
        have e : k = d * h + 1 := by rw [← hh]; omega
        have hh1 : 1 ≤ h := by
          rcases Nat.eq_zero_or_pos h with h0 | h0
          · subst h0; simp at e; omega
          · exact h0
        have hhH : h ≤ H := by
          by_contra hcon
          push Not at hcon
          have : d * H < d * h := Nat.mul_lt_mul_of_pos_left hcon (by omega)
          rw [hXdef] at hkX
          omega
        rw [mem_image]
        refine ⟨h, ?_, ?_⟩
        · simp only [A, mem_filter, mem_Icc]
          refine ⟨⟨hh1, hhH⟩, ?_⟩
          rw [mul_comm, ← e]; exact hkp
        · rw [mul_comm, ← e]
      exact (card_le_card hsub).trans card_image_le
    have hterm : ∀ k ∈ ((Ioc 0 X).filter Q).filter Nat.Prime,
        (ArithmeticFunction.vonMangoldt k : ℝ) ≤ Real.log X := by
      intro k hk
      simp only [mem_filter, mem_Ioc] at hk
      calc (ArithmeticFunction.vonMangoldt k : ℝ) ≤ Real.log k := ArithmeticFunction.vonMangoldt_le_log
        _ ≤ Real.log X := by
          apply Real.log_le_log (by exact_mod_cast hk.1.1.1) (by exact_mod_cast hk.1.1.2)
    have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
    calc _ ≤ (((Ioc 0 X).filter Q).filter Nat.Prime).card • Real.log X := sum_le_card_nsmul _ _ _ hterm
      _ = (((Ioc 0 X).filter Q).filter Nat.Prime).card * Real.log X := by rw [nsmul_eq_mul]
      _ ≤ (A d H).card * Real.log X := by gcongr
      _ = Real.log X * (A d H).card := by ring
  linarith

/-! ### Averaging over the multiplier -/

lemma exists_good_h (D : Finset ℕ) (H : ℕ) (hH : 1 ≤ H) (m : ℝ)
    (hm : ∀ d ∈ D, m ≤ (A d H).card) :
    ∃ h ∈ Icc 1 H, (D.card : ℝ) * m / H ≤ ((D.filter (fun d => (h * d + 1).Prime)).card : ℝ) := by
  have key : ∑ d ∈ D, ((A d H).card : ℝ) =
      ∑ h ∈ Icc 1 H, ((D.filter (fun d => (h * d + 1).Prime)).card : ℝ) := by
    simp only [A, card_filter]
    push_cast
    exact Finset.sum_comm
  have hne : (Icc 1 H).Nonempty := ⟨1, by simp; omega⟩
  apply exists_le_of_sum_le hne
  rw [← key, sum_const, Nat.card_Icc, nsmul_eq_mul]
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  calc ((H + 1 - 1 : ℕ) : ℝ) * ((D.card : ℝ) * m / H) = D.card * m := by
        rw [show H + 1 - 1 = H by omega]; field_simp
    _ = ∑ d ∈ D, m := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ d ∈ D, ((A d H).card : ℝ) := sum_le_sum hm

lemma w_ge (h k : ℕ) (hh : 1 ≤ h) (hk : k ≠ 0) (D : Finset ℕ) (hD : ∀ d ∈ D, d ∣ k) :
    (D.filter (fun d => (h * d + 1).Prime)).card ≤ w (h * k) := by
  unfold w
  apply card_le_card_of_injOn (fun d => h * d)
  · intro d hd
    simp only [coe_filter, Set.mem_ofPred_eq, mem_filter] at hd ⊢
    refine ⟨Nat.mem_divisors.mpr ⟨mul_dvd_mul_left h (hD d hd.1), by positivity⟩, hd.2⟩
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_left (by omega) hab

/-! ### The golden-ratio binomial choice -/

lemma exists_choose_ge (R : ℕ) :
    ∃ j ≤ R, goldenRatio ^ (R + j) / (R + 1) ≤ (R.choose j : ℝ) := by
  set g := goldenRatio with hgdef
  have hg : 0 < g := goldenRatio_pos
  have h1 : g⁻¹ + 1 = g := by
    have := goldenRatio_sq
    field_simp
    nlinarith [this]
  have hsum : ∑ j ∈ range (R + 1), (R.choose j : ℝ) * g⁻¹ ^ j = g ^ R := by
    have := add_pow g⁻¹ 1 R
    rw [h1] at this
    rw [this]
    apply sum_congr rfl
    intro j _
    simp only [one_pow, mul_one]
    ring
  have hne : (range (R + 1)).Nonempty := ⟨0, by simp⟩
  have hR1 : (0 : ℝ) < R + 1 := by positivity
  obtain ⟨j, hj, hle⟩ := exists_le_of_sum_le hne
    (f := fun _ => g ^ R / (R + 1)) (g := fun j => (R.choose j : ℝ) * g⁻¹ ^ j)
    (by rw [hsum, sum_const, card_range, nsmul_eq_mul]; push_cast; field_simp; rfl)
  refine ⟨j, by simpa [Nat.lt_succ_iff] using hj, ?_⟩
  have hgj : 0 < g ^ j := pow_pos hg j
  rw [pow_add, mul_div_right_comm]
  calc g ^ R / (R + 1) * g ^ j ≤ (R.choose j : ℝ) * g⁻¹ ^ j * g ^ j := by gcongr
    _ = R.choose j := by rw [inv_pow, inv_mul_cancel_right₀ hgj.ne']

/-! ### The divisor family -/

/-- Products of `j`-element sets of primes `≤ y`. -/
def fam (y j : ℕ) : Finset ℕ := ((Nat.primesLE y).powersetCard j).image (fun s => ∏ p ∈ s, p)

lemma primes_of_mem {y : ℕ} {s : Finset ℕ} (hs : s ⊆ Nat.primesLE y) : ∀ p ∈ s, p.Prime :=
  fun p hp => (Nat.mem_primesLE.mp (hs hp)).2

lemma le_of_mem {y : ℕ} {s : Finset ℕ} (hs : s ⊆ Nat.primesLE y) : ∀ p ∈ s, p ≤ y :=
  fun p hp => (Nat.mem_primesLE.mp (hs hp)).1

lemma card_fam (y j : ℕ) : (fam y j).card = (Nat.primesLE y).card.choose j := by
  rw [fam, card_image_of_injOn, card_powersetCard]
  intro s hs t ht hst
  simp only [Finset.mem_coe, mem_powersetCard] at hs ht
  have hps := primes_of_mem hs.1
  have hpt := primes_of_mem ht.1
  rw [← Nat.primeFactors_prod hps, ← Nat.primeFactors_prod hpt]
  simp only at hst
  rw [hst]

lemma fam_props {y j d : ℕ} (hd : d ∈ fam y j) : d ∣ primorial y ∧ d ≤ y ^ j ∧ 1 ≤ d := by
  simp only [fam, mem_image, mem_powersetCard] at hd
  obtain ⟨s, ⟨hs, hcard⟩, rfl⟩ := hd
  refine ⟨?_, ?_, ?_⟩
  · rw [primorial_eq_prod_primesLE]
    exact prod_dvd_prod_of_subset _ _ _ hs
  · rw [← hcard]
    exact prod_le_pow_card s id y (le_of_mem hs)
  · exact Nat.one_le_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun p hp => (primes_of_mem hs p hp).ne_zero)

/-! ### Chebyshev facts at `y` -/

lemma theta_le_card_mul_log (y : ℕ) : θ (y : ℝ) ≤ (Nat.primesLE y).card * Real.log y := by
  rw [theta_eq_sum_primesLE_log]
  calc ∑ p ∈ Nat.primesLE y, Real.log p ≤ (Nat.primesLE y).card • Real.log y := by
        apply sum_le_card_nsmul
        intro p hp
        have := Nat.mem_primesLE.mp hp
        exact Real.log_le_log (by exact_mod_cast this.2.pos) (by exact_mod_cast this.1)
    _ = _ := by rw [nsmul_eq_mul]

lemma theta_ge_half (y : ℕ) (hy : 3364 ≤ y) : (y : ℝ) / 2 ≤ θ (y : ℝ) := by
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast (show 1 ≤ y by omega)
  -- ψ y ≥ y log 2 − log (y+1)
  have h2 := two_pow_le_mul_lcmUpto y
  have hpsi : (y : ℝ) * Real.log 2 - Real.log (y + 1) ≤ ψ (y : ℝ) := by
    rw [psi_eq_log_lcmUpto]
    have hl : Real.log ((2 : ℝ) ^ y) ≤ Real.log (((y + 1 : ℕ) : ℝ) * (Nat.lcmUpto y : ℝ)) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast h2
    rw [Real.log_pow, Real.log_mul (by positivity) (by exact_mod_cast (Nat.lcmUpto_pos y).ne')] at hl
    push_cast at hl
    linarith
  have hd := psi_sub_theta_le_nine hy1
  have hlog : Real.log ((y : ℝ) + 1) ≤ 2 * Real.sqrt y := by
    have := PrimeCubes.log_le_sqrt (show (0 : ℝ) < y + 1 by positivity)
    have he := PrimeCubes.e_gt
    have hs : Real.sqrt ((y : ℝ) + 1) ≤ 2 * Real.sqrt y := by
      rw [show (2 : ℝ) * Real.sqrt y = Real.sqrt (4 * y) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have : 2 * Real.sqrt ((y : ℝ) + 1) / Real.exp 1 ≤ Real.sqrt ((y : ℝ) + 1) := by
      rw [div_le_iff₀ (Real.exp_pos 1)]
      nlinarith [Real.sqrt_nonneg ((y : ℝ) + 1)]
    linarith
  have hl2 := Real.log_two_gt_d9
  set t := Real.sqrt y with ht
  have htt : t * t = y := Real.mul_self_sqrt (by positivity)
  have ht58 : 58 ≤ t := by
    rw [ht, show (58 : ℝ) = Real.sqrt (58 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hy)
  nlinarith

end FanPollack
