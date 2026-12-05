import FanPollack.Erdos820
import FanPollack.LTS820R1H2

/-!
# Erdős Problem 820, variant `log_log_exponent`, assembled

`Erdos820.LogLogExponent` (formal-conjectures `erdos_820.variants.log_log_exponent`, research open there) asks for
`c > 0` such that for every `ε > 0`, `H(n) > exp(n^{(c−ε)/log log n})` infinitely often and
`H(n) < exp(n^{(c+ε)/log log n})` eventually.

* Reduction `OMA.R_Erdos820_erdos_820_variants_log_log_exponent_R1.main : H1 → H2 → LogLogExponent` and its step
  `H2` (an eventual upper bound for `K(n)`, after Liam Price, July 2026) are vendored from Left to Solve
  (lefttosolve2/open-math-agents, Apache-2.0): `LTS820R1.lean`, `LTS820R1H2.lean`.
* Step `H1` (`∃ a > 0, 4·n^{a/log log n} < #{p prime : p − 1 ∣ n}` infinitely often) is open there; we prove it
  here from `ProgressionBound` (Fan–Pollack's GRH route, any `a < log φ`). Unconditionally `H1` is known in the
  literature (Adleman–Pomerance–Rumely; Fan–Pollack's constant 0.6736·log 2) but not yet in Lean.
-/

open Real Finset Filter

namespace FanPollack.E820

/-- `#{p < n + 2 : p prime, p − 1 ∣ n} = ω*(n)` for `n ≥ 1`. -/
lemma card_primes_eq_w {n : ℕ} (hn : 1 ≤ n) :
    ((Finset.range (n + 2)).filter (fun p => p.Prime ∧ p - 1 ∣ n)).card = w n := by
  have : (Finset.range (n + 2)).filter (fun p => p.Prime ∧ p - 1 ∣ n) =
      ((Nat.divisors n).filter (fun d => (d + 1).Prime)).image (· + 1) := by
    ext p
    simp only [mem_filter, mem_range, mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨hpn, hp, hd⟩
      refine ⟨p - 1, ⟨⟨hd, by omega⟩, ?_⟩, ?_⟩
      · rw [Nat.sub_add_cancel hp.one_le]; exact hp
      · exact Nat.sub_add_cancel hp.one_le
    · rintro ⟨d, ⟨⟨hd, _⟩, hdp⟩, rfl⟩
      have := Nat.le_of_dvd (by omega) hd
      exact ⟨by omega, hdp, by simpa using hd⟩
  rw [this, card_image_of_injective _ (add_left_injective 1)]
  rfl

theorem four_lt_w (hP : ProgressionBound) (c : ℝ) (hc : c < Real.log goldenRatio) :
    ∃ᶠ n : ℕ in atTop, 4 * (n : ℝ) ^ (c / Real.log (Real.log (n : ℝ))) < (w n : ℝ) := by
  obtain ⟨hlg1, _⟩ := log_golden_bounds
  set c0 := max c 0 with hc0
  set c' := (c0 + Real.log goldenRatio) / 2 with hc'
  have hc0lt : c0 < Real.log goldenRatio := max_lt hc (by linarith)
  have hgap : 0 < c' - c0 := by rw [hc']; linarith
  rw [Nat.frequently_atTop_iff_infinite, Set.infinite_iff_exists_gt]
  intro N
  -- need log n large: √(log n) ≥ 2 / (c' − c0)
  set M : ℝ := (2 / (c' - c0)) ^ 2 + 1 with hM
  obtain ⟨n, hnN, hn16, hlt⟩ := fan_pollack hP c' (by rw [hc']; linarith)
    (N + 1 + ⌈Real.exp M⌉₊)
  refine ⟨n, ?_, by omega⟩
  have hn1 : 1 ≤ n := by omega
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hnpos : (0 : ℝ) < n := by linarith
  set ℓ := Real.log n with hℓ
  have hℓM : M ≤ ℓ := by
    have h1 : Real.exp M ≤ (n : ℝ) := by
      have := Nat.le_ceil (Real.exp M)
      have h2 : (⌈Real.exp M⌉₊ : ℝ) ≤ n := by exact_mod_cast (show ⌈Real.exp M⌉₊ ≤ n by omega)
      linarith
    have := Real.log_le_log (Real.exp_pos M) h1
    rwa [Real.log_exp] at this
  have he := Real.exp_one_lt_d9
  have hℓ1 : 1 ≤ ℓ := by
    have := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1 ≤ n by linarith)
    rwa [Real.log_exp] at this
  have hℓ1' : 1 < ℓ := by
    have : 0 < (2 / (c' - c0)) ^ 2 := by positivity
    linarith
  set LL := Real.log ℓ with hLL
  have hLLpos : 0 < LL := Real.log_pos hℓ1'
  have hLL0 : 0 ≤ LL := hLLpos.le
  -- LL ≤ √ℓ, and the ratio ℓ / LL ≥ √ℓ
  have hLLsq : LL ≤ Real.sqrt ℓ := by
    have := PrimeCubes.log_le_sqrt (show 0 < ℓ by linarith)
    have he' := PrimeCubes.e_gt
    have : 2 * Real.sqrt ℓ / Real.exp 1 ≤ Real.sqrt ℓ := by
      rw [div_le_iff₀ (Real.exp_pos 1)]
      nlinarith [Real.sqrt_nonneg ℓ]
    linarith
  -- c0 · (ℓ/LL) form
  have hc0nn : 0 ≤ c0 := le_max_right _ _
  -- key: log H > (log 2/2) w ≥ (log 2/2) exp(c' ℓ/LL)
  have hw : Real.exp (c' * ℓ / LL) < (w n : ℝ) := by
    have hw0 : (0 : ℝ) < w n := by
      by_contra hcon
      push Not at hcon
      have hz : (w n : ℝ) = 0 := le_antisymm hcon (Nat.cast_nonneg _)
      rw [hz, Real.log_zero] at hlt
      have : 0 ≤ c' * ℓ / LL := by
        apply div_nonneg _ hLL0
        have : 0 ≤ c' := by rw [hc']; linarith
        positivity
      linarith
    calc Real.exp (c' * ℓ / LL) < Real.exp (Real.log (w n)) := Real.exp_lt_exp.mpr hlt
      _ = w n := Real.exp_log hw0
  -- target: exp(n^(c/LL)) < H n, i.e. n^(c/LL) < log H n
  have hpow_le : (n : ℝ) ^ (c / LL) ≤ Real.exp (c0 * ℓ / LL) := by
    rw [Real.rpow_def_of_pos hnpos]
    apply Real.exp_le_exp.mpr
    rw [show Real.log n * (c / LL) = c * ℓ / LL by rw [hℓ]; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hLL0
  -- exp(c0 ℓ/LL) ≤ (log 2/2) exp(c' ℓ/LL)
  have hgapL : Real.log 4 ≤ (c' - c0) * ℓ / LL := by
    have hl2 := Real.log_two_gt_d9
    have hl2' := Real.log_two_lt_d9
    have h1 : Real.log 4 ≤ 2 := by
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      linarith
    have h0 := hLLpos
    · have hsq : Real.sqrt ℓ ≤ ℓ / LL := by
        rw [le_div_iff₀ h0]
        have := mul_le_mul_of_nonneg_left hLLsq (Real.sqrt_nonneg ℓ)
        have hs : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt (by linarith)
        nlinarith
      have hsqM : 2 / (c' - c0) ≤ Real.sqrt ℓ := by
        rw [show 2 / (c' - c0) = Real.sqrt ((2 / (c' - c0)) ^ 2) by
          rw [Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_le_sqrt (by linarith)
      have : 2 ≤ (c' - c0) * (ℓ / LL) := by
        have := mul_le_mul_of_nonneg_left (hsqM.trans hsq) hgap.le
        rwa [mul_div_cancel₀ _ hgap.ne'] at this
      rw [mul_div_assoc]
      linarith
  calc 4 * (n : ℝ) ^ (c / LL) ≤ 4 * Real.exp (c0 * ℓ / LL) := by gcongr
    _ = Real.exp (c0 * ℓ / LL + Real.log 4) := by
        rw [Real.exp_add, Real.exp_log (by norm_num)]; ring
    _ ≤ Real.exp (c' * ℓ / LL) := by
        apply Real.exp_le_exp.mpr
        have : c' * ℓ / LL = c0 * ℓ / LL + (c' - c0) * ℓ / LL := by ring
        linarith
    _ < w n := hw

/-- Left to Solve step `Erdos820.erdos_820.variants.log_log_exponent.R1.H1`, from `ProgressionBound`. -/
theorem lts_H1 (hP : ProgressionBound) : OMA.R_Erdos820_erdos_820_variants_log_log_exponent_R1.H1 := by
  refine ⟨0.3, by norm_num, ?_⟩
  have h := four_lt_w hP 0.3 (by linarith [log_golden_bounds.1])
  refine (h.and_eventually (eventually_ge_atTop 1)).mono ?_
  rintro n ⟨hlt, hn⟩
  rw [card_primes_eq_w hn]
  exact hlt

/-- **Erdős 820, `log_log_exponent`**, from `ProgressionBound` (plus the vendored Left to Solve reduction and upper
bound). -/
theorem logLogExponent (hP : ProgressionBound) : Erdos820.LogLogExponent :=
  OMA.R_Erdos820_erdos_820_variants_log_log_exponent_R1.main (lts_H1 hP) OMA.solution

end FanPollack.E820
