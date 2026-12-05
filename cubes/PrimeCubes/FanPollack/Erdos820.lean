import FanPollack.Main

/-!
# Erdős Problem 820: the golden-ratio lower bound for `H(n)`

`H n` is copied verbatim from `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/820.lean`:
the least `l` such that some `2 ≤ k < l` has `gcd(kⁿ − 1, lⁿ − 1) = 1`.

Erdős's Fermat argument: if `p − 1 ∣ n` then `p ∣ aⁿ − 1` for every `a` prime to `p`; so every such prime
divides `k · H(n)`, whence `2^{ω*(n)} ≤ ∏_{p−1∣n} p ≤ k H(n) < H(n)²`. Combined with Fan–Pollack's
golden-ratio bound for `ω*` this gives, for every `c < log φ`,
`H(n) > exp(n^{c / log log n})` for infinitely many `n` — the lower half of the open variant
`erdos_820.variants.log_log_exponent` with `c = log φ`, and (much more than) the solved variant
`erdos_820.variants.erdos_lower`.
-/

open Real Finset Filter

namespace FanPollack.Erdos820

/-- Verbatim from formal-conjectures (`Erdos820.H`). -/
noncomputable def H (n : ℕ) : ℕ :=
  sInf {l : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k < l ∧ Nat.Coprime (k ^ n - 1) (l ^ n - 1)}

/-- Same proof as formal-conjectures' `Erdos820.H_spec`. -/
theorem H_spec {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, 2 ≤ k ∧ k < H n ∧ Nat.Coprime (k ^ n - 1) (H n ^ n - 1) := by
  have hne : {l : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k < l ∧ Nat.Coprime (k ^ n - 1) (l ^ n - 1)}.Nonempty := by
    obtain rfl | hn2 := hn.eq_or_lt
    · exact ⟨3, 2, le_rfl, by norm_num, by decide⟩
    · have h4 : 4 ≤ 2 ^ n :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
      refine ⟨2 ^ n - 1, 2, le_rfl, by omega, ?_⟩
      have h1 : 1 ≤ (2 ^ n - 1) ^ n := Nat.one_le_pow _ _ (by omega)
      exact Nat.Coprime.coprime_dvd_left (dvd_pow_self _ (by omega))
        ((Nat.coprime_self_sub_right h1).2 (Nat.coprime_one_right _))
  exact Nat.sInf_mem hne

/-- Fermat: if `p` is prime, `p − 1 ∣ n` and `p ∤ a`, then `p ∣ aⁿ − 1`. -/
lemma dvd_pow_sub_one {p a n : ℕ} (hp : p.Prime) (hpn : p - 1 ∣ n) (ha : ¬ p ∣ a) : p ∣ a ^ n - 1 := by
  have he := Nat.ModEq.pow_totient ((hp.coprime_iff_not_dvd.mpr ha).symm)
  rw [Nat.totient_prime hp] at he
  obtain ⟨r, hr⟩ := hpn
  have hpow : a ^ n ≡ 1 [MOD p] := by
    rw [hr, pow_mul]
    simpa using he.pow r
  have ha0 : 0 < a := Nat.pos_of_ne_zero (fun eq => ha (eq ▸ dvd_zero p))
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha0)).mp hpow.symm

/-- `2^{ω*(n)} < H(n)²`. -/
theorem two_pow_w_lt {n : ℕ} (hn : 1 ≤ n) : 2 ^ w n < H n ^ 2 := by
  obtain ⟨k, hk, hkl, hcop⟩ := H_spec hn
  set S := (Nat.divisors n).filter (fun d => (d + 1).Prime) with hS
  set P := S.image (· + 1) with hP
  have hcard : P.card = w n := by
    rw [hP, card_image_of_injective _ (add_left_injective 1)]; rfl
  have hprime : ∀ p ∈ P, p.Prime := by
    intro p hp
    simp only [hP, hS, mem_image, mem_filter] at hp
    obtain ⟨d, ⟨_, hd⟩, rfl⟩ := hp
    exact hd
  have hdiv : ∀ p ∈ P, p ∣ k * H n := by
    intro p hpP
    have hpp := hprime p hpP
    have hpn : p - 1 ∣ n := by
      simp only [hP, hS, mem_image, mem_filter, Nat.mem_divisors] at hpP
      obtain ⟨d, ⟨⟨hdn, _⟩, _⟩, rfl⟩ := hpP
      simpa using hdn
    by_contra h
    have h1 := dvd_pow_sub_one hpp hpn (fun d => h (d.mul_right _))
    have h2 := dvd_pow_sub_one hpp hpn (fun d => h (d.mul_left _))
    have hg := Nat.dvd_gcd h1 h2
    rw [hcop.gcd_eq_one] at hg
    exact hpp.ne_one (Nat.dvd_one.mp hg)
  have hprod := Finset.prod_primes_dvd (k * H n) (fun p hp => (hprime p hp).prime) hdiv
  have hle : ∏ p ∈ P, p ≤ k * H n := Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hprod
  have hpow : 2 ^ P.card ≤ ∏ p ∈ P, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp => (hprime p hp).two_le)
  rw [← hcard]
  calc 2 ^ P.card ≤ k * H n := hpow.trans hle
    _ < H n * H n := Nat.mul_lt_mul_of_pos_right hkl (by omega)
    _ = H n ^ 2 := (sq _).symm

/-- `log H(n) > (log 2 / 2) · ω*(n)`. -/
lemma log_H_gt {n : ℕ} (hn : 1 ≤ n) : Real.log 2 / 2 * w n < Real.log (H n) := by
  have h := two_pow_w_lt hn
  have hH : (0 : ℝ) < H n := by
    have : 0 < H n ^ 2 := lt_of_le_of_lt (Nat.zero_le _) h
    exact_mod_cast pos_of_ne_zero (fun e => by simp [e] at this)
  have hR : (2 : ℝ) ^ w n < (H n : ℝ) ^ 2 := by exact_mod_cast h
  have := Real.log_lt_log (by positivity) hR
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this
  linarith

/-- **Erdős 820, golden-ratio lower bound (from the GRH progression bound).** For every `c < log φ`,
`H(n) > exp(n^{c / log log n})` for infinitely many `n`. -/
theorem H_lower (hP : ProgressionBound) (c : ℝ) (hc : c < Real.log goldenRatio) :
    ∃ᶠ n : ℕ in atTop, Real.exp ((n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)))) < (H n : ℝ) := by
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
  have hlogH := log_H_gt hn1
  -- target: exp(n^(c/LL)) < H n, i.e. n^(c/LL) < log H n
  have hpow_le : (n : ℝ) ^ (c / LL) ≤ Real.exp (c0 * ℓ / LL) := by
    rw [Real.rpow_def_of_pos hnpos]
    apply Real.exp_le_exp.mpr
    rw [show Real.log n * (c / LL) = c * ℓ / LL by rw [hℓ]; ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hLL0
  -- exp(c0 ℓ/LL) ≤ (log 2/2) exp(c' ℓ/LL)
  have hgapL : Real.log (2 / Real.log 2) ≤ (c' - c0) * ℓ / LL := by
    have hl2 := Real.log_two_gt_d9
    have hl2' := Real.log_two_lt_d9
    have h1 : Real.log (2 / Real.log 2) ≤ 2 := by
      have : 2 / Real.log 2 ≤ 2.9 := by rw [div_le_iff₀ (by linarith)]; linarith
      have h3 := Real.log_le_sub_one_of_pos (show 0 < 2 / Real.log 2 by positivity)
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
  have hexp_le : Real.exp (c0 * ℓ / LL) ≤ Real.log 2 / 2 * Real.exp (c' * ℓ / LL) := by
    have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have h1 : Real.exp (c0 * ℓ / LL) * (2 / Real.log 2) ≤ Real.exp (c' * ℓ / LL) := by
      calc Real.exp (c0 * ℓ / LL) * (2 / Real.log 2)
          = Real.exp (c0 * ℓ / LL + Real.log (2 / Real.log 2)) := by
            rw [Real.exp_add, Real.exp_log (by positivity)]
        _ ≤ Real.exp (c' * ℓ / LL) := by
            apply Real.exp_le_exp.mpr
            have : c' * ℓ / LL = c0 * ℓ / LL + (c' - c0) * ℓ / LL := by ring
            linarith
    have h2 : Real.exp (c0 * ℓ / LL) = Real.log 2 / 2 * (Real.exp (c0 * ℓ / LL) * (2 / Real.log 2)) := by
      field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hHpos : (0 : ℝ) < H n := by
    have := two_pow_w_lt hn1
    have : 0 < H n := by
      rcases Nat.eq_zero_or_pos (H n) with h | h
      · rw [h] at this; simp at this
      · exact h
    exact_mod_cast this
  have hfinal : (n : ℝ) ^ (c / LL) < Real.log (H n) := by
    have hl2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc (n : ℝ) ^ (c / LL) ≤ Real.exp (c0 * ℓ / LL) := hpow_le
      _ ≤ Real.log 2 / 2 * Real.exp (c' * ℓ / LL) := hexp_le
      _ ≤ Real.log 2 / 2 * w n := mul_le_mul_of_nonneg_left hw.le (by positivity)
      _ < Real.log (H n) := hlogH
  calc Real.exp ((n : ℝ) ^ (c / LL)) < Real.exp (Real.log (H n)) := Real.exp_lt_exp.mpr hfinal
    _ = H n := Real.exp_log hHpos

/-- formal-conjectures' `erdos_820.variants.erdos_lower` (Erdős 1974), as a corollary. -/
theorem erdos_lower (hP : ProgressionBound) :
    ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)) ^ 2)) < (H n : ℝ) := by
  refine ⟨0.3, by norm_num, ?_⟩
  have h := H_lower hP 0.3 (by linarith [log_golden_bounds.1])
  refine (h.and_eventually (eventually_ge_atTop 16)).mono ?_
  rintro n ⟨hlt, hn⟩
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hl2 := Real.log_two_gt_d9
  have he := Real.exp_one_lt_d9
  have hlog16 : Real.exp 1 ≤ Real.log n := by
    have : Real.log 16 ≤ Real.log n := Real.log_le_log (by norm_num) hnR
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    linarith
  have hLL : 1 ≤ Real.log (Real.log n) := by
    have := Real.log_le_log (Real.exp_pos 1) hlog16
    rwa [Real.log_exp] at this
  have hexp : (0.3 : ℝ) / Real.log (Real.log n) ^ 2 ≤ 0.3 / Real.log (Real.log n) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith)
    nlinarith
  have hpow : (n : ℝ) ^ ((0.3 : ℝ) / Real.log (Real.log n) ^ 2) ≤ (n : ℝ) ^ ((0.3 : ℝ) / Real.log (Real.log n)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
  exact lt_of_le_of_lt (Real.exp_le_exp.mpr hpow) hlt

end FanPollack.Erdos820
