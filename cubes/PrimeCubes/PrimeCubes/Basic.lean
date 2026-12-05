import Mathlib

/-!
# A prime between any two consecutive cubes, from Schoenfeld's bound

`SchoenfeldBound` is Schoenfeld's (1976) explicit form of RH:
`|ψ(x) − x| < √x · log² x / (8π)` for `x ≥ 73.2`. It is proved equivalent to Mathlib's `RiemannHypothesis` in
`AndrewVSutherland/schoenfeld-rh-lean` (`schoenfeld_strict_bound_iff_riemannHypothesis`), and `RiemannHypothesis` is
proved in `lsernau/grh-lean` (Alpöge's proof). Here we deduce, using only Mathlib, that for every `n ≥ 1` there is a
prime strictly between `n³` and `(n+1)³` (Caldwell–Cheng 2005 under RH; unconditionally open: Ingham 1937 covers large
`n`, Johnston–Sorenson–Thomas–Webster 2026 checked `n³ ≤ 1.649·10⁴⁰`).

Proof: if `(n³, (n+1)³]` had no prime then `θ((n+1)³) = θ(n³)`, so
`ψ(y) − ψ(x) ≤ ψ(y) − θ(y) ≤ ψ(√y) + ψ(y^{1/3}) + ψ(y^{1/5})` (Mathlib), while Schoenfeld gives
`ψ(y) − ψ(x) > (y − x) − E(x) − E(y)`. Elementary bounds (`log u ≤ u/e`) make the right sides `O(m^{3/2})`,
`E ≤ 0.777 m²` with `m = n + 1`, against `y − x = 3m² − 3m + 1`: contradiction for `m ≥ 16`. Small `n` by computation.
-/

open Real Chebyshev

namespace PrimeCubes

/-- Schoenfeld's explicit form of the Riemann hypothesis. -/
def SchoenfeldBound : Prop :=
  ∀ x : ℝ, 73.2 ≤ x → |Chebyshev.psi x - x| < Real.sqrt x * Real.log x ^ 2 / (8 * Real.pi)

/-! ## Elementary inequalities -/

lemma log_le_div_e {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu (Real.exp_pos 1))
  rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

lemma e_gt : (2.7182818 : ℝ) < Real.exp 1 := by
  have := Real.exp_one_gt_d9; linarith

lemma log4_lt : Real.log 4 < 1.3863 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  rw [h4]; linarith

/-- `log m ≤ 2 √m / e`. -/
lemma log_le_sqrt {m : ℝ} (hm : 0 < m) : Real.log m ≤ 2 * Real.sqrt m / Real.exp 1 := by
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have h := log_le_div_e hs
  rw [Real.log_sqrt hm.le] at h
  have : Real.log m = 2 * (Real.log m / 2) := by ring
  rw [this]
  calc 2 * (Real.log m / 2) ≤ 2 * (Real.sqrt m / Real.exp 1) := by linarith
    _ = 2 * Real.sqrt m / Real.exp 1 := by ring

/-- `(log m)² ≤ 16 √m / e²` for `m ≥ 1`. -/
lemma log_sq_le {m : ℝ} (hm : 1 ≤ m) :
    Real.log m ^ 2 ≤ 16 * Real.sqrt m / Real.exp 1 ^ 2 := by
  have hm0 : 0 < m := by linarith
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  have hss : 0 < Real.sqrt (Real.sqrt m) := Real.sqrt_pos.2 hs
  have h := log_le_div_e hss
  rw [Real.log_sqrt hs.le, Real.log_sqrt hm0.le] at h
  have hl0 : 0 ≤ Real.log m := Real.log_nonneg hm
  have hlog : Real.log m ≤ 4 * Real.sqrt (Real.sqrt m) / Real.exp 1 := by
    have : Real.log m = 4 * (Real.log m / 2 / 2) := by ring
    rw [this]
    calc 4 * (Real.log m / 2 / 2) ≤ 4 * (Real.sqrt (Real.sqrt m) / Real.exp 1) := by linarith
      _ = 4 * Real.sqrt (Real.sqrt m) / Real.exp 1 := by ring
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  calc Real.log m ^ 2 ≤ (4 * Real.sqrt (Real.sqrt m) / Real.exp 1) ^ 2 :=
        pow_le_pow_left₀ hl0 hlog 2
    _ = 16 * (Real.sqrt (Real.sqrt m)) ^ 2 / Real.exp 1 ^ 2 := by ring
    _ = 16 * Real.sqrt m / Real.exp 1 ^ 2 := by rw [Real.sq_sqrt hs.le]

/-- Schoenfeld's error at a cube: `E(k³) ≤ 0.777 k²` for `k ≥ 1`. -/
lemma E_cube_le {k : ℝ} (hk : 1 ≤ k) :
    Real.sqrt (k ^ 3) * Real.log (k ^ 3) ^ 2 / (8 * Real.pi) ≤ 0.777 * k ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hs : 0 < Real.sqrt k := Real.sqrt_pos.2 hk0
  have hsq : Real.sqrt (k ^ 3) = k * Real.sqrt k := by
    rw [show k ^ 3 = k ^ 2 * k by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hk0.le]
  have hlog : Real.log (k ^ 3) = 3 * Real.log k := by rw [Real.log_pow]; norm_num
  rw [hsq, hlog]
  have hl := log_sq_le hk
  have he := e_gt
  have hpi := Real.pi_gt_d4
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hss : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk0.le
  -- (3 log k)^2 = 9 (log k)^2 ≤ 144 √k / e²
  have h1 : k * Real.sqrt k * (3 * Real.log k) ^ 2 ≤ k * Real.sqrt k * (144 * Real.sqrt k / Real.exp 1 ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have e1 : (3 * Real.log k) ^ 2 = 9 * Real.log k ^ 2 := by ring
    have e2 : 144 * Real.sqrt k / Real.exp 1 ^ 2 = 9 * (16 * Real.sqrt k / Real.exp 1 ^ 2) := by ring
    rw [e1, e2]; linarith
  have h2 : k * Real.sqrt k * (144 * Real.sqrt k / Real.exp 1 ^ 2) = 144 * k ^ 2 / Real.exp 1 ^ 2 := by
    field_simp
    nlinarith [hss]
  rw [div_le_iff₀ (by positivity)]
  calc k * Real.sqrt k * (3 * Real.log k) ^ 2 ≤ 144 * k ^ 2 / Real.exp 1 ^ 2 := h1.trans h2.le
    _ ≤ 0.777 * k ^ 2 * (8 * Real.pi) := by
      rw [div_le_iff₀ (by positivity)]
      have he2 : (7.389 : ℝ) < Real.exp 1 ^ 2 := by nlinarith
      have hk2 : 0 ≤ k ^ 2 := by positivity
      have h8 : (25.132 : ℝ) < 8 * Real.pi := by linarith
      have hprod : (25.132 : ℝ) * 7.389 < (8 * Real.pi) * Real.exp 1 ^ 2 :=
        mul_lt_mul'' h8 he2 (by norm_num) (by norm_num)
      have hc : (144 : ℝ) ≤ 0.777 * ((8 * Real.pi) * Real.exp 1 ^ 2) := by nlinarith
      have : 0.777 * k ^ 2 * (8 * Real.pi) * Real.exp 1 ^ 2
          = (0.777 * ((8 * Real.pi) * Real.exp 1 ^ 2)) * k ^ 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hc hk2

/-- `ψ(m) ≤ 2.86 m` for `m ≥ 1`. -/
lemma psi_le_lin {m : ℝ} (hm : 1 ≤ m) : ψ m ≤ 2.86 * m := by
  have hm0 : 0 < m := by linarith
  have h := Chebyshev.psi_le hm
  have hl := log_le_sqrt hm0
  have he := e_gt
  have h4 := log4_lt
  have hs : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  have hss : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm0.le
  have h2 : 2 * Real.sqrt m * Real.log m ≤ 2 * Real.sqrt m * (2 * Real.sqrt m / Real.exp 1) :=
    mul_le_mul_of_nonneg_left hl (by positivity)
  have h3 : 2 * Real.sqrt m * (2 * Real.sqrt m / Real.exp 1) = 4 * m / Real.exp 1 := by
    field_simp; nlinarith [hss]
  have h5 : 4 * m / Real.exp 1 ≤ 1.4716 * m := by
    rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
  nlinarith

/-- `ψ(√(m³)) ≤ 1.3863 m √m + 4.42 m` for `m ≥ 1`. -/
lemma psi_sqrt_cube_le {m : ℝ} (hm : 1 ≤ m) :
    ψ (Real.sqrt (m ^ 3)) ≤ 1.3863 * (m * Real.sqrt m) + 4.42 * m := by
  have hm0 : 0 < m := by linarith
  have hsq : Real.sqrt (m ^ 3) = m * Real.sqrt m := by
    rw [show m ^ 3 = m ^ 2 * m by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hm0.le]
  rw [hsq]
  have hs1 : 1 ≤ Real.sqrt m := by rw [Real.le_sqrt (by norm_num) hm0.le]; linarith
  have ht : 1 ≤ m * Real.sqrt m := by nlinarith
  have h := Chebyshev.psi_le ht
  have h4 := log4_lt
  have he := e_gt
  -- log (m √m) = (3/2) log m ≤ (3/2) * 4 ⁴√m / e ; √(m√m) * ⁴√m = m
  have hlogt : Real.log (m * Real.sqrt m) = 3 / 2 * Real.log m := by
    rw [Real.log_mul hm0.ne' (by positivity), Real.log_sqrt hm0.le]; ring
  set q := Real.sqrt (Real.sqrt m) with hq
  have hs0 : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
  have hq0 : 0 < q := Real.sqrt_pos.2 hs0
  have hqq : q * q = Real.sqrt m := Real.mul_self_sqrt hs0.le
  have hss : Real.sqrt m * Real.sqrt m = m := Real.mul_self_sqrt hm0.le
  have hlq : Real.log m ≤ 4 * q / Real.exp 1 := by
    have h0 := log_le_div_e hq0
    rw [hq, Real.log_sqrt hs0.le, Real.log_sqrt hm0.le] at h0
    rw [← hq] at h0
    have : 4 * q / Real.exp 1 = 4 * (q / Real.exp 1) := by ring
    rw [this]; linarith
  have hroot : Real.sqrt (m * Real.sqrt m) = Real.sqrt m * q := by
    rw [Real.sqrt_mul hm0.le, hq]
  have hterm : 2 * Real.sqrt (m * Real.sqrt m) * Real.log (m * Real.sqrt m) ≤ 4.42 * m := by
    rw [hroot, hlogt]
    have hstep : 2 * (Real.sqrt m * q) * (3 / 2 * Real.log m)
        ≤ 2 * (Real.sqrt m * q) * (3 / 2 * (4 * q / Real.exp 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have heq : 2 * (Real.sqrt m * q) * (3 / 2 * (4 * q / Real.exp 1)) = 12 * m / Real.exp 1 := by
      field_simp
      nlinarith [hqq, hss]
    have hfin : 12 * m / Real.exp 1 ≤ 4.42 * m := by
      rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
    linarith
  have hlin : Real.log 4 * (m * Real.sqrt m) ≤ 1.3863 * (m * Real.sqrt m) :=
    mul_le_mul_of_nonneg_right h4.le (by positivity)
  linarith

/-! ## Primes in an interval and θ -/

lemma theta_eq_of_no_prime {a b : ℕ} (hab : a ≤ b) (h : ∀ p, p.Prime → a < p → p ≤ b → False) :
    θ (b : ℝ) = θ (a : ℝ) := by
  simp only [Chebyshev.theta, Nat.floor_natCast, Finset.sum_filter]
  rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hab]
  have : ∑ x ∈ Finset.Ioc a b, (if x.Prime then Real.log x else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro p hp
    rw [if_neg]
    intro hpp
    exact h p hpp (Finset.mem_Ioc.1 hp).1 (Finset.mem_Ioc.1 hp).2
  rw [this, add_zero]

/-! ## The main argument -/

set_option maxHeartbeats 1000000 in
theorem prime_between_cubes_large (hS : SchoenfeldBound) (n : ℕ) (hn : 15 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p < (n + 1) ^ 3 := by
  by_contra hcon
  push Not at hcon
  have hnoprime : ∀ p, p.Prime → n ^ 3 < p → p ≤ (n + 1) ^ 3 → False := by
    intro p hp h1 h2
    have h3 := hcon p hp h1
    have hpe : p = (n + 1) ^ 3 := le_antisymm h2 h3
    rw [hpe] at hp
    exact Nat.Prime.not_prime_pow (by norm_num) hp
  have hθ := theta_eq_of_no_prime (a := n ^ 3) (b := (n + 1) ^ 3)
    (Nat.pow_le_pow_left (by omega) 3) hnoprime
  push_cast at hθ
  set m : ℝ := (n : ℝ) + 1 with hm
  have hn1 : (15 : ℝ) ≤ n := by exact_mod_cast hn
  have hm16 : (16 : ℝ) ≤ m := by rw [hm]; linarith
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  set X : ℝ := (n : ℝ) ^ 3 with hX
  set Y : ℝ := m ^ 3 with hY
  have hX73 : (73.2 : ℝ) ≤ X := by
    have := pow_le_pow_left₀ (by norm_num) hn1 3
    rw [hX]; norm_num at this ⊢; linarith
  have hY73 : (73.2 : ℝ) ≤ Y := by
    have := pow_le_pow_left₀ (by norm_num) hm16 3
    rw [hY]; norm_num at this ⊢; linarith
  -- Schoenfeld at X and Y
  have hSX := abs_lt.1 (hS X hX73)
  have hSY := abs_lt.1 (hS Y hY73)
  have hEX := E_cube_le (k := (n : ℝ)) (by linarith)
  have hEY := E_cube_le (k := m) hm1
  rw [← hX] at hEX
  rw [← hY] at hEY
  -- ψ(Y) − θ(Y) ≤ ψ(√Y) + ψ(m) + ψ(Y^(1/5))
  have hdiff := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi Y
  have hY0 : 0 ≤ Y := by positivity
  have hY1 : 1 ≤ Y := by rw [hY]; nlinarith
  have h2 : Y ^ ((2 : ℝ)⁻¹) = Real.sqrt Y := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have h3 : Y ^ ((3 : ℝ)⁻¹) = m := by
    rw [hY]; exact_mod_cast Real.pow_rpow_inv_natCast hm0.le (n := 3) (by norm_num)
  have h5 : ψ (Y ^ ((5 : ℝ)⁻¹)) ≤ ψ m := by
    apply Chebyshev.psi_mono
    rw [← h3]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  rw [h2, h3] at hdiff
  have hψs := psi_sqrt_cube_le hm1
  rw [← hY] at hψs
  have hψm := psi_le_lin hm1
  have hθψ := Chebyshev.theta_le_psi X
  -- combine
  have hkey : Y - X - (Real.sqrt X * Real.log X ^ 2 / (8 * Real.pi))
      - (Real.sqrt Y * Real.log Y ^ 2 / (8 * Real.pi))
      < 1.3863 * (m * Real.sqrt m) + 4.42 * m + 2.86 * m + 2.86 * m := by
    linarith
  have hYX : Y - X = 3 * m ^ 2 - 3 * m + 1 := by rw [hY, hX, hm]; ring
  have hnm : (n : ℝ) ^ 2 ≤ m ^ 2 := by rw [hm]; nlinarith
  set s := Real.sqrt m with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg m
  have hss : s * s = m := Real.mul_self_sqrt hm0.le
  have hs4 : 4 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) hm0.le]; linarith
  have h4s : 4 * s ≤ m := by nlinarith
  have hms : m * s ≤ m ^ 2 / 4 := by nlinarith
  have hm2 : 16 * m ≤ m ^ 2 := by nlinarith
  linarith [hEX, hEY, hkey, hYX, hnm, hms, hm2]

/-- The small cases `1 ≤ n ≤ 14`. -/
theorem prime_between_cubes_small (n : ℕ) (hn1 : 1 ≤ n) (hn : n < 15) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p < (n + 1) ^ 3 := by
  interval_cases n
  · exact ⟨2, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2749, by norm_num, by norm_num, by norm_num⟩

/-- **A prime between consecutive cubes** (from Schoenfeld's bound, i.e. from RH). -/
theorem prime_between_cubes (hS : SchoenfeldBound) (n : ℕ) (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ 3 < p ∧ p < (n + 1) ^ 3 := by
  rcases lt_or_ge n 15 with h | h
  · exact prime_between_cubes_small n hn h
  · exact prime_between_cubes_large hS n h

/-! ## General short intervals and consecutive `k`-th powers -/

lemma no_prime_theta {X Y : ℝ} (hXY : X ≤ Y) (hX0 : 0 ≤ X)
    (h : ∀ p : ℕ, p.Prime → X < p → (p : ℝ) ≤ Y → False) : θ Y = θ X := by
  rw [Chebyshev.theta_eq_theta_coe_floor Y, Chebyshev.theta_eq_theta_coe_floor X]
  apply theta_eq_of_no_prime (Nat.floor_le_floor hXY)
  intro p hp h1 h2
  exact h p hp ((Nat.floor_lt hX0).1 h1) ((Nat.le_floor_iff (by linarith)).1 h2)

set_option maxHeartbeats 1000000 in
/-- **Primes in short intervals** (from Schoenfeld's bound): a prime in `(t³, t³ + 3t²]` for `t ≥ 16`. -/
theorem prime_short_interval_large (hS : SchoenfeldBound) (t : ℝ) (ht : 16 ≤ t) :
    ∃ p : ℕ, p.Prime ∧ t ^ 3 < p ∧ (p : ℝ) ≤ t ^ 3 + 3 * t ^ 2 := by
  by_contra hcon
  push Not at hcon
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  set X : ℝ := t ^ 3 with hX
  set Y : ℝ := t ^ 3 + 3 * t ^ 2 with hY
  have hX0 : 0 ≤ X := by positivity
  have hXY : X ≤ Y := by rw [hX, hY]; nlinarith
  have hθ : θ Y = θ X := no_prime_theta hXY hX0 (fun p hp h1 h2 => by
    have := hcon p hp h1; linarith)
  have hY0 : 0 ≤ Y := by linarith
  set m : ℝ := Y ^ ((3 : ℝ)⁻¹) with hmdef
  have hm0 : 0 ≤ m := Real.rpow_nonneg hY0 _
  have hmY : m ^ 3 = Y := by
    rw [hmdef]; exact_mod_cast Real.rpow_inv_natCast_pow hY0 (n := 3) (by norm_num)
  have htm : t ≤ m := by
    have : t ^ 3 ≤ m ^ 3 := by rw [hmY]; linarith
    exact (pow_le_pow_iff_left₀ ht0 hm0 (by norm_num)).1 this
  have hmt : m ≤ t + 1 := by
    have : m ^ 3 ≤ (t + 1) ^ 3 := by rw [hmY, hY]; nlinarith
    exact (pow_le_pow_iff_left₀ hm0 (by linarith) (by norm_num)).1 this
  have hm16 : 16 ≤ m := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hX73 : (73.2 : ℝ) ≤ X := by
    have := pow_le_pow_left₀ (by norm_num) ht 3
    rw [hX]; norm_num at this ⊢; linarith
  have hY73 : (73.2 : ℝ) ≤ Y := by linarith
  have hSX := abs_lt.1 (hS X hX73)
  have hSY := abs_lt.1 (hS Y hY73)
  have hEX := E_cube_le ht1
  have hEY := E_cube_le hm1
  rw [← hX] at hEX
  rw [hmY] at hEY
  have hdiff := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi Y
  have hY1 : 1 ≤ Y := by linarith
  have h2 : Y ^ ((2 : ℝ)⁻¹) = Real.sqrt Y := by
    rw [Real.sqrt_eq_rpow]; norm_num
  have h3 : Y ^ ((3 : ℝ)⁻¹) = m := rfl
  have h5 : ψ (Y ^ ((5 : ℝ)⁻¹)) ≤ ψ m := by
    apply Chebyshev.psi_mono
    rw [← h3]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  rw [h2, h3] at hdiff
  have hψs := psi_sqrt_cube_le hm1
  rw [hmY] at hψs
  have hψm := psi_le_lin hm1
  have hθψ := Chebyshev.theta_le_psi X
  have hkey : Y - X - (Real.sqrt X * Real.log X ^ 2 / (8 * Real.pi))
      - (Real.sqrt Y * Real.log Y ^ 2 / (8 * Real.pi))
      < 1.3863 * (m * Real.sqrt m) + 4.42 * m + 2.86 * m + 2.86 * m := by
    linarith
  have hYX : Y - X = 3 * t ^ 2 := by rw [hY, hX]; ring
  set s := Real.sqrt m with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg m
  have hss : s * s = m := Real.mul_self_sqrt hm0
  have hs4 : 4 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) hm0]; linarith
  have h4s : 4 * s ≤ m := by nlinarith
  have hms : m * s ≤ m ^ 2 / 4 := by nlinarith
  have hm2 : m ^ 2 ≤ (t + 1) ^ 2 := by nlinarith
  have ht2 : 16 * t ≤ t ^ 2 := by nlinarith
  linarith [hEX, hEY, hkey, hYX, hms, hm2, ht2]

/-- `n^(j+1) + (j+1) n^j ≤ (n+1)^(j+1)` (Bernoulli). -/
lemma bernoulli_nat (n : ℕ) : ∀ j : ℕ, n ^ (j + 1) + (j + 1) * n ^ j ≤ (n + 1) ^ (j + 1) := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have e1 : (n + 1) ^ (j + 1 + 1) = (n + 1) ^ (j + 1) * (n + 1) := pow_succ _ _
    have e2 : n ^ (j + 1 + 1) = n ^ (j + 1) * n := pow_succ _ _
    have e3 : n ^ (j + 1) = n ^ j * n := pow_succ _ _
    rw [e1, e2]
    nlinarith [ih, e3, Nat.zero_le (n ^ j), Nat.zero_le n]

/-- Small cases `2 ≤ n`, `n^k < 4096`. -/
lemma small_powers (k n : ℕ) (hk : 3 ≤ k) (hn : 2 ≤ n) (hsmall : n ^ k < 4096) :
    ∃ p : ℕ, p.Prime ∧ n ^ k < p ∧ p < (n + 1) ^ k := by
  have hk12 : k < 12 := by
    by_contra h
    push Not at h
    have : 2 ^ 12 ≤ n ^ k := (Nat.pow_le_pow_left hn 12).trans (Nat.pow_le_pow_right (by omega) h)
    omega
  have hn16 : n < 16 := by
    by_contra h
    push Not at h
    have : 16 ^ 3 ≤ n ^ k := (Nat.pow_le_pow_left h 3).trans (Nat.pow_le_pow_right (by omega) hk)
    omega
  interval_cases k <;> interval_cases n
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨127, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨223, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨347, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1009, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1361, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1733, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2749, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3389, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨83, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨631, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1297, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2411, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · exact ⟨37, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨251, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1031, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨3137, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · exact ⟨67, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨733, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · exact ⟨131, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2203, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · exact ⟨257, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · exact ⟨521, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · exact ⟨1031, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · exact ⟨2053, by norm_num, by norm_num, by norm_num⟩
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall
  · norm_num at hsmall

set_option maxHeartbeats 1000000 in
/-- **A prime between consecutive `k`-th powers, for every `k ≥ 3`** (from Schoenfeld's bound, i.e. RH). -/
theorem prime_between_powers (hS : SchoenfeldBound) (k n : ℕ) (hk : 3 ≤ k) (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n ^ k < p ∧ p < (n + 1) ^ k := by
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · -- n = 1: the prime 2
    obtain rfl : n = 1 := by omega
    refine ⟨2, Nat.prime_two, by simp, ?_⟩
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    simp only [Nat.reduceAdd]; omega
  rcases Nat.lt_or_ge (n ^ k) 4096 with hs | hl
  · exact small_powers k n hk h2 hs
  -- large: t = n^(k/3) ≥ 16
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set t : ℝ := (n : ℝ) ^ ((k : ℝ) / 3) with htdef
  have ht0 : 0 ≤ t := Real.rpow_nonneg hn0 _
  have ht3 : t ^ 3 = (n : ℝ) ^ k := by
    rw [htdef, ← Real.rpow_mul_natCast hn0, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have ht16 : 16 ≤ t := by
    have : (16 : ℝ) ^ 3 ≤ t ^ 3 := by
      rw [ht3]; have : ((4096 : ℕ) : ℝ) ≤ ((n ^ k : ℕ) : ℝ) := by exact_mod_cast hl
      push_cast at this; norm_num; linarith
    exact (pow_le_pow_iff_left₀ (by norm_num) ht0 (by norm_num)).1 this
  obtain ⟨p, hp, hp1, hp2⟩ := prime_short_interval_large hS t ht16
  rw [ht3] at hp1 hp2
  refine ⟨p, hp, by exact_mod_cast hp1, ?_⟩
  -- 3 t² ≤ 3 n^(k-1) ≤ k n^(k-1) ≤ (n+1)^k - n^k
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hb := bernoulli_nat n j
  have hb' : ((n : ℝ) ^ (j + 1) + (j + 1) * (n : ℝ) ^ j) ≤ ((n : ℝ) + 1) ^ (j + 1) := by
    exact_mod_cast hb
  have ht2 : t ^ 2 ≤ (n : ℝ) ^ j := by
    rw [htdef, ← Real.rpow_mul_natCast hn0, ← Real.rpow_natCast (n : ℝ) j]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    push_cast
    have : (3 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hk
    linarith
  have hj3 : (3 : ℝ) ≤ (j : ℝ) + 1 := by exact_mod_cast hk
  have hnj : (0 : ℝ) ≤ (n : ℝ) ^ j := by positivity
  have hle : (p : ℝ) ≤ ((n : ℝ) + 1) ^ (j + 1) := by nlinarith
  have hne : p ≠ (n + 1) ^ (j + 1) := by
    rintro rfl
    exact Nat.Prime.not_prime_pow (by omega) hp
  have hle' : p ≤ (n + 1) ^ (j + 1) := by exact_mod_cast hle
  omega

end PrimeCubes
