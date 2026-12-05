import FordLuca.Reduce

/-!
# The numerical criterion `G(a, d, v) < 1/2` with `v = p^{1/8}`

`G(a,d,v) = A₁/v^{4d} + B₁/v^{4d−1} + A₂/v^{4a+3} + A₃/v^{4a+11−8d} + A₄/v^{8(a+d)} + B₄/v^{8(a+d)−1}` with
`A₁ = 8.06`, `B₁ = 3.924(a+1)`, `A₂ = 70.632(2a+d)`, `A₃ = 282.528(2a+d)`, `A₄ = 15.87`,
`B₄ = 8.829(2a+d) + 11.772(a+1)`. Each term decreases in `v`; `G(a,d,p^{1/8}) < 1/2` implies the clean inequality.
-/

open Real

namespace FordLuca

/-- The criterion function. -/
noncomputable def G (a d : ℕ) (v : ℝ) : ℝ :=
  8.06 / v ^ (4 * d) + (4 / 3 * 2.9431) * (a + 1) / v ^ (4 * d - 1)
    + (24 * 2.9431) * (2 * a + d) / v ^ (4 * a + 3)
    + (96 * 2.9431) * (2 * a + d) / v ^ (4 * a + 11 - 8 * d) + 15.87 / v ^ (8 * (a + d))
    + ((3 * 2.9431) * (2 * a + d) + (4 * 2.9431) * (a + 1)) / v ^ (8 * (a + d) - 1)

lemma div_pow_antitone {α v v0 : ℝ} {n : ℕ} (hα : 0 ≤ α) (hv0 : 0 < v0) (hv : v0 ≤ v) :
    α / v ^ n ≤ α / v0 ^ n :=
  div_le_div_of_nonneg_left hα (pow_pos hv0 n) (pow_le_pow_left₀ hv0.le hv n)

lemma G_antitone {a d : ℕ} {v v0 : ℝ} (hv0 : 0 < v0) (hv : v0 ≤ v) : G a d v ≤ G a d v0 := by
  unfold G
  have h1 := div_pow_antitone (α := 8.06) (n := 4 * d) (by norm_num) hv0 hv
  have h2 := div_pow_antitone (α := (4 / 3 * 2.9431) * ((a : ℝ) + 1)) (n := 4 * d - 1) (by positivity) hv0 hv
  have h3 := div_pow_antitone (α := (24 * 2.9431) * (2 * (a : ℝ) + d)) (n := 4 * a + 3) (by positivity) hv0 hv
  have h4 := div_pow_antitone (α := (96 * 2.9431) * (2 * (a : ℝ) + d)) (n := 4 * a + 11 - 8 * d)
    (by positivity) hv0 hv
  have h5 := div_pow_antitone (α := 15.87) (n := 8 * (a + d)) (by norm_num) hv0 hv
  have h6 := div_pow_antitone (α := (3 * 2.9431) * (2 * (a : ℝ) + d) + (4 * 2.9431) * ((a : ℝ) + 1))
    (n := 8 * (a + d) - 1) (by positivity) hv0 hv
  linarith

set_option maxHeartbeats 1000000 in
/-- `G(a, d, p^{1/8}) < 1/2` implies the clean inequality of `conj2_of_clean`. -/
theorem clean_of_G {p a d : ℕ} (hp : 2 ≤ p) (ha : 1 ≤ a) (hd : 1 ≤ d) (hd8 : 8 * d + 1 ≤ 4 * a + 11)
    (hG : G a d ((p : ℝ) ^ ((1 : ℝ) / 8)) < 1 / 2) :
    √((p ^ (2 * a + d) : ℕ) : ℝ) / 10 + 9.2 + 3 * Real.log ((p ^ (2 * a + d) : ℕ) : ℝ)
        + (4 / 3) * (√((p ^ (2 * a + d) : ℕ) : ℝ) + 3) * ((a + 1) * Real.log p + 5 / 3)
        + 5.73 * √((p ^ (2 * a + d) : ℕ) : ℝ)
        + Real.log ((p ^ (2 * a + d) : ℕ) : ℝ) *
          (24 * (p : ℝ) ^ (a + d) / √((p : ℝ) ^ (a + 1)) +
            96 * ((p : ℝ) ^ (a + d)) ^ 2 / ((p : ℝ) ^ (a + 1) * √((p : ℝ) ^ (a + 1))))
        < (p : ℝ) ^ (a + d) / 2 := by
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set v := (p : ℝ) ^ ((1 : ℝ) / 8) with hv
  have hv0 : 0 < v := by positivity
  have hv1 : 1 ≤ v := Real.one_le_rpow (by linarith) (by norm_num)
  have hv8 : v ^ 8 = (p : ℝ) := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hpow : ∀ n : ℕ, (p : ℝ) ^ n = v ^ (8 * n) := fun n => by rw [← hv8, ← pow_mul]
  have hsqrt : ∀ n : ℕ, √((p : ℝ) ^ n) = v ^ (4 * n) := fun n => by
    rw [hpow, show v ^ (8 * n) = (v ^ (4 * n)) ^ 2 by rw [← pow_mul]; ring_nf, Real.sqrt_sq (by positivity)]
  -- log p ≤ 2.9431 v
  have he := PrimeCubes.e_gt
  have hlogv : Real.log v ≤ v / Real.exp 1 := PrimeCubes.log_le_div_e hv0
  have hu : Real.log p ≤ 2.9431 * v := by
    rw [← hv8, Real.log_pow]
    have : v / Real.exp 1 ≤ 0.36788 * v := by rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
    push_cast; nlinarith
  have hu0 : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  -- rewrite all quantities in `v`
  have hx : ((p ^ (2 * a + d) : ℕ) : ℝ) = v ^ (8 * (2 * a + d)) := by push_cast; exact hpow _
  have hsx : √((p ^ (2 * a + d) : ℕ) : ℝ) = v ^ (4 * (2 * a + d)) := by push_cast; exact hsqrt _
  have hL : Real.log ((p ^ (2 * a + d) : ℕ) : ℝ) = (2 * a + d) * Real.log p := by
    push_cast; rw [Real.log_pow]; push_cast; ring
  rw [hsx, hL, hsqrt, hpow, hpow]
  set u := Real.log (p : ℝ)
  set T := v ^ (8 * (a + d)) with hT
  have hT0 : 0 < T := by positivity
  -- divide by T
  have hk1 : v ^ (4 * (2 * a + d)) = T / v ^ (4 * d) := by
    rw [hT, eq_div_iff (by positivity), ← pow_add]; congr 1; ring
  have hk2 : 24 * T / v ^ (4 * (a + 1)) * 1 = 24 * T / v ^ (4 * (a + 1)) := by ring
  have hk3 : 96 * T ^ 2 / (v ^ (8 * (a + 1)) * v ^ (4 * (a + 1))) = 96 * T / v ^ (4 * a + 12 - 8 * d) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]
    have hexp : 8 * (a + d) + (4 * a + 12 - 8 * d) = 8 * (a + 1) + 4 * (a + 1) := by omega
    have key : T ^ 2 * v ^ (4 * a + 12 - 8 * d) = T * (v ^ (8 * (a + 1)) * v ^ (4 * (a + 1))) := by
      calc T ^ 2 * v ^ (4 * a + 12 - 8 * d) = T * (T * v ^ (4 * a + 12 - 8 * d)) := by ring
        _ = T * v ^ (8 * (a + d) + (4 * a + 12 - 8 * d)) := by rw [hT, pow_add]
        _ = T * (v ^ (8 * (a + 1)) * v ^ (4 * (a + 1))) := by rw [hexp, pow_add]
    linear_combination 96 * key
  rw [hk3, hk1]
  unfold G at hG
  set D := v ^ (4 * d) with hD
  have hD0 : 0 < D := by positivity
  set c := ((a : ℝ) + 1) * u + 5 / 3 with hc
  have hcle : c ≤ ((a : ℝ) + 1) * 2.9431 * v + 5 / 3 := by rw [hc]; nlinarith
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  set L' := ((2 : ℝ) * a + d) * u with hL'
  have hLle : L' ≤ ((2 : ℝ) * a + d) * 2.9431 * v := by rw [hL']; nlinarith
  have hL0 : 0 ≤ L' := by rw [hL']; positivity
  have hTD : 0 ≤ T / D := by positivity
  -- `v / v^n = 1 / v^(n-1)`
  have hshift : ∀ n : ℕ, 1 ≤ n → v / v ^ n = 1 / v ^ (n - 1) := fun n hn => by
    rw [div_eq_div_iff (by positivity) (by positivity), one_mul, ← pow_succ']; congr 1; omega
  -- piece 1
  have p1 : T / D / 10 + 5.73 * (T / D) + 4 / 3 * (T / D + 3) * c ≤
      T * (8.06 / D + (4 / 3 * 2.9431) * (a + 1) / v ^ (4 * d - 1)) + 4 * c := by
    have h1 : 4 / 3 * (T / D) * c ≤ 4 / 3 * (T / D) * (((a : ℝ) + 1) * 2.9431 * v + 5 / 3) :=
      mul_le_mul_of_nonneg_left hcle (by positivity)
    have h2 : 4 / 3 * (T / D) * (((a : ℝ) + 1) * 2.9431 * v) = T * ((4 / 3 * 2.9431) * (a + 1) / v ^ (4 * d - 1)) := by
      have := hshift (4 * d) (by omega)
      rw [hD]
      calc 4 / 3 * (T / v ^ (4 * d)) * (((a : ℝ) + 1) * 2.9431 * v)
          = T * ((4 / 3 * 2.9431) * (a + 1)) * (v / v ^ (4 * d)) := by ring
        _ = T * ((4 / 3 * 2.9431) * (a + 1)) * (1 / v ^ (4 * d - 1)) := by rw [this]
        _ = T * ((4 / 3 * 2.9431) * (a + 1) / v ^ (4 * d - 1)) := by ring
    have h3 : T * (8.06 / D) = 8.06 * (T / D) := by ring
    nlinarith
  -- piece 2 (the `24 T / √Y` term)
  have p2 : L' * (24 * T / v ^ (4 * (a + 1))) ≤ T * ((24 * 2.9431) * (2 * a + d) / v ^ (4 * a + 3)) := by
    have hW : 0 ≤ 24 * T / v ^ (4 * (a + 1)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hLle hW
    have hs := hshift (4 * (a + 1)) (by omega)
    have e : ((2 : ℝ) * a + d) * 2.9431 * v * (24 * T / v ^ (4 * (a + 1))) =
        T * ((24 * 2.9431) * (2 * a + d) / v ^ (4 * a + 3)) := by
      have : 4 * (a + 1) - 1 = 4 * a + 3 := by omega
      calc ((2 : ℝ) * a + d) * 2.9431 * v * (24 * T / v ^ (4 * (a + 1)))
          = T * ((24 * 2.9431) * (2 * a + d)) * (v / v ^ (4 * (a + 1))) := by ring
        _ = T * ((24 * 2.9431) * (2 * a + d)) * (1 / v ^ (4 * a + 3)) := by rw [hs, this]
        _ = T * ((24 * 2.9431) * (2 * a + d) / v ^ (4 * a + 3)) := by ring
    linarith
  -- piece 3 (the `96 T² / Y^{3/2}` term)
  have p3 : L' * (96 * T / v ^ (4 * a + 12 - 8 * d)) ≤ T * ((96 * 2.9431) * (2 * a + d) / v ^ (4 * a + 11 - 8 * d)) := by
    have hW : 0 ≤ 96 * T / v ^ (4 * a + 12 - 8 * d) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hLle hW
    have hs := hshift (4 * a + 12 - 8 * d) (by omega)
    have e : ((2 : ℝ) * a + d) * 2.9431 * v * (96 * T / v ^ (4 * a + 12 - 8 * d)) =
        T * ((96 * 2.9431) * (2 * a + d) / v ^ (4 * a + 11 - 8 * d)) := by
      have : 4 * a + 12 - 8 * d - 1 = 4 * a + 11 - 8 * d := by omega
      calc ((2 : ℝ) * a + d) * 2.9431 * v * (96 * T / v ^ (4 * a + 12 - 8 * d))
          = T * ((96 * 2.9431) * (2 * a + d)) * (v / v ^ (4 * a + 12 - 8 * d)) := by ring
        _ = T * ((96 * 2.9431) * (2 * a + d)) * (1 / v ^ (4 * a + 11 - 8 * d)) := by rw [hs, this]
        _ = T * ((96 * 2.9431) * (2 * a + d) / v ^ (4 * a + 11 - 8 * d)) := by ring
    linarith
  -- piece 4 (constants and lone logs)
  have p4 : 9.2 + 3 * L' + 4 * c ≤ T * (15.87 / v ^ (8 * (a + d))) +
      T * (((3 * 2.9431) * (2 * a + d) + (4 * 2.9431) * (a + 1)) / v ^ (8 * (a + d) - 1)) := by
    have e1 : T * (15.87 / v ^ (8 * (a + d))) = 15.87 := by rw [hT]; field_simp
    have e2 : T * (((3 * 2.9431) * (2 * a + d) + (4 * 2.9431) * (a + 1)) / v ^ (8 * (a + d) - 1)) =
        ((3 * 2.9431) * (2 * a + d) + (4 * 2.9431) * (a + 1)) * v := by
      rw [hT]
      have hv' : v ^ (8 * (a + d)) = v ^ (8 * (a + d) - 1) * v := by rw [← pow_succ]; congr 1; omega
      rw [hv']; field_simp
    rw [e1, e2]
    nlinarith
  -- combine
  have hTG : T * (8.06 / D + (4 / 3 * 2.9431) * (a + 1) / v ^ (4 * d - 1) + (24 * 2.9431) * (2 * a + d) / v ^ (4 * a + 3)
      + (96 * 2.9431) * (2 * a + d) / v ^ (4 * a + 11 - 8 * d) + 15.87 / v ^ (8 * (a + d))
      + ((3 * 2.9431) * (2 * a + d) + (4 * 2.9431) * (a + 1)) / v ^ (8 * (a + d) - 1)) < T / 2 := by
    have := mul_lt_mul_of_pos_left hG hT0
    linarith
  have hexpand : T * (8.06 / D + (4 / 3 * 2.9431) * (a + 1) / v ^ (4 * d - 1) + (24 * 2.9431) * (2 * a + d) / v ^ (4 * a + 3)
      + (96 * 2.9431) * (2 * a + d) / v ^ (4 * a + 11 - 8 * d) + 15.87 / v ^ (8 * (a + d))
      + ((3 * 2.9431) * (2 * a + d) + (4 * 2.9431) * (a + 1)) / v ^ (8 * (a + d) - 1)) =
      T * (8.06 / D + (4 / 3 * 2.9431) * (a + 1) / v ^ (4 * d - 1)) + T * ((24 * 2.9431) * (2 * a + d) / v ^ (4 * a + 3))
      + T * ((96 * 2.9431) * (2 * a + d) / v ^ (4 * a + 11 - 8 * d)) + T * (15.87 / v ^ (8 * (a + d)))
      + T * (((3 * 2.9431) * (2 * a + d) + (4 * 2.9431) * (a + 1)) / v ^ (8 * (a + d) - 1)) := by ring
  have hlhs : T / D / 10 + 9.2 + 3 * L' + 4 / 3 * (T / D + 3) * c + 5.73 * (T / D)
      + L' * (24 * T / v ^ (4 * (a + 1)) + 96 * T / v ^ (4 * a + 12 - 8 * d)) =
      (T / D / 10 + 5.73 * (T / D) + 4 / 3 * (T / D + 3) * c) + (9.2 + 3 * L')
      + L' * (24 * T / v ^ (4 * (a + 1))) + L' * (96 * T / v ^ (4 * a + 12 - 8 * d)) := by ring
  have hgoal : T / D / 10 + 9.2 + 3 * L' + 4 / 3 * (T / D + 3) * c + 5.73 * (T / D)
      + L' * (24 * T / v ^ (4 * (a + 1)) + 96 * T / v ^ (4 * a + 12 - 8 * d)) < T / 2 := by
    rw [hlhs]; linarith
  linarith [hgoal]

end FordLuca
