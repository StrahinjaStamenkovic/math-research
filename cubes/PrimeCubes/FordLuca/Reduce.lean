import FordLuca.Assembly
import PrimeCubes.Basic

/-!
# Reducing `conj2_of_ineq`'s hypothesis to a clean real inequality

With `x = p^(2a+d)`, `T = p^(a+d) = x/pᵃ`, `Y = p^(a+1)`, `L = log x`, `u = log p`, it suffices that
`T/2 > √x/10 + 9.2 + 3L + (4/3)(√x + 3)((a+1)u + 5/3) + 5.73√x + L(24T/√Y + 96T²/Y^{3/2})`.
-/

open Real Finset

namespace FordLuca

lemma ppSum_le_sqrt {x : ℕ} (hx : 65536 ≤ x) : BachSorenson.ppSum x ≤ 5.73 * √(x : ℝ) := by
  have hxR : (65536 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  refine (BachSorenson.ppSum_le x (by omega)).trans ?_
  unfold BachSorenson.ppBound
  have h13 : (x : ℝ) ^ ((1 : ℝ) / 3) ≤ √(x : ℝ) := by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  -- `x^{1/4} log x / log 2 ≤ 2.13 √x`
  set w := (x : ℝ) ^ ((1 : ℝ) / 4) with hw
  have hw0 : 0 < w := by positivity
  have hww : w * w = √(x : ℝ) := by
    rw [hw, ← Real.rpow_add hx0, Real.sqrt_eq_rpow]; norm_num
  have hlogx : Real.log x = 4 * Real.log w := by
    rw [hw, Real.log_rpow hx0]; ring
  have he := PrimeCubes.e_gt
  have hlogw : Real.log w ≤ w / Real.exp 1 := PrimeCubes.log_le_div_e hw0
  have hl2 := Real.log_two_gt_d9
  have hratio : w * (Real.log x / Real.log 2) ≤ 2.13 * √(x : ℝ) := by
    rw [← hww, hlogx]
    have h1 : Real.log w ≤ 0.3679 * w := by
      have : w / Real.exp 1 ≤ 0.3679 * w := by rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
      linarith
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  have hlog4 := PrimeCubes.log4_lt
  have hpos : 0 ≤ √(x : ℝ) + (x : ℝ) ^ ((1 : ℝ) / 3) + w * (Real.log x / Real.log 2) := by positivity
  calc Real.log 4 * (√(x : ℝ) + (x : ℝ) ^ ((1 : ℝ) / 3) + w * (Real.log x / Real.log 2))
      ≤ 1.3863 * (√(x : ℝ) + √(x : ℝ) + 2.13 * √(x : ℝ)) :=
        mul_le_mul hlog4.le (by linarith) hpos (by norm_num)
    _ ≤ 5.73 * √(x : ℝ) := by nlinarith [Real.sqrt_nonneg (x : ℝ)]

lemma EY_le {Y : ℕ} (hY : 4 ≤ Y) : EY Y ≤ 12 / √(Y : ℝ) := by
  unfold EY
  have hYR : (4 : ℝ) ≤ Y := by exact_mod_cast hY
  have hs2 : (2 : ℝ) ≤ √(Y : ℝ) := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hYR
  have hns : √(Y : ℝ) / 2 ≤ (Nat.sqrt Y : ℝ) := by
    have h := Real.real_sqrt_le_nat_sqrt_succ (a := Y)
    push_cast at h
    linarith
  have hnpos : (0 : ℝ) < Nat.sqrt Y := by linarith
  have : 4 / (Nat.sqrt Y : ℝ) ≤ 8 / √(Y : ℝ) := by
    rw [div_le_div_iff₀ hnpos (by linarith)]; linarith
  have : 4 / √(Y : ℝ) + 8 / √(Y : ℝ) = 12 / √(Y : ℝ) := by ring
  linarith

end FordLuca

namespace FordLuca

lemma charBound_le {q x : ℕ} {B : ℝ} (hq : 1 ≤ q) (hx : 3 ≤ x) (hB : Real.log q ≤ B) :
    BachSorenson.charBound q x ≤ (√(x : ℝ) + 3) * ((2 / 3) * (B + 5 / 3)) + Real.log x + 1.6 := by
  unfold BachSorenson.charBound
  have hxR : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have h3x : 3 / (x : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hxR
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have h1 : (√(x : ℝ) + 2 + 3 / x) * ((2 / 3) * (Real.log q + 5 / 3)) ≤ (√(x : ℝ) + 3) * ((2 / 3) * (B + 5 / 3)) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  linarith

/-- The algebra of the right-hand side. -/
lemma rhs_lower {x T sx L φ1 φ2 c1 c2 Bb : ℝ} (hφ1 : 1 ≤ φ1) (hφ2 : 1 ≤ φ2) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (hc1B : c1 ≤ Bb) (hc2B : c2 ≤ Bb) (hsx : 0 ≤ sx) (hL : 0 ≤ L) (hmain : x / 2 / φ1 - x / 2 / φ2 = T / 2) :
    T / 2 - sx / 10 - 6 - L - 2 * Bb ≤
      (x / 2 - sx / 20 - 3 - 1 * L - (φ1 - 1) * c1) / φ1 - (x / 2 + sx / 20 + 3 + (φ2 - 1) * c2) / φ2 := by
  have hφ1pos : 0 < φ1 := by linarith
  have hφ2pos : 0 < φ2 := by linarith
  have e1 : (x / 2 - sx / 20 - 3 - 1 * L - (φ1 - 1) * c1) / φ1 =
      x / 2 / φ1 - (sx / 20 + 3 + L) / φ1 - ((φ1 - 1) / φ1) * c1 := by field_simp; ring
  have e2 : (x / 2 + sx / 20 + 3 + (φ2 - 1) * c2) / φ2 =
      x / 2 / φ2 + (sx / 20 + 3) / φ2 + ((φ2 - 1) / φ2) * c2 := by field_simp; ring
  rw [e1, e2]
  have f1 : (sx / 20 + 3 + L) / φ1 ≤ sx / 20 + 3 + L := div_le_self (by positivity) hφ1
  have f2 : (sx / 20 + 3) / φ2 ≤ sx / 20 + 3 := div_le_self (by positivity) hφ2
  have g1 : ((φ1 - 1) / φ1) * c1 ≤ c1 := by
    have h1 : (φ1 - 1) / φ1 ≤ 1 := by rw [div_le_one hφ1pos]; linarith
    exact mul_le_of_le_one_left hc1 h1
  have g2 : ((φ2 - 1) / φ2) * c2 ≤ c2 := by
    have h1 : (φ2 - 1) / φ2 ≤ 1 := by rw [div_le_one hφ2pos]; linarith
    exact mul_le_of_le_one_left hc2 h1
  linarith

set_option maxHeartbeats 1000000 in
/-- **Ford–Luca, Conjecture 2 for one prime power, from a clean inequality (GRH).** -/
theorem conj2_of_clean (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) {p a d : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hx : 65536 ≤ p ^ (2 * a + d))
    (hC : √((p ^ (2 * a + d) : ℕ) : ℝ) / 10 + 9.2 + 3 * Real.log ((p ^ (2 * a + d) : ℕ) : ℝ)
        + (4 / 3) * (√((p ^ (2 * a + d) : ℕ) : ℝ) + 3) * ((a + 1) * Real.log p + 5 / 3)
        + 5.73 * √((p ^ (2 * a + d) : ℕ) : ℝ)
        + Real.log ((p ^ (2 * a + d) : ℕ) : ℝ) *
          (24 * (p : ℝ) ^ (a + d) / √((p : ℝ) ^ (a + 1)) +
            96 * ((p : ℝ) ^ (a + d)) ^ 2 / ((p : ℝ) ^ (a + 1) * √((p : ℝ) ^ (a + 1))))
        < (p : ℝ) ^ (a + d) / 2) :
    ∃ q, q.Prime ∧ p ^ a ∣ q - 1 ∧ F q < p ^ (a + 1) := by
  set x := p ^ (2 * a + d) with hxdef
  have hp2 := hp.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hxR : (65536 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  set T := (p : ℝ) ^ (a + d) with hT
  set Yr := (p : ℝ) ^ (a + 1) with hYr
  set sx := √(x : ℝ) with hsx
  set L := Real.log (x : ℝ) with hL
  set u := Real.log (p : ℝ) with hu
  have hu0 : 0 ≤ u := Real.log_nonneg (by linarith)
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hsx0 : 0 ≤ sx := Real.sqrt_nonneg _
  have hT0 : 0 < T := by positivity
  have hY0 : 0 < Yr := by positivity
  have hpa0 : (0 : ℝ) < (p : ℝ) ^ a := by positivity
  -- `x / pᵃ = T`
  have hxT : (x : ℝ) / ((p ^ a : ℕ) : ℝ) = T := by
    rw [hxdef, hT]; push_cast
    rw [div_eq_iff (by positivity), ← pow_add]; congr 1; ring
  -- totients
  have hφ1 : ((p ^ a).totient : ℝ) = (p : ℝ) ^ (a - 1) * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by omega)]; push_cast [Nat.cast_sub hp.one_lt.le]; ring
  have hφ2 : ((p ^ (a + 1)).totient : ℝ) = (p : ℝ) ^ a * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by omega)]; push_cast [Nat.cast_sub hp.one_lt.le]; simp
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hφ1pos : (0 : ℝ) < ((p ^ a).totient : ℝ) := by rw [hφ1]; positivity
  have hφ2pos : (0 : ℝ) < ((p ^ (a + 1)).totient : ℝ) := by rw [hφ2]; positivity
  have hφ1ge : (1 : ℝ) ≤ ((p ^ a).totient : ℝ) := by exact_mod_cast Nat.totient_pos.2 (pow_pos hp.pos a)
  have hφ2ge : (1 : ℝ) ≤ ((p ^ (a + 1)).totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (pow_pos hp.pos (a + 1))
  have hmain : (x : ℝ) / 2 / ((p ^ a).totient : ℝ) - (x : ℝ) / 2 / ((p ^ (a + 1)).totient : ℝ) = T / 2 := by
    rw [hφ1, hφ2]
    have hx' : (x : ℝ) = T * (p : ℝ) ^ a := by rw [← hxT]; push_cast; field_simp
    rw [hx']
    have hpa : (p : ℝ) ^ a = (p : ℝ) ^ (a - 1) * p := by rw [← pow_succ]; congr 1; omega
    rw [hpa]
    field_simp
  -- charBound estimates
  have hB1 := charBound_le (q := p ^ a) (x := x) (B := (a + 1) * u) (Nat.one_le_pow _ _ hp.pos) (by omega)
    (by rw [Nat.cast_pow, Real.log_pow]; push_cast; nlinarith)
  have hB2 := charBound_le (q := p ^ (a + 1)) (x := x) (B := (a + 1) * u) (Nat.one_le_pow _ _ hp.pos) (by omega)
    (by rw [Nat.cast_pow, Real.log_pow]; push_cast; nlinarith)
  set Bb := (sx + 3) * ((2 / 3) * ((a + 1) * u + 5 / 3)) + L + 1.6 with hBb
  have hcb1 := BachSorenson.charBound_nonneg (p ^ a) x (Nat.one_le_pow _ _ hp.pos) (by omega)
  have hcb2 := BachSorenson.charBound_nonneg (p ^ (a + 1)) x (Nat.one_le_pow _ _ hp.pos) (by omega)
  have hω : ((p ^ a).primeFactors.card : ℝ) = 1 := by
    rw [Nat.primeFactors_prime_pow (by omega) hp, card_singleton]; norm_num
  -- RHS lower bound
  have hRHS : T / 2 - sx / 10 - 6 - L - 2 * Bb ≤
      ((x : ℝ) / 2 - sx / 20 - 3 - (p ^ a).primeFactors.card * L
          - (((p ^ a).totient : ℝ) - 1) * BachSorenson.charBound (p ^ a) x) / (p ^ a).totient
        - ((x : ℝ) / 2 + sx / 20 + 3
          + (((p ^ (a + 1)).totient : ℝ) - 1) * BachSorenson.charBound (p ^ (a + 1)) x) / (p ^ (a + 1)).totient := by
    rw [hω]
    exact rhs_lower hφ1ge hφ2ge hcb1 hcb2 hB1 hB2 hsx0 hL0 hmain
  -- LHS upper bound
  have hY4 : 4 ≤ p ^ (a + 1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ p ^ 2 := Nat.pow_le_pow_left hp2 2
      _ ≤ p ^ (a + 1) := Nat.pow_le_pow_right hp.pos (by omega)
  have hE := EY_le hY4
  have hYcast : ((p ^ (a + 1) : ℕ) : ℝ) = Yr := by rw [hYr]; push_cast; rfl
  rw [hYcast] at hE
  have hpp := ppSum_le_sqrt hx
  have hsY : 0 < √Yr := Real.sqrt_pos.mpr hY0
  have hLHS : BachSorenson.ppSum x + L * (2 * ((x : ℝ) / (p ^ a : ℕ)) * EY (p ^ (a + 1)) +
        8 * ((x : ℝ) / (p ^ a : ℕ)) ^ 2 * EY (p ^ (a + 1)) / (p ^ (a + 1) : ℕ)) ≤
      5.73 * sx + L * (24 * T / √Yr + 96 * T ^ 2 / (Yr * √Yr)) := by
    rw [hxT, hYcast]
    have hEY0 : 0 ≤ EY (p ^ (a + 1)) := by unfold EY; positivity
    have h1 : 2 * T * EY (p ^ (a + 1)) + 8 * T ^ 2 * EY (p ^ (a + 1)) / Yr ≤
        24 * T / √Yr + 96 * T ^ 2 / (Yr * √Yr) := by
      have a1 : 2 * T * EY (p ^ (a + 1)) ≤ 2 * T * (12 / √Yr) := by gcongr
      have a2 : 8 * T ^ 2 * EY (p ^ (a + 1)) / Yr ≤ 8 * T ^ 2 * (12 / √Yr) / Yr := by gcongr
      have e1 : 2 * T * (12 / √Yr) = 24 * T / √Yr := by ring
      have e2 : 8 * T ^ 2 * (12 / √Yr) / Yr = 96 * T ^ 2 / (Yr * √Yr) := by field_simp; norm_num
      linarith
    have := mul_le_mul_of_nonneg_left h1 hL0
    linarith
  apply conj2_of_ineq (x := x) hGRH hp ha (by omega)
  refine lt_of_le_of_lt hLHS (lt_of_lt_of_le ?_ hRHS)
  -- (C)
  rw [hBb]
  linarith

end FordLuca
