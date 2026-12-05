import Elkies.Char
import Elkies.PrimePowers
import Erdos985.Analytic.Principal
import BachSorenson.Character

/-!
# The least Elkies prime under GRH (Lippmann–McGown, journal constant `(2 log 4q)²`)

Integer form: for `Q ≥ 10⁹`, `3 ≤ m ≤ 4Q` with `m ≡ 0, 3 (mod 4)` and any excluded `r`, there is an odd prime
`ℓ ≠ r` with `J(−m | ℓ) = 1` and `ℓ < (2 log 4Q)²`. Applied with `m = 4q − t²` (`t` the Frobenius trace, `Δ = t² − 4q`,
`r` the characteristic) this is the least Elkies prime bound.

Proof (Astra's derivation, ASTRA_RH1.md §5): with `x = ⌊(2 log 4Q)²⌋` and `χ` the quadratic character of `−m`,
`Σ_{n<x} Λ(n)(1 − n/x)(1 + Re χ(n))` is `≥ x/2 − √x/20 − 3 − B(m, x)` (Bach's principal bound and the twisted bound
for imprimitive characters, both under GRH; vendored from senamakel/erdos-985, ankeny-grh, bach-sorenson-grh)
and, if no admissible `ℓ < x` exists, `≤ log m + 2 log 2 + 2 log x + 2·ppSum(x)`. The explicit prime-power bounds
of `Elkies.PrimePowers` make these incompatible.
-/

open Real Finset Chebyshev ArithmeticFunction
open scoped NumberTheorySymbols

namespace Elkies

/-- The final numerical inequality. -/
lemma final_ineq (x : ℕ) (L pp : ℝ) (hx : 1936 ≤ x) (hL0 : 0 ≤ L) (hL : 4 * L ^ 2 < x + 1)
    (hpp : (x ≤ 4097 ∧ pp ≤ 115 * Real.log 2) ∨ (4097 < x ∧ x ≤ 12001 ∧ pp ≤ 198 * Real.log 2) ∨
      (12001 < x ∧ pp ≤ BachSorenson.ppBound x)) :
    2 * pp + L + 2 * Real.log 2 + 2 * Real.log x <
      x / 2 - √(x : ℝ) / 20 - 3 -
        ((√(x : ℝ) + 2 + 3 / x) * ((2 / 3) * (Real.log (Real.exp L) + 5 / 3)) + (Real.log x + 1) + 0.6) := by
  rw [Real.log_exp]
  have hxR : (1936 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  set t := √(x : ℝ) with ht
  have htt : t ^ 2 = x := Real.sq_sqrt hx0.le
  have ht44 : 44 ≤ t := by
    rw [ht, show (44 : ℝ) = √(44 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  -- L ≤ t/2 + 0.01
  have hLt : L ≤ t / 2 + 0.01 := by
    have h1 : (2 * L) ^ 2 < (t + 0.02) ^ 2 := by nlinarith
    have h2 := abs_lt_of_sq_lt_sq h1 (by linarith)
    linarith [le_abs_self (2 * L)]
  -- log x ≤ 0.223 t
  set w := √t with hw
  have hww : w ^ 2 = t := Real.sq_sqrt (by linarith)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg t
  have hw6 : 6.6 ≤ w := by
    rw [hw, show (6.6 : ℝ) = √(6.6 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num; linarith)
  have he := PrimeCubes.e_gt
  have hlogt : Real.log t ≤ 0.7358 * w := by
    have h := PrimeCubes.log_le_sqrt (show 0 < t by linarith)
    rw [← hw] at h
    have : 2 * w / Real.exp 1 ≤ 0.7358 * w := by
      rw [div_le_iff₀ (Real.exp_pos 1)]; nlinarith
    linarith
  have hlogx : Real.log x = 2 * Real.log t := by rw [← htt, Real.log_pow]; push_cast; ring
  have hlx : Real.log x ≤ 0.223 * t := by
    have : 1.4716 * w ≤ 0.223 * t := by rw [← hww]; nlinarith
    linarith
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have h3x : 3 / (x : ℝ) ≤ 0.0016 := by rw [div_le_iff₀ hx0]; linarith
  have h3x0 : 0 ≤ 3 / (x : ℝ) := by positivity
  have hprod : (t + 2 + 3 / x) * ((2 / 3) * (L + 5 / 3)) ≤ (t + 2.0016) * ((2 / 3) * (t / 2 + 1.6767)) := by
    apply mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  have hq : (t + 2.0016) * ((2 / 3) * (t / 2 + 1.6767)) = t ^ 2 / 3 + 1.785 * t + 6991839 / 3125000 := by ring
  rcases hpp with ⟨_, hp⟩ | ⟨hx1, _, hp⟩ | ⟨hx2, hp⟩
  · have hsq : 44 * t ≤ t ^ 2 := by nlinarith
    linarith
  · have ht64 : 64 ≤ t := by
      rw [ht, show (64 : ℝ) = √(64 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast (by omega : 4096 ≤ x))
    have hsq : 64 * t ≤ t ^ 2 := by nlinarith
    linarith
  · have ht109 : 109 ≤ t := by
      rw [ht, show (109 : ℝ) = √(109 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast (by omega : 11881 ≤ x))
    have hb : BachSorenson.ppBound x ≤ 5.716 * t := by
      unfold BachSorenson.ppBound
      have h13 : (x : ℝ) ^ ((1 : ℝ) / 3) ≤ t := by
        rw [ht, Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h14 : (x : ℝ) ^ ((1 : ℝ) / 4) = w := by
        rw [hw, ht, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le]
        norm_num
      have hlog4 := PrimeCubes.log4_lt
      have hl2pos : 0 < Real.log 2 := by linarith
      have hwl : 1.4716 * w ≤ 2.1232 * w * Real.log 2 := by
        have := mul_le_mul_of_nonneg_left hl2'.le hw0
        nlinarith
      have hratio : Real.log x / Real.log 2 ≤ 2.1232 * w := by
        rw [div_le_iff₀ hl2pos]
        linarith
      rw [h14]
      have hww' : w * (2.1232 * w) = 2.1232 * t := by rw [← hww]; ring
      have hmw : w * (Real.log x / Real.log 2) ≤ w * (2.1232 * w) := mul_le_mul_of_nonneg_left hratio hw0
      have hin : t + (x : ℝ) ^ ((1 : ℝ) / 3) + w * (Real.log x / Real.log 2) ≤ 4.1232 * t := by linarith
      have hpos : 0 ≤ t + (x : ℝ) ^ ((1 : ℝ) / 3) + w * (Real.log x / Real.log 2) := by positivity
      calc Real.log 4 * (t + (x : ℝ) ^ ((1 : ℝ) / 3) + w * (Real.log x / Real.log 2))
          ≤ 1.3863 * (4.1232 * t) := mul_le_mul hlog4.le hin hpos (by norm_num)
        _ ≤ 5.716 * t := by nlinarith
    have hsq : 109 * t ≤ t ^ 2 := by nlinarith
    linarith

/-- **Least Elkies prime, integer form** (Lippmann–McGown's journal constant), from GRH for Dirichlet L-functions. -/
theorem elkies_integer (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) (Q m r : ℕ) (hQ : 10 ^ 9 ≤ Q)
    (hm3 : 3 ≤ m) (hmQ : m ≤ 4 * Q) (hmod : m % 4 = 0 ∨ m % 4 = 3) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ≠ r ∧ J(-(m : ℤ) | ℓ) = 1 ∧
      (ℓ : ℝ) < (2 * Real.log (4 * (Q : ℝ))) ^ 2 := by
  haveI : NeZero m := ⟨by omega⟩
  obtain ⟨χ, hχ1, hχv⟩ := exists_quadChar m hm3 hmod
  set u := Real.log (4 * (Q : ℝ)) with hu
  have hQR : (4e9 : ℝ) ≤ 4 * Q := by
    have : (10 ^ 9 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  have hu22 : 22 ≤ u := by
    have he := Real.exp_one_lt_d9
    have h22 : Real.exp 22 ≤ 4e9 := by
      have : Real.exp 22 = Real.exp 1 ^ 22 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]
      calc Real.exp 1 ^ 22 ≤ (2.7182818286 : ℝ) ^ 22 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 22
        _ ≤ 4e9 := by norm_num
    rw [hu, Real.le_log_iff_exp_le (by positivity)]
    linarith
  set x := ⌊(2 * u) ^ 2⌋₊ with hx
  have hxle : (x : ℝ) ≤ (2 * u) ^ 2 := Nat.floor_le (by positivity)
  have hxlt : (2 * u) ^ 2 < x + 1 := Nat.lt_floor_add_one _
  have hx1936 : 1936 ≤ x := by
    apply Nat.le_floor
    push_cast
    nlinarith
  have hxR : (1936 : ℝ) ≤ x := by exact_mod_cast hx1936
  by_contra hno
  push Not at hno
  -- the character is `−1` at the remaining primes
  have hneg : ∀ ℓ : ℕ, ℓ.Prime → ℓ < x → ℓ ≠ 2 → ℓ ≠ r → ¬ ℓ ∣ m → χ ℓ = -1 := by
    intro ℓ hp hlx h2 hr hdm
    have hodd : Odd ℓ := hp.odd_of_ne_two h2
    rw [hχv ℓ hodd hdm]
    rcases jacobiSym.trichotomy (-(m : ℤ)) ℓ with h0 | h1 | hm1
    · exfalso
      rw [jacobiSym.eq_zero_iff] at h0
      apply h0.2
      rw [Int.neg_gcd, Int.gcd_natCast_natCast]
      exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hdm).symm
    · exfalso
      have h := hno ℓ hp h2 hr h1
      have : (ℓ : ℝ) < x := by exact_mod_cast hlx
      linarith
    · rw [hm1]; push_cast; ring
  -- weights
  set W : ℕ → ℝ := fun n => 1 - (n : ℝ) / x with hW
  have hxpos : (0 : ℝ) < x := by linarith
  have hW01 : ∀ n ∈ range x, 0 ≤ W n ∧ W n ≤ 1 := by
    intro n hn
    rw [mem_range] at hn
    have : (n : ℝ) < x := by exact_mod_cast hn
    have h0 : (0 : ℝ) ≤ n / x := by positivity
    have h1 : (n : ℝ) / x < 1 := by rw [div_lt_one hxpos]; exact this
    exact ⟨by simp only [hW]; linarith, by simp only [hW]; linarith⟩
  have hre : ∀ n : ℕ, |(χ n).re| ≤ 1 := fun n => (Complex.abs_re_le_norm _).trans (χ.norm_le_one _)
  set T := ∑ n ∈ range x, (Λ n : ℝ) * W n * (1 + (χ n).re) with hT
  -- lower bound
  have hS0 := Erdos985.Analytic.bach_principal_of_GRH hGRH x (by omega)
  have hSχ := BachSorenson.norm_bachSum_le_charBound hGRH χ hχ1 x (by omega)
  have hsplit : T = (∑ n ∈ range x, (Λ n : ℝ) * (1 - (n : ℝ) / x)) + (Erdos985.bachSum χ x).re := by
    rw [hT, Erdos985.bachSum, Complex.re_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro n _
    have e : (1 - (n : ℂ) / x) = ((1 - (n : ℝ) / x : ℝ) : ℂ) := by push_cast; ring
    rw [e]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hW]
    ring
  have hlow : (x : ℝ) / 2 - √(x : ℝ) / 20 - 3 - BachSorenson.charBound m x ≤ T := by
    rw [hsplit]
    have h1 := (abs_le.mp hS0).1
    have h2 : -BachSorenson.charBound m x ≤ (Erdos985.bachSum χ x).re :=
      neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hSχ)
    linarith
  -- upper bound
  set g : ℕ → ℝ := fun n => 2 * (if ¬ n.Prime then (Λ n : ℝ) else 0) +
      (if n.Prime ∧ n ∣ m then Real.log n else 0) + (if n = 2 then 2 * Real.log 2 else 0) +
      (if n = r then 2 * Real.log x else 0) with hg
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hterm : ∀ n ∈ range x, (Λ n : ℝ) * W n * (1 + (χ n).re) ≤ g n := by
    intro n hn
    obtain ⟨hw0, hw1⟩ := hW01 n hn
    have hΛ : 0 ≤ (Λ n : ℝ) := vonMangoldt_nonneg
    have hc := abs_le.mp (hre n)
    have hg0 : ∀ a b c d : Prop, [Decidable a] → [Decidable b] → [Decidable c] → [Decidable d] → True := fun _ _ _ _ _ _ _ _ => trivial
    have e1 : 0 ≤ (if n.Prime ∧ n ∣ m then Real.log n else 0) := by
      split_ifs with h
      · exact Real.log_nonneg (by exact_mod_cast h.1.one_lt.le)
      · exact le_refl _
    have e2 : 0 ≤ (if n = 2 then 2 * Real.log 2 else 0) := by split_ifs <;> linarith
    have e3 : 0 ≤ (if n = r then 2 * Real.log x else 0) := by split_ifs <;> linarith
    have e0 : 0 ≤ (if ¬ n.Prime then (Λ n : ℝ) else 0) := by split_ifs <;> linarith
    have hbase : (Λ n : ℝ) * W n * (1 + (χ n).re) ≤ (Λ n : ℝ) * 2 := by
      have : W n * (1 + (χ n).re) ≤ 1 * 2 := mul_le_mul hw1 (by linarith) (by linarith) (by norm_num)
      nlinarith
    simp only [hg]
    by_cases hp : n.Prime
    · have hΛp : (Λ n : ℝ) = Real.log n := vonMangoldt_apply_prime hp
      by_cases hdm : n ∣ m
      · have hχ0 : χ n = 0 := by
          apply MulChar.map_nonunit
          rw [ZMod.isUnit_iff_coprime]
          intro hcop
          exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd hcop hdm)
        rw [if_neg (show ¬¬ n.Prime from not_not_intro hp), if_pos (show n.Prime ∧ n ∣ m from ⟨hp, hdm⟩)]
        have : (Λ n : ℝ) * W n * (1 + (χ n).re) ≤ Real.log n := by
          rw [hχ0, Complex.zero_re, add_zero, mul_one, hΛp]
          have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
          nlinarith
        linarith
      · by_cases h2 : n = 2
        · rw [if_neg (show ¬¬ n.Prime from not_not_intro hp),
            if_neg (show ¬(n.Prime ∧ n ∣ m) from fun h => hdm h.2), if_pos (show n = 2 from h2)]
          have hL2 : (Λ n : ℝ) * 2 ≤ 2 * Real.log 2 := by rw [hΛp, h2]; push_cast; linarith
          linarith
        · by_cases hr : n = r
          · rw [if_neg (show ¬¬ n.Prime from not_not_intro hp),
              if_neg (show ¬(n.Prime ∧ n ∣ m) from fun h => hdm h.2), if_neg (show ¬ n = 2 from h2),
              if_pos (show n = r from hr)]
            have hnx : (n : ℝ) ≤ x := by rw [mem_range] at hn; exact_mod_cast hn.le
            have : Real.log n ≤ Real.log x := Real.log_le_log (by exact_mod_cast hp.pos) hnx
            have hLr : (Λ n : ℝ) * 2 ≤ 2 * Real.log x := by rw [hΛp]; linarith
            linarith
          · have hn' : n < x := mem_range.mp hn
            have := hneg n hp hn' h2 hr hdm
            rw [this]
            simp only [Complex.neg_re, Complex.one_re, add_neg_cancel, mul_zero]
            linarith
    · rw [if_pos (show ¬ n.Prime from hp)]
      linarith
  have hsumg : ∑ n ∈ range x, g n ≤ 2 * BachSorenson.ppSum x + Real.log m + 2 * Real.log 2 + 2 * Real.log x := by
    simp only [hg, sum_add_distrib, ← mul_sum]
    have hpp : ∑ n ∈ range x, (if ¬ n.Prime then (Λ n : ℝ) else 0) = BachSorenson.ppSum x := by
      rw [BachSorenson.ppSum, sum_filter]
    have hdiv : ∑ n ∈ range x, (if n.Prime ∧ n ∣ m then Real.log n else 0) ≤ Real.log m := by
      rw [← sum_filter]
      have hmemS : ∀ p ∈ (range x).filter (fun n => n.Prime ∧ n ∣ m), p.Prime ∧ p ∣ m :=
        fun p hp => (mem_filter.mp hp).2
      have hprod : (∏ p ∈ (range x).filter (fun n => n.Prime ∧ n ∣ m), p) ∣ m :=
        Finset.prod_primes_dvd m (fun p hp => (hmemS p hp).1.prime) (fun p hp => (hmemS p hp).2)
      have hle : (∏ p ∈ (range x).filter (fun n => n.Prime ∧ n ∣ m), p) ≤ m := Nat.le_of_dvd (by omega) hprod
      have hne : ∀ p ∈ (range x).filter (fun n => n.Prime ∧ n ∣ m), (p : ℝ) ≠ 0 :=
        fun p hp => by exact_mod_cast (hmemS p hp).1.ne_zero
      rw [← Real.log_prod hne, ← Nat.cast_prod]
      apply Real.log_le_log
      · exact_mod_cast Finset.prod_pos fun p hp => (hmemS p hp).1.pos
      · exact_mod_cast hle
    have h2 : ∑ n ∈ range x, (if n = 2 then 2 * Real.log 2 else 0) ≤ 2 * Real.log 2 := by
      rw [sum_ite_eq']; split_ifs <;> linarith
    have h3 : ∑ n ∈ range x, (if n = r then 2 * Real.log x else 0) ≤ 2 * Real.log x := by
      rw [sum_ite_eq']; split_ifs <;> linarith
    rw [hpp]
    linarith
  have hup : T ≤ 2 * BachSorenson.ppSum x + Real.log m + 2 * Real.log 2 + 2 * Real.log x :=
    (sum_le_sum hterm).trans hsumg
  -- contradiction with the numerics
  set L := Real.log (m : ℝ) with hL
  have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm3
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hLu : L ≤ u := Real.log_le_log (by linarith) (by exact_mod_cast hmQ)
  have hL4 : 4 * L ^ 2 < x + 1 := by nlinarith
  have hppcase : (x ≤ 4097 ∧ BachSorenson.ppSum x ≤ 115 * Real.log 2) ∨
      (4097 < x ∧ x ≤ 12001 ∧ BachSorenson.ppSum x ≤ 198 * Real.log 2) ∨
      (12001 < x ∧ BachSorenson.ppSum x ≤ BachSorenson.ppBound x) := by
    rcases le_or_gt x 4097 with h | h
    · exact Or.inl ⟨h, ppSum_small h⟩
    · rcases le_or_gt x 12001 with h' | h'
      · exact Or.inr (Or.inl ⟨h, h', ppSum_mid h'⟩)
      · exact Or.inr (Or.inr ⟨h', BachSorenson.ppSum_le x (by omega)⟩)
  have hfin := final_ineq x L (BachSorenson.ppSum x) hx1936 hL0 hL4 hppcase
  rw [Real.log_exp] at hfin
  have hcb : BachSorenson.charBound m x =
      (√(x : ℝ) + 2 + 3 / x) * ((2 / 3) * (L + 5 / 3)) + (Real.log x + 1) + 0.6 := by
    rw [BachSorenson.charBound, hL]
  rw [hcb] at hlow
  linarith

/-- **Least Elkies prime** (Lippmann–McGown, J. Number Theory 2025, journal constant), arithmetic form, from GRH:
for `q ≥ 10⁹`, an integer `t` with `t² < 4q` (the trace of Frobenius of an ordinary or supersingular curve over
`𝔽_q`, by Hasse) and any `p` (the characteristic), there is an odd prime `ℓ ≠ p` with `(t² − 4q / ℓ) = 1`
(an Elkies prime) and `ℓ < (2 log 4q)²`. -/
theorem elkies_trace (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) (q : ℕ) (t : ℤ) (p : ℕ)
    (hq : 10 ^ 9 ≤ q) (ht : t ^ 2 < 4 * q) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ 2 ∧ ℓ ≠ p ∧ J(t ^ 2 - 4 * q | ℓ) = 1 ∧
      (ℓ : ℝ) < (2 * Real.log (4 * (q : ℝ))) ^ 2 := by
  have hsq : t ^ 2 % 4 = 0 ∨ t ^ 2 % 4 = 1 := by
    have h0 := Int.emod_nonneg t (by norm_num : (4 : ℤ) ≠ 0)
    have h1 := Int.emod_lt_of_pos t (by norm_num : (0 : ℤ) < 4)
    rw [pow_two, Int.mul_emod]
    generalize t % 4 = a at h0 h1 ⊢
    interval_cases a <;> simp
  set T := t ^ 2 with hT
  have hT0 : 0 ≤ T := sq_nonneg t
  clear_value T
  set m := (4 * (q : ℤ) - T).toNat with hm
  have hmZ : (m : ℤ) = 4 * q - T := Int.toNat_of_nonneg (by linarith)
  have hmod : m % 4 = 0 ∨ m % 4 = 3 := by omega
  have hm3 : 3 ≤ m := by omega
  have hmQ : m ≤ 4 * q := by omega
  obtain ⟨ℓ, hp, h2, hr, hJ, hlt⟩ := elkies_integer hGRH q m p hq hm3 hmQ hmod
  refine ⟨ℓ, hp, h2, hr, ?_, hlt⟩
  rw [show T - 4 * (q : ℤ) = -(m : ℤ) by rw [hmZ]; ring]
  exact hJ

end Elkies
