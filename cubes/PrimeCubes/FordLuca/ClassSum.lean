import BachSorenson.Orthogonality

/-! # The GRH upper bound for weighted prime sums in a residue class (twin of `totient_mul_classSum_ge`) -/

open Finset ArithmeticFunction Erdos985 Ankeny BachSorenson

namespace FordLuca

/-- `Re bachSum 1 x ≤ x/2 + √x/20 + 3` for the principal character of any modulus. -/
lemma re_bachSum_one_le (hGRH : DirichletLNonvanishingRightOfHalf) {q : ℕ} [NeZero q]
    (x : ℕ) (hx : 1 ≤ x) :
    (bachSum (1 : DirichletCharacter ℂ q) x).re ≤ (x : ℝ) / 2 + √(x : ℝ) / 20 + 3 := by
  have hle : (bachSum (1 : DirichletCharacter ℂ q) x).re ≤ ∑ n ∈ range x, (Λ n : ℝ) * (1 - (n : ℝ) / x) := by
    rw [re_bachSum]
    refine sum_le_sum fun n hn => ?_
    obtain ⟨hw0, _⟩ := weight_mem (mem_range.1 hn)
    have hΛ : (0 : ℝ) ≤ Λ n := vonMangoldt_nonneg
    have h1 : ((1 : DirichletCharacter ℂ q) n).re ≤ 1 :=
      (Complex.re_le_norm _).trans (DirichletCharacter.norm_le_one _ _)
    have := mul_nonneg hΛ hw0
    nlinarith
  have hprin := (abs_le.1 (Analytic.bach_principal_of_GRH hGRH x hx)).2
  linarith

/-- The class-sum upper bound under GRH. -/
theorem totient_mul_classSum_le (hGRH : DirichletLNonvanishingRightOfHalf) {q : ℕ} [NeZero q]
    {a : ZMod q} (ha : IsUnit a) (x : ℕ) (hx : 144 ≤ x) :
    q.totient * classSum q a x ≤
      (x : ℝ) / 2 + √(x : ℝ) / 20 + 3 + ((q.totient : ℝ) - 1) * charBound q x := by
  have hx1 : 1 ≤ x := by omega
  have horth := congrArg Complex.re (classSum_orthogonality ha x)
  rw [show ((q.totient : ℂ) * (classSum q a x : ℂ)) = ((q.totient * classSum q a x : ℝ) : ℂ) by
    push_cast; ring, Complex.ofReal_re] at horth
  rw [horth, Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  have hu : IsUnit a⁻¹ := by
    obtain ⟨u, rfl⟩ := ha
    rw [ZMod.inv_coe_unit]; exact Units.isUnit _
  have h1 : ((1 : DirichletCharacter ℂ q) a⁻¹) = 1 := MulChar.one_apply hu
  rw [h1, one_mul]
  have hprin := re_bachSum_one_le hGRH (q := q) x hx1
  have hrest : ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, (χ a⁻¹ * bachSum χ x).re
      ≤ ((univ : Finset (DirichletCharacter ℂ q)).erase 1).card * charBound q x := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun χ hχ => ?_
    have hχ1 : χ ≠ 1 := (mem_erase.1 hχ).1
    have hn := norm_bachSum_le_charBound hGRH χ hχ1 x hx
    have hc : ‖χ a⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have hre := Complex.abs_re_le_norm (χ a⁻¹ * bachSum χ x)
    rw [norm_mul] at hre
    have : ‖χ a⁻¹‖ * ‖bachSum χ x‖ ≤ charBound q x :=
      (mul_le_of_le_one_left (norm_nonneg _) hc).trans hn
    rw [abs_le] at hre
    linarith [hre.2]
  have hcard : (((univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) = q.totient - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_dirichletCharacter]
    have : 1 ≤ q.totient := Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    push_cast [this]
    ring
  rw [hcard] at hrest
  linarith

end FordLuca
