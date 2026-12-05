import Mathlib

/-! Lean/Mathlib v4.35.0 compatibility shims for the vendored erdos-985 files (lemmas present in Mathlib 4.36). -/

namespace DirichletCharacter

variable {N : ℕ} [NeZero N]

theorem completedLFunction_ne_zero_of_one_le_re (χ : DirichletCharacter ℂ N) ⦃s : ℂ⦄
    (hχs : χ ≠ 1 ∨ s ≠ 1) (hs : 1 ≤ s.re) : completedLFunction χ s ≠ 0 := by
  intro h
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have := LFunction_eq_completed_div_gammaFactor χ s (Or.inl hs0)
  rw [h, zero_div] at this
  exact LFunction_ne_zero_of_one_le_re χ hχs hs this

theorem rootNumber_ne_zero {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) : rootNumber χ ≠ 0 := by
  intro h
  have hfe := hχ.completedLFunction_one_sub (-1)
  rw [h, mul_zero, zero_mul] at hfe
  have h2 : completedLFunction χ 2 = 0 := by
    have : (1 : ℂ) - (-1) = 2 := by norm_num
    rwa [this] at hfe
  exact completedLFunction_ne_zero_of_one_le_re χ (Or.inr (by norm_num)) (by norm_num) h2

@[simp] theorem even_one' {M : ℕ} : (1 : DirichletCharacter ℂ M).Even :=
  MulChar.one_apply isUnit_one.neg

end DirichletCharacter
