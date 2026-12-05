import LLS.Kronecker

/-!
# The quadratic character `ℓ ↦ (−m / ℓ)` as a Dirichlet character modulo `m`

For `m ≥ 3` with `m ≡ 0, 3 (mod 4)` (so `−m` is a negative discriminant), there is a nontrivial Dirichlet character
`χ` modulo `m` with `χ ℓ = J(−m | ℓ)` for every odd prime `ℓ ∤ m`:
* `4 ∣ m`: LLS's `kroneckerChar m` (vendored);
* `m ≡ 3 (mod 4)`: `n ↦ J(n | m)`, using quadratic reciprocity `J(ℓ | m) = J(−m | ℓ)`.
-/

open scoped NumberTheorySymbols

namespace Elkies

/-- `n ↦ J(n | m)` as a Dirichlet character modulo `m` (for odd `m`). -/
noncomputable def jacobiChar (m : ℕ) [NeZero m] (hodd : Odd m) : DirichletCharacter ℂ m where
  toFun x := ((J((x.val : ℤ) | m) : ℤ) : ℂ)
  map_one' := by
    rcases eq_or_ne m 1 with rfl | h1
    · simp [jacobiSym.one_right]
    · have hm : 1 < m := by have := NeZero.ne m; omega
      have : (1 : ZMod m).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm]
      simp [this, jacobiSym.one_left]
  map_mul' x y := by
    show ((J(((x * y).val : ℤ) | m) : ℤ) : ℂ) =
      ((J((x.val : ℤ) | m) : ℤ) : ℂ) * ((J((y.val : ℤ) | m) : ℤ) : ℂ)
    rw [ZMod.val_mul, ← Int.cast_mul, ← jacobiSym.mul_left]
    congr 1
    rw [jacobiSym.mod_left ((x.val * y.val % m : ℕ) : ℤ), jacobiSym.mod_left ((x.val : ℤ) * y.val)]
    push_cast
    rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
  map_nonunit' x hx := by
    show ((J((x.val : ℤ) | m) : ℤ) : ℂ) = 0
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime] at hx
    rw [Int.cast_eq_zero, jacobiSym.eq_zero_iff]
    refine ⟨NeZero.ne m, ?_⟩
    rw [Int.gcd_natCast_natCast]
    exact hx

lemma jacobiChar_natCast (m : ℕ) [NeZero m] (hodd : Odd m) (n : ℕ) :
    jacobiChar m hodd n = ((J((n : ℤ) | m) : ℤ) : ℂ) := by
  show ((J((((n : ZMod m)).val : ℤ) | m) : ℤ) : ℂ) = _
  rw [ZMod.val_natCast, Int.natCast_mod, ← jacobiSym.mod_left]

/-- Quadratic reciprocity in the form `J(ℓ | m) = J(−m | ℓ)` for `m ≡ 3 (mod 4)` and odd `ℓ`. -/
lemma jacobi_flip {m ℓ : ℕ} (hm : m % 4 = 3) (hℓ : Odd ℓ) :
    J((ℓ : ℤ) | m) = J(-(m : ℤ) | ℓ) := by
  have hmo : Odd m := Nat.odd_iff.mpr (by omega)
  rw [show -(m : ℤ) = -1 * m by ring, jacobiSym.mul_left, jacobiSym.at_neg_one hℓ]
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hℓ) with h1 | h3
  · rw [ZMod.χ₄_nat_one_mod_four h1, one_mul]
    exact jacobiSym.quadratic_reciprocity_one_mod_four h1 hmo
  · rw [ZMod.χ₄_nat_three_mod_four h3, jacobiSym.quadratic_reciprocity_three_mod_four h3 hm]
    ring

/-- The character exists. -/
theorem exists_quadChar (m : ℕ) [NeZero m] (hm3 : 3 ≤ m) (hmod : m % 4 = 0 ∨ m % 4 = 3) :
    ∃ χ : DirichletCharacter ℂ m, χ ≠ 1 ∧
      ∀ ℓ : ℕ, Odd ℓ → ¬ ℓ ∣ m → χ ℓ = ((J(-(m : ℤ) | ℓ) : ℤ) : ℂ) := by
  -- the witness `m − 1`: a unit with character value `−1`
  have hunit : IsUnit ((m - 1 : ℕ) : ZMod m) := by
    rw [ZMod.isUnit_iff_coprime]
    have : Nat.Coprime (m - 1) (m - 1 + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hne : ∀ χ : DirichletCharacter ℂ m, χ ((m - 1 : ℕ) : ZMod m) = -1 → χ ≠ 1 := by
    intro χ hχ h1
    rw [h1, MulChar.one_apply hunit] at hχ
    norm_num at hχ
  rcases hmod with h0 | h3
  · have h4 : 4 ∣ m := Nat.dvd_of_mod_eq_zero h0
    refine ⟨LLS.kroneckerChar m h4, hne _ ?_, fun ℓ hℓ _ => LLS.kroneckerChar_natCast_of_odd h4 hℓ⟩
    have hodd : Odd (m - 1) := Nat.odd_iff.mpr (by omega)
    rw [LLS.kroneckerChar_natCast_of_odd h4 hodd]
    have : J(-(m : ℤ) | m - 1) = -1 := by
      have e : -(m : ℤ) = -1 + (-1) * ((m - 1 : ℕ) : ℤ) := by push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
      rw [jacobiSym.mod_left, e, Int.add_mul_emod_self_right, ← jacobiSym.mod_left, jacobiSym.at_neg_one hodd,
        ZMod.χ₄_nat_three_mod_four (by omega)]
    rw [this]; norm_num
  · have hodd : Odd m := Nat.odd_iff.mpr (by omega)
    refine ⟨jacobiChar m hodd, hne _ ?_, fun ℓ hℓ _ => ?_⟩
    · rw [jacobiChar_natCast]
      have : J(((m - 1 : ℕ) : ℤ) | m) = -1 := by
        have e : ((m - 1 : ℕ) : ℤ) = -1 + 1 * (m : ℤ) := by push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
        rw [jacobiSym.mod_left, e, Int.add_mul_emod_self_right, ← jacobiSym.mod_left, jacobiSym.at_neg_one hodd,
          ZMod.χ₄_nat_three_mod_four h3]
      rw [this]; norm_num
    · rw [jacobiChar_natCast, jacobi_flip h3 hℓ]

end Elkies
