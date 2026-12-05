import Mathlib

/-!
# Erdős Problem 820: definitions and statements copied verbatim from formal-conjectures

Source: github.com/google-deepmind/formal-conjectures, `FormalConjectures/ErdosProblems/820.lean` (Apache-2.0).
`H`, `K` and the two statements are copied verbatim (as `Prop`s; the originals are `sorry`ed theorems).
-/

open Filter

namespace Erdos820

noncomputable def H (n : ℕ) : ℕ :=
  sInf {l : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k < l ∧ Nat.Coprime (k ^ n - 1) (l ^ n - 1)}

noncomputable def K (n : ℕ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ Nat.Coprime (k ^ n - 1) (2 ^ n - 1)}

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

/-- The statement of `Erdos820.erdos_820.variants.log_log_exponent` (research open in formal-conjectures). -/
def LogLogExponent : Prop :=
    ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ),
      (∃ᶠ n : ℕ in atTop,
        Real.exp ((n : ℝ) ^ ((c - ε) / Real.log (Real.log (n : ℝ)))) < (H n : ℝ)) ∧
      ∀ᶠ n : ℕ in atTop,
        (H n : ℝ) < Real.exp ((n : ℝ) ^ ((c + ε) / Real.log (Real.log (n : ℝ))))

/-- The statement of `Erdos820.erdos_820.variants.two_pow_upper`. -/
def TwoPowUpper : Prop :=
    ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (K n : ℝ) < Real.exp ((n : ℝ) ^ ((c + ε) / Real.log (Real.log (n : ℝ))))

end Erdos820
