import FordLuca.Count

/-! # Prime chains formed from factors of `q − 6` (Schemmel totient with shift 6) -/

open Finset

namespace Schemmel6

/-- The maximum of the proper prime-power parts reached by descending simple prime factors of
`n − 6`; small inputs `n ≤ 6` are their own value. -/
def F (n : ℕ) : ℕ :=
  if _hn : 7 ≤ n then
    max 1 ((n - 6).primeFactors.attach.sup fun r =>
      if 2 ≤ (n - 6).factorization r.1 then r.1 ^ (n - 6).factorization r.1 else F r.1)
  else n
termination_by n
decreasing_by
  have := Nat.le_of_mem_primeFactors r.2
  omega

lemma F_eq {n : ℕ} (hn : 7 ≤ n) : F n = max 1 ((n - 6).primeFactors.attach.sup fun r =>
    if 2 ≤ (n - 6).factorization r.1 then r.1 ^ (n - 6).factorization r.1 else F r.1) := by
  rw [F, dif_pos hn]

lemma F_small {n : ℕ} (hn : n < 7) : F n = n := by
  rw [F, dif_neg (by omega)]

lemma F_le_self (n : ℕ) : F n ≤ max 1 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : 7 ≤ n
    · rw [F_eq hn]
      apply max_le (le_max_left _ _)
      apply Finset.sup_le
      rintro ⟨r, hr⟩ _
      have hrle := Nat.le_of_mem_primeFactors hr
      show (if 2 ≤ (n - 6).factorization r then r ^ (n - 6).factorization r else F r) ≤ max 1 n
      split_ifs
      · exact (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)).trans (by omega)
      · exact (ih r (by omega)).trans (max_le (le_max_left _ _) ((by omega : r ≤ n).trans (le_max_right _ _)))
    · rw [F_small (by omega)]; exact le_max_right _ _

lemma F_le (n : ℕ) (hn : 7 ≤ n) : F n ≤ max 1 (n - 6) := by
  rw [F_eq hn]
  apply max_le (le_max_left _ _)
  apply Finset.sup_le
  rintro ⟨r, hr⟩ _
  have hrle := Nat.le_of_mem_primeFactors hr
  show (if 2 ≤ (n - 6).factorization r then r ^ (n - 6).factorization r else F r) ≤ max 1 (n - 6)
  split_ifs
  · exact (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)).trans (le_max_right _ _)
  · exact (F_le_self r).trans (max_le (le_max_left _ _) (hrle.trans (le_max_right _ _)))

lemma F_ge_of_simple {s r : ℕ} (hs : 7 ≤ s) (hr : r ∈ (s - 6).primeFactors)
    (h₁ : (s - 6).factorization r < 2) : F r ≤ F s := by
  rw [F_eq hs]
  refine le_max_of_le_right (le_trans ?_ (Finset.le_sup (f := fun r : {x // x ∈ (s - 6).primeFactors} =>
    if 2 ≤ (s - 6).factorization r.1 then r.1 ^ (s - 6).factorization r.1 else F r.1) (mem_attach _ ⟨r, hr⟩)))
  simp only [if_neg (not_le_of_gt h₁)]
  exact le_rfl

lemma F_ge_of_proper {s r : ℕ} (hs : 7 ≤ s) (hr : r ∈ (s - 6).primeFactors)
    (h₂ : 2 ≤ (s - 6).factorization r) : r ^ (s - 6).factorization r ≤ F s := by
  rw [F_eq hs]
  refine le_max_of_le_right (le_trans ?_ (Finset.le_sup (f := fun r : {x // x ∈ (s - 6).primeFactors} =>
    if 2 ≤ (s - 6).factorization r.1 then r.1 ^ (s - 6).factorization r.1 else F r.1) (mem_attach _ ⟨r, hr⟩)))
  simp only [if_pos h₂]
  exact le_rfl

/-- A prime with a large value of `F` exceeds that value by the shift. -/
lemma large_prime {r Y : ℕ} (hY : 7 ≤ Y) (hr : Y ≤ F r) : Y + 6 ≤ r := by
  by_cases h7 : 7 ≤ r
  · rcases le_max_iff.mp (hr.trans (F_le r h7)) with h | h <;> omega
  · rw [F_small (by omega)] at hr; omega

def IsRoot (Y r : ℕ) : Prop :=
  ∃ s ∈ (r - 6).primeFactors, 2 ≤ (r - 6).factorization s ∧ Y ≤ s ^ (r - 6).factorization s

lemma descent {Y r : ℕ} (hY : 2 ≤ Y) (hr : 7 ≤ r) (hF : Y ≤ F r) :
    IsRoot Y r ∨ ∃ s ∈ (r - 6).primeFactors, (r - 6).factorization s < 2 ∧ Y ≤ F s := by
  rw [F_eq hr] at hF
  rcases le_max_iff.mp hF with h | h
  · omega
  obtain ⟨⟨s, hs⟩, _, hle⟩ :=
    (Finset.le_sup_iff (by rw [Nat.bot_eq_zero]; omega : (⊥ : ℕ) < Y)).mp h
  by_cases h₂ : 2 ≤ (r - 6).factorization s
  · exact Or.inl ⟨s, hs, h₂, by simpa only [if_pos h₂] using hle⟩
  · exact Or.inr ⟨s, hs, Nat.lt_of_not_ge h₂, by simpa only [if_neg h₂] using hle⟩

/-- A good witness for the prime power `p^a`. -/
def Good (p a q : ℕ) : Prop :=
  q.Prime ∧ 7 ≤ q ∧ p ^ a ∣ q - 6 ∧ ¬ p ^ (a + 1) ∣ q - 6 ∧ F q < p ^ (a + 1)

/-- Shifted tree witnesses at shift 6: one per prime power, two distinct ones at the base 5. -/
def Witnesses : Prop :=
  ∀ p a : ℕ, p.Prime → 5 ≤ p → 1 ≤ a →
    ∃ q₁ q₂, Good p a q₁ ∧ Good p a q₂ ∧ (p = 5 → q₁ ≠ q₂)

lemma F_lt_of_small_cofactor {p a c : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) (ha : 1 ≤ a) (hc : 0 < c)
    (hpc : ¬ p ∣ c) (hcY : c < p ^ (a + 1)) : F (c * p ^ a + 6) < p ^ (a + 1) := by
  have hp₀ : 0 < p ^ a := pow_pos hp.pos a
  have hq : 7 ≤ c * p ^ a + 6 := by have := Nat.mul_pos hc hp₀; omega
  have hY : 1 < p ^ (a + 1) := Nat.one_lt_pow (by omega) hp.one_lt
  have hpa : p ^ a < p ^ (a + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _)
  rw [F_eq hq, Nat.add_sub_cancel]
  apply max_lt hY
  rw [Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)]
  rintro ⟨r, hr⟩ _
  show (if 2 ≤ (c * p ^ a).factorization r then r ^ (c * p ^ a).factorization r else F r) < p ^ (a + 1)
  have hrp := Nat.prime_of_mem_primeFactors hr
  by_cases h : r = p
  · subst r
    have hv : (c * p ^ a).factorization p = a := by
      rw [Nat.factorization_mul hc.ne' hp₀.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpc, hp.factorization_pow, Finsupp.single_eq_same, zero_add]
    rw [hv]
    split_ifs
    · exact hpa
    · have hle : p ≤ p ^ a := Nat.le_self_pow (by omega) p
      exact (F_le_self p).trans_lt (max_lt hY (lt_of_le_of_lt hle hpa))
  · have hrd := Nat.dvd_of_mem_primeFactors hr
    have hrc : r ∣ c := by
      rcases (hrp.dvd_mul).mp hrd with h' | h'
      · exact h'
      · exact (h ((Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow h'))).elim
    have hv : (c * p ^ a).factorization r = c.factorization r := by
      rw [Nat.factorization_mul hc.ne' hp₀.ne', Finsupp.add_apply, hp.factorization_pow,
        Finsupp.single_apply, if_neg (Ne.symm h), add_zero]
    rw [hv]
    split_ifs
    · exact (Nat.le_of_dvd hc (Nat.ordProj_dvd c r)).trans_lt hcY
    · have hle := Nat.le_of_dvd hc hrc
      exact (F_le_self r).trans_lt (max_lt hY (lt_of_le_of_lt hle hcY))

end Schemmel6
