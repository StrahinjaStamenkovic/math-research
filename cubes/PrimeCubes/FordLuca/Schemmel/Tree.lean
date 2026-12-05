import FordLuca.Count

/-! # Prime chains formed from factors of `q − 2` -/

open Finset

namespace Schemmel

/-- The maximum of the proper prime-power parts reached by descending simple prime factors of `n − 2`. -/
def F (n : ℕ) : ℕ :=
  if _hn : 3 ≤ n then
    max 1 ((n - 2).primeFactors.attach.sup fun r =>
      if 2 ≤ (n - 2).factorization r.1 then r.1 ^ (n - 2).factorization r.1 else F r.1)
  else 1
termination_by n
decreasing_by
  have := Nat.le_of_mem_primeFactors r.2
  omega

lemma F_eq {n : ℕ} (hn : 3 ≤ n) : F n = max 1 ((n - 2).primeFactors.attach.sup fun r =>
    if 2 ≤ (n - 2).factorization r.1 then r.1 ^ (n - 2).factorization r.1 else F r.1) := by
  rw [F, dif_pos hn]

lemma F_le (n : ℕ) : F n ≤ max 1 (n - 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : 3 ≤ n
    · rw [F_eq hn]
      apply max_le (le_max_left _ _)
      apply Finset.sup_le
      rintro ⟨r, hr⟩ _
      have hrle := Nat.le_of_mem_primeFactors hr
      show (if 2 ≤ (n - 2).factorization r then r ^ (n - 2).factorization r else F r) ≤ max 1 (n - 2)
      split_ifs
      · exact (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)).trans (le_max_right _ _)
      · exact (ih r (by omega)).trans (max_le (le_max_left _ _) ((by omega : r - 2 ≤ n - 2).trans (le_max_right _ _)))
    · rw [F, dif_neg hn]
      exact le_max_left _ _

lemma F_ge_of_simple {s r : ℕ} (hs : 3 ≤ s) (hr : r ∈ (s - 2).primeFactors)
    (h₁ : (s - 2).factorization r < 2) : F r ≤ F s := by
  rw [F_eq hs]
  refine le_max_of_le_right (le_trans ?_ (Finset.le_sup (f := fun r : {x // x ∈ (s - 2).primeFactors} =>
    if 2 ≤ (s - 2).factorization r.1 then r.1 ^ (s - 2).factorization r.1 else F r.1) (mem_attach _ ⟨r, hr⟩)))
  simp only [if_neg (not_le_of_gt h₁)]
  exact le_rfl

lemma F_ge_of_proper {s r : ℕ} (hs : 3 ≤ s) (hr : r ∈ (s - 2).primeFactors)
    (h₂ : 2 ≤ (s - 2).factorization r) : r ^ (s - 2).factorization r ≤ F s := by
  rw [F_eq hs]
  refine le_max_of_le_right (le_trans ?_ (Finset.le_sup (f := fun r : {x // x ∈ (s - 2).primeFactors} =>
    if 2 ≤ (s - 2).factorization r.1 then r.1 ^ (s - 2).factorization r.1 else F r.1) (mem_attach _ ⟨r, hr⟩)))
  simp only [if_pos h₂]
  exact le_rfl

def IsRoot (Y r : ℕ) : Prop :=
  ∃ s ∈ (r - 2).primeFactors, 2 ≤ (r - 2).factorization s ∧ Y ≤ s ^ (r - 2).factorization s

lemma descent {Y r : ℕ} (hY : 2 ≤ Y) (hr : 3 ≤ r) (hF : Y ≤ F r) :
    IsRoot Y r ∨ ∃ s ∈ (r - 2).primeFactors, (r - 2).factorization s < 2 ∧ Y ≤ F s := by
  rw [F_eq hr] at hF
  rcases le_max_iff.mp hF with h | h
  · omega
  obtain ⟨⟨s, hs⟩, _, hle⟩ :=
    (Finset.le_sup_iff (by rw [Nat.bot_eq_zero]; omega : (⊥ : ℕ) < Y)).mp h
  by_cases h₂ : 2 ≤ (r - 2).factorization s
  · exact Or.inl ⟨s, hs, h₂, by simpa only [if_pos h₂] using hle⟩
  · exact Or.inr ⟨s, hs, Nat.lt_of_not_ge h₂, by simpa only [if_neg h₂] using hle⟩

lemma odd_sub_two {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) : Odd (n - 2) := by
  obtain ⟨k, hk⟩ := ho
  exact ⟨k - 1, by omega⟩

lemma prime_three_le_of_dvd_odd {p n : ℕ} (hp : p.Prime) (hn : Odd n) (hd : p ∣ n) : 3 ≤ p := by
  have hp₂ := hp.two_le
  by_contra! h
  have he : p = 2 := by omega
  subst p
  exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hd)

/-- The shifted tree witness used to rule out the hypothesis of Subbarao–Yip's Theorem 5.8. -/
def ShiftedWitnesses : Prop :=
  ∀ p a : ℕ, p.Prime → 3 ≤ p → 1 ≤ a →
    ∃ q, q.Prime ∧ 3 ≤ q ∧ p ^ a ∣ q - 2 ∧ ¬ p ^ (a + 1) ∣ q - 2 ∧ F q < p ^ (a + 1)

lemma F_lt_of_small_cofactor {p a k : ℕ} (hp : p.Prime) (hp₃ : 3 ≤ p) (ha : 1 ≤ a) (hk : 0 < k)
    (hpk : ¬ p ∣ k) (hkY : k < p ^ (a + 1)) : F (k * p ^ a + 2) < p ^ (a + 1) := by
  have hp₀ : 0 < p ^ a := pow_pos hp.pos a
  have hq : 3 ≤ k * p ^ a + 2 := by have := Nat.mul_pos hk hp₀; omega
  have hY : 1 < p ^ (a + 1) := Nat.one_lt_pow (by omega) hp.one_lt
  rw [F_eq hq, Nat.add_sub_cancel]
  apply max_lt hY
  rw [Finset.sup_lt_iff (by rw [Nat.bot_eq_zero]; omega)]
  rintro ⟨r, hr⟩ _
  show (if 2 ≤ (k * p ^ a).factorization r then r ^ (k * p ^ a).factorization r else F r) < p ^ (a + 1)
  have hrp := Nat.prime_of_mem_primeFactors hr
  by_cases h : r = p
  · subst r
    have hv : (k * p ^ a).factorization p = a := by
      rw [Nat.factorization_mul hk.ne' hp₀.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hpk, hp.factorization_pow, Finsupp.single_eq_same, zero_add]
    rw [hv]
    have hpa : p ^ a < p ^ (a + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _)
    split_ifs
    · exact hpa
    · have hle : p ≤ p ^ a := Nat.le_self_pow (by omega) p
      exact (F_le p).trans_lt (max_lt hY (lt_of_le_of_lt (by omega) hpa))
  · have hrd := Nat.dvd_of_mem_primeFactors hr
    have hrk : r ∣ k := by
      rcases (hrp.dvd_mul).mp hrd with h' | h'
      · exact h'
      · exact (h ((Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow h'))).elim
    have hv : (k * p ^ a).factorization r = k.factorization r := by
      rw [Nat.factorization_mul hk.ne' hp₀.ne', Finsupp.add_apply, hp.factorization_pow,
        Finsupp.single_apply, if_neg (Ne.symm h), add_zero]
    rw [hv]
    split_ifs
    · exact (Nat.le_of_dvd hk (Nat.ordProj_dvd k r)).trans_lt hkY
    · have hle := Nat.le_of_dvd hk hrk
      exact (F_le r).trans_lt (max_lt hY (lt_of_le_of_lt (by omega) hkY))

end Schemmel
