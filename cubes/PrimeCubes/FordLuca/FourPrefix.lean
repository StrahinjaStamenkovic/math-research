import FordLuca.Sublevel

namespace FordLuca

open Finset

def fourPrefix (Y : ℕ) := (range (Y+1)).filter fun p => p.Prime ∧ F p ≤ 4

def fourProduct (Y : ℕ) := 2 * ∏ p ∈ fourPrefix Y, p

private lemma in_prefix {p Y : ℕ} : p ∈ fourPrefix Y ↔ p ≤ Y ∧ p.Prime ∧ F p ≤ 4 := by
  simp [fourPrefix]

private lemma product_pos (Y : ℕ) : 0 < fourProduct Y := by
  exact Nat.mul_pos (by decide) (prod_pos fun _ h => (in_prefix.mp h).2.1.pos)

private lemma product_exponent (Y p : ℕ) : (fourProduct Y).factorization p =
    (if 2 = p then 1 else 0) + (if p ∈ fourPrefix Y then 1 else 0) := by
  have hn (t) (ht : t ∈ fourPrefix Y) := (in_prefix.mp ht).2.1.ne_zero
  unfold fourProduct
  rw [Nat.factorization_mul (by decide) (Finset.prod_ne_zero_iff.mpr hn),
      Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_apply,
      Nat.factorization_prod_apply hn]
  congr 1
  calc
    _ = ∑ t ∈ fourPrefix Y, (if p = t then 1 else 0) := by
      apply sum_congr rfl
      intro t ht
      simp [(in_prefix.mp ht).2.1.factorization, Finsupp.single_apply, eq_comm]
    _ = _ := by simp

lemma F_le_four_of_dvd_fourProduct {q Y : ℕ} (hq : q.Prime)
    (hd : q-1 ∣ fourProduct Y) : F q ≤ 4 := by
  have hq2 := hq.two_le
  have hle := (Nat.factorization_le_iff_dvd (by omega : q-1 ≠ 0) (product_pos Y).ne').mpr hd
  rw [F_eq hq2]
  refine max_le (by decide) (Finset.sup_le ?_)
  intro p _
  let e := (q-1).factorization p.val
  have he : e ≤ _ := hle p.val
  rw [product_exponent] at he
  have he0 : 0 < e := (Nat.prime_of_mem_primeFactors p.property).factorization_pos_of_dvd
    (by omega) (Nat.dvd_of_mem_primeFactors p.property)
  change (if 2 ≤ e then p.val ^ e else F p.val) ≤ 4
  split_ifs with hh
  · have hp : 2 = p.val := by split_ifs at he <;> omega
    have he2 : e = 2 := by split_ifs at he <;> omega
    rw [← hp, he2]
    decide
  · by_cases hm : p.val ∈ fourPrefix Y
    · exact (in_prefix.mp hm).2.2
    · have hp : 2 = p.val := by split_ifs at he <;> omega
      rw [← hp]
      exact (F_le 2 le_rfl).trans (by decide)

lemma sub_one_dvd_fourProduct {Y q : ℕ} (hq : q.Prime) (hF : F q ≤ 4)
    (hfirst : ∀ t < q, t.Prime → F t ≤ 4 → t ≤ Y) : q-1 ∣ fourProduct Y := by
  have hq2 := hq.two_le
  apply (Nat.factorization_le_iff_dvd (by omega : q-1 ≠ 0) (product_pos Y).ne').mp
  intro p
  rw [product_exponent]
  by_cases hm : p ∈ (q-1).primeFactors
  · have hp := Nat.prime_of_mem_primeFactors hm
    have hf := (F_le_of_dvd_sub_one hp hq (Nat.dvd_of_mem_primeFactors hm)).trans hF
    have hlt := Nat.le_of_mem_primeFactors hm
    have hs := in_prefix.mpr ⟨hfirst p (by omega) hp hf,hp,hf⟩
    rw [ite_eq_left hs]
    by_cases he : 2 ≤ (q-1).factorization p
    · have hu := (F_ge_of_proper hq2 hm he).trans hF
      have hsquare := (Nat.pow_le_pow_right hp.pos he).trans hu
      have hp2 := hp.two_le
      have hp_eq : p = 2 := by nlinarith
      subst p
      change (q-1).factorization 2 ≤ 2
      by_contra! hn
      have h8 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ (q-1).factorization 2)
      omega
    · split_ifs <;> omega
  · have hz : (q-1).factorization p = 0 := by
      exact Finsupp.notMem_support_iff.mp hm
    omega

/-- A complete prefix at level four extends iff its doubled product has a
divisor one less than a prime beyond the cutoff. -/
theorem four_prefix_extends_iff (Y : ℕ) :
    (∃ q, Y < q ∧ q.Prime ∧ F q ≤ 4) ↔
      ∃ d, d ∣ fourProduct Y ∧ Y < d+1 ∧ (d+1).Prime := by
  classical
  constructor
  · intro hex
    obtain ⟨hlt,hq,hF⟩ := Nat.find_spec hex
    have hq2 := hq.two_le
    have hcancel : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel (by omega)
    refine ⟨Nat.find hex - 1, sub_one_dvd_fourProduct hq hF ?_, hcancel.symm ▸ hlt, hcancel.symm ▸ hq⟩
    intro t ht hp hf
    by_contra! hy
    exact Nat.find_min hex ht ⟨hy,hp,hf⟩
  · rintro ⟨d,hd,hy,hp⟩
    exact ⟨_,hy,hp,F_le_four_of_dvd_fourProduct hp (by simpa using hd)⟩

end FordLuca
