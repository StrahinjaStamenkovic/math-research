import Main
import ShiftCriterion.General
import ShiftCriterion.MaskCheck
import FordLuca.BarthelMueller.Main

/-!
# The exact criterion for every shift `k ≥ 1`

`FiniteSupply k` asks, for every prime `k < p < 8192` and `e ≥ 2`, for `e - 1` primes
`k < s < p^e + k` with `p ∣ s - k`. Take the least prime of the class below `p²`
(`least_below_sq`, the kernel-checked bitmask `MaskData`: 35,310 Lucas-certified witnesses cover
all 3,907,613 pairs `(p, k)`), and one Barthel–Müller prime in each window `(p^t, p^(t+1))`,
`2 ≤ t < e`. This removes the bound `k ≤ 50` of `criterion_le_50`
(blueprint ASTRA_SHIFT_ALL_K.md, Lemma 6 and Theorem 7).
-/

open Finset ShiftedProduct

namespace ShiftCriterion

/-- The least prime of each class `k mod p` (`1 ≤ k < p < 8192`) lies below `p²`. -/
theorem least_below_sq {p k : ℕ} (hp : p.Prime) (hp8 : p < 8192) (hk1 : 1 ≤ k) (hkp : k < p) :
    ∃ s, s.Prime ∧ k < s ∧ s < p ^ 2 ∧ p ∣ s - k := by
  have hok := mcover (b := p / 256) (by omega)
  unfold maskBlockOK at hok
  rw [List.all_eq_true] at hok
  have hmem : p ∈ List.range' (p / 256 * 256) 256 := by
    rw [List.mem_range'_1]; omega
  have hcov := hok p hmem
  simp only [hp.two_le, decide_true, FordLuca.noSmallDiv_of_prime hp (by omega), Bool.and_self,
    Bool.not_true, Bool.false_or] at hcov
  exact cover_sound (fun n hn => PTree.mask_sound mtree_valid hn) hcov hk1 hkp

/-- One prime of the class `k mod p` in each window `(p^t, p^(t+1))`, `t ≥ 2` (Barthel–Müller). -/
lemma window_prime {p k t : ℕ} (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) (ht : 2 ≤ t) :
    ∃ s, s.Prime ∧ p ^ t < s ∧ s < p ^ (t + 1) ∧ p ∣ s - k := by
  have hnd : ¬ p ∣ k := fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega)
  have hunit : IsUnit (k : ZMod p) :=
    (ZMod.isUnit_iff_coprime k p).2 (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hnd))
  obtain ⟨s, hs, h1, h2, h3⟩ := BarthelMueller.core
    (fun N _ χ z h1 h2 => LFunction_ne_zero_of_half_lt_re N χ z h1 h2) (k : ZMod p) hp.two_le
    (Nat.pow_le_pow_right hp.pos ht) hunit
  refine ⟨s, hs, h1, by rw [pow_succ, mul_comm]; exact h2, ?_⟩
  have hks : k ≤ s := by
    have : p ≤ p ^ t := Nat.le_self_pow (by omega) p
    omega
  exact (Nat.modEq_iff_dvd' hks).1 ((ZMod.natCast_eq_natCast_iff s k p).1 h3).symm

/-- The finite supply for every shift. -/
theorem finiteSupply_all {k : ℕ} (hk1 : 1 ≤ k) : FiniteSupply k := by
  intro p e hp hkp hp8 he
  -- by induction on `e`: `e - 1` primes, all below `p^e`
  suffices H : ∀ e, 2 ≤ e → ∃ S : Finset ℕ, S.card = e - 1 ∧
      ∀ s ∈ S, s.Prime ∧ k < s ∧ p ∣ s - k ∧ s < p ^ e by
    obtain ⟨S, hS, hall⟩ := H e he
    exact ⟨S, hS.ge, fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hall s hs; exact ⟨h1, h2, h3, by omega⟩⟩
  intro e he
  induction e, he using Nat.le_induction with
  | base =>
    obtain ⟨s, hs, h1, h2, h3⟩ := least_below_sq hp hp8 hk1 hkp
    exact ⟨{s}, by simp, fun x hx => by
      rw [mem_singleton] at hx; subst hx; exact ⟨hs, h1, h3, h2⟩⟩
  | succ e he ih =>
    obtain ⟨S, hS, hall⟩ := ih
    obtain ⟨w, hw, h1, h2, h3⟩ := window_prime hp hk1 hkp he
    have hwS : w ∉ S := fun h => by have := (hall w h).2.2.2; omega
    refine ⟨insert w S, by rw [card_insert_of_notMem hwS, hS]; omega, fun x hx => ?_⟩
    rw [mem_insert] at hx
    rcases hx with rfl | hx
    · exact ⟨hw, by have : p ≤ p ^ e := Nat.le_self_pow (by omega) p; omega, h3, h2⟩
    · obtain ⟨a1, a2, a3, a4⟩ := hall x hx
      exact ⟨a1, a2, a3, lt_of_lt_of_le a4 (Nat.pow_le_pow_right hp.pos (by omega))⟩

/-- **Exact criterion for every shift `k ≥ 1`.** `r - k ∤ P_k(r)` iff a prime `p ≤ k` is
deficient (then `r < (64 k max(24,k))²`), or some prime `p ≥ 8192`, `p > k`, has `p² ∣ r - k`
and `r` is the least prime `s > k` with `p ∣ s - k`. -/
theorem criterion_all {k r : ℕ} (hk1 : 1 ≤ k) (hr : r.Prime) (hkr : k < r) :
    ¬ r - k ∣ priorProduct k r ↔
      (SmallDeficient k r ∧ r < (64 * k * max 24 k) ^ 2) ∨
      ∃ p, p.Prime ∧ 8192 ≤ p ∧ k < p ∧ p ^ 2 ∣ r - k ∧
        ∀ s, s.Prime → k < s → p ∣ s - k → r ≤ s := by
  rw [criterion_general (by omega) (finiteSupply_all hk1) hr hkr]
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨h, smallDeficient_lt (by omega) hr hkr h⟩
    · exact Or.inr h
  · rintro (⟨h, _⟩ | h)
    · exact Or.inl h
    · exact Or.inr h

end ShiftCriterion
