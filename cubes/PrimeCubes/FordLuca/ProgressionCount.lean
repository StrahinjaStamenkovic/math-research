import FordLuca.Reduce

/-! # Lower bounds for the number of primes in an exact prime-power progression -/

open Finset ArithmeticFunction Real
open scoped Classical

namespace FordLuca

/-- Primes below `x` in the class `r` modulo `m₁` with the subclass modulo `m₂` removed. -/
noncomputable def exactProgression (m₁ m₂ x r : ℕ) : Finset ℕ :=
  (range x).filter (fun q => q.Prime ∧ m₁ ∣ q - r ∧ ¬ m₂ ∣ q - r)

private lemma cast_eq_residue_iff {m n r : ℕ} (hnr : r ≤ n) :
    ((n : ZMod m) = (r : ZMod m)) ↔ m ∣ n - r := by
  rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm (n := m)]
  exact Nat.modEq_iff_dvd' hnr

private theorem class_difference_upper {m₁ m₂ x r : ℕ} (h12 : m₁ ∣ m₂) (hr : r < m₁)
    (hx : 1 ≤ x) :
    BachSorenson.classSum m₁ (r : ZMod m₁) x - BachSorenson.classSum m₂ (r : ZMod m₂) x ≤
      BachSorenson.ppSum x + (exactProgression m₁ m₂ x r).card * Real.log x := by
  let w : ℕ → ℝ := fun n => (Λ n : ℝ) * (1 - (n : ℝ) / x)
  let S₁ := (range x).filter (fun n : ℕ => (n : ZMod m₁) = (r : ZMod m₁))
  let S₂ := (range x).filter (fun n : ℕ => (n : ZMod m₂) = (r : ZMod m₂))
  let P := exactProgression m₁ m₂ x r
  have hS : S₂ ⊆ S₁ := by
    intro n hn
    obtain ⟨hnx, hrn⟩ := mem_filter.mp hn
    rw [ZMod.natCast_eq_natCast_iff] at hrn
    exact mem_filter.mpr ⟨hnx, (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hrn.of_dvd h12)⟩
  have hW : BachSorenson.classSum m₁ (r : ZMod m₁) x - BachSorenson.classSum m₂ (r : ZMod m₂) x =
      ∑ n ∈ S₁ \ S₂, w n := by
    rw [BachSorenson.classSum, BachSorenson.classSum, ← sum_sdiff hS]
    ring
  have hL : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx)
  let c : ℕ → ℝ := fun n => (if ¬ n.Prime then (Λ n : ℝ) else 0) + (if n ∈ P then Real.log x else 0)
  have hc : ∀ n, 0 ≤ c n := by
    intro n
    dsimp only [c]
    split_ifs <;> linarith [vonMangoldt_nonneg (n := n)]
  have hw : ∀ n ∈ S₁ \ S₂, w n ≤ c n := by
    intro n hn
    obtain ⟨hn₁, hn₂⟩ := mem_sdiff.mp hn
    obtain ⟨hnx, hm₁⟩ := mem_filter.mp hn₁
    have hnx' := mem_range.mp hnx
    have hΛ : 0 ≤ (Λ n : ℝ) := vonMangoldt_nonneg
    have hwΛ : w n ≤ Λ n := mul_le_of_le_one_right hΛ (Ankeny.weight_mem hnx').2
    have hterm : 0 ≤ if n ∈ P then Real.log x else 0 := by split_ifs <;> linarith
    by_cases hnp : n.Prime
    · have hnr : r ≤ n := by
        by_contra! h
        have heq := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hm₁).eq_of_lt_of_lt (h.trans hr) hr
        omega
      have hd₁ := (cast_eq_residue_iff hnr).mp hm₁
      have hd₂ : ¬ m₂ ∣ n - r := fun hd => hn₂ (mem_filter.mpr ⟨hnx, (cast_eq_residue_iff hnr).mpr hd⟩)
      have hnP : n ∈ P := mem_filter.mpr ⟨hnx, hnp, hd₁, hd₂⟩
      have hΛL : (Λ n : ℝ) ≤ Real.log x := by
        rw [vonMangoldt_apply_prime hnp]
        exact Real.log_le_log (by exact_mod_cast hnp.pos) (by exact_mod_cast hnx'.le)
      simpa only [c, not_not_intro hnp, if_false, if_pos hnP, zero_add] using hwΛ.trans hΛL
    · simp only [c, if_pos hnp]
      linarith
  rw [hW]
  calc
    ∑ n ∈ S₁ \ S₂, w n ≤ ∑ n ∈ S₁ \ S₂, c n := sum_le_sum hw
    _ ≤ ∑ n ∈ range x, c n := sum_le_sum_of_subset_of_nonneg
      (fun n hn => (mem_filter.mp (mem_sdiff.mp hn).1).1) (fun n _ _ => hc n)
    _ = _ := by
      dsimp only [c]
      rw [sum_add_distrib, BachSorenson.ppSum, sum_filter, sum_ite_mem, sum_const, nsmul_eq_mul,
        inter_eq_right.mpr (show P ⊆ range x from filter_subset _ _)]

/-- The normalized loss in the exact progression, with `B` bounding the logarithm of its larger modulus. -/
noncomputable def progressionLoss (M h : ℕ) (B : ℝ) : ℝ :=
  (8.06 + 4 / 3 * B) / h +
    (15.87 + 3 * Real.log ((M * h) ^ 2 : ℕ) + 4 * B) / ((M : ℝ) * h ^ 2)

set_option maxHeartbeats 1000000 in
theorem exact_progression_card_ge (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    {p a h r : ℕ} {B : ℝ} (hp : p.Prime) (ha : 1 ≤ a) (hh : 0 < h)
    (hx : 65536 ≤ (p ^ a * h) ^ 2) (hr : r < p ^ a) (hc : r.Coprime p)
    (hB : Real.log ((p ^ (a + 1) : ℕ) : ℝ) ≤ B) :
    let M := p ^ a
    let x := (M * h) ^ 2
    let T := (M : ℝ) * (h : ℝ) ^ 2
    T / 2 - T * progressionLoss M h B ≤
      (exactProgression M (p ^ (a + 1)) x r).card * Real.log x := by
  dsimp only
  let M := p ^ a
  let N := p ^ (a + 1)
  let x := (M * h) ^ 2
  let T := (M : ℝ) * (h : ℝ) ^ 2
  let L := Real.log x
  let s := √(x : ℝ)
  have hM : 0 < M := pow_pos hp.pos a
  have hN : 0 < N := pow_pos hp.pos (a + 1)
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hhr : (0 : ℝ) < h := by exact_mod_cast hh
  have hMN : M ∣ N := pow_dvd_pow p (Nat.le_succ a)
  have hMN' : M ≤ N := Nat.le_of_dvd hN hMN
  have hx' : 65536 ≤ x := hx
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs_eq : s = (M : ℝ) * h := by
    dsimp [s, x]
    push_cast
    exact Real.sqrt_sq (by positivity)
  let φ₁ : ℝ := M.totient
  let φ₂ : ℝ := N.totient
  have ht₁ : 1 ≤ φ₁ := by
    change (1 : ℝ) ≤ M.totient
    exact_mod_cast (Nat.totient_pos.2 hM : 1 ≤ M.totient)
  have ht₂ : 1 ≤ φ₂ := by
    change (1 : ℝ) ≤ N.totient
    exact_mod_cast (Nat.totient_pos.2 hN : 1 ≤ N.totient)
  have hmain : (x : ℝ) / 2 / φ₁ - (x : ℝ) / 2 / φ₂ = T / 2 := by
    have hφ₁ : φ₁ = (p : ℝ) ^ (a - 1) * (p - 1) := by
      dsimp [φ₁, M]
      rw [Nat.totient_prime_pow hp (by omega)]
      push_cast [Nat.cast_sub hp.one_lt.le]
      ring
    have hφ₂ : φ₂ = (p : ℝ) ^ a * (p - 1) := by
      dsimp [φ₂, N]
      rw [Nat.totient_prime_pow hp (by omega)]
      push_cast [Nat.cast_sub hp.one_lt.le]
      simp
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast hp.one_lt)
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hpa : (p : ℝ) ^ a = (p : ℝ) ^ (a - 1) * p := by
      rw [← pow_succ]
      congr 1
      omega
    rw [hφ₁, hφ₂]
    dsimp [T, x, M]
    push_cast
    rw [hpa]
    field_simp
  letI : NeZero M := ⟨hM.ne'⟩
  letI : NeZero N := ⟨hN.ne'⟩
  have hlow := BachSorenson.totient_mul_classSum_ge hGRH (q := M) (a := (r : ZMod M))
    ((ZMod.isUnit_iff_coprime r M).mpr (hc.pow_right a)) x (by omega)
  have hup := totient_mul_classSum_le hGRH (q := N) (a := (r : ZMod N))
    ((ZMod.isUnit_iff_coprime r N).mpr (hc.pow_right (a + 1))) x (by omega)
  have hmcard : M.primeFactors.card = 1 := by
    change (p ^ a).primeFactors.card = 1
    rw [Nat.primeFactors_prime_pow (by omega) hp, card_singleton]
  rw [hmcard, Nat.cast_one] at hlow
  have hB' : Real.log M ≤ B := (Real.log_le_log hMr (by exact_mod_cast hMN')).trans hB
  let R := (s + 3) * ((2 / 3) * (B + 5 / 3)) + L + 1.6
  have hB₁ := charBound_le (x := x) hM (by omega) hB'
  have hB₂ := charBound_le (x := x) hN (by omega) hB
  have hcb₁ := BachSorenson.charBound_nonneg M x hM (by omega)
  have hcb₂ := BachSorenson.charBound_nonneg N x hN (by omega)
  have hR := rhs_lower ht₁ ht₂ hcb₁ hcb₂ (show _ ≤ R from hB₁) (show _ ≤ R from hB₂) hs hL hmain
  have ht₁pos : 0 < φ₁ := by linarith
  have ht₂pos : 0 < φ₂ := by linarith
  have hc₁ : ((x : ℝ) / 2 - s / 20 - 3 - 1 * L - (φ₁ - 1) * BachSorenson.charBound M x) / φ₁ ≤
      BachSorenson.classSum M (r : ZMod M) x := by
    rw [div_le_iff₀ ht₁pos, mul_comm _ φ₁]
    exact hlow
  have hc₂ : BachSorenson.classSum N (r : ZMod N) x ≤
      ((x : ℝ) / 2 + s / 20 + 3 + (φ₂ - 1) * BachSorenson.charBound N x) / φ₂ := by
    rw [le_div_iff₀ ht₂pos, mul_comm _ φ₂]
    exact hup
  have hdiff := class_difference_upper hMN hr (by omega : 1 ≤ x)
  have hpp := ppSum_le_sqrt hx'
  have hloss : (8.06 + 4 / 3 * B) * s + (15.87 + 3 * L + 4 * B) = T * progressionLoss M h B := by
    rw [hs_eq]
    unfold progressionLoss
    change _ = ((M : ℝ) * (h : ℝ) ^ 2) * ((8.06 + 4 / 3 * B) / h +
      (15.87 + 3 * L + 4 * B) / ((M : ℝ) * (h : ℝ) ^ 2))
    field_simp
  change T / 2 - T * progressionLoss M h B ≤ (exactProgression M N x r).card * L
  dsimp only [R] at hR
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ 8.06 - (0.1 + 5.73 + 20 / 9) by norm_num) hs]

end FordLuca
