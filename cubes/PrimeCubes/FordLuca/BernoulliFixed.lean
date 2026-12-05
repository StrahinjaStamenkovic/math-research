import FordLuca.FourPrefix
import Mathlib.NumberTheory.Bernoulli

namespace FordLuca

open Finset

private def shiftedDivisors (n : ℕ) := (range (n+2)).filter fun p => p.Prime ∧ p-1 ∣ n

private lemma mem_shifted {n p : ℕ} (hn : 0 < n) :
    p ∈ shiftedDivisors n ↔ p.Prime ∧ p-1 ∣ n := by
  constructor
  · exact fun h => (mem_filter.mp h).2
  · rintro ⟨hp,hd⟩
    have := Nat.le_of_dvd hn hd
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hd⟩

/-- The denominator form of von Staudt–Clausen, for positive even indices. -/
private theorem denom_product {n : ℕ} (hn : 0 < n) (he : Even n) :
    (bernoulli n).den = ∏ p ∈ shiftedDivisors n, p := by
  obtain ⟨k,hk⟩ := he
  obtain rfl : n = 2*k := by omega
  let s := shiftedDivisors (2*k)
  have hk' : 0 < k := by omega
  have hs {p} (hp : p ∈ s) := (mem_shifted hn).mp hp
  apply Nat.dvd_antisymm
  · obtain ⟨z,hz⟩ := Bernoulli.vonStaudt_clausen k
    let t : ℚ := ∑ p ∈ s, 1 / (p : ℚ)
    change (z : ℚ) = bernoulli (2*k) + t at hz
    have hB : bernoulli (2*k) = z + -t := by linarith
    have hden := Rat.add_den_dvd (z : ℚ) (-t)
    rw [hB]
    refine hden.trans ?_
    simp only [Rat.den_intCast, Rat.neg_den, one_mul]
    have ht := Rat.den_sum_dvd_prod_den s (fun p : ℕ => 1 / (p : ℚ))
    change t.den ∣ _ at ht
    convert ht using 1
    apply prod_congr rfl
    intro p hp
    simp [one_div, (hs hp).1.ne_zero]
  · apply Finset.prod_primes_dvd _ (fun p hp => (hs hp).1.prime)
    intro p hp
    let : Fact p.Prime := ⟨(hs hp).1⟩
    exact Bernoulli.dvd_den_bernoulli hk' (hs hp).2

private lemma prime_denom_exponent {n p : ℕ} (hn : 0 < n) (he : Even n) (hp : p.Prime) :
    (bernoulli n).den.factorization p = if p-1 ∣ n then 1 else 0 := by
  rw [denom_product hn he, Nat.factorization_prod_apply (fun t ht => ((mem_shifted hn).mp ht).1.ne_zero)]
  calc
    _ = ∑ t ∈ shiftedDivisors n, (if p = t then 1 else 0) := by
      refine sum_congr rfl fun t ht => ?_
      simp [((mem_shifted hn).mp ht).1.factorization, Finsupp.single_apply, eq_comm]
    _ = _ := by simp [mem_shifted hn, hp]

/-- On positive even indices the ratio n / denom(B_n) determines n.
Cross multiplication keeps the statement in natural numbers. -/
theorem eq_of_mul_bernoulli_den_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (em : Even m) (en : Even n) (h : m * (bernoulli n).den = n * (bernoulli m).den) :
    m = n := by
  apply Nat.eq_of_factorization_eq hm.ne' hn.ne'
  intro p
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    by_cases hp : p.Prime
    · have hp2 := hp.two_le
      have base : p-1 ≠ 0 := by omega
      have hdiv : p-1 ∣ m ↔ p-1 ∣ n := by
        rw [← Nat.factorization_le_iff_dvd base hm.ne', ← Nat.factorization_le_iff_dvd base hn.ne']
        constructor <;> intro hl t <;> by_cases ht : t ∈ (p-1).primeFactors
        · have := Nat.le_of_mem_primeFactors ht
          rw [← ih t (by omega)]
          exact hl t
        · have hz : (p-1).factorization t = 0 := Finsupp.notMem_support_iff.mp ht
          rw [hz]; exact Nat.zero_le _
        · have := Nat.le_of_mem_primeFactors ht
          rw [ih t (by omega)]
          exact hl t
        · have hz : (p-1).factorization t = 0 := Finsupp.notMem_support_iff.mp ht
          rw [hz]; exact Nat.zero_le _
      have hv := congrArg (fun x : ℕ => x.factorization p) h
      simpa only [Nat.factorization_mul hm.ne' (bernoulli n).den_nz,
        Nat.factorization_mul hn.ne' (bernoulli m).den_nz, Finsupp.add_apply,
        prime_denom_exponent hn en hp, prime_denom_exponent hm em hp,
        hdiv, Nat.add_left_inj] using hv
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Every level-four prefix product divides any positive even index which is
a multiple of twice its own Bernoulli denominator. -/
theorem fourProduct_dvd_of_twice_den_dvd {n : ℕ} (hn : 0 < n) (en : Even n)
    (hd : 2 * (bernoulli n).den ∣ n) (Y : ℕ) : fourProduct Y ∣ n := by
  rw [denom_product hn en] at hd
  have hall (p : ℕ) (hp : p.Prime) (hf : F p ≤ 4) : p ∈ shiftedDivisors n := by
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      apply (mem_shifted hn).mpr
      refine ⟨hp,(sub_one_dvd_fourProduct (Y := p-1) hp hf (by omega)).trans (dvd_trans ?_ hd)⟩
      apply Nat.mul_dvd_mul_left
      apply prod_dvd_prod_of_subset
      intro q hq
      obtain ⟨hl,hprime,hF⟩ := mem_filter.mp hq
      have := mem_range.mp hl
      have := hp.two_le
      exact ih q (by omega) hprime hF
  refine dvd_trans ?_ hd
  apply Nat.mul_dvd_mul_left
  apply prod_dvd_prod_of_subset
  intro p h
  exact hall p (mem_filter.mp h).2.1 (mem_filter.mp h).2.2

private lemma bounded_of_twice_den_dvd {n : ℕ} (hn : 0 < n) (en : Even n)
    (hd : 2 * (bernoulli n).den ∣ n) : ∀ p, p.Prime → F p ≤ 4 → p ≤ n := by
  intro p hp hf
  have hmem : p ∈ fourPrefix p := mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hf⟩
  apply Nat.le_of_dvd hn
  exact (dvd_prod_of_mem (fun t : ℕ => t) hmem).trans
    ((dvd_mul_left _ 2).trans (fourProduct_dvd_of_twice_den_dvd hn en hd p))

/-- A finite level-four sublevel exists precisely when the Bernoulli denominator
equation with multiplier two has a positive even solution. -/
theorem bounded_four_iff_bernoulli_fixed :
    (∃ Y, ∀ p, p.Prime → F p ≤ 4 → p ≤ Y) ↔
    ∃ n : ℕ, 0 < n ∧ Even n ∧ n = 2 * (bernoulli n).den := by
  constructor
  · rintro ⟨Y,hY⟩
    let n := fourProduct Y
    have hn : 0 < n := Nat.mul_pos (by decide) (prod_pos fun p h => (mem_filter.mp h).2.1.pos)
    have en : Even n := even_two_mul _
    refine ⟨n,hn,en,?_⟩
    rw [denom_product hn en]
    change 2 * _ = 2 * _
    congr 1
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext p
    rw [mem_shifted hn]
    constructor
    · intro h
      obtain ⟨hp,hf⟩ := (mem_filter.mp h).2
      exact ⟨hp,sub_one_dvd_fourProduct hp hf (fun t _ => hY t)⟩
    · rintro ⟨hp,hd⟩
      have hf := F_le_four_of_dvd_fourProduct hp hd
      exact mem_filter.mpr ⟨mem_range.mpr (by have := hY p hp hf; omega),hp,hf⟩
  · rintro ⟨n,hn,en,heq⟩
    exact ⟨n,bounded_of_twice_den_dvd hn en (dvd_of_eq heq.symm)⟩

/-- It suffices to find any index divisible by twice its denominator to force
boundedness, even when the two sides differ. -/
theorem bounded_four_iff_twice_den_dvd :
    (∃ Y, ∀ p, p.Prime → F p ≤ 4 → p ≤ Y) ↔
    ∃ n : ℕ, 0 < n ∧ Even n ∧ 2 * (bernoulli n).den ∣ n := by
  constructor
  · intro h
    obtain ⟨n,hn,en,heq⟩ := bounded_four_iff_bernoulli_fixed.mp h
    exact ⟨n,hn,en,dvd_of_eq heq.symm⟩
  · rintro ⟨n,hn,en,hd⟩
    exact ⟨n,bounded_of_twice_den_dvd hn en hd⟩

private lemma den_dvd_den {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (ea : Even a)
    (eb : Even b) (hd : a ∣ b) : (bernoulli a).den ∣ (bernoulli b).den := by
  rw [denom_product ha ea, denom_product hb eb]
  apply prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hpp,hpa⟩ := (mem_shifted ha).mp hp
  exact (mem_shifted hb).mpr ⟨hpp,hpa.trans hd⟩

private lemma two_dvd_den {n : ℕ} (hn : 0 < n) (en : Even n) : 2 ∣ (bernoulli n).den := by
  rw [denom_product hn en]
  exact dvd_prod_of_mem (fun t : ℕ => t) ((mem_shifted hn).mpr ⟨Nat.prime_two,by simp⟩)

private lemma fixed_of_multiple {k : ℕ} (hk : 0 < k)
    (hex : ∃ n : ℕ, 0 < n ∧ Even n ∧ k * (bernoulli n).den ∣ n) :
    ∃ n : ℕ, 0 < n ∧ Even n ∧ n = k * (bernoulli n).den := by
  classical
  let n := Nat.find hex
  obtain ⟨hn,en,hd⟩ := Nat.find_spec hex
  let m := k * (bernoulli n).den
  have hm : 0 < m := Nat.mul_pos hk (bernoulli n).pos
  have em : Even m := even_iff_two_dvd.mpr ((two_dvd_den hn en).trans (dvd_mul_left _ k))
  have hlow : n ≤ m := Nat.find_min' hex ⟨hm,em,
    Nat.mul_dvd_mul_left k (den_dvd_den hm hn em en hd)⟩
  exact ⟨n,hn,en,le_antisymm hlow (Nat.le_of_dvd hn hd)⟩

private lemma fixed_of_bounded_sublevels
    (h : ∀ B : ℕ, ∃ Y, ∀ p, p.Prime → F p ≤ B → p ≤ Y)
    (k : ℕ) (hk : 0 < k) : ∃ n : ℕ, 0 < n ∧ Even n ∧ n = k * (bernoulli n).den := by
  let B := k*k + 2
  obtain ⟨Y,hY⟩ := h B
  let s := (range (Y+1)).filter fun p => Nat.Prime p ∧ F p ≤ B
  have mem (p : ℕ) : p ∈ s ↔ p.Prime ∧ F p ≤ B := by
    constructor
    · exact fun h => (mem_filter.mp h).2
    · rintro ⟨hp,hf⟩
      exact mem_filter.mpr ⟨mem_range.mpr (by have := hY p hp hf; omega),hp,hf⟩
  let P := ∏ p ∈ s, p
  have hP : 0 < P := prod_pos fun p hp => ((mem p).mp hp).1.pos
  have expP (p : ℕ) : P.factorization p = if p ∈ s then 1 else 0 := by
    dsimp only [P]
    rw [Nat.factorization_prod_apply (fun t ht => ((mem t).mp ht).1.ne_zero)]
    calc
      _ = ∑ t ∈ s, (if p = t then 1 else 0) := by
        refine sum_congr rfl fun t ht => ?_
        simp [((mem t).mp ht).1.factorization, Finsupp.single_apply, eq_comm]
      _ = _ := by simp
  let H := k*P
  have hH : 0 < H := Nat.mul_pos hk hP
  have h2 : 2 ∈ s := (mem 2).mpr ⟨Nat.prime_two,(F_le 2 le_rfl).trans (by dsimp [B]; omega)⟩
  have eH : Even H := even_iff_two_dvd.mpr
    ((dvd_prod_of_mem (fun t : ℕ => t) h2).trans (dvd_mul_left P k))
  apply fixed_of_multiple hk
  refine ⟨H,hH,eH,Nat.mul_dvd_mul_left k ?_⟩
  rw [denom_product hH eH]
  apply prod_dvd_prod_of_subset
  intro q hq
  obtain ⟨prime,hd⟩ := (mem_shifted hH).mp hq
  have hq2 := prime.two_le
  apply (mem q).mpr
  refine ⟨prime,?_⟩
  rw [F_eq hq2]
  refine max_le (by dsimp [B]; omega) (Finset.sup_le ?_)
  intro r _
  let p := r.val
  let e := (q-1).factorization p
  have hp : p.Prime := Nat.prime_of_mem_primeFactors r.property
  have he0 : 0 < e := hp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors r.property)
  have he : e ≤ k.factorization p + (if p ∈ s then 1 else 0) := by
    have hh := (Nat.factorization_le_iff_dvd (by omega : q-1 ≠ 0) hH.ne').mpr hd p
    simpa only [H,Nat.factorization_mul hk.ne' hP.ne',Finsupp.add_apply,expP] using hh
  change (if 2 ≤ e then p^e else F p) ≤ B
  split_ifs with he2
  · have he' : 1 ≤ k.factorization p := by split_ifs at he <;> omega
    have hpk := Nat.le_of_dvd hk ((hp.dvd_iff_one_le_factorization hk.ne').mpr he')
    have hpow := Nat.le_of_dvd hk (Nat.ordProj_dvd k p)
    have hle : e ≤ k.factorization p + 1 := by split_ifs at he <;> omega
    exact (Nat.pow_le_pow_right hp.pos hle).trans
      ((by simpa only [pow_succ] using Nat.mul_le_mul hpow hpk :
        p ^ (k.factorization p + 1) ≤ k*k).trans (by dsimp [B]; omega))
  · by_cases hmem : p ∈ s
    · exact ((mem p).mp hmem).2
    · rw [ite_eq_right hmem,add_zero] at he
      have hpk := Nat.le_of_dvd hk ((hp.dvd_iff_one_le_factorization hk.ne').mpr (he0.trans_le he))
      exact (F_le p hp.two_le).trans (by dsimp [B]; nlinarith [Nat.sub_le p 1])

private lemma bounded_of_factorial_fixed {B n : ℕ} (hn : 0 < n) (en : Even n)
    (heq : n = B.factorial * (bernoulli n).den) :
    ∀ q, q.Prime → F q ≤ B → q ≤ n := by
  have hk : B.factorial ∣ n := by rw [heq]; exact dvd_mul_right _ _
  have hD : (bernoulli n).den ∣ n := by
    conv_rhs => rw [heq]
    exact dvd_mul_left _ _
  have hall (q : ℕ) (hq : q.Prime) (hf : F q ≤ B) : q ∣ n := by
    induction q using Nat.strong_induction_on with
    | _ q ih =>
      have hq2 := hq.two_le
      refine dvd_trans ?_ hD
      rw [denom_product hn en]
      apply dvd_prod_of_mem (fun p : ℕ => p)
      apply (mem_shifted hn).mpr
      refine ⟨hq,(Nat.factorization_le_iff_dvd (by omega : q-1 ≠ 0) hn.ne').mp ?_⟩
      intro p
      by_cases hm : p ∈ (q-1).primeFactors
      · have hp := Nat.prime_of_mem_primeFactors hm
        by_cases he : 2 ≤ (q-1).factorization p
        · apply (hp.pow_dvd_iff_le_factorization hn.ne').mp
          exact (Nat.dvd_factorial (pow_pos hp.pos _) ((F_ge_of_proper hq2 hm he).trans hf)).trans hk
        · have := Nat.le_of_mem_primeFactors hm
          have hd := ih p (by omega) hp ((F_ge_of_simple hq2 hm (by omega)).trans hf)
          have := (hp.dvd_iff_one_le_factorization hn.ne').mp hd
          omega
      · have hz : (q-1).factorization p = 0 := Finsupp.notMem_support_iff.mp hm
        omega
  exact fun q hq hf => Nat.le_of_dvd hn (hall q hq hf)

/-- Ford–Luca Q3 holds precisely when every positive integer occurs as
n / denom(B_n) at a positive even index. -/
theorem all_sublevels_bounded_iff_bernoulli_ratios :
    (∀ B : ℕ, ∃ Y, ∀ q, q.Prime → F q ≤ B → q ≤ Y) ↔
    ∀ k : ℕ, 0 < k → ∃ n : ℕ, 0 < n ∧ Even n ∧ n = k * (bernoulli n).den := by
  refine ⟨fixed_of_bounded_sublevels,?_⟩
  intro h B
  obtain ⟨n,hn,en,heq⟩ := h B.factorial (Nat.factorial_pos B)
  exact ⟨n,bounded_of_factorial_fixed hn en heq⟩

end FordLuca
