import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

/-!
# Singleton fibers of the Schemmel totient `Φ_k` at every shift

`Φ_k` is multiplicative with `Φ_k(p^a) = p^(a-1) (p - k)` for `p > k` and `0` for `p ≤ k`
(Schemmel 1869). Subbarao–Yip (1989) proved Theorem 5.8 for `k = 2`: if every prime `r` with
`r - 2 ∣ Φ_2(x)` has `r² ∣ x`, then `x` is the only preimage of `Φ_2(x)`.

* `singleton_of_condition`: the same holds for every shift `k ≥ 1` (blueprint: Astra, Lemma 1).
* `phi78_singleton`: at `k = 78`, a member of Subbarao–Yip's §7 family (`k+1 = 79` and
  `2k+1 = 157` prime) for which they suggested a Carmichael analogue might hold, the value
  `979837 = 79²·157` has the single preimage `(79·157)²`. Hence that analogue fails at `k = 78`.
-/

open Finset

namespace SchemmelShift

/-- The Schemmel totient with shift `k`, given by its prime-power product (positive inputs). -/
def totient (k n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - k)

lemma prime_gt_of_mem {k n p : ℕ} (hm : totient k n ≠ 0) (hp : p ∈ n.primeFactors) : k < p := by
  by_contra! h
  apply hm
  exact prod_eq_zero hp (by rw [Nat.sub_eq_zero_of_le h, mul_zero])

lemma sub_dvd_of_mem {k n p : ℕ} (hp : p ∈ n.primeFactors) : p - k ∣ totient k n :=
  (dvd_mul_left (p - k) _).trans (dvd_prod_of_mem _ hp)

/-- The power-part of the product. -/
private lemma totient_split (k n : ℕ) :
    totient k n = (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) *
      ∏ p ∈ n.primeFactors, (p - k) := by
  unfold totient; rw [prod_mul_distrib]

private lemma factorization_prod_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (g : ℕ → ℕ) (q : ℕ) :
    (∏ p ∈ S, p ^ g p).factorization q = if q ∈ S then g q else 0 := by
  rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (hS p hp).ne_zero)]
  simp only [Finset.sum_apply']
  rw [Finset.sum_congr rfl (fun p hp => by rw [(hS p hp).factorization_pow])]
  simp only [Finsupp.single_apply]
  split_ifs with hq
  · rw [Finset.sum_eq_single q (fun p _ hpq => if_neg hpq) (fun h => absurd hq h), if_pos rfl]
  · exact Finset.sum_eq_zero fun p hp => if_neg (by rintro rfl; exact hq hp)

private lemma prime_dvd_prod_pow {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (g : ℕ → ℕ) {q : ℕ}
    (hq : q.Prime) (hd : q ∣ ∏ p ∈ S, p ^ g p) : q ∈ S := by
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hd
  have := (Nat.prime_dvd_prime_iff_eq hq (hS p hp)).mp (hq.dvd_of_dvd_pow hqp)
  exact this ▸ hp

/-- **Theorem 5.8 for every shift.** If every prime `r > k` with `r - k ∣ Φ_k(x)` satisfies
`r² ∣ x`, then `x` is the only positive preimage of `Φ_k(x)`. -/
theorem singleton_of_condition {k x : ℕ} (hx : 0 < x) (hm : totient k x ≠ 0)
    (H : ∀ r, r.Prime → k < r → r - k ∣ totient k x → r ^ 2 ∣ x)
    {y : ℕ} (hy : 0 < y) (hxy : totient k y = totient k x) : y = x := by
  classical
  set S := x.primeFactors
  set U := y.primeFactors
  have hS : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hU : ∀ p ∈ U, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hm' : totient k y ≠ 0 := hxy ▸ hm
  -- every prime of `x` occurs at least squared
  have hsq (p : ℕ) (hp : p ∈ S) : 2 ≤ x.factorization p := by
    have h2 := H p (hS p hp) (prime_gt_of_mem hm hp) (sub_dvd_of_mem hp)
    exact (hS p hp).pow_dvd_iff_le_factorization hx.ne' |>.mp h2
  -- the support of `y` lies in that of `x`
  have hUS : U ⊆ S := by
    intro p hp
    have h2 := H p (hU p hp) (prime_gt_of_mem hm' hp) (hxy ▸ sub_dvd_of_mem hp)
    exact Nat.mem_primeFactors.mpr ⟨hU p hp, (dvd_pow_self p two_ne_zero).trans h2, hx.ne'⟩
  -- cancel the common factor `∏_{p ∈ U} (p - k)`
  have hsplit : ∏ p ∈ S, (p - k) = (∏ p ∈ S \ U, (p - k)) * ∏ p ∈ U, (p - k) :=
    (prod_sdiff hUS).symm
  have hne : ∏ p ∈ U, (p - k) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => by have := prime_gt_of_mem hm' hp; omega
  have heq : (∏ p ∈ S, p ^ (x.factorization p - 1)) * ∏ p ∈ S \ U, (p - k) =
      ∏ p ∈ U, p ^ (y.factorization p - 1) := by
    have h := hxy
    rw [totient_split, totient_split, hsplit] at h
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hne)
    rw [mul_assoc]; exact h.symm
  -- no prime of `x` is missing from `y`
  have hSU : S = U := by
    refine (Finset.Subset.antisymm_iff).mpr ⟨fun p hp => ?_, hUS⟩
    by_contra hpU
    have hpd : p ∣ ∏ q ∈ S, q ^ (x.factorization q - 1) :=
      (dvd_pow_self p (by have := hsq p hp; omega)).trans
        (dvd_prod_of_mem (fun q => q ^ (x.factorization q - 1)) hp)
    exact hpU (prime_dvd_prod_pow hU _ (hS p hp) (heq ▸ hpd.trans (dvd_mul_right _ _)))
  have hpow : ∏ p ∈ S, p ^ (x.factorization p - 1) = ∏ p ∈ S, p ^ (y.factorization p - 1) := by
    have h := heq
    simp only [← hSU, sdiff_self, Finset.bot_eq_empty, prod_empty, mul_one] at h
    rw [h, hSU]
  apply Nat.eq_of_factorization_eq hy.ne' hx.ne'
  intro p
  by_cases hp : p ∈ S
  · have h1 := congrArg (fun n => n.factorization p) hpow
    simp only [factorization_prod_pow hS, if_pos hp] at h1
    have hpy : p ∈ U := hSU ▸ hp
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp
      (by rw [Nat.support_factorization]; exact hpy))
    have := hsq p hp
    omega
  · have hpx : p ∉ x.primeFactors := hp
    have hpy : p ∉ y.primeFactors := by rw [hSU] at hp; exact hp
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hpx hpy
    rw [hpx, hpy]

/-! ### The counterexample at `k = 78` -/

private lemma p79 : Nat.Prime 79 := by norm_num
private lemma p157 : Nat.Prime 157 := by norm_num

lemma totient_78 : totient 78 ((79 * 157) ^ 2) = 79 ^ 2 * 157 := by
  have hx : (79 * 157) ^ 2 = 79 ^ 2 * 157 ^ 2 := by ring
  have hpf : ((79 * 157) ^ 2).primeFactors = {79, 157} := by
    rw [hx, Nat.primeFactors_mul (by norm_num) (by norm_num),
      Nat.primeFactors_prime_pow (by norm_num) p79, Nat.primeFactors_prime_pow (by norm_num) p157]
    rfl
  have h79 : ((79 * 157) ^ 2).factorization 79 = 2 := by
    rw [hx, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      p79.factorization_pow, p157.factorization_pow]
    simp
  have h157 : ((79 * 157) ^ 2).factorization 157 = 2 := by
    rw [hx, Nat.factorization_mul (by norm_num) (by norm_num), Finsupp.add_apply,
      p79.factorization_pow, p157.factorization_pow]
    simp
  rw [totient, hpf, prod_pair (by norm_num), h79, h157]
  norm_num

/-- The divisors of `79² · 157`. -/
private lemma divisors_cases {d : ℕ} (hd : d ∣ 79 ^ 2 * 157) :
    d = 1 ∨ d = 79 ∨ d = 79 ^ 2 ∨ d = 157 ∨ d = 79 * 157 ∨ d = 79 ^ 2 * 157 := by
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow p79).mp ha
  rcases (Nat.dvd_prime p157).mp hb with rfl | rfl <;>
    interval_cases i <;> simp

/-- At `k = 78` the value `979837 = 79²·157` has exactly one preimage, `(79·157)²`. -/
theorem phi78_singleton :
    totient 78 ((79 * 157) ^ 2) = 979837 ∧
    ∀ y, 0 < y → totient 78 y = 979837 → y = (79 * 157) ^ 2 := by
  refine ⟨by rw [totient_78]; norm_num, fun y hy hxy => ?_⟩
  apply singleton_of_condition (by norm_num) (by rw [totient_78]; norm_num) _ hy
    (by rw [hxy, totient_78]; norm_num)
  intro r hr hkr hd
  rw [totient_78] at hd
  rcases divisors_cases hd with h | h | h | h | h | h <;>
    (have hr' : r = 78 + (r - 78) := by omega) <;> rw [h] at hr' <;> subst hr' <;>
    first | (exfalso; norm_num at hr; done) | norm_num

end SchemmelShift
