import FordLuca.BernoulliFixed

/-!
# Carmichael–Klee Case I primes have `F ≤ 4`

Ford's Case I construction is from Schlafly–Wagon, and Ford, *The number of solutions of φ(x) = m*,
§7.3. It starts from `7, 13, 43` and adjoins primes `P` with `P - 1 = 6k` or `P - 1 = 12k`, where
`k` is a product of distinct earlier primes above `3`.

`F_le_four_of_rule`: if `P - 1 = 2^a · 3 · k` with `a ∈ {1, 2}`, and `k` squarefree with all prime
factors above `3` of value `F ≤ 4`, then `F P ≤ 4`.
- The proper prime powers of `P - 1` are at most `2² = 4`.
- `F 2 = F 3 = 1`, and every other prime factor is simple with value at most `4`.

By induction every Case I prime lies in the level-four set. `prod_dvd_bernoulli_fixed` then makes the
product of any finite set of such primes divide a positive even solution of `n = 2·denom(B_n)`. Ford
reports 126,520,174 Case I primes with product above `10^5,001,850,000`, which makes that the lower
bound for such an `n` (`bounded_four_iff_bernoulli_fixed`; OEIS A229289).
-/

open Finset

namespace FordLuca

lemma F_three : F 3 = 1 := by
  rw [F_eq (by norm_num)]
  apply le_antisymm _ (le_max_left _ _)
  refine max_le le_rfl (Finset.sup_le fun r _ => ?_)
  obtain ⟨r, hr⟩ := r
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hr2 : r = 2 := (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).1 (Nat.dvd_of_mem_primeFactors hr)
  subst hr2
  have hf : (3 - 1 : ℕ).factorization 2 = 1 := Nat.prime_two.factorization_self
  simp only [hf]
  simp [F_two]

/-- **The Case I rule keeps `F ≤ 4`.** -/
theorem F_le_four_of_rule {P a k : ℕ} (hP : 2 ≤ P) (ha : a = 1 ∨ a = 2)
    (hPk : P - 1 = 2 ^ a * 3 * k) (hk0 : 0 < k) (hksq : Squarefree k)
    (hk : ∀ r ∈ k.primeFactors, 3 < r ∧ F r ≤ 4) : F P ≤ 4 := by
  have h2a : 2 ^ a ≠ 0 := by positivity
  have hfac : ∀ r, (P - 1).factorization r =
      Finsupp.single 2 a r + Finsupp.single 3 1 r + k.factorization r := by
    intro r
    rw [hPk, Nat.factorization_mul (by positivity) hk0.ne', Nat.factorization_mul h2a (by norm_num),
      Nat.Prime.factorization_pow Nat.prime_two, Nat.prime_three.factorization]
    simp only [Finsupp.add_apply]
  have hk2 : k.factorization 2 = 0 := by
    by_contra h
    have : 2 ∈ k.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_two,
      Nat.dvd_of_factorization_pos h, hk0.ne'⟩
    exact absurd (hk 2 this).1 (by norm_num)
  have hk3 : k.factorization 3 = 0 := by
    by_contra h
    have : 3 ∈ k.primeFactors := Nat.mem_primeFactors.2 ⟨Nat.prime_three,
      Nat.dvd_of_factorization_pos h, hk0.ne'⟩
    exact absurd (hk 3 this).1 (by norm_num)
  rw [F_eq hP]
  refine max_le (by norm_num) (Finset.sup_le fun r _ => ?_)
  obtain ⟨r, hr⟩ := r
  have hrp := Nat.prime_of_mem_primeFactors hr
  simp only
  rw [hfac r]
  by_cases h2 : r = 2
  · subst h2
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by norm_num), hk2]
    rcases ha with rfl | rfl
    · simp [F_two]
    · norm_num
  by_cases h3 : r = 3
  · subst h3
    rw [Finsupp.single_eq_of_ne (by norm_num), Finsupp.single_eq_same, hk3]
    simp [F_three]
  · have hrk : r ∈ k.primeFactors := by
      have hdvd := Nat.dvd_of_mem_primeFactors hr
      rw [hPk] at hdvd
      rcases (Nat.Prime.dvd_mul hrp).1 hdvd with h | h
      · rcases (Nat.Prime.dvd_mul hrp).1 h with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).1 (hrp.dvd_of_dvd_pow h)) h2
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).1 h) h3
      · exact Nat.mem_primeFactors.2 ⟨hrp, h, hk0.ne'⟩
    have hle1 : k.factorization r ≤ 1 := hksq.natFactorization_le_one r
    rw [Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3, zero_add, zero_add,
      if_neg (by omega)]
    exact (hk r hrk).2

/-- The three Case I seeds. -/
theorem F_seven : F 7 ≤ 4 := F_le_four_of_rule (a := 1) (k := 1) (by norm_num) (Or.inl rfl)
  (by norm_num) one_pos squarefree_one (by simp)

theorem F_thirteen : F 13 ≤ 4 := F_le_four_of_rule (a := 2) (k := 1) (by norm_num) (Or.inr rfl)
  (by norm_num) one_pos squarefree_one (by simp)

theorem F_fortythree : F 43 ≤ 4 := by
  refine F_le_four_of_rule (a := 1) (k := 7) (by norm_num) (Or.inl rfl) (by norm_num) (by norm_num)
    (Nat.prime_seven.squarefree) ?_
  intro r hr
  rw [Nat.prime_seven.primeFactors, Finset.mem_singleton] at hr
  subst hr
  exact ⟨by norm_num, F_seven⟩

/-- Any finite set of primes of value at most `4` has its product, doubled, dividing every positive
even solution of `n = 2·denom(B_n)`. -/
theorem prod_dvd_bernoulli_fixed {n : ℕ} (hn : 0 < n) (en : Even n)
    (heq : n = 2 * (bernoulli n).den) (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ F p ≤ 4) :
    2 * ∏ p ∈ T, p ∣ n := by
  refine dvd_trans ?_ (fourProduct_dvd_of_twice_den_dvd hn en (dvd_of_eq heq.symm) (T.sup id))
  apply Nat.mul_dvd_mul_left
  apply prod_dvd_prod_of_subset
  intro p hp
  simp only [fourPrefix, mem_filter, mem_range]
  exact ⟨Nat.lt_succ_of_le (Finset.le_sup (f := id) hp), (hT p hp).1, (hT p hp).2⟩

end FordLuca
