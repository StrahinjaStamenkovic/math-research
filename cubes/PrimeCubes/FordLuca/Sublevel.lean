import FordLuca.Count

namespace FordLuca

/-- Each fixed sublevel of F is closed under taking prime factors of q−1,
as required by Ford's thin-set theorem. -/
theorem F_le_of_dvd_sub_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hd : p ∣ q-1) : F p ≤ F q := by
  have hm := (Nat.mem_primeFactors.mpr ⟨hp,hd,by have := hq.two_le; omega⟩)
  by_cases hh : 2 ≤ (q-1).factorization p
  · have hpow := Nat.le_self_pow (by omega : (q-1).factorization p ≠ 0) p
    exact (F_le p hp.two_le).trans ((Nat.sub_le _ _).trans
      (hpow.trans (F_ge_of_proper hq.two_le hm hh)))
  · exact F_ge_of_simple hq.two_le hm (by omega)

/-- No fixed sublevel contains all primes, even after dropping any finite prefix. -/
theorem exists_prime_F_gt (B N : ℕ) : ∃ q, q.Prime ∧ N < q ∧ B < F q := by
  let a := B+2
  obtain ⟨q,hq,hN,hm⟩ := Nat.exists_prime_gt_modEq_one (k := 2^a) N (by positivity)
  have hq2 := hq.two_le
  have hd : 2^a ∣ q-1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp hm.symm
  have he := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : q-1 ≠ 0)).mp hd
  have ha : 2 ≤ a := by dsimp [a]; omega
  have hdiv := (dvd_pow_self 2 (by omega : a ≠ 0)).trans hd
  have hl := F_ge_of_proper hq2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hdiv,by omega⟩)
    (ha.trans he)
  exact ⟨q,hq,hN,(by exact (by dsimp [a]; omega : B ≤ a).trans_lt (Nat.lt_two_pow_self (n := a)) : B < 2^a).trans_le
    ((Nat.pow_le_pow_right (by decide : 0 < 2) he).trans hl)⟩

end FordLuca
