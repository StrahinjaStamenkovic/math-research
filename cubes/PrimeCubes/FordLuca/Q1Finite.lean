import FordLuca.Q1TableCheck

/-! # Ford–Luca Question 1 for prime powers below `2^30` -/

namespace FordLuca

attribute [local irreducible] q1Rows q1Pairs q1BlockOK validRow

set_option maxHeartbeats 1000000 in
/-- Every proper prime power below `2^30` occurs at the root and as the maximum. -/
theorem q1_of_small {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hsmall : p ^ a < 2 ^ 30) :
    ∃ q, q.Prime ∧ p ^ a ∣ q - 1 ∧ ¬ p ^ (a + 1) ∣ q - 1 ∧ F q = p ^ a := by
  have hp2 := hp.two_le
  have hpcap : p < 32768 := by
    by_contra! h
    have hsq : 32768 ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h 2
    have hpow := Nat.pow_le_pow_right hp.pos ha
    omega
  have hacap : a < 30 := by
    by_contra! h
    have hpow : 2 ^ 30 ≤ p ^ a :=
      (Nat.pow_le_pow_left hp2 30).trans (Nat.pow_le_pow_right hp.pos h)
    omega
  let block := p / 1024
  have hblock : block < 32 := by dsimp [block]; omega
  have hpair : (p, a) ∈ q1Pairs block := by
    rw [q1Pairs, List.mem_flatMap]
    refine ⟨p, ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨?_, by simp [hp2, noSmallDiv_of_prime hp (by omega)]⟩
      rw [List.mem_range']
      exact ⟨p % 1024, Nat.mod_lt _ (by decide), by dsimp [block]; omega⟩
    · apply List.mem_map_of_mem
      simp only [List.mem_filter, decide_eq_true_eq]
      refine ⟨?_, hsmall⟩
      rw [List.mem_range']
      exact ⟨a - 2, by omega, by omega⟩
  have hok := q1TableChecked hblock
  simp only [q1BlockOK, Bool.and_eq_true, beq_iff_eq] at hok
  obtain ⟨hvalid, hcomplete⟩ := hok
  rw [← hcomplete, List.mem_map] at hpair
  obtain ⟨⟨p', a', k, b⟩, hrow, heq⟩ := hpair
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hp', ha'⟩ := heq
  subst p'
  subst a'
  have hgood := List.all_eq_true.mp hvalid (p, a, k, b) hrow
  change validRow a p k b = true at hgood
  obtain ⟨hprime, hfac, hk, hkm, hpk⟩ :=
    validRow_prime (a := a) (p := p) (k := k) (b := b) hp (by omega : 1 ≤ a) hgood
  set q := k * p ^ a + 1 with hq
  have hqm : q - 1 = k * p ^ a := by omega
  have hq0 : q - 1 ≠ 0 := by have := hprime.two_le; omega
  have hd : p ^ a ∣ q - 1 := ⟨k, by rw [hqm, mul_comm]⟩
  have hf : (q - 1).factorization p = a := by rw [hqm, hfac]
  have hmem : p ∈ (q - 1).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hp, (dvd_pow_self p (by omega)).trans hd, hq0⟩
  refine ⟨q, hprime, hd, ?_, le_antisymm ?_ ?_⟩
  · rw [hp.pow_dvd_iff_le_factorization hq0, hf]
    omega
  · exact (F_le_of_witness hp (by omega) hq hk hpk).trans (max_le le_rfl hkm.le)
  · simpa only [hf] using F_ge_of_proper hprime.two_le hmem (by omega)

end FordLuca
