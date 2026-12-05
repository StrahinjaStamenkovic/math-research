import FordLuca.Schemmel.Tree
import FordLuca.Theorem1

/-! # The hypothesis of Subbarao–Yip, Theorem 5.8 -/

open Finset

namespace Schemmel

/-- The second Schemmel totient on positive integers, given by its prime-power product. -/
def totientTwo (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 2)

lemma totientTwo_prime_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    totientTwo (p ^ e) = p ^ (e - 1) * (p - 2) := by
  simp [totientTwo, Nat.primeFactors_prime_pow he hp, hp.factorization_pow]

lemma totientTwo_dvd_of_dvd {d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) :
    totientTwo d ∣ totientTwo n := by
  have hd₀ := ne_zero_of_dvd_ne_zero hn hd
  unfold totientTwo
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hn))
  apply prod_dvd_prod_of_dvd
  intro p _
  exact mul_dvd_mul (pow_dvd_pow p (Nat.sub_le_sub_right ((Nat.factorization_le_iff_dvd hd₀ hn).mpr hd p) 1))
    dvd_rfl

lemma totientTwo_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : m.Coprime n) :
    totientTwo (m * n) = totientTwo m * totientTwo n := by
  have hdis := hcop.disjoint_primeFactors
  simp only [totientTwo, Nat.primeFactors_mul hm hn, prod_union hdis, Nat.factorization_mul hm hn,
    Finsupp.add_apply]
  congr 1
  · apply prod_congr rfl
    intro p hp
    have hnot := Finset.disjoint_left.mp hdis hp
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hnot
    rw [hnot, add_zero]
  · apply prod_congr rfl
    intro p hp
    have hnot := Finset.disjoint_right.mp hdis hp
    rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hnot
    rw [hnot, zero_add]

lemma totientTwo_pos_of_odd {n : ℕ} (hn : Odd n) : 0 < totientTwo n := by
  apply prod_pos
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp₃ := prime_three_le_of_dvd_odd hprime hn (Nat.dvd_of_mem_primeFactors hp)
  exact Nat.mul_pos (pow_pos hprime.pos _) (by omega)

lemma totientTwo_eq_zero_of_even {n : ℕ} (hn : n ≠ 0) (he : Even n) : totientTwo n = 0 := by
  unfold totientTwo
  apply prod_eq_zero (i := 2)
  · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he, hn⟩
  · simp

/-- Shifted tree witnesses rule out the sufficient condition for a singleton fiber of the second
Schemmel totient in Subbarao–Yip, Theorem 5.8. -/
theorem subbarao_yip_of_shifted (hW : ShiftedWitnesses) (n : ℕ) (hn : 0 < n) :
    ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ r - 2 ∣ totientTwo n ∧ ¬ r ^ 2 ∣ n := by
  classical
  rcases Nat.even_or_odd n with hne | hno
  · let r := (2 * n + 1).minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrd : r ∣ 2 * n + 1 := Nat.minFac_dvd _
    have hr₃ := prime_three_le_of_dvd_odd hr (show Odd (2 * n + 1) from ⟨n, rfl⟩) hrd
    refine ⟨r, hr, hr₃, by rw [totientTwo_eq_zero_of_even hn.ne' hne]; exact dvd_zero _, ?_⟩
    intro h
    have hdn := (dvd_pow_self r (by decide : 2 ≠ 0)).trans h
    have htwo : r ∣ 2 * n := hdn.mul_left 2
    have hone : r ∣ 1 := by
      have hd := Nat.dvd_sub hrd htwo
      rwa [show (2 * n + 1) - 2 * n = 1 by omega] at hd
    exact hr.ne_one (Nat.dvd_one.mp hone)
  · by_contra hcon
    push Not at hcon
    let m := totientTwo n
    have hm : 0 < m := totientTwo_pos_of_odd hno
    have hrm : ∀ r, r.Prime → 3 ≤ r → r - 2 ∣ m → r ∣ m := by
      intro r hr hr₃ hd
      have h2 := totientTwo_dvd_of_dvd (hcon r hr hr₃ hd) hn.ne'
      rw [totientTwo_prime_pow hr (by decide), show 2 - 1 = 1 by decide, pow_one] at h2
      exact (dvd_mul_right r _).trans h2
    have hPex : ∃ P, IsPrimePow P ∧ Odd P ∧ ¬ P ∣ m := by
      refine ⟨3 ^ m, Nat.prime_three.isPrimePow.pow hm.ne', (show Odd 3 by decide).pow, fun h => ?_⟩
      have hlt := Nat.lt_two_pow_self (n := m)
      exact (hlt.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) m)).not_ge (Nat.le_of_dvd hm h)
    let P := Nat.find hPex
    have hP : IsPrimePow P ∧ Odd P ∧ ¬ P ∣ m := Nat.find_spec hPex
    have hPmin : ∀ k, k < P → IsPrimePow k → Odd k → k ∣ m := by
      intro k hk hkp hko
      by_contra h
      exact Nat.find_min hPex hk ⟨hkp, hko, h⟩
    have hsmall : ∀ d, 0 < d → Odd d → d < P → d ∣ m := by
      intro d hd hdo hdP
      apply FordLuca.dvd_of_parts hd hm
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hv := hrp.factorization_pos_of_dvd hd.ne' (Nat.dvd_of_mem_primeFactors hr)
      exact hPmin _ ((Nat.ordProj_le r hd.ne').trans_lt hdP) (hrp.isPrimePow.pow hv.ne')
        (hdo.of_dvd_nat (Nat.ordProj_dvd d r))
    obtain ⟨p, e, hp, he, hPe⟩ := (isPrimePow_nat_iff P).mp hP.1
    have hpPdvd : p ∣ P := hPe ▸ dvd_pow_self p he.ne'
    have hp₃ := prime_three_le_of_dvd_odd hp hP.2.1 hpPdvd
    have hpP : p ≤ P := by rw [← hPe]; exact Nat.le_self_pow he.ne' p
    have hp2 : p - 2 ∣ m :=
      hsmall _ (by omega) (odd_sub_two hp₃ (hP.2.1.of_dvd_nat hpPdvd)) (by omega)
    have hpm := hrm p hp hp₃ hp2
    have he2 : 2 ≤ e := by
      by_contra! h
      have : e = 1 := by omega
      rw [this, pow_one] at hPe
      exact hP.2.2 (hPe ▸ hpm)
    let a := e - 1
    have ha : 1 ≤ a := by dsimp [a]; omega
    have hPa : P = p ^ (a + 1) := by rw [← hPe]; congr 1; dsimp [a]; omega
    have hs : ∀ s, s.Prime → 3 ≤ s → F s < P → s - 2 ∣ m := by
      intro s
      induction s using Nat.strong_induction_on with
      | _ s ih =>
        intro hsp hs₃ hFs
        have hodd := odd_sub_two hs₃ (hsp.odd_of_ne_two (by omega))
        apply FordLuca.dvd_of_parts (by omega) hm
        intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        have hr₃ := prime_three_le_of_dvd_odd hrp hodd (Nat.dvd_of_mem_primeFactors hr)
        by_cases hc : 2 ≤ (s - 2).factorization r
        · exact hsmall _ (pow_pos hrp.pos _) (hodd.of_dvd_nat (Nat.ordProj_dvd _ _))
            ((F_ge_of_proper hs₃ hr hc).trans_lt hFs)
        · have hc1 : (s - 2).factorization r = 1 := by
            have := hrp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hr)
            omega
          rw [hc1, pow_one]
          have hrs : r < s := by have := Nat.le_of_mem_primeFactors hr; omega
          exact hrm r hrp hr₃ (ih r hrs hrp hr₃ ((F_ge_of_simple hs₃ hr (by omega)).trans_lt hFs))
    obtain ⟨q, hq, hq₃, hpq, _, hFq⟩ := hW p a hp hp₃ ha
    have hq2 : q - 2 ∣ m := hs q hq hq₃ (hPa ▸ hFq)
    have hqp : q ≠ p := by
      intro h
      have hd := (dvd_pow_self p (by omega : a ≠ 0)).trans hpq
      rw [h] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
    have hcop := (Nat.coprime_primes hp hq).mpr hqp.symm
    have hpow := Nat.Coprime.pow 2 2 hcop
    have hd := hpow.mul_dvd_of_dvd_of_dvd (hcon p hp hp₃ hp2) (hcon q hq hq₃ hq2)
    have htot := totientTwo_dvd_of_dvd hd hn.ne'
    rw [totientTwo_mul (by positivity) (by positivity) hpow,
      totientTwo_prime_pow hp (by decide), totientTwo_prime_pow hq (by decide),
      show 2 - 1 = 1 by decide, pow_one, pow_one] at htot
    apply hP.2.2
    rw [hPa]
    have hd' : p ^ (a + 1) ∣ p * (q - 2) := by
      rw [pow_succ, mul_comm]; exact mul_dvd_mul_left p hpq
    exact hd'.trans ((show p * (q - 2) ∣ p * (p - 2) * (q * (q - 2)) from
      ⟨(p - 2) * q, by ring⟩).trans htot)

end Schemmel
