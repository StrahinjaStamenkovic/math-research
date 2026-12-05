import FordLuca.Schemmel6.Tree
import FordLuca.Theorem1

/-! # The Schemmel totient with shift 6 and the singleton condition

`Φ₆(n) = ∏_{p^e ∥ n} p^(e-1) (p - 6)` (zero as soon as a prime `p ≤ 6` divides `n`).
From shifted tree witnesses we show: every positive `n` with `Φ₆(n) ≠ 0` and `5 ∣ Φ₆(n)` has
a prime `r > 6` with `r − 6 ∣ Φ₆(n)` and `r² ∤ n`, so the analogue of Subbarao–Yip's
Theorem 5.8 condition fails for such `n` (blueprint: ASTRA_SCHEMMEL_K.md, Lemma 7). -/

open Finset

namespace Schemmel6

def totient (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 6)

lemma totient_prime_pow {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) :
    totient (p ^ e) = p ^ (e - 1) * (p - 6) := by
  simp [totient, Nat.primeFactors_prime_pow he hp, hp.factorization_pow]

lemma totient_dvd_of_dvd {d n : ℕ} (hd : d ∣ n) (hn : n ≠ 0) : totient d ∣ totient n := by
  have hd₀ := ne_zero_of_dvd_ne_zero hn hd
  unfold totient
  refine dvd_trans ?_ (prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hn))
  apply prod_dvd_prod_of_dvd
  intro p _
  exact mul_dvd_mul (pow_dvd_pow p (Nat.sub_le_sub_right ((Nat.factorization_le_iff_dvd hd₀ hn).mpr hd p) 1))
    dvd_rfl

lemma totient_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcop : m.Coprime n) :
    totient (m * n) = totient m * totient n := by
  have hdis := hcop.disjoint_primeFactors
  simp only [totient, Nat.primeFactors_mul hm hn, prod_union hdis, Nat.factorization_mul hm hn,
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

lemma prime_coprime_six {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) (h3 : r ≠ 3) : r.Coprime 6 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num]
  exact Nat.Coprime.mul_right ((Nat.coprime_primes hr Nat.prime_two).mpr h2)
    ((Nat.coprime_primes hr Nat.prime_three).mpr h3)

lemma ne_two_three_of_dvd_sub_six {r s : ℕ} (hr : r.Prime) (hs : s.Prime) (hs₇ : 7 ≤ s)
    (hd : r ∣ s - 6) : r ≠ 2 ∧ r ≠ 3 := by
  have key : ∀ q, q.Prime → q ∣ 6 → q ∣ s - 6 → False := by
    intro q hq h6 hq'
    have h := Nat.dvd_add hq' h6
    rw [show s - 6 + 6 = s by omega] at h
    have := (Nat.prime_dvd_prime_iff_eq hq hs).mp h
    have := Nat.le_of_dvd (by norm_num) h6
    omega
  constructor
  · rintro rfl; exact key 2 Nat.prime_two (by norm_num) hd
  · rintro rfl; exact key 3 Nat.prime_three (by norm_num) hd

/-- Shift-6 tree witnesses rule out the singleton condition whenever `5 ∣ Φ₆(n)`. -/
theorem condition_fails_of_witnesses (hW : Witnesses) (n : ℕ) (hn : 0 < n)
    (hm₀ : totient n ≠ 0) (h5 : 5 ∣ totient n) :
    ∃ r : ℕ, r.Prime ∧ 7 ≤ r ∧ r - 6 ∣ totient n ∧ ¬ r ^ 2 ∣ n := by
  classical
  by_contra hcon
  push Not at hcon
  set m := totient n with hmdef
  have hm : 0 < m := Nat.pos_of_ne_zero hm₀
  have hrm : ∀ r, r.Prime → 7 ≤ r → r - 6 ∣ m → r ∣ m := by
    intro r hr hr₇ hd
    have h2 := totient_dvd_of_dvd (hcon r hr hr₇ hd) hn.ne'
    rw [totient_prime_pow hr (by decide), show 2 - 1 = 1 by decide, pow_one] at h2
    exact (dvd_mul_right r _).trans h2
  have hPex : ∃ P, IsPrimePow P ∧ P.Coprime 6 ∧ ¬ P ∣ m := by
    refine ⟨5 ^ m, Nat.prime_five.isPrimePow.pow hm.ne', Nat.Coprime.pow_left _ (by norm_num),
      fun h => ?_⟩
    have hlt : m < 5 ^ m := Nat.lt_pow_self (by norm_num)
    exact hlt.not_ge (Nat.le_of_dvd hm h)
  let P := Nat.find hPex
  have hP : IsPrimePow P ∧ P.Coprime 6 ∧ ¬ P ∣ m := Nat.find_spec hPex
  have hPmin : ∀ k, k < P → IsPrimePow k → k.Coprime 6 → k ∣ m := by
    intro k hk hkp hko
    by_contra h
    exact Nat.find_min hPex hk ⟨hkp, hko, h⟩
  have hsmall : ∀ d, 0 < d → d.Coprime 6 → d < P → d ∣ m := by
    intro d hd hdo hdP
    apply FordLuca.dvd_of_parts hd hm
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hv := hrp.factorization_pos_of_dvd hd.ne' (Nat.dvd_of_mem_primeFactors hr)
    exact hPmin _ ((Nat.ordProj_le r hd.ne').trans_lt hdP) (hrp.isPrimePow.pow hv.ne')
      (Nat.Coprime.coprime_dvd_left (Nat.ordProj_dvd d r) hdo)
  obtain ⟨p, e, hp, he, hPe⟩ := (isPrimePow_nat_iff P).mp hP.1
  have hpP : p ≤ P := by rw [← hPe]; exact Nat.le_self_pow he.ne' p
  have hpcop : p.Coprime 6 := Nat.Coprime.coprime_dvd_left (hPe ▸ dvd_pow_self p he.ne') hP.2.1
  have hp57 : p = 5 ∨ 7 ≤ p := by
    have h2 : p ≠ 2 := by rintro rfl; norm_num at hpcop
    have h3 : p ≠ 3 := by rintro rfl; norm_num at hpcop
    have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
    have h6 : p ≠ 6 := by rintro rfl; norm_num at hp
    have := hp.two_le
    omega
  have hp₅ : 5 ≤ p := by rcases hp57 with h | h <;> omega
  have hpm6 : 7 ≤ p → p - 6 ∣ m := by
    intro hp₇
    have hcop' : (p - 6).Coprime 6 := (Nat.coprime_sub_self_left (by omega)).mpr hpcop
    exact hsmall _ (by omega) hcop' (by omega)
  -- the exponent of the missing power is at least two
  have he2 : 2 ≤ e := by
    by_contra! h
    have he1 : e = 1 := by omega
    rw [he1, pow_one] at hPe
    apply hP.2.2
    rw [← hPe]
    rcases hp57 with rfl | hp₇
    · exact h5
    · exact hrm p hp hp₇ (hpm6 hp₇)
  let a := e - 1
  have ha : 1 ≤ a := by dsimp [a]; omega
  have hPa : P = p ^ (a + 1) := by rw [← hPe]; congr 1; dsimp [a]; omega
  -- tree descent: small trees give divisors of `m`
  have hs : ∀ s, s.Prime → 7 ≤ s → F s < P → s - 6 ∣ m := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hsp hs₇ hFs
      apply FordLuca.dvd_of_parts (by omega) hm
      intro r hr
      have hrp := Nat.prime_of_mem_primeFactors hr
      have hrd := Nat.dvd_of_mem_primeFactors hr
      obtain ⟨h2, h3⟩ := ne_two_three_of_dvd_sub_six hrp hsp hs₇ hrd
      have hrcop := prime_coprime_six hrp h2 h3
      by_cases hc : 2 ≤ (s - 6).factorization r
      · exact hsmall _ (pow_pos hrp.pos _) (Nat.Coprime.pow_left _ hrcop)
          ((F_ge_of_proper hs₇ hr hc).trans_lt hFs)
      · have hc1 : (s - 6).factorization r = 1 := by
          have := hrp.factorization_pos_of_dvd (by omega) hrd
          omega
        rw [hc1, pow_one]
        have hFr := (F_ge_of_simple hs₇ hr (by omega)).trans_lt hFs
        by_cases hr₇ : 7 ≤ r
        · have hrs : r < s := by have := Nat.le_of_mem_primeFactors hr; omega
          exact hrm r hrp hr₇ (ih r hrs hrp hr₇ hFr)
        · rw [F_small (by omega)] at hFr
          exact hsmall r hrp.pos hrcop hFr
  have hgood : ∀ q, Good p a q →
      q.Prime ∧ p ^ a ∣ q - 6 ∧ q - 6 ∣ m ∧ q ^ 2 ∣ n ∧ q ≠ p := by
    rintro q ⟨hq, hq₇, hpq, _, hFq⟩
    have hq6 := hs q hq hq₇ (hPa ▸ hFq)
    refine ⟨hq, hpq, hq6, hcon q hq hq₇ hq6, ?_⟩
    rintro rfl
    have hd := (dvd_pow_self q (by omega : a ≠ 0)).trans hpq
    have h6 := Nat.dvd_sub (dvd_refl q) hd
    rw [show q - (q - 6) = 6 by omega] at h6
    have := Nat.le_of_dvd (by norm_num) h6
    omega
  obtain ⟨q₁, q₂, g₁, g₂, hne⟩ := hW p a hp hp₅ ha
  apply hP.2.2
  rw [hPa]
  rcases hp57 with rfl | hp₇
  · obtain ⟨hq₁, hpq₁, _, hq₁n, _⟩ := hgood q₁ g₁
    obtain ⟨hq₂, hpq₂, _, hq₂n, _⟩ := hgood q₂ g₂
    have hcop := Nat.Coprime.pow 2 2 ((Nat.coprime_primes hq₁ hq₂).mpr (hne rfl))
    have hd := hcop.mul_dvd_of_dvd_of_dvd hq₁n hq₂n
    have htot := totient_dvd_of_dvd hd hn.ne'
    rw [totient_mul (pow_ne_zero 2 hq₁.ne_zero) (pow_ne_zero 2 hq₂.ne_zero) hcop, totient_prime_pow hq₁ (by decide),
      totient_prime_pow hq₂ (by decide), show 2 - 1 = 1 by decide, pow_one, pow_one] at htot
    have h55 : 5 ^ (a + 1) ∣ 5 ^ a * 5 ^ a := by
      rw [← pow_add]; exact pow_dvd_pow 5 (by omega)
    exact h55.trans ((Nat.mul_dvd_mul hpq₁ hpq₂).trans
      ((show (q₁ - 6) * (q₂ - 6) ∣ q₁ * (q₁ - 6) * (q₂ * (q₂ - 6)) from ⟨q₁ * q₂, by ring⟩).trans htot))
  · obtain ⟨hq, hpq, _, hqn, hqp⟩ := hgood q₁ g₁
    have hp2 : p ^ 2 ∣ n := hcon p hp hp₇ (hpm6 hp₇)
    have hcop := Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp hq).mpr hqp.symm)
    have hd := hcop.mul_dvd_of_dvd_of_dvd hp2 hqn
    have htot := totient_dvd_of_dvd hd hn.ne'
    rw [totient_mul (pow_ne_zero 2 hp.ne_zero) (pow_ne_zero 2 hq.ne_zero) hcop, totient_prime_pow hp (by decide),
      totient_prime_pow hq (by decide), show 2 - 1 = 1 by decide, pow_one, pow_one] at htot
    have hd' : p ^ (a + 1) ∣ p * (q₁ - 6) := by
      rw [pow_succ, mul_comm]; exact mul_dvd_mul_left p hpq
    exact hd'.trans ((show p * (q₁ - 6) ∣ p * (p - 6) * (q₁ * (q₁ - 6)) from
      ⟨(p - 6) * q₁, by ring⟩).trans htot)

end Schemmel6
