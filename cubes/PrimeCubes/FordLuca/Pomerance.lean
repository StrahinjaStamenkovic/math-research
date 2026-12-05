import FordLuca.Final

/-!
# Pomerance's 1974 sufficient condition for a Carmichael counterexample is never met

Pomerance (*On Carmichael's conjecture*, Proc. AMS 43 (1974)) showed that if `n` satisfies
"`r² ∣ n` for every prime `r` with `r − 1 ∣ φ(n)`" then `φ(n)` has the single preimage `n`, and conjectured that no such
`n` exists. From Ford–Luca's Conjecture 2 (proved here under GRH) we deduce: for every `n ≥ 1` there is a prime `r` with
`r − 1 ∣ φ(n)` and `r² ∤ n`. Argument: Astra (ASTRA_RH3_CARMICHAEL.md).
-/

open ArithmeticFunction

namespace FordLuca

theorem pomerance_of_conj2 (hC2 : Conj2) (n : ℕ) (hn : 0 < n) :
    ∃ r : ℕ, r.Prime ∧ r - 1 ∣ n.totient ∧ ¬ r ^ 2 ∣ n := by
  classical
  by_contra hcon
  push Not at hcon
  set m := n.totient with hmdef
  have hm : 0 < m := Nat.totient_pos.2 hn
  -- primes with `r − 1 ∣ m` divide `m`
  have hrm : ∀ r, r.Prime → r - 1 ∣ m → r ∣ m := by
    intro r hr hd
    have h2 := Nat.totient_dvd_of_dvd (hcon r hr hd)
    rw [Nat.totient_prime_pow hr (by norm_num), pow_one] at h2
    exact (dvd_mul_right r _).trans h2
  -- the least prime power not dividing `m`
  have hPex : ∃ P, IsPrimePow P ∧ ¬ P ∣ m := by
    refine ⟨2 ^ m, (Nat.prime_two.isPrimePow).pow hm.ne', fun h => ?_⟩
    have := Nat.le_of_dvd hm h
    have := Nat.lt_two_pow_self (n := m)
    omega
  set P := Nat.find hPex with hPdef
  have hP : IsPrimePow P ∧ ¬ P ∣ m := Nat.find_spec hPex
  have hPmin : ∀ k, k < P → IsPrimePow k → k ∣ m := fun k hk hkp => by
    by_contra h; exact Nat.find_min hPex hk ⟨hkp, h⟩
  have hsmall : ∀ d, 0 < d → d < P → d ∣ m := by
    intro d hd hdP
    apply dvd_of_parts hd hm
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hv : 0 < d.factorization r := hrp.factorization_pos_of_dvd hd.ne' (Nat.dvd_of_mem_primeFactors hr)
    apply hPmin
    · exact lt_of_le_of_lt (Nat.ordProj_le r hd.ne') hdP
    · exact hrp.isPrimePow.pow hv.ne'
  obtain ⟨p, e, hp, he, hPe⟩ := (isPrimePow_nat_iff P).mp hP.1
  have hpP : p ≤ P := by rw [← hPe]; exact Nat.le_self_pow he.ne' p
  have hp1 : p - 1 ∣ m := by
    rcases Nat.eq_or_lt_of_le hp.two_le with h | h
    · rw [← h]; exact one_dvd _
    · exact hsmall _ (by omega) (by omega)
  have hpm : p ∣ m := hrm p hp hp1
  have he2 : 2 ≤ e := by
    by_contra h
    have : e = 1 := by omega
    rw [this, pow_one] at hPe
    exact hP.2 (hPe ▸ hpm)
  set a := e - 1 with ha
  have ha1 : 1 ≤ a := by omega
  have hPa : P = p ^ (a + 1) := by rw [← hPe]; congr 1; omega
  -- every prime `s` with `F s < P` has `s − 1 ∣ m`
  have hs : ∀ s, s.Prime → F s < P → s - 1 ∣ m := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hsp hFs
      rcases Nat.eq_or_lt_of_le hsp.two_le with h | h
      · rw [← h]; exact one_dvd _
      · apply dvd_of_parts (by omega) hm
        intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        by_cases hc : 2 ≤ (s - 1).factorization r
        · exact hsmall _ (pow_pos hrp.pos _) (lt_of_le_of_lt (F_ge_of_proper (by omega) hr hc) hFs)
        · have hc1 : (s - 1).factorization r = 1 := by
            have := hrp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hr)
            omega
          rw [hc1, pow_one]
          have hrs : r < s := by
            have := Nat.le_of_mem_primeFactors hr
            omega
          exact hrm r hrp (ih r hrs hrp (lt_of_le_of_lt (F_ge_of_simple (by omega) hr (by omega)) hFs))
  -- Conjecture 2 at `pᵃ`
  obtain ⟨q, hq, hpq, hFq⟩ := hC2 p a hp ha1
  have hq1 : q - 1 ∣ m := hs q hq (by rw [hPa]; exact hFq)
  have hqp : q ≠ p := by
    intro h
    have : p ∣ q - 1 := (dvd_pow_self p (by omega)).trans hpq
    rw [h] at this
    have h2 := hp.two_le
    have := Nat.le_of_dvd (by omega) this
    omega
  have hp2n := hcon p hp hp1
  have hq2n := hcon q hq hq1
  have hcop : Nat.Coprime (p ^ 2) (q ^ 2) :=
    Nat.Coprime.pow 2 2 ((Nat.coprime_primes hp hq).mpr (Ne.symm hqp))
  have hpq2 : p ^ 2 * q ^ 2 ∣ n := hcop.mul_dvd_of_dvd_of_dvd hp2n hq2n
  have htot := Nat.totient_dvd_of_dvd hpq2
  rw [Nat.totient_mul hcop, Nat.totient_prime_pow hp (by norm_num), Nat.totient_prime_pow hq (by norm_num),
    pow_one, pow_one] at htot
  apply hP.2
  rw [hPa]
  refine dvd_trans ?_ htot
  -- `p^(a+1) ∣ p (p−1) · q (q−1)`
  have h1 : p ^ (a + 1) ∣ p * (q - 1) := by
    rw [pow_succ, mul_comm]; exact mul_dvd_mul_left p hpq
  exact h1.trans ⟨(p - 1) * q, by ring⟩

/-- Dirichlet GRH implies that Pomerance's sufficient condition never holds. -/
theorem pomerance_of_GRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) (n : ℕ) (hn : 0 < n) :
    ∃ r : ℕ, r.Prime ∧ r - 1 ∣ n.totient ∧ ¬ r ^ 2 ∣ n :=
  pomerance_of_conj2 (conj2_of_GRH hGRH) n hn

end FordLuca
