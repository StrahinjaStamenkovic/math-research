import FordLuca.Basic

/-! # Ford–Luca, Theorem 1: Conjecture 2 implies Conjecture 1 -/

open ArithmeticFunction

namespace FordLuca

/-- `d ∣ L` as soon as every full prime-power part of `d` divides `L`. -/
lemma dvd_of_parts {d L : ℕ} (hd : 0 < d) (hL : 0 < L)
    (h : ∀ r ∈ d.primeFactors, r ^ d.factorization r ∣ L) : d ∣ L := by
  rw [← Nat.factorization_le_iff_dvd hd.ne' hL.ne']
  intro r
  by_cases hr : r ∈ d.primeFactors
  · exact ((Nat.prime_of_mem_primeFactors hr).pow_dvd_iff_le_factorization hL.ne').mp (h r hr)
  · rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hr)]
    exact Nat.zero_le _

lemma carmichael_odd_prime_pow {p j : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hj : 0 < j) :
    carmichael (p ^ j) = p ^ (j - 1) * (p - 1) := by
  rw [carmichael_pow_of_prime_ne_two j hp h2, Nat.totient_prime_pow hp hj]

theorem conj2_imp_conj1 (hC2 : Conj2) : Conj1 := by
  classical
  by_contra hc
  have hex : ∃ n, Bad n := by
    simp only [Conj1, not_forall, not_exists] at hc
    obtain ⟨n, hn, hall⟩ := hc
    exact ⟨n, hn, fun m hm hmn he => hall m ⟨hm, hmn, he⟩⟩
  set n₀ := Nat.find hex with hn₀
  have hbad : Bad n₀ := Nat.find_spec hex
  have hmin : ∀ k : ℕ, 0 < k → k < n₀ → ¬ Bad k := fun k _ hk => Nat.find_min hex hk
  have hn0 : 0 < n₀ := hbad.1
  have h16 := sixteen_dvd hbad hmin
  set L := carmichael n₀ with hLdef
  have hL : 0 < L := carmichael_pos hn0
  -- `P`: the smallest prime power not dividing `L`
  have hPex : ∃ P, IsPrimePow P ∧ ¬ P ∣ L := by
    refine ⟨2 ^ L, (Nat.prime_two.isPrimePow).pow hL.ne', fun h => ?_⟩
    have := Nat.le_of_dvd hL h
    have := Nat.lt_two_pow_self (n := L)
    omega
  set P := Nat.find hPex with hPdef
  have hP : IsPrimePow P ∧ ¬ P ∣ L := Nat.find_spec hPex
  have hPmin : ∀ k, k < P → IsPrimePow k → k ∣ L := fun k hk hkp => by
    by_contra h; exact Nat.find_min hPex hk ⟨hkp, h⟩
  -- every `0 < d < P` divides `L`
  have hsmall : ∀ d, 0 < d → d < P → d ∣ L := by
    intro d hd hdP
    apply dvd_of_parts hd hL
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hv : 0 < d.factorization r := hrp.factorization_pos_of_dvd hd.ne' (Nat.dvd_of_mem_primeFactors hr)
    apply hPmin
    · exact lt_of_le_of_lt (Nat.ordProj_le r hd.ne') hdP
    · exact hrp.isPrimePow.pow hv.ne'
  obtain ⟨p, e, hp, he, hPe⟩ := (isPrimePow_nat_iff P).mp hP.1
  have hpP : p ≤ P := by rw [← hPe]; exact Nat.le_self_pow he.ne' p
  -- (s1) `p − 1 ∣ L`
  have hp1 : p - 1 ∣ L := by
    rcases Nat.eq_or_lt_of_le hp.two_le with h | h
    · rw [← h]; exact one_dvd _
    · exact hsmall _ (by omega) (by omega)
  -- (s2) `p² ∣ n₀`, so `p ∣ L` and `e ≥ 2`
  have hp2 := sq_dvd_of_sub_one_dvd hbad hmin hp hp1
  have hpL : p ∣ L := prime_dvd_carmichael hp h16 hp2
  have he2 : 2 ≤ e := by
    by_contra h
    have : e = 1 := by omega
    rw [this, pow_one] at hPe
    exact hP.2 (hPe ▸ hpL)
  set a := e - 1 with ha
  have ha1 : 1 ≤ a := by omega
  have hPa : P = p ^ (a + 1) := by rw [← hPe]; congr 1; omega
  -- split `n₀ = p^v · n'`
  set v := n₀.factorization p with hv
  set n' := n₀ / p ^ v with hn'
  have hsplit : p ^ v * n' = n₀ := Nat.ordProj_mul_ordCompl_eq_self n₀ p
  have hcop : ∀ j, Nat.Coprime (p ^ j) n' := fun j =>
    Nat.Coprime.pow_left j (Nat.coprime_ordCompl hp hn0.ne')
  have hn'pos : 0 < n' := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hsplit; omega)
  have hlam : ∀ j, carmichael (p ^ j * n') = Nat.lcm (carmichael (p ^ j)) (carmichael n') :=
    fun j => carmichael_mul (hcop j)
  have hn'L : carmichael n' ∣ L := carmichael_dvd ⟨p ^ v, by rw [← hsplit]; ring⟩
  -- `m ≠ n₀`, `λ m = L` is impossible
  have hno : ∀ m, 0 < m → m ≠ n₀ → carmichael m = L → False := fun m hm hmn he => hbad.2 m hm hmn he
  -- the exponent `b` with `λ(p^b) = p^a (p − 1)`
  set b := if p = 2 then a + 2 else a + 1 with hb
  -- (s4a) `v ≤ b`
  have hvb : v ≤ b := by
    by_contra hvb
    push Not at hvb
    have hdv : carmichael (p ^ (b + 1)) ∣ L := carmichael_dvd ((Nat.pow_dvd_pow p hvb).trans
      ⟨n', hsplit.symm⟩)
    apply hP.2
    rw [hPa]
    refine dvd_trans ?_ hdv
    by_cases h2 : p = 2
    · subst h2
      rw [if_pos rfl] at hb
      rw [hb, carmichael_two_pow_of_ne_two (by omega)]
      exact Nat.pow_dvd_pow 2 (by omega)
    · rw [if_neg h2] at hb
      rw [hb, carmichael_odd_prime_pow hp h2 (by omega)]
      exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow p (by omega)) _
  -- (s4b) `b ≤ v`
  have hbv : b ≤ v := by
    by_contra hbv
    push Not at hbv
    -- `λ(p^(v+1)) < P`
    have hlt : carmichael (p ^ (v + 1)) < P := by
      rw [hPa]
      have hdvt := carmichael_dvd_totient (p ^ (v + 1))
      rw [Nat.totient_prime_pow hp (by omega)] at hdvt
      have hle := Nat.le_of_dvd (Nat.mul_pos (pow_pos hp.pos _) (by have := hp.two_le; omega)) hdvt
      by_cases h2 : p = 2
      · subst h2
        rw [if_pos rfl] at hb
        rcases Nat.lt_or_ge v (a + 1) with h | h
        · calc carmichael (2 ^ (v + 1)) ≤ 2 ^ (v + 1 - 1) * (2 - 1) := hle
            _ = 2 ^ v := by simp
            _ < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by norm_num) h
        · have hva : v = a + 1 := by omega
          rw [hva, carmichael_two_pow_of_ne_two (by omega)]
          exact Nat.pow_lt_pow_right (by norm_num) (by omega)
      · rw [if_neg h2] at hb
        calc carmichael (p ^ (v + 1)) ≤ p ^ (v + 1 - 1) * (p - 1) := hle
          _ < p ^ (v + 1 - 1) * p := Nat.mul_lt_mul_of_pos_left (by have := hp.pos; omega)
              (by have := hp.pos; positivity)
          _ = p ^ (v + 1) := by rw [Nat.add_sub_cancel, pow_succ]
          _ ≤ p ^ (a + 1) := Nat.pow_le_pow_right hp.pos (by omega)
    have hdv : carmichael (p ^ (v + 1)) ∣ L := hsmall _ (carmichael_pos (pow_pos hp.pos _)) hlt
    apply hno (p ^ (v + 1) * n') (Nat.mul_pos (pow_pos hp.pos _) hn'pos)
    · intro h
      rw [← hsplit] at h
      have := Nat.eq_of_mul_eq_mul_right hn'pos h
      have := Nat.pow_right_injective hp.two_le this
      omega
    · apply dvd_antisymm
      · rw [hlam]; exact Nat.lcm_dvd hdv hn'L
      · rw [hLdef, ← hsplit]
        exact carmichael_dvd (Nat.mul_dvd_mul_right (Nat.pow_dvd_pow p (by omega)) _)
  have hvb' : v = b := le_antisymm hvb hbv
  -- (s5) every prime `s` with `F s < P` has `s² ∣ n₀`
  have hs5 : ∀ s, s.Prime → F s < P → s ^ 2 ∣ n₀ := by
    intro s
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro hs hFs
      rcases Nat.eq_or_lt_of_le hs.two_le with h | h
      · rw [← h]; exact (show 2 ^ 2 ∣ 16 by norm_num).trans h16
      · apply sq_dvd_of_sub_one_dvd hbad hmin hs
        apply dvd_of_parts (by omega) hL
        intro r hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        by_cases hc : 2 ≤ (s - 1).factorization r
        · exact hsmall _ (pow_pos hrp.pos _)
            (lt_of_le_of_lt (F_ge_of_proper (by omega) hr hc) hFs)
        · have hc1 : (s - 1).factorization r = 1 := by
            have := hrp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hr)
            omega
          rw [hc1, pow_one]
          have hrs : r < s := by
            have := Nat.le_of_mem_primeFactors hr
            omega
          have hr2 := ih r hrs hrp (lt_of_le_of_lt (F_ge_of_simple (by omega) hr (by omega)) hFs)
          exact prime_dvd_carmichael hrp h16 hr2
  -- (s6) apply Conjecture 2
  obtain ⟨q, hq, hpq, hFq⟩ := hC2 p a hp ha1
  have hq2 := hs5 q hq (by rw [hPa]; exact hFq)
  have hq_ne_two : q ≠ 2 := by
    rintro rfl
    have h1 : p ^ a ≤ 1 := Nat.le_of_dvd one_pos (by simpa using hpq)
    exact absurd h1 (not_le.mpr (Nat.one_lt_pow (by omega : a ≠ 0) hp.one_lt))
  have hqp : ¬ p ∣ q := by
    intro h
    have hqp : q = p := ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm
    have : p ∣ q - 1 := (dvd_pow_self p (by omega)).trans hpq
    rw [hqp] at this
    have h2 := hp.two_le
    have := Nat.le_of_dvd (by omega) this
    omega
  have hqn' : q ^ 2 ∣ n' := by
    have hc : Nat.Coprime (q ^ 2) (p ^ v) :=
      Nat.Coprime.pow 2 v ((Nat.Prime.coprime_iff_not_dvd hq).mpr (fun h => hqp
        ((Nat.prime_dvd_prime_iff_eq hq hp).mp h ▸ dvd_refl q)))
    exact hc.dvd_of_dvd_mul_left (hsplit ▸ hq2)
  have hpa_n' : p ^ a ∣ carmichael n' := by
    refine hpq.trans ?_
    have := carmichael_dvd hqn'
    rw [carmichael_prime_sq hq hq_ne_two] at this
    exact (dvd_mul_left _ _).trans this
  -- `λ(n₀ / p) = λ(n₀)`
  have hb1 : 1 ≤ b := by rw [hb]; split_ifs <;> omega
  apply hno (p ^ (b - 1) * n') (Nat.mul_pos (pow_pos hp.pos _) hn'pos)
  · intro h
    rw [← hsplit, hvb'] at h
    have := Nat.eq_of_mul_eq_mul_right hn'pos h
    have := Nat.pow_right_injective hp.two_le this
    omega
  · rw [hlam, hLdef, ← hsplit, hlam, hvb']
    apply dvd_antisymm
    · exact Nat.lcm_dvd ((carmichael_dvd (Nat.pow_dvd_pow p (by omega))).trans (Nat.dvd_lcm_left _ _))
        (Nat.dvd_lcm_right _ _)
    · apply Nat.lcm_dvd _ (Nat.dvd_lcm_right _ _)
      by_cases h2 : p = 2
      · subst h2
        rw [if_pos rfl] at hb
        rw [hb, carmichael_two_pow_of_ne_two (by omega), show a + 2 - 2 = a by omega]
        exact hpa_n'.trans (Nat.dvd_lcm_right _ _)
      · rw [if_neg h2] at hb
        rw [hb, carmichael_odd_prime_pow hp h2 (by omega), show a + 1 - 1 = a by omega]
        apply Nat.Coprime.mul_dvd_of_dvd_of_dvd
        · apply Nat.Coprime.pow_left
          rw [Nat.coprime_self_sub_right hp.one_lt.le]
          exact Nat.coprime_one_right _
        · exact hpa_n'.trans (Nat.dvd_lcm_right _ _)
        · refine dvd_trans ?_ (Nat.dvd_lcm_left _ _)
          rw [carmichael_odd_prime_pow hp h2 (by omega)]
          exact dvd_mul_left _ _

end FordLuca
