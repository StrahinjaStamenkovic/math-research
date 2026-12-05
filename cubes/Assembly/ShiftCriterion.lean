import ShiftCriterion.Analytic
import ShiftCriterion.TableCheck
import ShiftDensity

/-!
# An exact least-prime criterion for the ordered shifted-product conjectures

For `k ∈ {1, 2}` and a prime `r > k` let `P_k(r) = ∏ p (p - k)` over primes `k < p < r`
(`ShiftedProduct.priorProduct`). `k = 1` is Pomerance's 1974 conjecture `r - 1 ∣ P_1(r)`
(Barthel–Müller, Conjecture 10); `k = 2` is Subbarao–Yip's Conjecture 5.9.

`criterion`: with the project's Dirichlet-GRH input,
`r - k ∤ P_k(r)` iff some prime `p ≥ 8192` has `p² ∣ r - k` and `r` is the least prime `s > k`
with `p ∣ s - k`.

For `k = 1` this is Koch's Corollary 2 (Zenodo 10.5281/zenodo.24560310, Nov 2026; threshold
45000, not formalized there). For `k = 2` the statement appears to be new.
Blueprint: ASTRA_KOCH_SHIFT.md. Finite part: `ShiftCriterion/generate_table.py`.
-/

open Finset ShiftedProduct

namespace ShiftCriterion

/-- Earlier primes in the class `k (mod p)` give copies of `p` in the product. -/
lemma pow_dvd_prior {k r p : ℕ} (hp : p.Prime) (hkp : k < p) (hpr : p < r) (S : Finset ℕ)
    (hS : ∀ s ∈ S, s.Prime ∧ k < s ∧ s < r ∧ p ∣ s - k) :
    p ^ (S.card + 1) ∣ priorProduct k r := by
  have hpmem : p ∈ earlier k r := mem_filter.mpr ⟨mem_range.mpr hpr, hp, hkp⟩
  have hsub : S ⊆ earlier k r := fun s hs =>
    mem_filter.mpr ⟨mem_range.mpr (hS s hs).2.2.1, (hS s hs).1, (hS s hs).2.1⟩
  have h1 : p ∣ ∏ t ∈ earlier k r, t := dvd_prod_of_mem _ hpmem
  have h2 : p ^ S.card ∣ ∏ t ∈ earlier k r, (t - k) := by
    have hpow : p ^ S.card = ∏ _s ∈ S, p := by rw [prod_const]
    rw [hpow]
    exact (prod_dvd_prod_of_dvd _ _ fun s hs => (hS s hs).2.2.2).trans
      (prod_dvd_prod_of_subset _ _ _ hsub)
  unfold priorProduct
  rw [prod_mul_distrib, pow_succ, mul_comm (p ^ S.card) p]
  exact Nat.mul_dvd_mul h1 h2

/-- If no earlier prime lies in the class, `p` divides the product exactly once. -/
lemma not_sq_dvd_prior {k r p : ℕ} (hp : p.Prime) (hkp : k < p) (hk0 : 0 < k) (hpr : p < r)
    (hnone : ∀ s, s.Prime → k < s → s < r → ¬ p ∣ s - k) :
    ¬ p ^ 2 ∣ priorProduct k r := by
  have hpmem : p ∈ earlier k r := mem_filter.mpr ⟨mem_range.mpr hpr, hp, hkp⟩
  intro hdvd
  unfold priorProduct at hdvd
  rw [← mul_prod_erase _ _ hpmem, pow_two, mul_assoc] at hdvd
  have hd := Nat.dvd_of_mul_dvd_mul_left hp.pos hdvd
  rcases (Nat.Prime.dvd_mul hp).mp hd with h | h
  · have h' := Nat.dvd_sub (dvd_refl p) h
    rw [show p - (p - k) = k by omega] at h'
    have := Nat.le_of_dvd hk0 h'
    omega
  · obtain ⟨t, ht, htd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    obtain ⟨hte, htp⟩ := mem_erase.mp ht
    obtain ⟨htr, htprime, hkt⟩ := mem_filter.mp htp
    rcases (Nat.Prime.dvd_mul hp).mp htd with h' | h'
    · exact hte ((Nat.prime_dvd_prime_iff_eq hp htprime).mp h').symm
    · exact hnone t htprime hkt (mem_range.mp htr) h'

/-- Table lookup for bases below 8192. -/
lemma table_supply {k p e : ℕ} (hk : k = 1 ∨ k = 2) (hp : p.Prime) (hkp : k < p)
    (hcap : p < 8192) (he2 : 2 ≤ e) :
    analytic p e ∨ ∃ S : Finset ℕ, S.card = e - 1 ∧ Supply k p e 0 S := by
  let b := p / 256
  have hb : b < 32 := by dsimp [b]; omega
  have hpair : (k, p) ∈ blockPairs k b := by
    rw [blockPairs, List.mem_map]
    refine ⟨p, ?_, rfl⟩
    rw [List.mem_filter, List.mem_range'_1]
    refine ⟨⟨by dsimp [b]; omega, by dsimp [b]; omega⟩, ?_⟩
    simp [hkp, hp.two_le, FordLuca.noSmallDiv_of_prime hp (by omega)]
  have hok := table_checked hk hb
  simp only [blockOK, Bool.and_eq_true, beq_iff_eq] at hok
  rw [← hok.2, List.mem_map] at hpair
  obtain ⟨row, hrow, heq⟩ := hpair
  obtain ⟨rk, rp, certs⟩ := row
  change (rk, rp) = (k, p) at heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hv := List.all_eq_true.mp hok.1 _ hrow
  rcases chainOK_sound hp.two_le certs 2 0 le_rfl hv e he2 with ha | ⟨S, hcard, hS⟩
  · exact Or.inl ha
  · exact Or.inr ⟨S, by rw [hcard]; omega, hS⟩

/-- Enough earlier primes in the class for every base `p < 8192` and exponent `e ≥ 2`, and for
every base `p ≥ 8192` and exponent `e ≥ 3`. -/
lemma supply {k p e : ℕ} (hk : k = 1 ∨ k = 2) (hp : p.Prime) (hkp : k < p) (he2 : 2 ≤ e)
    (hcase : p < 8192 ∨ 3 ≤ e) :
    ∃ S : Finset ℕ, e - 1 ≤ S.card ∧ ∀ s ∈ S, s.Prime ∧ k < s ∧ p ∣ s - k ∧ s < p ^ e + k := by
  by_cases hsmall : p < 8192
  · rcases table_supply hk hp hkp hsmall he2 with ha | ⟨S, hcard, hS⟩
    · exact supply_small (by rcases hk with rfl | rfl <;> norm_num) hp hkp hsmall he2 ha
    · exact ⟨S, hcard.ge, fun s hs => by
        obtain ⟨h1, h2, h3, h4, _⟩ := hS s hs; exact ⟨h1, h2, h3, h4⟩⟩
  · exact supply_large (by rcases hk with rfl | rfl <;> norm_num) hkp hp (by omega)
      (hcase.resolve_left hsmall)

private lemma prior_pos {k r : ℕ} : 0 < priorProduct k r :=
  prod_pos fun t ht => by
    obtain ⟨_, htp, hkt⟩ := mem_filter.mp ht
    exact Nat.mul_pos htp.pos (by omega)

/-- **Exact least-prime criterion.** For `k ∈ {1, 2}` and a prime `r > k`,
`r - k ∤ P_k(r)` iff some prime `p ≥ 8192` has `p² ∣ r - k` and `r` is the least prime `s > k`
with `p ∣ s - k`. -/
theorem criterion {k r : ℕ} (hk : k = 1 ∨ k = 2) (hr : r.Prime) (hkr : k < r) :
    ¬ r - k ∣ priorProduct k r ↔
      ∃ p, p.Prime ∧ 8192 ≤ p ∧ p ^ 2 ∣ r - k ∧ ∀ s, s.Prime → k < s → p ∣ s - k → r ≤ s := by
  have hk0 : 0 < k := by rcases hk with rfl | rfl <;> norm_num
  have hrk : 0 < r - k := by omega
  -- a prime divisor of `r - k` exceeds `k`
  have hbig : ∀ p, p.Prime → p ∣ r - k → k < p ∧ p < r := by
    intro p hp hd
    have hle := Nat.le_of_dvd hrk hd
    refine ⟨?_, by omega⟩
    rcases hk with rfl | rfl
    · exact hp.one_lt
    · by_contra! h
      have hp2 : p = 2 := by have := hp.two_le; omega
      subst hp2
      have hodd := hr.odd_of_ne_two (by omega)
      obtain ⟨j, hj⟩ := hodd
      obtain ⟨c, hc⟩ := hd
      omega
  constructor
  · intro hndvd
    rw [← Nat.factorization_le_iff_dvd hrk.ne' prior_pos.ne'] at hndvd
    obtain ⟨p, hlt⟩ : ∃ p, (priorProduct k r).factorization p < (r - k).factorization p := by
      by_contra! h
      exact hndvd h
    have hpos : 0 < (r - k).factorization p := by omega
    have hp : p.Prime := by
      by_contra hnp
      rw [Nat.factorization_eq_zero_of_not_prime _ hnp] at hpos
      omega
    set e := (r - k).factorization p with he
    have hpe : p ^ e ∣ r - k := Nat.ordProj_dvd _ _
    have hp1 : p ∣ r - k := (dvd_pow_self p hpos.ne').trans hpe
    obtain ⟨hkp, hpr⟩ := hbig p hp hp1
    have hcontra : ∀ S : Finset ℕ, e - 1 ≤ S.card →
        (∀ s ∈ S, s.Prime ∧ k < s ∧ s < r ∧ p ∣ s - k) → False := by
      intro S hcard hS
      obtain ⟨S', hS'sub, hS'card⟩ := exists_subset_card_eq hcard
      have hd := pow_dvd_prior hp hkp hpr S' (fun s hs => hS s (hS'sub hs))
      rw [hS'card, show e - 1 + 1 = e by omega] at hd
      have := (hp.pow_dvd_iff_le_factorization prior_pos.ne').mp hd
      omega
    have hpe_le : p ^ e + k ≤ r := by have := Nat.le_of_dvd hrk hpe; omega
    by_cases he1 : e = 1
    · exact (hcontra ∅ (by omega) (by simp)).elim
    by_cases hcase : p < 8192 ∨ 3 ≤ e
    · obtain ⟨S, hcard, hS⟩ := supply hk hp hkp (by omega) hcase
      exact (hcontra S hcard fun s hs => by
        obtain ⟨h1, h2, h3, h4⟩ := hS s hs
        exact ⟨h1, h2, by omega, h3⟩).elim
    · push Not at hcase
      have he2 : e = 2 := by omega
      refine ⟨p, hp, hcase.1, by rw [← he2]; exact hpe, fun s hs hks hps => ?_⟩
      by_contra! hsr
      exact hcontra {s} (by simp; omega) (fun t ht => by
        rw [mem_singleton] at ht; subst ht; exact ⟨hs, hks, hsr, hps⟩)
  · rintro ⟨p, hp, hp8, hp2, hleast⟩ hdvd
    have hp1 : p ∣ r - k := (dvd_pow_self p two_ne_zero).trans hp2
    obtain ⟨hkp, hpr⟩ := hbig p hp hp1
    exact not_sq_dvd_prior hp hkp hk0 hpr
      (fun s hs hks hsr hps => absurd (hleast s hs hks hps) (by omega)) (hp2.trans hdvd)

/-- Pomerance's ordered conjecture (`k = 1`): failures are exactly least primes `≡ 1 (mod p)`
that are `≡ 1 (mod p²)`, for primes `p ≥ 8192`. -/
theorem pomerance_criterion {r : ℕ} (hr : r.Prime) :
    ¬ r - 1 ∣ priorProduct 1 r ↔
      ∃ p, p.Prime ∧ 8192 ≤ p ∧ p ^ 2 ∣ r - 1 ∧ ∀ s, s.Prime → p ∣ s - 1 → r ≤ s := by
  rw [criterion (Or.inl rfl) hr hr.one_lt]
  constructor
  · rintro ⟨p, h1, h2, h3, h4⟩
    exact ⟨p, h1, h2, h3, fun s hs hps => h4 s hs hs.one_lt hps⟩
  · rintro ⟨p, h1, h2, h3, h4⟩
    exact ⟨p, h1, h2, h3, fun s hs _ hps => h4 s hs hps⟩

/-- Subbarao–Yip Conjecture 5.9 (`k = 2`): failures are exactly least primes `s > 2` with
`s ≡ 2 (mod p)` that are `≡ 2 (mod p²)`, for primes `p ≥ 8192`. -/
theorem subbarao_yip_criterion {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) :
    ¬ r - 2 ∣ priorProduct 2 r ↔
      ∃ p, p.Prime ∧ 8192 ≤ p ∧ p ^ 2 ∣ r - 2 ∧ ∀ s, s.Prime → 2 < s → p ∣ s - 2 → r ≤ s :=
  criterion (Or.inr rfl) hr (by omega)

end ShiftCriterion
