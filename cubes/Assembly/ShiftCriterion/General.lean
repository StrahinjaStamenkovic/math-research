import ShiftCriterion

/-!
# The exact criterion for every positive shift

For `k ≥ 1` and a prime `r > k` (blueprint: ASTRA_SHIFT_ALL_K.md, Theorem 7):
`r - k ∤ P_k(r)` iff either a prime `p ≤ k` is deficient (`v_p(P_k(r)) < v_p(r - k)`), which can
only happen for `r < R_k = (64 k max(24,k))²`, or some prime `p ≥ max(8192, k+1)` has
`p² ∣ r - k` and `r` is the least prime `s > k` with `p ∣ s - k`.

The finite input for `k < p < 8192` is the hypothesis `FiniteSupply k`.
-/

open Finset ShiftedProduct Real

namespace ShiftCriterion

/-- Earlier primes in the class supply copies of `p` through the shifted factors alone. -/
lemma pow_card_dvd_prior {k r p : ℕ} (S : Finset ℕ)
    (hS : ∀ s ∈ S, s.Prime ∧ k < s ∧ s < r ∧ p ∣ s - k) :
    p ^ S.card ∣ priorProduct k r := by
  have hsub : S ⊆ earlier k r := fun s hs =>
    mem_filter.mpr ⟨mem_range.mpr (hS s hs).2.2.1, (hS s hs).1, (hS s hs).2.1⟩
  have hpow : p ^ S.card = ∏ _s ∈ S, p := by rw [prod_const]
  rw [hpow]
  unfold priorProduct
  rw [prod_mul_distrib]
  exact (prod_dvd_prod_of_dvd _ _ fun s hs => (hS s hs).2.2.2).trans
    ((prod_dvd_prod_of_subset _ _ _ hsub).trans (dvd_mul_left _ _))

/-- Lemma 3: for a prime `p ≤ k` not dividing `k` and `n ≥ max(24,k)`, at least `n` primes
`k < s < (64 p n)²` have `p ∣ s - k`. -/
theorem small_base_supply {k p n : ℕ} (hp : p.Prime) (hpk : p ≤ k) (hndvd : ¬ p ∣ k)
    (hn24 : 24 ≤ n) (hkn : k ≤ n) :
    ∃ S : Finset ℕ, n ≤ S.card ∧
      ∀ s ∈ S, s.Prime ∧ k < s ∧ p ∣ s - k ∧ s < (64 * p * n) ^ 2 := by
  classical
  let a := k % p
  let h := 64 * n
  let x := (p * h) ^ 2
  have hp2 := hp.two_le
  have ha : a < p := Nat.mod_lt _ hp.pos
  have ha0 : a ≠ 0 := fun h0 => hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hcop : a.Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd; have := Nat.le_of_dvd (by omega) hd; omega
  have hh : 0 < h := by dsimp [h]; omega
  have hx : 65536 ≤ x := by
    have : 256 ≤ p * h := by dsimp [h]; nlinarith
    exact (by decide : 65536 ≤ 256 ^ 2).trans (Nat.pow_le_pow_left this 2)
  have hxeq : x = (64 * p * n) ^ 2 := by dsimp [x, h]; ring
  -- real estimates
  have hnR : (24 : ℝ) ≤ n := by exact_mod_cast hn24
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hpn : (p : ℝ) ≤ n := by exact_mod_cast hpk.trans hkn
  have hp0 : (0 : ℝ) < p := by linarith
  have hhR : (h : ℝ) = 64 * n := by simp [h]
  have hlogp : Real.log p ≤ n := by
    have := Real.log_le_sub_one_of_pos hp0; linarith
  have hlogn : Real.log n ≤ n := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by linarith); linarith
  have hlog64 : Real.log 64 < 5 := by
    have h1 : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
    rw [h1]; linarith [Real.log_two_lt_d9]
  have hxpos : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hL0 : 0 < Real.log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hL : Real.log x ≤ 5 * n := by
    have hx' : (x : ℝ) = ((64 : ℝ) * p * n) ^ 2 := by rw [hxeq]; push_cast; ring
    rw [hx', Real.log_pow, Real.log_mul (by positivity) (by linarith),
      Real.log_mul (by norm_num) hp0.ne']
    push_cast
    nlinarith
  have hB : Real.log ((p ^ (1 + 1) : ℕ) : ℝ) ≤ 2 * n := by
    push_cast; rw [Real.log_pow]; push_cast; linarith
  have hc := FordLuca.exact_progression_card_ge (a := 1) (r := a) (h := h) (B := 2 * n)
    (fun N _ χ z h1 h2 => LFunction_ne_zero_of_half_lt_re N χ z h1 h2) hp le_rfl hh
    (by simpa using hx) (by simpa using ha) hcop hB
  simp only [pow_one] at hc
  have hT : (0 : ℝ) < (p : ℝ) * (h : ℝ) ^ 2 := by positivity
  have hf : (8.06 + 4 / 3 * (2 * (n : ℝ))) / (h : ℝ) ≤ 1 / 16 := by
    rw [div_le_iff₀ (by positivity), hhR]; nlinarith
  have hs : (15.87 + 3 * Real.log x + 4 * (2 * (n : ℝ))) / ((p : ℝ) * (h : ℝ) ^ 2) ≤ 1 / 16 := by
    rw [div_le_iff₀ hT, hhR]
    nlinarith [mul_le_mul_of_nonneg_right hpR (sq_nonneg (64 * (n : ℝ)))]
  let Q := FordLuca.exactProgression p (p ^ 2) x a
  have hcount : (p : ℝ) * (h : ℝ) ^ 2 * (3 / 8) ≤ (Q.card : ℝ) * Real.log x := by
    unfold FordLuca.progressionLoss at hc
    change (p : ℝ) * (h : ℝ) ^ 2 / 2 - (p : ℝ) * (h : ℝ) ^ 2 *
      ((8.06 + 4 / 3 * (2 * (n : ℝ))) / (h : ℝ) +
        (15.87 + 3 * Real.log x + 4 * (2 * (n : ℝ))) / ((p : ℝ) * (h : ℝ) ^ 2)) ≤ _ at hc
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hf hs) hT.le]
  -- at least 2n + 1 progression primes
  have hQ : 2 * n + 1 ≤ Q.card := by
    by_contra! hlt
    have hle : (Q.card : ℝ) ≤ 2 * n := by exact_mod_cast (by omega : Q.card ≤ 2 * n)
    rw [hhR] at hcount
    nlinarith [mul_le_mul_of_nonneg_right hle hL0.le, mul_le_mul_of_nonneg_left hL
      (show (0 : ℝ) ≤ 2 * n by positivity),
      mul_le_mul_of_nonneg_right hpR (show (0 : ℝ) ≤ (64 * (n : ℝ)) ^ 2 by positivity)]
  let S := Q.filter (fun s => k < s)
  have hsmall : (Q.filter (fun s => ¬ k < s)).card ≤ k + 1 := by
    have hsub : Q.filter (fun s => ¬ k < s) ⊆ range (k + 1) := by
      intro s hs; rw [mem_filter] at hs; exact mem_range.mpr (by omega)
    simpa using card_le_card hsub
  have hsplit := card_filter_add_card_filter_not (s := Q) (p := fun s => k < s)
  refine ⟨S, ?_, ?_⟩
  · show n ≤ (Q.filter (fun s => k < s)).card
    omega
  intro s hsS
  obtain ⟨hsQ, hks⟩ := mem_filter.mp hsS
  obtain ⟨hlt, hsp, hd, _⟩ := mem_filter.mp hsQ
  refine ⟨hsp, hks, ?_, by rw [← hxeq]; exact mem_range.mp hlt⟩
  have hka : p ∣ k - a := Nat.dvd_sub_mod k
  have hak : a ≤ k := Nat.mod_le k p
  have := Nat.dvd_sub hd hka
  rwa [Nat.sub_sub_sub_cancel_right hak] at this

/-- A prime at most the shift is deficient. -/
def SmallDeficient (k r : ℕ) : Prop :=
  ∃ p, p.Prime ∧ p ≤ k ∧ (priorProduct k r).factorization p < (r - k).factorization p

private lemma analytic_24 {p : ℕ} (hp : 2 ≤ p) : analytic p 24 := by
  unfold analytic
  calc (64 * 24) ^ 2 ≤ 2 ^ (24 - 2) := by norm_num
    _ ≤ p ^ (24 - 2) := Nat.pow_le_pow_left hp _

/-- Lemma 4: small-base deficiencies only occur below `R_k = (64 k max(24,k))²`. -/
theorem smallDeficient_lt {k r : ℕ} (hk : 0 < k) (hr : r.Prime) (hkr : k < r)
    (h : SmallDeficient k r) : r < (64 * k * max 24 k) ^ 2 := by
  obtain ⟨p, hp, hpk, hlt⟩ := h
  have hrk : 0 < r - k := by omega
  have hpos : 0 < (r - k).factorization p := by omega
  set e := (r - k).factorization p
  have hpe : p ^ e ∣ r - k := Nat.ordProj_dvd _ _
  have hpe_le : p ^ e + k ≤ r := by have := Nat.le_of_dvd hrk hpe; omega
  have hndvd : ¬ p ∣ k := by
    intro hpk'
    have h1 : p ∣ r - k := (dvd_pow_self p hpos.ne').trans hpe
    have h2 := Nat.dvd_add h1 hpk'
    rw [show r - k + k = r by omega] at h2
    have := (Nat.prime_dvd_prime_iff_eq hp hr).mp h2
    omega
  have hP0 : 0 < priorProduct k r := prod_pos fun t ht => by
    obtain ⟨_, htp, hkt⟩ := mem_filter.mp ht
    exact Nat.mul_pos htp.pos (by omega)
  -- `n` witnesses below `r` give `p^n ∣ P`, contradicting deficiency when `e ≤ n`
  have hcontra : ∀ n, e ≤ n → ∀ S : Finset ℕ, n ≤ S.card →
      (∀ s ∈ S, s.Prime ∧ k < s ∧ s < r ∧ p ∣ s - k) → False := by
    intro n hen S hcard hS
    obtain ⟨S', hS'sub, hS'card⟩ := exists_subset_card_eq (le_trans hen hcard)
    have hd := pow_card_dvd_prior S' (fun s hs => hS s (hS'sub hs))
    rw [hS'card] at hd
    have := (hp.pow_dvd_iff_le_factorization hP0.ne').mp hd
    omega
  by_contra! hR
  let m := max 24 k
  by_cases hem : m ≤ e
  · -- large exponent: witnesses below (64 p e)² ≤ p^e ≤ r - k
    obtain ⟨S, hcard, hS⟩ := small_base_supply hp hpk hndvd (le_trans (le_max_left _ _) hem)
      (le_trans (le_max_right _ _) hem)
    have han : analytic p e := analytic_mono hp.two_le (by norm_num) (analytic_24 hp.two_le)
      (le_trans (le_max_left _ _) hem)
    unfold analytic at han
    have hbound : (64 * p * e) ^ 2 ≤ p ^ e := by
      calc (64 * p * e) ^ 2 = p ^ 2 * (64 * e) ^ 2 := by ring
        _ ≤ p ^ 2 * p ^ (e - 2) := Nat.mul_le_mul_left _ han
        _ = p ^ e := by rw [← pow_add]; congr 1; have := le_trans (le_max_left 24 k) hem; omega
    exact hcontra e le_rfl S hcard fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hS s hs
      exact ⟨h1, h2, by omega, h3⟩
  · -- small exponent: `m` witnesses below (64 p m)² ≤ R_k ≤ r
    push Not at hem
    obtain ⟨S, hcard, hS⟩ := small_base_supply hp hpk hndvd (le_max_left _ _) (le_max_right _ _)
    have hbound : (64 * p * m) ^ 2 ≤ (64 * k * max 24 k) ^ 2 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpk)) 2
    exact hcontra m hem.le S hcard fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hS s hs
      exact ⟨h1, h2, lt_of_lt_of_le h4 (hbound.trans hR), h3⟩

/-- The finite input: enough earlier primes in each class for bases `k < p < 8192`. -/
def FiniteSupply (k : ℕ) : Prop :=
  ∀ p e, p.Prime → k < p → p < 8192 → 2 ≤ e →
    ∃ S : Finset ℕ, e - 1 ≤ S.card ∧ ∀ s ∈ S, s.Prime ∧ k < s ∧ p ∣ s - k ∧ s < p ^ e + k

/-- **Theorem 7 (exact criterion for every positive shift).** -/
theorem criterion_general {k r : ℕ} (hk : 0 < k) (hFS : FiniteSupply k) (hr : r.Prime)
    (hkr : k < r) :
    ¬ r - k ∣ priorProduct k r ↔
      SmallDeficient k r ∨
      ∃ p, p.Prime ∧ 8192 ≤ p ∧ k < p ∧ p ^ 2 ∣ r - k ∧
        ∀ s, s.Prime → k < s → p ∣ s - k → r ≤ s := by
  have hrk : 0 < r - k := by omega
  have hP0 : 0 < priorProduct k r := prod_pos fun t ht => by
    obtain ⟨_, htp, hkt⟩ := mem_filter.mp ht
    exact Nat.mul_pos htp.pos (by omega)
  constructor
  · intro hndvd
    rw [← Nat.factorization_le_iff_dvd hrk.ne' hP0.ne'] at hndvd
    obtain ⟨p, hlt⟩ : ∃ p, (priorProduct k r).factorization p < (r - k).factorization p := by
      by_contra! h
      exact hndvd h
    have hpos : 0 < (r - k).factorization p := by omega
    have hp : p.Prime := by
      by_contra hnp
      rw [Nat.factorization_eq_zero_of_not_prime _ hnp] at hpos
      omega
    by_cases hpk : p ≤ k
    · exact Or.inl ⟨p, hp, hpk, hlt⟩
    push Not at hpk
    right
    set e := (r - k).factorization p with he
    have hpe : p ^ e ∣ r - k := Nat.ordProj_dvd _ _
    have hp1 : p ∣ r - k := (dvd_pow_self p hpos.ne').trans hpe
    have hpr : p < r := by have := Nat.le_of_dvd hrk hp1; omega
    have hcontra : ∀ S : Finset ℕ, e - 1 ≤ S.card →
        (∀ s ∈ S, s.Prime ∧ k < s ∧ s < r ∧ p ∣ s - k) → False := by
      intro S hcard hS
      obtain ⟨S', hS'sub, hS'card⟩ := exists_subset_card_eq hcard
      have hd := pow_dvd_prior hp hpk hpr S' (fun s hs => hS s (hS'sub hs))
      rw [hS'card, show e - 1 + 1 = e by omega] at hd
      have := (hp.pow_dvd_iff_le_factorization hP0.ne').mp hd
      omega
    have hpe_le : p ^ e + k ≤ r := by have := Nat.le_of_dvd hrk hpe; omega
    by_cases he1 : e = 1
    · exact (hcontra ∅ (by omega) (by simp)).elim
    have hsupply : ∀ S : Finset ℕ, e - 1 ≤ S.card →
        (∀ s ∈ S, s.Prime ∧ k < s ∧ p ∣ s - k ∧ s < p ^ e + k) → False := fun S hc hS =>
      hcontra S hc fun s hs => by
        obtain ⟨h1, h2, h3, h4⟩ := hS s hs
        exact ⟨h1, h2, by omega, h3⟩
    by_cases hsmall : p < 8192
    · obtain ⟨S, hc, hS⟩ := hFS p e hp hpk hsmall (by omega)
      exact (hsupply S hc hS).elim
    by_cases he3 : 3 ≤ e
    · obtain ⟨S, hc, hS⟩ := supply_large hk hpk hp (by omega) he3
      exact (hsupply S hc hS).elim
    have he2 : e = 2 := by omega
    refine ⟨p, hp, by omega, hpk, by rw [← he2]; exact hpe, fun s hs hks hps => ?_⟩
    by_contra! hsr
    exact hcontra {s} (by simp; omega) (fun t ht => by
      rw [mem_singleton] at ht; subst ht; exact ⟨hs, hks, hsr, hps⟩)
  · rintro (⟨p, hp, hpk, hlt⟩ | ⟨p, hp, hp8, hkp, hp2, hleast⟩) hdvd
    · have := (Nat.factorization_le_iff_dvd hrk.ne' hP0.ne').mpr hdvd p
      omega
    · have hp1 : p ∣ r - k := (dvd_pow_self p two_ne_zero).trans hp2
      have hpr : p < r := by have := Nat.le_of_dvd hrk hp1; omega
      exact not_sq_dvd_prior hp hkp hk hpr
        (fun s hs hks hsr hps => absurd (hleast s hs hks hps) (by omega)) (hp2.trans hdvd)

end ShiftCriterion
