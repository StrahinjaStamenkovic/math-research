import Mathlib

/-!
# Ford–Luca: values of Carmichael's function are taken at least twice

Ford, Luca, *The number of solutions of λ(x) = n*, Integers 11 (2011), arXiv 1010.5442.

* `Conj1` (Banks–Friedlander–Luca–Pappalardi–Shparlinski): every value `λ(n)` (`n ≥ 1`) is also `λ(m)` for some
  `m ≠ n`.
* `F q`: the largest proper prime power in the Pratt tree of `q` (`1` if none).
* `Conj2`: for every prime power `pᵃ` (`a ≥ 1`) there is a prime `q` with `pᵃ ∣ q − 1` and `F q < p^(a+1)`.
* `conj2_imp_conj1` (their Theorem 1).
-/

open ArithmeticFunction

namespace FordLuca

/-- Conjecture 1. -/
def Conj1 : Prop := ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ m ≠ n ∧ carmichael m = carmichael n

/-- The largest proper prime power occurring in the Pratt tree of `n` (`1` if there is none). -/
def F (n : ℕ) : ℕ :=
  if h : 2 ≤ n then
    max 1 ((n - 1).primeFactors.attach.sup fun r =>
      if 2 ≤ (n - 1).factorization r.1 then r.1 ^ (n - 1).factorization r.1 else F r.1)
  else 1
termination_by n
decreasing_by
  have := Nat.le_of_mem_primeFactors r.2
  omega

/-- Conjecture 2. -/
def Conj2 : Prop :=
  ∀ p a : ℕ, p.Prime → 1 ≤ a → ∃ q : ℕ, q.Prime ∧ p ^ a ∣ q - 1 ∧ F q < p ^ (a + 1)

lemma F_eq {n : ℕ} (hn : 2 ≤ n) : F n = max 1 ((n - 1).primeFactors.attach.sup fun r =>
      if 2 ≤ (n - 1).factorization r.1 then r.1 ^ (n - 1).factorization r.1 else F r.1) := by
  rw [F, dif_pos hn]

lemma F_ge_of_simple {s r : ℕ} (hs : 2 ≤ s) (hr : r ∈ (s - 1).primeFactors)
    (h1 : (s - 1).factorization r < 2) : F r ≤ F s := by
  rw [F_eq hs]
  refine le_max_of_le_right (le_trans ?_ (Finset.le_sup (f := fun r : {x // x ∈ (s - 1).primeFactors} =>
      if 2 ≤ (s - 1).factorization r.1 then r.1 ^ (s - 1).factorization r.1 else F r.1)
    (Finset.mem_attach _ ⟨r, hr⟩)))
  simp only
  rw [if_neg (by omega)]

lemma F_ge_of_proper {s r : ℕ} (hs : 2 ≤ s) (hr : r ∈ (s - 1).primeFactors)
    (h2 : 2 ≤ (s - 1).factorization r) : r ^ (s - 1).factorization r ≤ F s := by
  rw [F_eq hs]
  refine le_max_of_le_right (le_trans ?_ (Finset.le_sup (f := fun r : {x // x ∈ (s - 1).primeFactors} =>
      if 2 ≤ (s - 1).factorization r.1 then r.1 ^ (s - 1).factorization r.1 else F r.1)
    (Finset.mem_attach _ ⟨r, hr⟩)))
  simp only
  rw [if_pos h2]

/-! ### Carmichael function facts -/

lemma carmichael_pos {n : ℕ} (hn : 0 < n) : 0 < carmichael n := by
  haveI : NeZero n := ⟨hn.ne'⟩
  rw [carmichael_eq_exponent hn.ne']
  exact Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite

lemma carmichael_prime_mul {p n : ℕ} (hp : p.Prime) (hpn : ¬ p ∣ n) :
    carmichael (p * n) = Nat.lcm (p - 1) (carmichael n) := by
  rw [carmichael_mul ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpn), carmichael_of_prime hp]

lemma carmichael_prime_sq {r : ℕ} (hr : r.Prime) (h2 : r ≠ 2) : carmichael (r ^ 2) = r * (r - 1) := by
  rw [carmichael_pow_of_prime_ne_two 2 hr h2, Nat.totient_prime_pow hr (by norm_num)]
  ring

/-- If `16 ∣ n` and `r² ∣ n` for a prime `r`, then `r ∣ λ(n)`. -/
lemma prime_dvd_carmichael {r n : ℕ} (hr : r.Prime) (h16 : 16 ∣ n) (hr2 : r ^ 2 ∣ n) : r ∣ carmichael n := by
  by_cases h2 : r = 2
  · subst h2
    have := carmichael_dvd h16
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, carmichael_two_pow_of_ne_two (by norm_num)] at this
    exact (dvd_pow_self 2 (by norm_num)).trans this
  · have := carmichael_dvd hr2
    rw [carmichael_prime_sq hr h2] at this
    exact (dvd_mul_right r _).trans this

/-! ### A minimal counterexample -/

/-- `n` is a counterexample to Conjecture 1. -/
def Bad (n : ℕ) : Prop := 0 < n ∧ ∀ m : ℕ, 0 < m → m ≠ n → carmichael m ≠ carmichael n

section Minimal

variable {n₀ : ℕ} (hbad : Bad n₀) (hmin : ∀ k : ℕ, 0 < k → k < n₀ → ¬ Bad k)
include hbad hmin

/-- Lemma 1.1 (i). -/
lemma sixteen_dvd : 16 ∣ n₀ := by
  obtain ⟨hn0, hb⟩ := hbad
  set v := n₀.factorization 2 with hv
  set n' := n₀ / 2 ^ v with hn'
  have hsplit : 2 ^ v * n' = n₀ := Nat.ordProj_mul_ordCompl_eq_self n₀ 2
  have hcop : ∀ j, Nat.Coprime (2 ^ j) n' := fun j =>
    Nat.Coprime.pow_left j (Nat.coprime_ordCompl Nat.prime_two hn0.ne')
  have hn'pos : 0 < n' := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hsplit; omega)
  have hlam : ∀ j, carmichael (2 ^ j * n') = Nat.lcm (carmichael (2 ^ j)) (carmichael n') :=
    fun j => carmichael_mul (hcop j)
  -- a partner exponent with the same λ(2^j)
  have key : ∀ j, j ≠ v → carmichael (2 ^ j) = carmichael (2 ^ v) → False := by
    intro j hj he
    apply hb (2 ^ j * n') (by positivity)
    · intro h
      rw [← hsplit] at h
      exact hj (Nat.pow_right_injective le_rfl (Nat.eq_of_mul_eq_mul_right hn'pos h))
    · rw [← hsplit, hlam, hlam, he]
  by_contra h16
  have hv4 : v < 4 := by
    by_contra hv4
    push Not at hv4
    apply h16
    rw [← hsplit]
    exact Dvd.dvd.mul_right (show 16 ∣ 2 ^ v from
      (show 16 = 2 ^ 4 by norm_num) ▸ Nat.pow_dvd_pow 2 hv4) _
  interval_cases v
  · exact key 1 (by norm_num) (by simp)
  · exact key 0 (by norm_num) (by simp)
  · exact key 3 (by norm_num) (by
      rw [carmichael_two_pow_of_ne_two (show 3 ≠ 2 by norm_num), carmichael_two_pow_of_le_two (le_refl 2)])
  · exact key 2 (by norm_num) (by
      rw [carmichael_two_pow_of_ne_two (show 3 ≠ 2 by norm_num), carmichael_two_pow_of_le_two (le_refl 2)])

/-- Lemma 1.1 (ii). -/
lemma sq_dvd_of_sub_one_dvd {p : ℕ} (hp : p.Prime) (hdiv : p - 1 ∣ carmichael n₀) : p ^ 2 ∣ n₀ := by
  have hb := hbad
  obtain ⟨hn0, hbm⟩ := hbad
  -- p ∣ n₀
  have hpn : p ∣ n₀ := by
    by_contra hpn
    apply hbm (p * n₀) (Nat.mul_pos hp.pos hn0)
    · intro h
      have : p * n₀ = 1 * n₀ := by rw [h, one_mul]
      exact hp.one_lt.ne' (Nat.eq_of_mul_eq_mul_right hn0 this)
    · rw [carmichael_prime_mul hp hpn, Nat.lcm_eq_right_iff_dvd.mpr hdiv]
  by_contra hp2
  obtain ⟨k, rfl⟩ := hpn
  have hpk : ¬ p ∣ k := by
    rintro ⟨j, rfl⟩
    exact hp2 ⟨j, by ring⟩
  have hk0 : 0 < k := Nat.pos_of_mul_pos_left hn0
  have hklt : k < p * k := by
    have := hp.one_lt
    nlinarith
  have hkg := hmin k hk0 hklt
  simp only [Bad, not_and, not_forall, not_not] at hkg
  obtain ⟨m, hm0, hmk, hmeq⟩ := hkg hk0
  by_cases hpm : p ∣ m
  · -- then `p − 1 ∣ λ k`, so `λ(p k) = λ k`
    have h1 : p - 1 ∣ carmichael k := by
      rw [← hmeq, ← carmichael_of_prime hp]
      exact carmichael_dvd hpm
    apply hbm k hk0 (by omega)
    rw [carmichael_prime_mul hp hpk, Nat.lcm_eq_right_iff_dvd.mpr h1]
  · apply hbm (p * m) (Nat.mul_pos hp.pos hm0)
    · intro h
      exact hmk (Nat.eq_of_mul_eq_mul_left hp.pos h)
    · rw [carmichael_prime_mul hp hpm, carmichael_prime_mul hp hpk, hmeq]

end Minimal

end FordLuca
