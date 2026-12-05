import FordLuca.BarthelMueller.Tail
import FordLuca.BarthelMueller.Finite
import Mathlib.NumberTheory.Bertrand

/-!
# Barthel–Müller, Conjecture 2 for exponents `t ≥ 2`, under Dirichlet GRH

`core`: for `q ≥ 2`, `n ≥ q²` and a unit `a` of `ZMod q` there is a prime `n < p < q n` with
`p ≡ a (mod q)`. For `q = 2` this is Bertrand's postulate. For `q ≥ 1024`, or `n ≥ H(q)`, it is the
explicit GRH estimate. The remaining `3 ≤ q < 1024`, `q² ≤ n < H(q)` is the kernel-checked
table (69,308 Lucas-certified witnesses). `real_window` extends this to real `X ≥ q²`, and
`conjecture_two` / `conjecture_two_rpow` give the integer- and real-exponent forms.
-/

namespace BarthelMueller

lemma exists_of_window {q n : ℕ} {a : ZMod q} (h : (window q n a).Nonempty) :
    ∃ p, p.Prime ∧ n < p ∧ p < q * n ∧ (p : ZMod q) = a := by
  obtain ⟨p, hp⟩ := h
  rw [mem_window] at hp
  exact ⟨p, hp.2.2.1, hp.1, hp.2.1, hp.2.2.2⟩

theorem core_three (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) {q n : ℕ} (a : ZMod q)
    (hq : 3 ≤ q) (hn : q ^ 2 ≤ n) (ha : IsUnit a) :
    ∃ p, p.Prime ∧ n < p ∧ p < q * n ∧ (p : ZMod q) = a := by
  have hqq : q * q ≤ n := by rw [← sq]; exact hn
  rcases lt_or_ge q 1024 with hq1 | hq1
  · obtain ⟨k, r, hk, hr, hcov⟩ := finite_cover hq hq1
    by_cases hnH : n < cutoff q k r
    · haveI : NeZero q := ⟨by omega⟩
      have hcop : Nat.Coprime a.val q := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact ha
      obtain ⟨p, hp, h1, h2, h3⟩ := hcov a.val (ZMod.val_lt a) hcop n hqq hnH
      refine ⟨p, hp, h1, h2, ?_⟩
      rw [← ZMod.natCast_mod p q, h3, ZMod.natCast_zmod_val]
    · push_neg at hnH
      have h32 : 32768 ≤ n := le_trans (le_max_left _ _) hnH
      exact exists_of_window (window_nonempty_of_lt hGRH hq h32 ha
        (cond_of_sqrt hq (by omega) (small_cond hq hk hr hnH)))
  · have h32 : 32768 ≤ n := by nlinarith
    exact exists_of_window (window_nonempty_of_lt hGRH (by omega) h32 ha
      (cond_of_sqrt (by omega) (by omega) (large_cond hq1 hn)))

theorem core_two {n : ℕ} (a : ZMod 2) (hn : 4 ≤ n) (ha : IsUnit a) :
    ∃ p, p.Prime ∧ n < p ∧ p < 2 * n ∧ (p : ZMod 2) = a := by
  obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hne : p ≠ 2 * n := by
    rintro rfl
    have := hp.eq_one_or_self_of_dvd 2 (dvd_mul_right 2 n)
    omega
  have ha1 : a = 1 := by
    fin_cases a
    · exact absurd ha not_isUnit_zero
    · rfl
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  refine ⟨p, hp, h1, lt_of_le_of_ne h2 hne, ?_⟩
  rw [ha1, ← ZMod.natCast_mod, hodd, Nat.cast_one]

/-- **Core theorem.** For `q ≥ 2`, `n ≥ q²` and every unit `a` mod `q`, a prime `n < p < q n`,
`p ≡ a (mod q)`. -/
theorem core (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) {q n : ℕ} (a : ZMod q)
    (hq : 2 ≤ q) (hn : q ^ 2 ≤ n) (ha : IsUnit a) :
    ∃ p, p.Prime ∧ n < p ∧ p < q * n ∧ (p : ZMod q) = a := by
  rcases eq_or_lt_of_le hq with rfl | hq3
  · exact core_two a (by simpa using hn) ha
  · exact core_three hGRH a hq3 hn ha

/-- **Real windows.** For real `X ≥ q²`: a prime `X < p < q X` in every reduced class. -/
theorem real_window (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) {q : ℕ} (a : ZMod q)
    (X : ℝ) (hq : 2 ≤ q) (hX : (q : ℝ) ^ 2 ≤ X) (ha : IsUnit a) :
    ∃ p : ℕ, p.Prime ∧ X < p ∧ (p : ℝ) < q * X ∧ (p : ZMod q) = a := by
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  have hn : q ^ 2 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX)
  obtain ⟨p, hp, h1, h2, h3⟩ := core hGRH a hq hn ha
  refine ⟨p, hp, ?_, ?_, h3⟩
  · have := Nat.lt_floor_add_one X
    have h1' : ((⌊X⌋₊ : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast h1
    linarith
  · have h2' : (p : ℝ) < q * (⌊X⌋₊ : ℕ) := by exact_mod_cast h2
    have := Nat.floor_le hX0
    have hq0 : (0 : ℝ) ≤ q := by positivity
    nlinarith

/-- **Barthel–Müller, Conjecture 2, integer exponents `t ≥ 2`.** -/
theorem conjecture_two (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) {q t a : ℕ}
    (hq : 2 ≤ q) (ht : 2 ≤ t) (ha : a.Coprime q) :
    ∃ p, p.Prime ∧ q ^ t < p ∧ p < q ^ (t + 1) ∧ p ≡ a [MOD q] := by
  have hn : q ^ 2 ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht
  obtain ⟨p, hp, h1, h2, h3⟩ := core hGRH (a : ZMod q) hq hn ((ZMod.isUnit_iff_coprime a q).2 ha)
  refine ⟨p, hp, h1, by rw [pow_succ, mul_comm]; exact h2, ?_⟩
  exact (ZMod.natCast_eq_natCast_iff p a q).1 h3

/-- **Barthel–Müller, Conjecture 2, real exponents `t ≥ 2`.** -/
theorem conjecture_two_rpow (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) {q a : ℕ} {t : ℝ}
    (hq : 2 ≤ q) (ht : 2 ≤ t) (ha : a.Coprime q) :
    ∃ p : ℕ, p.Prime ∧ (q : ℝ) ^ t < p ∧ (p : ℝ) < (q : ℝ) ^ (t + 1) ∧ p ≡ a [MOD q] := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hX : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ t := by
    have := Real.rpow_le_rpow_of_exponent_le hq1 ht
    rwa [Real.rpow_two] at this
  obtain ⟨p, hp, h1, h2, h3⟩ :=
    real_window hGRH (a : ZMod q) _ hq hX ((ZMod.isUnit_iff_coprime a q).2 ha)
  refine ⟨p, hp, h1, ?_, (ZMod.natCast_eq_natCast_iff p a q).1 h3⟩
  rw [Real.rpow_add_one (by positivity), mul_comm]; exact h2

end BarthelMueller
