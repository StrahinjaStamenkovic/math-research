import FordLuca.ProgressionCount

/-! # Normalized weighted-prime inequality for Ford–Luca Question 1 -/

open Real Finset
open scoped Classical

namespace FordLuca

/-- The analytic loss after division by ` = M h²`, where `x = (M h)²`. -/
noncomputable def q1Loss (M h : ℕ) : ℝ :=
  (8.06 + 2 * Real.log M) / h +
    (15.87 + 3 * Real.log ((M * h) ^ 2 : ℕ) + 6 * Real.log M) / ((M : ℝ) * h ^ 2)

/-- Primes below `x` with the exact exponent and no larger Pratt-tree prime power. -/
noncomputable def q1Witnesses (p a x : ℕ) : Finset ℕ :=
  (exactProgression (p ^ a) (p ^ (a + 1)) x 1).filter (fun q => F q < p ^ a + 1)

theorem mem_q1Witnesses {p a x q : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    q ∈ q1Witnesses p a x ↔
      q < x ∧ q.Prime ∧ p ^ a ∣ q - 1 ∧ ¬ p ^ (a + 1) ∣ q - 1 ∧ F q = p ^ a := by
  simp only [q1Witnesses, exactProgression, mem_filter, mem_range, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun hq => and_congr_right fun hd =>
    and_congr_right fun hexact => ?_
  refine ⟨fun hF => le_antisymm (by omega) ?_, fun hF => by omega⟩
  have hq0 : q - 1 ≠ 0 := by have := hq.two_le; omega
  have hfac : (q - 1).factorization p = a := by
    have hlow := (hp.pow_dvd_iff_le_factorization hq0).mp hd
    rw [hp.pow_dvd_iff_le_factorization hq0] at hexact
    omega
  have hmem : p ∈ (q - 1).primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hp, (dvd_pow_self p (by omega)).trans hd, hq0⟩
  simpa only [hfac] using F_ge_of_proper hq.two_le hmem (by omega)

theorem q1_witness_card_ge (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    {p a h : ℕ} {D : ℝ} (hp : p.Prime) (ha : 2 ≤ a) (hh : 0 < h)
    (hx : 65536 ≤ (p ^ a * h) ^ 2)
    (hcount : ((badPrimes p a ((p ^ a * h) ^ 2) (p ^ a + 1)).card : ℝ) ≤
      (p : ℝ) ^ a * (h : ℝ) ^ 2 * D) :
    let M := p ^ a
    let x := (M * h) ^ 2
    let T := (M : ℝ) * (h : ℝ) ^ 2
    T / 2 - T * (q1Loss M h + Real.log x * D) ≤ (q1Witnesses p a x).card * Real.log x := by
  dsimp only
  let M := p ^ a
  let N := p ^ (a + 1)
  let x := (M * h) ^ 2
  let T := (M : ℝ) * (h : ℝ) ^ 2
  let U := Real.log M
  let L := Real.log x
  have hpM : p ≤ M := Nat.le_self_pow (by omega) p
  have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  have hB : Real.log N ≤ 3 * U / 2 := by
    dsimp [N, U, M]
    rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
    push_cast
    have har : (2 : ℝ) ≤ a := by exact_mod_cast ha
    nlinarith [mul_nonneg (sub_nonneg.mpr har) hlogp]
  have hbound := exact_progression_card_ge (r := 1) hGRH hp (by omega) hh hx (by have := hp.two_le; omega)
    (Nat.coprime_one_left p) hB
  have hloss : progressionLoss M h (3 * U / 2) = q1Loss M h := by
    unfold progressionLoss q1Loss
    change _ = (8.06 + 2 * U) / h + (15.87 + 3 * L + 6 * U) / T
    ring
  have hbad : badPrimes p a x (M + 1) = (exactProgression M N x 1).filter (fun q => ¬ F q < M + 1) := by
    ext q
    simp only [badPrimes, exactProgression, mem_filter, not_lt, M, N, and_assoc]
  have hpartition : (exactProgression M N x 1).card =
      (q1Witnesses p a x).card + (badPrimes p a x (M + 1)).card := by
    rw [hbad]
    exact (card_filter_add_card_filter_not _).symm
  have hx' : 65536 ≤ x := hx
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have hbadL := mul_le_mul_of_nonneg_right
    (show ((badPrimes p a x (M + 1)).card : ℝ) ≤ T * D from by
      simpa only [T, M, Nat.cast_pow] using hcount) hL
  change T / 2 - T * progressionLoss M h (3 * U / 2) ≤ (exactProgression M N x 1).card * L at hbound
  rw [hloss, hpartition, Nat.cast_add] at hbound
  change T / 2 - T * (q1Loss M h + L * D) ≤ (q1Witnesses p a x).card * L
  linarith only [hbound, hbadL]

theorem q1_of_count (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    {p a h : ℕ} {D : ℝ} (hp : p.Prime) (ha : 2 ≤ a) (hh : 0 < h)
    (hx : 65536 ≤ (p ^ a * h) ^ 2)
    (hcount : ((badPrimes p a ((p ^ a * h) ^ 2) (p ^ a + 1)).card : ℝ) ≤
      (p : ℝ) ^ a * (h : ℝ) ^ 2 * D)
    (hgood : q1Loss (p ^ a) h + Real.log ((p ^ a * h) ^ 2 : ℕ) * D < 1 / 2) :
    ∃ q, q.Prime ∧ p ^ a ∣ q - 1 ∧ ¬ p ^ (a + 1) ∣ q - 1 ∧ F q = p ^ a := by
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hh₀ : (0 : ℝ) < h := by exact_mod_cast hh
  have hT : 0 < ((p : ℝ) ^ a) * (h : ℝ) ^ 2 := by positivity
  have hstrict := mul_lt_mul_of_pos_left hgood hT
  have hcard := q1_witness_card_ge hGRH hp ha hh hx hcount
  simp only [Nat.cast_pow, mul_one_div] at hcard hstrict
  have hne : (q1Witnesses p a ((p ^ a * h) ^ 2)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero, zero_mul] at hcard
    linarith only [hcard, hstrict]
  obtain ⟨q, hq⟩ := hne
  exact ⟨q, ((mem_q1Witnesses hp ha).mp hq).2⟩

end FordLuca
