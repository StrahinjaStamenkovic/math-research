import FordLuca.Schemmel6.BadCount
import FordLuca.Schemmel6.Numerics

/-! # Existence of shifted witnesses in the analytic range -/

open Finset Real
open FordLuca (exactProgression EY progressionLoss)

namespace Schemmel6

private lemma shifted_bad_count {p a h : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) (ha : 1 ≤ a) :
    let M := p ^ a
    let x := (M * h) ^ 2
    ((badPrimes p a x (p ^ (a + 1))).card : ℝ) ≤ (M : ℝ) * (h : ℝ) ^ 2 * shiftedLoss p M h := by
  dsimp only
  let M := p ^ a
  let Y := p ^ (a + 1)
  let x := (M * h) ^ 2
  let T := (M : ℝ) * (h : ℝ) ^ 2
  have hM : 0 < M := pow_pos hp.pos _
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hYR : (Y : ℝ) = (p : ℝ) * M := by simp [Y, M, pow_succ, mul_comm]
  have hY : 7 ≤ Y := by
    have h := Nat.pow_le_pow_right hp.pos (show 2 ≤ a + 1 by omega)
    have h' := Nat.pow_le_pow_left hp₅ 2
    omega
  have hYM : M < Y := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a)
  have hxT : (x : ℝ) / (M : ℝ) = T := by
    dsimp [x, T]
    push_cast
    field_simp
  have hc := bad_card_le_inverse_square (x := x) hp ha hYM hY
  change _ ≤ (x : ℝ) / (M : ℝ) * (EY Y + (x : ℝ) / (M : ℝ) * (200 / 11 / (Y : ℝ) * EY Y)) at hc
  rw [hxT] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hE := FordLuca.EY_le (by omega : 4 ≤ Y)
  rw [hYR] at hE ⊢
  have hs : √((p : ℝ) ^ 3 * M) = (p : ℝ) * √((p : ℝ) * M) := by
    rw [show (p : ℝ) ^ 3 * M = (p : ℝ) ^ 2 * ((p : ℝ) * M) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hpR.le]
  have hs₀ := Real.sqrt_pos.2 (show (0 : ℝ) < (p : ℝ) * M by positivity)
  calc
    _ ≤ 12 / √((p : ℝ) * M) + T * (200 / 11 / ((p : ℝ) * M) * (12 / √((p : ℝ) * M))) :=
      add_le_add hE (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by positivity)) (by positivity))
    _ = shiftedLoss p M h := by
      unfold shiftedLoss
      rw [hs]
      dsimp [T]
      field_simp
      ring

/-- In the analytic range there are two distinct good witnesses. -/
theorem witnesses_of_analytic (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    {p a : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) (ha : 1 ≤ a)
    (hlarge : 2 ^ 74 ≤ p ^ a ∨ 2 ^ 75 ≤ p ^ (a + 3) ∨ (a = 1 ∧ 2 ^ 15 ≤ p)) :
    ∃ q₁ q₂, Good p a q₁ ∧ Good p a q₂ ∧ q₁ ≠ q₂ := by
  classical
  let M := p ^ a
  let Y := p ^ (a + 1)
  let h := 8 * Nat.log 2 M
  let x := (M * h) ^ 2
  let T := (M : ℝ) * (h : ℝ) ^ 2
  let L := Real.log x
  let P := exactProgression M Y x 6
  let Bad := badPrimes p a x Y
  obtain ⟨hh, hx, hB, hloss, hLT⟩ := shifted_analytic_bounds hp hp₅ ha hlarge
  have hM := Nat.le_self_pow (show a ≠ 0 by omega) p
  have hMbig : 2 ^ 15 ≤ M := by
    rcases hlarge with h₁ | h₁ | ⟨ha₁, hp₁⟩
    · exact (by norm_num : (2 : ℕ) ^ 15 ≤ 2 ^ 74).trans h₁
    · by_contra! hlt
      have h₂ : p ^ (a + 3) ≤ M ^ 4 := by
        calc p ^ (a + 3) = M * p ^ 3 := pow_add p a 3
          _ ≤ M * M ^ 3 := Nat.mul_le_mul_left M (Nat.pow_le_pow_left hM 3)
          _ = M ^ 4 := by ring
      have h₃ : M ^ 4 < (2 ^ 15) ^ 4 := Nat.pow_lt_pow_left hlt (by decide)
      have : (2 : ℕ) ^ 75 ≤ (2 ^ 15) ^ 4 := (h₁.trans h₂).trans h₃.le
      norm_num at this
    · simpa only [M, ha₁, pow_one] using hp₁
  have hT : 0 < T := by
    have hMr : (0 : ℝ) < M := by exact_mod_cast (pow_pos hp.pos a)
    have hhR : (0 : ℝ) < h := by exact_mod_cast hh
    dsimp [T]
    positivity
  change 65536 ≤ x at hx
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have hcop : (6 : ℕ).Coprime p := by
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hd
    have h23 : p ∣ 2 * 3 := hd
    rcases (Nat.Prime.dvd_mul hp).mp h23 with h' | h' <;>
      have := Nat.le_of_dvd (by norm_num) h' <;> omega
  have hlow := FordLuca.exact_progression_card_ge (r := 6) (h := h) hGRH hp ha hh hx
    (by change 6 < M; omega) hcop hB
  change T / 2 - T * progressionLoss M h (2 * Real.log M) ≤ (P.card : ℝ) * L at hlow
  have hbad : (Bad.card : ℝ) ≤ T * shiftedLoss p M h := shifted_bad_count (h := h) hp hp₅ ha
  have hsplit : P.card ≤ (P \ Bad).card + Bad.card := card_le_card_sdiff_add_card
  have hsplitR : (P.card : ℝ) ≤ ((P \ Bad).card : ℝ) + Bad.card := by exact_mod_cast hsplit
  have hgood : 1 < (P \ Bad).card := by
    by_contra! hle
    have hleR : ((P \ Bad).card : ℝ) ≤ 1 := by exact_mod_cast hle
    have hb := mul_le_mul_of_nonneg_right hbad hL.le
    have hl := mul_le_mul_of_nonneg_left hloss hT.le
    nlinarith [mul_le_mul_of_nonneg_right hsplitR hL.le, mul_le_mul_of_nonneg_right hleR hL.le]
  obtain ⟨q₁, hq₁, q₂, hq₂, hne⟩ := Finset.one_lt_card.mp hgood
  have good_of_mem : ∀ q ∈ P \ Bad, Good p a q := by
    intro q hq
    obtain ⟨hqP, hqB⟩ := mem_sdiff.mp hq
    obtain ⟨_, hprime, hd, hnot⟩ := mem_filter.mp hqP
    have hq₇ : 7 ≤ q := by
      by_contra! h₇
      exact hnot (by rw [Nat.sub_eq_zero_of_le (by omega)]; exact dvd_zero _)
    refine ⟨hprime, hq₇, hd, hnot, ?_⟩
    by_contra! hF
    exact hqB (mem_filter.mpr ⟨hqP, hF⟩)
  exact ⟨q₁, q₂, good_of_mem q₁ hq₁, good_of_mem q₂ hq₂, hne⟩

end Schemmel6
