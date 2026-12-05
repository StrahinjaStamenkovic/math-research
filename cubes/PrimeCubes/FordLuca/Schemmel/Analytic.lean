import FordLuca.Schemmel.BadCount
import FordLuca.Schemmel.Numerics

/-! # Existence of shifted witnesses in the analytic range -/

open Finset Real
open FordLuca (exactProgression EY progressionLoss)

namespace Schemmel

private lemma shifted_bad_count {p a h : ℕ} (hp : p.Prime) (hp₃ : 3 ≤ p) (ha : 1 ≤ a) :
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
  have hY : 4 ≤ Y := by
    have h := Nat.pow_le_pow_right hp.pos (show 2 ≤ a + 1 by omega)
    have h' := Nat.pow_le_pow_left hp₃ 2
    omega
  have hYM : M < Y := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self a)
  have hxT : (x : ℝ) / (M : ℝ) = T := by
    dsimp [x, T]
    push_cast
    field_simp
  have hc := bad_card_le_inverse_square (x := x) hp ha hYM
  change _ ≤ (x : ℝ) / (M : ℝ) * (EY Y + (x : ℝ) / (M : ℝ) * (9 / (Y : ℝ) * EY Y)) at hc
  rw [hxT] at hc
  refine hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hE := FordLuca.EY_le hY
  rw [hYR] at hE ⊢
  have hs : √((p : ℝ) ^ 3 * M) = (p : ℝ) * √((p : ℝ) * M) := by
    rw [show (p : ℝ) ^ 3 * M = (p : ℝ) ^ 2 * ((p : ℝ) * M) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hpR.le]
  have hs₀ := Real.sqrt_pos.2 (show (0 : ℝ) < (p : ℝ) * M by positivity)
  calc
    _ ≤ 12 / √((p : ℝ) * M) + T * (9 / ((p : ℝ) * M) * (12 / √((p : ℝ) * M))) :=
      add_le_add hE (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (by positivity)) (by positivity))
    _ = shiftedLoss p M h := by
      unfold shiftedLoss
      rw [hs]
      dsimp [T]
      field_simp
      ring

theorem shifted_of_analytic (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    {p a : ℕ} (hp : p.Prime) (hp₃ : 3 ≤ p) (ha : 1 ≤ a)
    (hlarge : 2 ^ 78 ≤ p ^ a ∨ 2 ^ 72 ≤ p ^ (a + 3) ∨ (a = 1 ∧ 2 ^ 15 ≤ p)) :
    ∃ q, q.Prime ∧ 3 ≤ q ∧ p ^ a ∣ q - 2 ∧ ¬ p ^ (a + 1) ∣ q - 2 ∧ F q < p ^ (a + 1) := by
  classical
  let M := p ^ a
  let Y := p ^ (a + 1)
  let h := 8 * Nat.log 2 M
  let x := (M * h) ^ 2
  let T := (M : ℝ) * (h : ℝ) ^ 2
  let L := Real.log x
  let P := exactProgression M Y x 2
  obtain ⟨hh, hx, hB, hloss⟩ := shifted_analytic_bounds hp hp₃ ha hlarge
  have hM := Nat.le_self_pow (show a ≠ 0 by omega) p
  have hT : 0 < T := by
    have hMr : (0 : ℝ) < M := by exact_mod_cast (pow_pos hp.pos a)
    have hhR : (0 : ℝ) < h := by exact_mod_cast hh
    dsimp [T]
    positivity
  change 65536 ≤ x at hx
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have hcop : (2 : ℕ).Coprime p := (hp.odd_of_ne_two (by omega)).coprime_two_left
  have hlow := FordLuca.exact_progression_card_ge (r := 2) (h := h) hGRH hp ha hh hx (by omega) hcop hB
  change T / 2 - T * progressionLoss M h (2 * Real.log M) ≤ (P.card : ℝ) * L at hlow
  by_contra hnone
  have hsub : P ⊆ badPrimes p a x Y := by
    intro q hq
    refine mem_filter.mpr ⟨hq, ?_⟩
    obtain ⟨_, hprime, hd, hnot⟩ := mem_filter.mp hq
    have hq₃ : 3 ≤ q := by
      have := hprime.two_le
      by_contra! h
      apply hnot
      rw [show q = 2 by omega, Nat.sub_self]
      exact dvd_zero _
    exact le_of_not_gt (fun h => hnone ⟨q, hprime, hq₃, hd, hnot, h⟩)
  have hcard : (P.card : ℝ) ≤ (badPrimes p a x Y).card := by exact_mod_cast card_le_card hsub
  have hbad : ((badPrimes p a x Y).card : ℝ) ≤ T * shiftedLoss p M h := shifted_bad_count (h := h) hp hp₃ ha
  have hu := mul_le_mul_of_nonneg_right (hcard.trans hbad) hL
  have hl := mul_lt_mul_of_pos_left hloss hT
  change T * (progressionLoss M h (2 * Real.log M) + L * shiftedLoss p M h) < T * (1 / 2) at hl
  linarith only [hlow, hu, hl, show T * shiftedLoss p M h * L = T * (L * shiftedLoss p M h) by ring,
    show T * (progressionLoss M h (2 * Real.log M) + L * shiftedLoss p M h) =
      T * progressionLoss M h (2 * Real.log M) + T * (L * shiftedLoss p M h) by ring]

end Schemmel
