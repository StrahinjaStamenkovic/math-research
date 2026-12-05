import BachSorenson.PrimePowers
import FanPollack.Basic

/-!
# Explicit bounds for the prime-power sum `ppSum x = Σ_{n<x, n not prime} Λ(n)`

`ψ(X) − θ(X) = Σ_{p ≤ X} (⌊log_p X⌋ − 1) log p ≤ log K(X)`, `K(X) = ∏_{p ≤ √X} p^{⌊log_p X⌋ − 1}`, and `K(X)` is
evaluated by `decide`.
-/

open Real Finset Chebyshev ArithmeticFunction

namespace Elkies

/-- `K(X) = ∏_{p ≤ √X} p^(⌊log_p X⌋ − 1)`. -/
def KP (X s : ℕ) : ℕ := ∏ p ∈ Nat.primesLE s, p ^ (Nat.log p X - 1)

lemma psi_sub_theta_le_log_KP (X s : ℕ) (hX : 1 ≤ X) (hs : s ≤ X) (hsX : X < (s + 1) ^ 2) :
    ψ (X : ℝ) - θ (X : ℝ) ≤ Real.log (KP X s) := by
  rw [psi_eq_sum_mul_log_prime, theta_eq_sum_primesLE_log, ← sum_sub_distrib]
  have hsub : Nat.primesLE s ⊆ Nat.primesLE X := by
    intro p hp
    rw [Nat.mem_primesLE] at hp ⊢
    exact ⟨hp.1.trans hs, hp.2⟩
  rw [← sum_sdiff hsub]
  have hrest : ∑ p ∈ Nat.primesLE X \ Nat.primesLE s,
      ((Nat.log p X : ℝ) * Real.log p - Real.log p) ≤ 0 := by
    apply sum_nonpos
    intro p hp
    rw [mem_sdiff, Nat.mem_primesLE, Nat.mem_primesLE] at hp
    have hpp := hp.1.2
    have hgt : s < p := by
      by_contra h; push Not at h; exact hp.2 ⟨h, hpp⟩
    have hX2 : X < p ^ 2 := lt_of_lt_of_le hsX (Nat.pow_le_pow_left hgt 2)
    have hlog : Nat.log p X < 2 := Nat.log_lt_of_lt_pow (by omega) hX2
    have hlog' : (Nat.log p X : ℝ) ≤ 1 := by exact_mod_cast (show Nat.log p X ≤ 1 by omega)
    have hlp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    nlinarith
  have hmain : ∑ p ∈ Nat.primesLE s, ((Nat.log p X : ℝ) * Real.log p - Real.log p) =
      Real.log (KP X s) := by
    rw [KP, Nat.cast_prod, Real.log_prod]
    · apply sum_congr rfl
      intro p hp
      rw [Nat.mem_primesLE] at hp
      have hpX : p ≤ X := hp.1.trans hs
      have h1 : 1 ≤ Nat.log p X := Nat.log_pos hp.2.one_lt hpX
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub h1]
      push_cast; ring
    · intro p hp
      rw [Nat.mem_primesLE] at hp
      exact_mod_cast pow_ne_zero _ hp.2.ne_zero
  linarith

lemma ppSum_le_psi_sub_theta_of_le {x X : ℕ} (h : x ≤ X + 1) :
    BachSorenson.ppSum x ≤ ψ (X : ℝ) - θ (X : ℝ) := by
  rw [psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, BachSorenson.ppSum]
  rw [← FanPollack.sum_range_filter_eq_Ioc X (fun n => ¬ n.Prime)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro n hn
    simp only [mem_filter, mem_range] at hn ⊢
    exact ⟨by omega, hn.2⟩
  · intro n _ _
    exact vonMangoldt_nonneg

lemma KP_4096 : KP 4096 64 ≤ 2 ^ 115 := by decide

lemma KP_12000 : KP 12000 109 ≤ 2 ^ 198 := by decide

lemma log_KP_le {X s k : ℕ} (h : KP X s ≤ 2 ^ k) : Real.log (KP X s) ≤ k * Real.log 2 := by
  have hpos : (0 : ℝ) < KP X s := by
    exact_mod_cast Finset.prod_pos fun p hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos _
  rw [← Real.log_pow]
  exact Real.log_le_log hpos (by exact_mod_cast h)

lemma ppSum_small {x : ℕ} (hx : x ≤ 4097) : BachSorenson.ppSum x ≤ 115 * Real.log 2 :=
  (ppSum_le_psi_sub_theta_of_le (X := 4096) hx).trans
    ((psi_sub_theta_le_log_KP 4096 64 (by norm_num) (by norm_num) (by norm_num)).trans (by exact_mod_cast log_KP_le KP_4096))

lemma ppSum_mid {x : ℕ} (hx : x ≤ 12001) : BachSorenson.ppSum x ≤ 198 * Real.log 2 :=
  (ppSum_le_psi_sub_theta_of_le (X := 12000) hx).trans
    ((psi_sub_theta_le_log_KP 12000 109 (by norm_num) (by norm_num) (by norm_num)).trans (by exact_mod_cast log_KP_le KP_12000))

end Elkies
