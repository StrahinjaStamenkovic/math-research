import FordLuca.Schemmel6.Analytic
import FordLuca.Schemmel6.Finite
import FordLuca.Schemmel6.Totient

/-! # Shift-6 witnesses under Dirichlet GRH and the failure of the singleton condition -/

namespace Schemmel6

theorem witnesses_of_GRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) : Witnesses := by
  intro p a hp hp₅ ha
  by_cases hlarge : 2 ^ 74 ≤ p ^ a ∨ 2 ^ 75 ≤ p ^ (a + 3) ∨ (a = 1 ∧ 2 ^ 15 ≤ p)
  · obtain ⟨q₁, q₂, g₁, g₂, hne⟩ := witnesses_of_analytic hGRH hp hp₅ ha hlarge
    exact ⟨q₁, q₂, g₁, g₂, fun _ => hne⟩
  · push Not at hlarge
    obtain ⟨_, hY, hone⟩ := hlarge
    have hcap : p < 2 ^ 15 := by
      by_contra! hp'
      have ha' : 2 ≤ a := by
        by_contra! h
        exact (hone (by omega)).not_ge hp'
      have hbig : 2 ^ 75 ≤ p ^ (a + 3) := by
        have hh := (Nat.pow_le_pow_left hp' 5).trans
          (Nat.pow_le_pow_right hp.pos (show 5 ≤ a + 3 by omega))
        rwa [← pow_mul] at hh
      omega
    exact witnesses_of_small hp hp₅ ha hcap hY

theorem condition_fails_of_GRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) (n : ℕ)
    (hn : 0 < n) (hm₀ : totient n ≠ 0) (h5 : 5 ∣ totient n) :
    ∃ r : ℕ, r.Prime ∧ 7 ≤ r ∧ r - 6 ∣ totient n ∧ ¬ r ^ 2 ∣ n :=
  condition_fails_of_witnesses (witnesses_of_GRH hGRH) n hn hm₀ h5

end Schemmel6
