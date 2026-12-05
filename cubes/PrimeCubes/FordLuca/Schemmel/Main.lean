import FordLuca.Schemmel.Analytic
import FordLuca.Schemmel.Finite
import FordLuca.Schemmel.Totient

/-! # Shifted witnesses and the second Schemmel totient under Dirichlet GRH -/

namespace Schemmel

theorem shifted_witnesses_of_GRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) : ShiftedWitnesses := by
  intro p a hp hp₃ ha
  by_cases hlarge : 2 ^ 78 ≤ p ^ a ∨ 2 ^ 72 ≤ p ^ (a + 3) ∨ (a = 1 ∧ 2 ^ 15 ≤ p)
  · exact shifted_of_analytic hGRH hp hp₃ ha hlarge
  · push Not at hlarge
    obtain ⟨_, hY, hone⟩ := hlarge
    have hcap : p < 2 ^ 15 := by
      by_contra! hp'
      have ha' : 2 ≤ a := by
        by_contra! h
        exact (hone (by omega)).not_ge hp'
      have hbig : 2 ^ 75 ≤ p ^ (a + 3) := by
        have hh := (Nat.pow_le_pow_left hp' 5).trans (Nat.pow_le_pow_right hp.pos (show 5 ≤ a + 3 by omega))
        rwa [← pow_mul] at hh
      omega
    exact shifted_of_small hp hp₃ ha hcap hY

theorem subbarao_yip_of_GRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) (n : ℕ) (hn : 0 < n) :
    ∃ r : ℕ, r.Prime ∧ 3 ≤ r ∧ r - 2 ∣ totientTwo n ∧ ¬ r ^ 2 ∣ n :=
  subbarao_yip_of_shifted (shifted_witnesses_of_GRH hGRH) n hn

end Schemmel
