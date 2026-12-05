import FordLuca.Q1Finite
import FordLuca.Q1Large
import FordLuca.Q1Middle

/-! # Ford–Luca Question 1 -/

namespace FordLuca

/-- Every proper prime power is the maximum in a Pratt tree, with a witness that realizes
the prescribed power immediately below the root. -/
theorem q1_of_GRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) :
    ∃ q, q.Prime ∧ p ^ a ∣ q - 1 ∧ ¬ p ^ (a + 1) ∣ q - 1 ∧ F q = p ^ a := by
  by_cases hs : p ^ a < 2 ^ 30
  · exact q1_of_small hp ha hs
  by_cases hm : p ^ a < 2 ^ 78
  · exact q1_of_middle hGRH hp ha (Nat.le_of_not_gt hs) hm
  · exact q1_of_large hGRH hp ha (Nat.le_of_not_gt hm)

end FordLuca
