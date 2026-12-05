import FordLuca.LargeA
import FordLuca.TableCheck
import FordLuca.Theorem1

/-!
# Ford–Luca: GRH ⇒ Conjecture 2 ⇒ Conjecture 1 (every value of Carmichael's λ is taken twice)
-/

open ArithmeticFunction

namespace FordLuca

theorem conj2_of_GRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) : Conj2 := by
  intro p a hp ha
  by_cases hA : 120 ≤ a
  · have hd : 1 ≤ a / 3 := by omega
    have hd8 : 8 * (a / 3) + 1 ≤ 4 * a + 11 := by omega
    have hx : 65536 ≤ p ^ (2 * a + a / 3) := by
      calc 65536 = 2 ^ 16 := by norm_num
        _ ≤ 2 ^ (2 * a + a / 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ p ^ (2 * a + a / 3) := Nat.pow_le_pow_left hp.two_le _
    exact conj2_of_clean hGRH hp ha hx (clean_of_G hp.two_le ha hd hd8 (G_large_real hA hp.two_le))
  · push Not at hA
    obtain ⟨r, hr, hra⟩ := smallParams_a a ha (by omega)
    subst hra
    by_cases hp0 : r.2.2.2 ≤ p
    · obtain ⟨hG, hd, hd8, hx⟩ := G_lt_of_row hr hp0
      exact conj2_of_clean hGRH hp ha hx (clean_of_G hp.two_le ha hd hd8 hG)
    · push Not at hp0
      exact table_witness hr hp hp0 ha

/-- **Ford–Luca, Theorem 2 + Theorem 1**: under GRH for Dirichlet L-functions, every value of Carmichael's
function is taken at least twice. -/
theorem conj1_of_GRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) :
    ∀ n : ℕ, 0 < n → ∃ m : ℕ, 0 < m ∧ m ≠ n ∧ carmichael m = carmichael n :=
  conj2_imp_conj1 (conj2_of_GRH hGRH)

end FordLuca
