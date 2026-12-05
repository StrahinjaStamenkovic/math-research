import FanPollack.Main
import FanPollack.GrhProgressionError

/-! GRH for Dirichlet L-functions (in grh-lean's `DirichletLZerosOnLine` form) ⇒ Fan–Pollack's golden-ratio bound. -/

namespace FanPollack

theorem fan_pollack_of_GRH
    (hGRH : ∀ (Q : ℕ) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2)
    (c : ℝ) (hc : c < Real.log Real.goldenRatio) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 16 ≤ n ∧ c * Real.log n / Real.log (Real.log n) < Real.log (w n) :=
  fan_pollack (Conjectures.Goldbach.GrhProgressionError hGRH) c hc N

end FanPollack
