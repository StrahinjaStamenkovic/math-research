import Main
import FordLuca.Schemmel6.Main
import SchemmelShift

/-!
# The Schemmel totient with shift 6: the Theorem 5.8 condition fails whenever `5 ∣ Φ₆(x)`

Subbarao–Yip (1989, §7) suggested the Carmichael analogue "may hold" for even shifts `k` with
`k+1` and `2k+1` prime; `k = 6` is the first. `SchemmelShift.singleton_of_condition` shows the
condition `∀ prime r > 6, r − 6 ∣ Φ₆(x) → r² ∣ x` forces a singleton fiber. Here, with the
Dirichlet-GRH input of `grh-compact`, no positive `x` with `0 ≠ Φ₆(x)` and `5 ∣ Φ₆(x)` satisfies
it (blueprint: ASTRA_SCHEMMEL_K.md, Corollary 11 at `k = 6`).
-/

theorem schemmel6_condition_fails (n : ℕ) (hn : 0 < n) (hm : Schemmel6.totient n ≠ 0)
    (h5 : 5 ∣ Schemmel6.totient n) :
    ∃ r : ℕ, r.Prime ∧ 7 ≤ r ∧ r - 6 ∣ Schemmel6.totient n ∧ ¬ r ^ 2 ∣ n :=
  Schemmel6.condition_fails_of_GRH
    (fun N _ χ s h1 h2 => LFunction_ne_zero_of_half_lt_re N χ s h1 h2) n hn hm h5

/-- The shift-6 totient here is the `k = 6` case of `SchemmelShift.totient`. -/
theorem schemmel6_totient_eq (n : ℕ) : Schemmel6.totient n = SchemmelShift.totient 6 n := rfl
