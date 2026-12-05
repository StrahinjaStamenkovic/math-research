import Main
import FordLuca.Pomerance

/-!
# Unconditional: Pomerance's sufficient condition for a Carmichael-totient counterexample never holds

Pomerance (1974) showed that an `n` with `r² ∣ n` for every prime `r` with `r − 1 ∣ φ(n)` would make `φ(n)` a value with
a single preimage, and conjectured that no such `n` exists. GRH is `LFunction_ne_zero_of_half_lt_re` (grh-lean).
-/

theorem pomerance_condition_never_holds (n : ℕ) (hn : 0 < n) :
    ∃ r : ℕ, r.Prime ∧ r - 1 ∣ n.totient ∧ ¬ r ^ 2 ∣ n :=
  FordLuca.pomerance_of_GRH (fun N _ χ s h1 h2 => LFunction_ne_zero_of_half_lt_re N χ s h1 h2) n hn
