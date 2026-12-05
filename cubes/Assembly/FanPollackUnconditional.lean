import Main
import FanPollack.Conditional
import FanPollack.Erdos820
import FanPollack.LTS820

/-!
# Unconditional: Fan–Pollack's golden-ratio lower bound for the shifted-prime divisor function

`LFunction_eq_zero_re : DirichletLZerosOnLine` is GRH for Dirichlet L-functions from Alpöge's proof (compact Lean
version `lsernau/grh-lean`). `FanPollack.fan_pollack_of_GRH` is our Mathlib-only deduction via the vendored
`Conjectures.Goldbach.GrhProgressionError` (CGandGameEngineLearner/goldbach-proofs, Apache-2.0, ported to 4.35).

`w n = #{d ∣ n : d + 1 prime}`. Unconditionally (before the GRH proof) only the constant `0.6736 · log 2` was known
(Fan–Pollack 2025); `log φ = 0.4812…` was their GRH result.
-/

/-- For every `c < log φ` (`φ` the golden ratio) and every `N` there is `n ≥ N` with
`log ω*(n) > c · log n / log log n`, where `ω*(n) = #{d ∣ n : d + 1 prime}`. -/
theorem shifted_prime_divisors_golden (c : ℝ) (hc : c < Real.log Real.goldenRatio) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 16 ≤ n ∧
      c * Real.log n / Real.log (Real.log n) < Real.log (FanPollack.w n) :=
  FanPollack.fan_pollack_of_GRH (fun Q _ χ s h0 h1 hz => LFunction_eq_zero_re Q χ s h0 h1 hz) c hc N


/-- The GRH progression bound, unconditionally. -/
theorem progressionBound_unconditional : FanPollack.ProgressionBound :=
  Conjectures.Goldbach.GrhProgressionError (fun Q _ χ s h0 h1 hz => LFunction_eq_zero_re Q χ s h0 h1 hz)

/-- **Erdős Problem 820, lower half of `erdos_820.variants.log_log_exponent` with `c = log φ`:** for every
`c < log φ`, `H(n) > exp(n^{c / log log n})` for infinitely many `n` (`H` verbatim from formal-conjectures). -/
theorem erdos820_golden_lower (c : ℝ) (hc : c < Real.log Real.goldenRatio) :
    ∃ᶠ n : ℕ in Filter.atTop,
      Real.exp ((n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)))) < (FanPollack.Erdos820.H n : ℝ) :=
  FanPollack.Erdos820.H_lower progressionBound_unconditional c hc

/-- formal-conjectures' `Erdos820.erdos_820.variants.erdos_lower` (statement verbatim, `H` verbatim). -/
theorem erdos820_erdos_lower :
    ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in Filter.atTop,
      Real.exp ((n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)) ^ 2)) < (FanPollack.Erdos820.H n : ℝ) :=
  FanPollack.Erdos820.erdos_lower progressionBound_unconditional

/-- **Erdős Problem 820, variant `log_log_exponent`** (formal-conjectures `Erdos820.erdos_820.variants.log_log_exponent`,
statement and `H` verbatim): there is `c > 0` such that for all `ε > 0`, `H(n) > exp(n^{(c−ε)/log log n})` for
infinitely many `n` and `H(n) < exp(n^{(c+ε)/log log n})` for all large `n`.
Upper bound and reduction: Left to Solve (vendored); lower bound: Fan–Pollack via the GRH proof. -/
theorem erdos820_log_log_exponent : Erdos820.LogLogExponent :=
  FanPollack.E820.logLogExponent progressionBound_unconditional
