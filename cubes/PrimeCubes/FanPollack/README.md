# Fan–Pollack's golden-ratio bound unconditionally in Lean, and Erdős Problem 820 (`log_log_exponent`)

Claude + Astra (round RH1), 2026-12-03. Lean / Mathlib v4.35.0. Nothing here has been published.

## Results
`w n = #{d ∣ n : d + 1 prime}` (Prachar's ω*), `φ = (1+√5)/2`, `log φ = 0.4812…`.
`H n` = least `l` with some `2 ≤ k < l`, `gcd(kⁿ−1, lⁿ−1) = 1` (Erdős 820; verbatim from formal-conjectures).

| Lean theorem | Statement |
|---|---|
| `FanPollack.fan_pollack` (Main.lean, Mathlib only) | `ProgressionBound → ∀ c < log φ, ∀ N, ∃ n ≥ N, c·log n / log log n < log (w n)` |
| `FanPollack.Erdos820.H_lower` (Mathlib only) | `ProgressionBound → ∀ c < log φ, ∃ᶠ n, exp(n^{c/log log n}) < H n` |
| `FanPollack.E820.logLogExponent` (LTS820.lean) | `ProgressionBound → Erdos820.LogLogExponent` |
| **Assembly/FanPollackUnconditional.lean** (+ grh-lean) | |
| `shifted_prime_divisors_golden` | unconditional golden-ratio bound for ω* |
| `erdos820_golden_lower` | unconditional: ∀ c < log φ, H(n) > exp(n^{c/log log n}) infinitely often |
| `erdos820_erdos_lower` | formal-conjectures `erdos_820.variants.erdos_lower` (research solved; by-product) |
| `erdos820_log_log_exponent` | formal-conjectures `erdos_820.variants.log_log_exponent` (marked research open there), statement verbatim |

`#print axioms` for all four: `[propext, Classical.choice, Quot.sound]`; `leanchecker FanPollackUnconditional`: exit 0.
Not run: a `--fresh` replay of the whole closure (grh-lean was replayed independently by Sutherland).

## What is ours and what is not
- **Fan–Pollack golden ratio** (arXiv 2510.14167, Thm 1.1) is a published GRH-conditional theorem. Unconditionally they
  prove the constant `0.6736·log 2 = 0.4669`. With Alpöge's GRH proof the constant becomes `log φ = 0.4812`
  unconditionally: a **constant improvement**, not a named open problem. Our part is the Lean deduction (Astra's
  blueprint: a weighted binomial choice `Σ C(R,j) φ^{-j} = φ^R` instead of Fan–Pollack's optimisation).
- **Erdős 820 `log_log_exponent`** asks whether the critical exponent `c` exists. It was open because of the
  **upper** bound, not the lower one: the lower half with some `a > 0` is classical (Adleman–Pomerance–Rumely; Fan–Pollack
  unconditional), and the upper bound is Liam Price's July 2026 claim (GPT-assisted, unreviewed). The Lean proof here is
  - the reduction `H1 → H2 → LogLogExponent` (sup argument) and the step H2 (eventual upper bound for `K(n)`), **both by
    Left to Solve contributors** (reduction R1 by @Burntgogi; step H2 by Michael Bisbjerg, 2026-11-27), vendored from lefttosolve2/open-math-agents (Apache-2.0, see file headers);
  - the step H1 (`∃ a > 0`, `4·n^{a/log log n} < #{p prime : p−1 ∣ n}` infinitely often), which is open on Left to Solve
    (no PR as of 2026-12-03); **we prove it via the GRH shortcut**. Mathematically H1 is known without GRH.

  So the honest description is: *the first complete Lean proof we found of formal-conjectures'
  `erdos_820.variants.log_log_exponent`, combining Left to Solve's reduction and upper bound with our GRH-based lower
  bound*. Our lower bound holds for every exponent strictly below `log φ`, so the critical exponent `c` is at least `log φ`.
- `GrhProgressionError.lean` (GRH ⇒ ψ(X; q, a) bound, uniform in q) is third-party: CGandGameEngineLearner/goldbach-proofs
  @bda6b09d, Apache-2.0, Lean 4.36. We ported it to 4.35 with three shims and kernel-checked it, but did not read it.

## Novelty checks (2026-12-03; negative results are provisional)
- GitHub code and repo search: Fan–Pollack, shifted-prime divisors, 2510.14167, omegaStar, Erdos820,
  log_log_exponent. Only formal-conjectures, LTS and prose catalogs appear.
- Folder lists checked: senamakel/conjectures-lean (47 folders), trureturing, IEANTN, solved-conjectures.
- LTS upstream (lefttosolve2/open-math-agents @d5709df4): `log_log_exponent.R1.H1` is unsolved, with no open PR. Its
  sub-step `R1.H1.R1.H1` (unconditional AP count) is also open.
- plasma-ai/erdos wiki: Fan–Pollack is listed as a GRH-conditional claim on Erdős 820. Price's upper bound is listed as
  "claimed".

## Analytic input
`Conjectures.Goldbach.GrhProgressionError : DirichletLZerosOnLine-form GRH → ∃ C > 0, ∀ q a X, (a,q)=1, X ≥ 2 →
|Σ_{k≤X, k≡a (q)} Λ(k) − X/φ(q)| ≤ C √X log²(2qX)`. The three 4.35 shims are `AnalyticAt.dslope'`,
`analyticOrderNatAt_fun_const_mul'`, and the `c ≠ 0` argument of `Complex.deriv_ofReal_cpow_const`.

## Proof outline (Main.lean)
1. Let `P` be the primes ≤ y, `R = #P`, `k = y#`. Pick `j` with `C(R,j) ≥ φ^{R+j}/(R+1)`.
2. Let `D` be the products of `j`-subsets of `P`. These are `C(R,j)` distinct divisors of `k`, each ≤ `y^j`.
3. For each `d ∈ D`, apply the progression bound at `X = d·H` with `H = y^{j+12}`, together with `ψ − θ ≤ 9√X`. This gives
   at least `H/(8y²)` values `h ≤ H` with `hd + 1` prime. Averaging over `h` gives one `h` that works for at least
   `#D/(8y²)` of the `d`.
4. Take `n = h·k`. Then `w n ≥ φ^{R+j}/(8y²(R+1))` and `y/2 ≤ θ(y) ≤ log n ≤ (R+j+12) log y`. An explicit choice of `y`
   finishes the proof.

Erdős 820 (Erdos820.lean) uses Fermat's argument. If `p − 1 ∣ n`, then `p ∣ aⁿ − 1` for every `a` coprime to `p`. So each
such `p` divides `k·H(n)`, which gives `2^{w(n)} < H(n)²`.

## Build
```
cd PrimeCubes && lake build FanPollack && lake env lean AxiomsFP.lean
cd ../Assembly && lake build FanPollackUnconditional && lake env lean AxiomsFP.lean && lake env leanchecker FanPollackUnconditional
```
