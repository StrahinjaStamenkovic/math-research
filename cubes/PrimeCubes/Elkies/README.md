# Least Elkies prime below (2 log 4q)², unconditionally in Lean

Claude + Astra (round RH1, Astra's target #2), 2026-12-03. Lean / Mathlib v4.35.0. Not published.

## Result
`Assembly/ElkiesUnconditional.lean`, `least_elkies_prime`:
for `q ≥ 10⁹`, any integer `t` with `t² < 4q` (the Frobenius trace of an elliptic curve over `𝔽_q`, by Hasse), and any `p`
(the characteristic), there is an odd prime `ℓ ≠ p` with `(t² − 4q | ℓ) = 1` (Jacobi = Legendre symbol, i.e. ℓ is an
Elkies prime) and `ℓ < (2 log 4q)²`.

`#print axioms`: `[propext, Classical.choice, Quot.sound]`; `leanchecker ElkiesUnconditional`: exit 0.

## Status
- Lippmann–McGown, *The counting function for Elkies primes* (arXiv 2311.17231 Thm 1: `(2 log 4q + 4)²`; J. Number
  Theory 2025: `(2 log 4q)²`), proved under GRH. With Alpöge's GRH proof it is unconditional. The Lean statement is the
  arithmetic core. The elliptic-curve interface (Hasse's bound in every characteristic) is not formalized.
- The proof follows Astra's derivation (ASTRA_RH1.md §5), not the arXiv proof. It avoids the arXiv §3 small-discriminant
  shortcut, which fails at Δ = −163. The characteristic is excluded explicitly.
- No prior Lean proof found (ASTRA_RH1 search table).

## Inputs
- `Erdos985.Analytic.bach_principal_of_GRH`: `|Σ_{n<x} Λ(n)(1−n/x) − x/2| ≤ √x/20 + 3`.
- `BachSorenson.norm_bachSum_le_charBound`: twisted sum for any nonprincipal (imprimitive) χ mod q, x ≥ 144.
- `BachSorenson.ppSum_le`.

All three are vendored from senamakel/erdos-985, ankeny-grh (from the conjectures-lean superproject) and bach-sorenson-grh.
They are GPL-3.0, so keep them local unless the license is honoured. The closure is 46 modules (~5.8k lines) plus
PNT+ Hadamard files (Apache-2.0). Porting from 4.36 to 4.35 needed:
- `Erdos985/Compat435.lean` shims: `completedLFunction_ne_zero_of_one_le_re`, `rootNumber_ne_zero`, `even_one'`;
- `eNorm` → `enorm` renames;
- `Finset.prod_le_prod` → `prod_le_prod₀`;
- the `parity_one` proof.

The Kronecker character comes from LLS (vendored). For m ≡ 3 (mod 4) we add a Jacobi character mod m
(`Elkies/Char.lean`).

## Proof (Elkies/Main.lean)
x = ⌊(2 log 4Q)²⌋, χ the quadratic character of −m (m = 4q − t²). If no admissible ℓ < x exists, then:
- `Σ Λ(n)(1−n/x)(1 + Re χ(n)) ≥ x/2 − √x/20 − 3 − B(m, x)`;
- the same sum is `≤ log m + 2 log 2 + 2 log x + 2 ppSum(x)`.

These contradict each other because ppSum(x) is bounded by:
- `log K(4096, 64) ≤ 115 log 2` (x ≤ 4097, `decide`);
- `198 log 2` (x ≤ 12001);
- `ppBound` beyond 12001.

`Elkies.final_ineq` checks the numerics; the worst margin is about 23, at x = 1936.
