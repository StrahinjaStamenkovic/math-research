# math-research

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24864428.svg)](https://doi.org/10.5281/zenodo.24864428)

Lean 4 formalizations and computations in analytic and elementary number theory, built on the
Lean proof of Dirichlet GRH. Results, status and prior-art notes: **[RESULTS.md](RESULTS.md)**.
Paper draft: **[paper/main.pdf](paper/main.pdf)** (source `paper/main.tex`).

## Main results (Lean 4.35, Mathlib `56a00585`)

| Topic | Lean theorem | Target |
|---|---|---|
| Ford–Luca Question 1: every proper prime power `p^a` is `f(q)` for a prime `q`, `p^a ∥ q − 1` (and a count) | `ford_luca_question_one`, `ford_luca_question_one_many` | `FordLucaQ1Unconditional` |
| Subbarao–Yip's Theorem 5.8 condition for the second Schemmel totient never holds | `subbarao_yip_condition_never_holds` | `SchemmelUnconditional` |
| Exact least-prime criterion for Pomerance's ordered conjecture (k = 1) and Subbarao–Yip 5.9 (k = 2) | `ShiftCriterion.criterion` | `ShiftCriterion` |
| Ordered shifted-product divisibility fails for at most `⌊√X⌋ + k⌊log₂ X⌋` primes `≤ X`, every shift (elementary) | `ShiftedProduct.exceptions_card_le` | `ShiftDensity` |
| Shift 6 (Yip's conjectured case): the Pomerance-type condition fails whenever `5 ∣ Φ₆(x)` | `schemmel6_condition_fails` | `Schemmel6Unconditional` |
| Ford–Luca Q2/Q3 ⇔ Bernoulli-denominator equations | `FordLuca.bounded_four_iff_bernoulli_fixed` | `FordLucaQ2` |
| Every value of Carmichael's λ is taken twice (formalization of a known deduction) | `carmichael_value_taken_twice` | `FordLucaUnconditional` |
| Pomerance's 1974 criterion never holds (formalization; prose proof known) | `pomerance_condition_never_holds` | `PomeranceUnconditional` |

Every listed theorem depends only on `propext`, `Classical.choice` and `Quot.sound`, and the
targets pass `leanchecker`. The `Axioms*.lean` files in `cubes/Assembly` print the axiom audits.
See [RESULTS.md](RESULTS.md) for exact credit. Some items are formalizations of results that were
already known. Prior art is listed for each result.

## Layout

- `cubes/PrimeCubes/`: the Lean library. `FordLuca/` holds Pratt trees, Ford–Luca, Pomerance and
  Schemmel (k = 2 and k = 6). `ProgressionCount.lean` is the GRH prime count in progressions.
  `Vendor/` holds the ported third-party files (see Licenses).
- `cubes/Assembly/`: the unconditional theorems (GRH discharged), the shift criterion and the
  axiom audits.
- `paper/`: the preprint draft. `oeis/`: OEIS b-file extensions and drafts.
- `ASTRA_*.md`: mathematical blueprints and reviews. `SURVEY.md`, `landscape/`: literature survey.
- Python scripts next to the Lean files regenerate every certificate table. Each prints the
  SHA-256 that is recorded in the generated Lean file.

## Building

The Assembly package expects two external Lean projects next to it, at these commits:

```sh
cd cubes
git clone https://github.com/lsernau/grh-lean && git -C grh-lean checkout 72fead102f663d5c7a407964a13dc0cf9d977207
git clone https://github.com/AndrewVSutherland/schoenfeld-rh-lean && git -C schoenfeld-rh-lean checkout 0e52d7b1a83fb548f6395546828a923a2e3d9627
cd Assembly
lake exe cache get        # Mathlib cache
lake build FordLucaUnconditional PomeranceUnconditional FordLucaQ1Unconditional \
  SchemmelUnconditional SchemmelDensity FordLucaQ2 ShiftDensity PomeranceOrdered \
  SchemmelShift Schemmel6Unconditional ShiftCriterion
lake env lean AxiomsCriterion.lean   # and the other Axioms*.lean files
```

The largest kernel checks are the certificate tables. They take minutes, not hours.

## Licenses

This repository is licensed under **GPL-3.0** (see [LICENSE](LICENSE)). It includes files ported
from GPL-3.0 projects: senamakel/erdos-985, ankeny-grh and bach-sorenson-grh. It also includes
Apache-2.0 files from PrimeNumberTheoremAnd, under `cubes/PrimeCubes/Vendor/PNT`, with their own
[LICENSE](cubes/PrimeCubes/Vendor/PNT/LICENSE). The external dependencies grh-lean and
schoenfeld-rh-lean are not included.

## Citation

Zenodo DOI: [10.5281/zenodo.24864428](https://doi.org/10.5281/zenodo.24864428) covers all versions; v0.1.0 is 10.5281/zenodo.24864429. See [CITATION.cff](CITATION.cff).

## Credit

Strahinja Stamenković. Mathematical blueprints and reviews were produced with Astra (OpenAI).
Lean formalizations and computations were produced with Claude (Anthropic).
