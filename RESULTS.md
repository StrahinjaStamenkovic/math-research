# Results: Ford–Luca, Pomerance and Subbarao–Yip (Lean 4.35, Mathlib)

This file lists our 2026-12-03 to 12-05 results, with status, verification and prior art for each.
Claude, gpt-6.2-sol and Astra (gpt-6.2-astra) produced them. Nothing has been published.
The detailed notes are in [FordLuca/README.md](cubes/PrimeCubes/FordLuca/README.md).
"GRH" below is Dirichlet GRH, supplied by grh-lean's `LFunction_ne_zero_of_half_lt_re`,
which makes those theorems unconditional in the project.

## Verification

Run from `cubes/Assembly`:

```powershell
lake build FordLucaUnconditional PomeranceUnconditional FordLucaQ1Unconditional SchemmelUnconditional SchemmelDensity FordLucaQ2 ShiftDensity PomeranceOrdered SchemmelShift Schemmel6Unconditional ShiftCriterion BarthelMuellerUnconditional
lake env lean AxiomsFL.lean; lake env lean AxiomsPom.lean; lake env lean AxiomsFLQ1.lean
lake env lean AxiomsSchemmel.lean; lake env lean AxiomsFLQ2.lean; lake env lean AxiomsShift.lean; lake env lean AxiomsSchemmel6.lean; lake env lean AxiomsCriterion.lean; lake env lean AxiomsAllK.lean; lake env lean AxiomsAllShifts.lean; lake env lean AxiomsBM.lean
lake env leanchecker <target>   # for each target above
```

**Verified 2026-12-05 on the workspace drive (E:), not on a copy.** Rows 9–11 (targets ShiftDensity, PomeranceOrdered, SchemmelShift, Schemmel6Unconditional, ShiftCriterion) were built and replayed separately later the same day, with the same outcome. `lake build` of the first six targets
succeeded in 9985 jobs and 25 minutes. Many FordLuca modules were rebuilt from source because their
earlier builds were on the deleted SSD copy. Every theorem in the table below depends only on
`propext`, `Classical.choice` and `Quot.sound`. `leanchecker` replay exited 0 for all six targets.
The Python computations were not rerun in this pass: the Q1 and Schemmel witness generators, and the numerical bounds in rows 6b and 7.

## Results

| # | Statement | Lean name (target) | Uses GRH | Prior art (search of 2026-12-05) |
|---|---|---|---|---|
| 1 | Every value of Carmichael's λ is taken at least twice (BFLPS conjecture) | `carmichael_value_taken_twice` (FordLucaUnconditional) | yes | Deduction known in prose: solved-conjectures issue #120, 2026-11-20. **New:** the Lean proof, and a different proof of Ford–Luca's Conjecture 2 (no FKL prime chains, 5164 certificates) |
| 2 | Pomerance's 1974 sufficient condition never holds: for every n > 0 there is a prime r with r−1 ∣ φ(n) and r² ∤ n | `pomerance_condition_never_holds` (PomeranceUnconditional) | yes | **Duplicate in prose:** solved-conjectures `research/rh-transfer/carmichael.md` §4, 2026-11-20, same argument. **New:** the Lean proof only |
| 3 | Ford–Luca Question 1: for each prime p and a ≥ 2 there is a prime q with p^a ∥ q−1 and F(q) = p^a | `ford_luca_question_one` (FordLucaQ1Unconditional) | yes | None found (searched 12-03 and again 12-05). Candidate new result |
| 3b | For p^a = M ≥ 2^78, more than 8Mb such q lie below M²(8b)², where b = ⌊log₂M⌋ | `ford_luca_question_one_many` | yes | None found |
| 4 | Subbarao–Yip Thm 5.8's sufficient condition for a singleton fiber of the second Schemmel totient never holds | `subbarao_yip_condition_never_holds` (SchemmelUnconditional) | yes | None found (GitHub issues/code, web). Candidate new result |
| 5 | Subbarao–Yip Conjecture 5.9 holds at arbitrarily large primes, and fails at most at ⌊√X⌋ primes ≤ X (relative density 0) | `subbarao_yip_59_arbitrarily_large`, `SubbaraoYip.exceptions_card_le_sqrt`, `exceptions_relative_density_zero` (SchemmelUnconditional, SchemmelDensity) | first only | None found. Conjecture 5.9 itself stays open |
| 5b | Square case of 5.9: for every prime p ≥ 8192 there is a prime 2 < s < (8p⌊log₂p⌋)² with p ∣ s−2 | `subbarao_yip_square_cutoff` | yes | None found. Python check: no obstruction for p ≤ 10^6 |
| 6 | Forced primes of Subbarao–Yip (OEIS A110358) are exactly the primes whose shifted tree has F ≤ 1 | `Schemmel.forced_iff_tree_le_one` | no | — |
| 6b | Any singleton fiber of the second Schemmel totient has input > 10^18855295, from 1,049,720 forced primes below 4·10^9 (compute/forced.c; the first 49,745 terms were cross-checked by two Python sieves) | — | no | OEIS A110358 records > 10^120000 from 10,000 terms. Ours is a computational improvement |
| 7 | F(q) ≤ 4 for only finitely many primes q ⇔ n = 2·denom(B_n) has a positive even solution. Any solution is unique. Every prime of Ford's 1998 case (I) Carmichael–Klee search has F ≤ 4, so any solution exceeds 10^5,001,850,000 (Ford's computation; our sieve gave 10^731195) |  `FordLuca.bounded_four_iff_bernoulli_fixed`, `eq_of_mul_bernoulli_den_eq` (FordLucaQ2), `F_le_four_of_rule`, `prod_dvd_bernoulli_fixed` (FordLuca.CaseI) | no | The question is the **open OEIS conjecture A229289**, equivalently A341858, "Is this sequence infinite?". Ours restates it via von Staudt–Clausen. The links to Ford–Luca Q2 and to Bernoulli denominators did not appear in the sources we read. The Case I transfer was found by Astra on 2026-12-06; the rule is checked in Lean and the figures in Ford §7.3 (arXiv:1104.3264, pp. 38–39). Hughes (Nov 2026, unrefereed) reports a larger Case I set implying about 10^50,000,000,000 |
| 7b | Ford–Luca Q3 (F → ∞ along primes) ⇔ every k ≥ 1 occurs as n/denom(B_n) at a positive even n | `FordLuca.all_sublevels_bounded_iff_bernoulli_ratios` (FordLucaQ2) | no | Not found |
| 7c | Complete prefix extension test at F ≤ 4; F(q) > B for arbitrarily large primes | `FordLuca.four_prefix_extends_iff`, `exists_prime_F_gt` (FordLucaQ2) | no | — |
| 8 | Prime layers with even-multiplier parents eventually exceed C·2^j (Kőnig) | `FordLuca.prime_layers_eventually_exceed_doubling` (FordLucaQ2) | no | Auxiliary; not yet connected to the generation definition |
| 9 | Ordered shifted product `r − k ∣ ∏_{k<p<r} p(p−k)` fails for at most ⌊√X⌋ + k⌊log₂X⌋ primes r ≤ X, every k ≥ 1 (density zero). Covers Pomerance's ordered conjecture (k=1), SY 5.9 (k=2) and SY Remark 5.11 (general k) | `ShiftedProduct.exceptions_card_le`, `exceptions_relative_density_zero` (ShiftDensity) | no | For k=1, Koch (Zenodo, 2026-11-26, Cor. 2, not in Lean) gives the stronger π(√X) under GRH. General-k statement not found |
| 9b | Pomerance's ordered divisibility holds at arbitrarily large primes; a prime ≡ 1 (mod p) below (8p⌊log₂p⌋)² for p ≥ 8192 | `pomerance_ordered_arbitrarily_large`, `pomerance_square_cutoff` (PomeranceOrdered) | yes | Follows from Koch's reduction; ours is in Lean |
| 10 | Subbarao–Yip Thm 5.8 for every shift k: if r−k ∣ Φ_k(x) ⇒ r² ∣ x for all primes r > k, then x is the only preimage of Φ_k(x) | `SchemmelShift.singleton_of_condition` (SchemmelShift) | no | Pomerance's argument (Yip thesis 1989, Thm 2.2.8, for k=2); a routine extension, not new |
| 10b | k=78 (in SY §7 family: 79, 157 prime): Φ₇₈(x)=979837 has the single preimage (79·157)², so the Carmichael analogue fails there. Python: singletons also at k=18,30,96,138,228 | `SchemmelShift.phi78_singleton` | no | **Duplicate**: Yip's 1989 thesis, Thm 2.4.9 / Remark 2.4.17 (N₁₈(13357)=1 is his example). Lean formalization only |
| 10c | Shift k=6: for every x>0 with Φ₆(x)≠0 and 5∣Φ₆(x) there is a prime r>6 with r−6∣Φ₆(x), r²∤x, so the Thm 5.8 condition fails (8,415 Lucas certificates) | `schemmel6_condition_fails` (Schemmel6Unconditional) | yes | None found; Yip's thesis conjectures ℓ₆=∞ (the Carmichael analogue at k=6, Conj. 5.8.1) with no GRH results. The case 5∤Φ₆(x) stays open |
| 11 | Exact criterion, k ∈ {1,2}: r−k ∤ P_k(r) ⇔ some prime p ≥ 8192 has p² ∣ r−k and r is the least prime s>k with p ∣ s−k (2,055 chains, 4,306 Lucas certificates). Computation (compute/leastprime.c): no base p ≤ 4·10⁹ fails, for both k | `ShiftCriterion.criterion`, `pomerance_criterion`, `subbarao_yip_criterion` (ShiftCriterion) | yes | k=1 is Koch's Corollary 2 (Nov 2026, threshold 45000, not in Lean). k=2 appears new |
| 11b | Exact criterion for every shift 1 ≤ k ≤ 50: r−k ∤ P_k(r) ⇔ either a prime p ≤ k is deficient (then r < (64k·max(24,k))²; Python lists 406 such pairs (k, r), largest (43, 617), none for k = 1, 2), or the case-11 condition holds with p > k. General form `criterion_general` takes a finite supply hypothesis for k < p < 8192; the k ≤ 50 supply is a kernel-checked table (50,963 chains, 104,596 Lucas certificates, SHA-256 d041a0c5…) | `ShiftCriterion.criterion_le_50`, `criterion_general`, `smallDeficient_lt` (ShiftCriterion) | yes | SY Remark 5.11 asks about general k; no exact criterion found for k ≥ 2 |
| 11c | Exact criterion for **every** shift k ≥ 1 (same form as 11b). The finite supply comes from Barthel–Müller windows (p^t, p^(t+1)) plus a kernel-checked bitmask: for every prime p < 8192 and 1 ≤ k < p, the least prime ≡ k (mod p) above k is below p² (3,907,613 pairs; 35,310 Lucas-certified witnesses) | `ShiftCriterion.criterion_all`, `least_below_sq`, `finiteSupply_all` (ShiftCriterion) | yes | SY Remark 5.11 asks about general k; not found elsewhere |
| 12 | Barthel–Müller Conjecture 2 for t ≥ 2: for every q ≥ 2, real X ≥ q² and a coprime to q there is a prime p ≡ a (mod q) with X < p < qX; hence q^t < p < q^(t+1) for every real (and integer) t ≥ 2. Analytic for q ≥ 1024 and beyond an explicit cutoff H(q); the rest is a kernel-checked table (338 moduli, 69,308 Lucas certificates); q = 2 is Bertrand | `barthel_mueller_conjecture_two`, `barthel_mueller_conjecture_two_rpow`, `barthel_mueller_window` (BarthelMuellerUnconditional) | yes | Integer t: Koch, Zenodo 24560310 (2026-11-26), prose, GRH for q ≥ 45000 plus Barthel–Müller's computation. **New:** the Lean proof, threshold 1024, real exponents at small moduli |
| 12b | Koch's count: for q ≥ 45000 and real t ≥ 2, every reduced class mod q has more than q^((t+1)/2) primes in (q^t, q^(t+1)); no new tables, from the same window estimate | `barthel_mueller_koch_count` (BarthelMuellerUnconditional) | yes | Koch, Zenodo 24560310, Theorem 1 (prose). **New:** the Lean proof |

## Open
- Ford–Luca Q2 / OEIS A229289 (infinitely many F = 4) and Q3. See the README sections from
  "Bernoulli denominators and the level-four question" onward for the negative results.
- Subbarao–Yip Conjecture 5.9 in full, i.e. the square case for p > 10^6 below the cutoff, and the
  singleton conjecture, i.e. A110358 infinite.

## Before publishing anything
Check 1337isnot1337/solved-conjectures again (issues and file tree). It is updated daily and is
curated with 6.2-astra. Also re-check the OEIS entries above. Results 3, 4 and 5 are the
candidates with the strongest claim to being new. Results 1 and 2 count only as formalizations.
