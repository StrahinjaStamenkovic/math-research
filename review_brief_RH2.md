# Review brief (Astra RH2): Ford–Luca in Lean, plus the Fan–Pollack/Erdős 820 claims

All files are under E:\develop\lts-work\ai_math_2026\cubes\PrimeCubes\ (Lean 4.35), with the GRH discharge in ..\Assembly.

A. Ford–Luca (Carmichael λ never takes a value exactly once), under GRH for Dirichlet L-functions:
   FordLuca/*.lean. Route (Claude's, avoiding Ford–Konyagin–Luca and Oesterlé):
   - Basic.lean: definitions F (Pratt tree), Conj1, Conj2, Lemma 1.1. Theorem1.lean: Conj2 ⇒ Conj1.
   - ClassSum.lean: GRH upper bound for weighted class sums (twin of Bach–Sorenson's lower bound).
   - Chain.lean, PPSums.lean: chain lemma Σ_{F(r) ≥ Y, r ≤ T} r⁻² ≤ 2 Σ_{roots} r⁻² ≤ 4 Σ_{proper pp n ≥ Y} n⁻²,
     with Σ_{pp ≥ Y} 1/n ≤ 4/√Y + 4/⌊√Y⌋.
   - Assembly.lean: conj2_of_ineq. If ppSum(x) + log x·(2T E + 8T²E/Y) < GRH lower bound for weighted primes
     ≡ 1 (pᵃ) minus GRH upper bound for ≡ 1 (p^{a+1}), then some prime q has pᵃ | q−1 and F(q) < p^{a+1}.
     Bad q are counted via descent: F(q) ≥ Y ⇒ a root (a proper prime power ≥ Y divides q−1) or a simple prime r ∥ q−1 with F(r) ≥ Y.
   - Reduce.lean, GBound.lean: with x = p^{2a+d}, v = p^{1/8}, the criterion G(a,d,v) < 1/2 suffices.
   - Numerics.lean, LargeA.lean: G < 1/2 for a ≤ 119 and p ≥ p₀(a) (parameter table), and for all a ≥ 120 (d = ⌊a/3⌋).
   - TableCheck.lean + TableData.lean: Pocklington witnesses q = k pᵃ + 1 for all a ≤ 119, p < p₀(a) (5164 rows).
   - Final.lean: conj2_of_GRH, conj1_of_GRH.
   Please check:
   (1) Do the statements match Ford–Luca's Conjecture 1/2 and the definition of f(q)?
   (2) Is the chain-lemma argument correct as written (choice of parent, even multipliers, r ≥ 5)?
   (3) Is the descent/bad-counting correct (r ≠ p, s ≠ p cases; counts ≤ x/d + 1)?
   (4) Novelty: is this route (no FKL, no explicit Oesterlé) known? Is Ford–Luca's Conjecture 1 formalized anywhere,
       or proved unconditionally since 2011?
B. Fan–Pollack/Erdős 820: FanPollack/README.md claims (wording/status), as in the earlier brief.
