# AI-lab mathematics 2025–2026: survey and research directions (Claude, 2026-12-03)

Sources: Wikipedia "OpenAI bulk release of mathematical papers" and "List of mathematical discoveries made with AI";
Quanta (quasi-RH, 19 Oct; Transformation column, Nov); arXiv 2610.17090 (Xie, instruments mined from OpenAI's release);
arXiv 2605.22763 (DeepMind AlphaProof Nexus); math.mit.edu/~drew/grh and /shortgrh (Sutherland's verification pages);
github.com/lsernau/grh-lean; arXiv 2601.15564 (Johnston–Sorenson–Thomas–Webster, primes between cubes). Statuses below
are as reported by those sources; most results are not peer-reviewed.

## What happened
- **OpenAI, 6 Oct 2026**: 722 manuscripts (372 families), about half with Lean. Headline claims:
  - quasi-RH (zeros in 1/8..7/8, Lean; 1/12..11/12, human-edited, not Lean), via metaplectic L-functions and Dunn–Radziwiłł;
  - no Siegel zeros; full BSD formula for Selmer corank ≤ 1; ω ≤ 9/4; Unique Games;
  - Hadwiger disproof, Hadwiger–Nelson ≥ 6 colours, Kakeya in R^3/R^4.

  Three papers were withdrawn and 14 revised. Experts are split (Tao: "maybe treated waste"; Maynard: "exceptionally clever").
- **OpenAI, other 2026**:
  - unit-distance disproof (May);
  - cycle double cover (Jul), Crouzeix (Jul, confirmed by Crouzeix and Greenbaum), Sendov (Aug, Lean);
  - bounded prime gaps 186; Navier–Stokes with forcing (claimed); Yang–Mills existence (claimed, being vetted).
- **Anthropic (Claude)**:
  - zeta zeros on the critical line 41.6% → 67.25% (Aug, confirmed by Lamzouri);
  - Hadamard matrices for 12 new orders; elliptic-curve rank records 30 and 31;
  - Jacobian counterexample in dimension 3 (Jul); percolation θ(p_c) = 0 (Lean); Aaronson–Ambainis (Nov);
  - VP ≠ VNP (Nov, with OpenAI the same day).
  - **RH and GRH for Dirichlet L-functions** (Alpöge, 20 Nov). Released as a Lean proof of about 17M lines, now compacted to 113k lines (github.com/lsernau/grh-lean). It is accepted by the Lean kernel, the paranoid kernel, nanoda, lean4lean and comparator. The Lean FRO and Mathlib Initiative state "full confidence". No human-readable proof exists yet.
- **Consequences already formalized on top of RH**:
  - Robin and Lagarias inequalities (kimihiro64/Robin1984);
  - Schoenfeld: |ψ(x) − x| < √x·log²x/(8π) for x ≥ 73.2 (AndrewVSutherland/schoenfeld-rh-lean);
  - the GRH-for-cyclotomic Robin variant.
- **Google DeepMind**:
  - AlphaEvolve: kissing numbers, matrix multiplication, Ramsey lower bounds, autocorrelation and minimum-overlap constants;
  - Aletheia: 4 of 700 Erdős problems;
  - **AlphaProof Nexus** (May): an agentic Gemini + Lean loop that proved 9 Erdős problems (#12 i/ii, #125, #138 variant, #152, #741, #846, #26) and 44 of 492 OEIS conjectures, at a few hundred dollars per problem. A simple compile-feedback loop solved all of them.
- **Epoch AI + GPT-6 Astra**:
  - Köthe disproof, Ibragimov–Iosifescu disproof, Dittert proof;
  - 147 of the 492 DeepMind OEIS conjectures settled.
- **Collatz**: still open. The only AI "disproof" (Jul 2026) exploited a Lean kernel bug, fixed in 4.32.2.

## Lessons for our pipeline
1. **Lean-first wins.** Every credible 2026 claim ships a kernel-checked artifact, and simple compile-error loops (Ralph loops) suffice for many problems. Our Astra-blueprint + Claude-Lean loop is the same architecture.
2. **Agent failure modes** (from the AlphaProof paper): the agent hides the core difficulty in one `sorry` helper, or hallucinates "literature" lemmas. Our `#print axioms` + leanchecker discipline addresses both.
3. **Recurring successful techniques**:
   - block constructions + CRT;
   - Diophantine approximation of near-coincident powers (3^m ≈ 4^k);
   - greedy extension;
   - explicit fast-growing constructions.
4. **Kernel bugs are real.** Always check against the fixed Lean (≥ 4.32.2) and replay with an independent checker.
5. **The new frontier is harvesting.** Formal RH and Dirichlet-GRH turn every classical "assuming RH/GRH" theorem into an unconditional Lean theorem, once the deduction is formalized. CORRECTION (later on 2026-12-03): far more had been done than this survey found. senamakel's ChatAndBuild/conjectures alone has 17+11 projects; see landscape/ and the duplicate-check section below.

## Research directions (ranked for us)
1. **Primes between consecutive cubes for all n ≥ 1.** Open unconditionally: Ingham covers large n, and JSTW 2026 checked n³ ≤ 1.649·10⁴⁰. It is known to follow from RH (Caldwell–Cheng 2005). Deduction: Schoenfeld ⇒ θ((n+1)³) − θ(n³) > 0 for n ≥ N0 (N0 ≈ 10²), plus a finite check for small n. This gives the first unconditional Lean proof, depending on the formal RH. It generalizes to all k ≥ 3: primes between consecutive k-th powers.
2. **Primes in short intervals (Cramér 1920, unconditional now).** A prime in (x, x + c√x·log²x] for x ≥ x0, and prime gaps g_n < c√p_n·log²p_n. This is a lemma on the way to direction 1.
3. **GRH-Dirichlet consequences.**
   - Ankeny/Bach: least quadratic non-residue n(p) ≤ 2 log²p, which gives Vinogradov's n(p) ≪ p^ε and a deterministic Miller test.
   - Least prime in an arithmetic progression ≪ (φ(q) log q)².

   These need the explicit formula for L(s, χ), a large formalization; first check what grh-lean already provides.
4. **AlphaProof-Nexus follow-ups:**
   - Erdős #12(iii) (is Σ1/a divergent?);
   - #125 upper density;
   - #138 r-colour variant.

   These are crowded on Left to Solve (open PRs exist).
5. **AlphaEvolve-style construction search on our GPU** (autocorrelation C1 record about 1.5027, minimum overlap about 0.38087). Highly competitive; low expected yield.

## Started (2026-12-03)
Direction 1 DONE conditionally (cubes/README.md): Lean theorems (Mathlib only, standard axioms, leanchecker OK)
`SchoenfeldBound → primes between consecutive cubes (all n ≥ 1)`, `→ primes in (t³, t³+3t²] for t ≥ 16`,
`→ primes between consecutive k-th powers for all k ≥ 3`. UNCONDITIONAL assembly (grh-lean + schoenfeld-rh-lean) built and checked: standard axioms, leanchecker OK.

## Duplicate check, after the fact (2026-12-03 afternoon) — our cubes result is NOT new
- ryankalfus/rh-mills-cubes-lean (2026-11-22): primes between consecutive cubes + least Mills constant, from RH.
- okcd00/primes-between-cubes (2026-11-22; v2 unconditional via the Lean RH proof; arXiv submission planned).
- senamakel mills-rh (87 decimals of Mills' constant) and cramer-rh (a prime in [x, x+(22/25)√x log x] for every x ≥ 4),
  which subsumes our cubes and k-th powers theorems (the k-th power form is a trivial corollary, not separately posted).
- Direction 3 (least quadratic non-residue / Bach / Miller) is also done: amrehan/grh-miller (Bach's 2, verified
  executable Miller test), senamakel lls-grh (all Lamzouri–Li–Soundararajan theorems with paper constants).
- Ramanujan's prime-counting inequality: proved unconditionally Oct 2026 (jaideepsaipadhi, zenodo 23408098); IEANTN formalizing.
- Lesson: our earlier novelty search (code search for exact strings) was far too narrow. Search repos by creation date
  (`gh search repos "<topic> created:>2026-11-19"`) and the big catalogs (ChatAndBuild/conjectures, FibonacciAi/lean-grh-settled,
  teorth/IEANTN, 1337isnot1337/solved-conjectures) BEFORE starting.

## Round RH1 (2026-12-03 afternoon): Astra direction review + first non-duplicated result
- Astra's verdict (ASTRA_RH1.md): the famous RH/GRH-conditional statements are harvested. What is left is
  "short independent proofs that reuse verified analytic inputs". Ranked targets:
  1. Fan–Pollack golden ratio;
  2. least Elkies prime (journal constant, 51-row certificate);
  3. Ford–Luca (Carmichael λ has no singleton fibres; ~1.16M witness rows).

  Dropped: Ramanujan (already done), Pólya index 2 (independent claim exists), Shusterman/Liouville (already in Lean),
  Solé–Planat (already in Lean).
- DONE (cubes/PrimeCubes/FanPollack, cubes/Assembly/FanPollackUnconditional.lean, standard axioms, leanchecker OK):
  - the Fan–Pollack golden-ratio bound for ω*(n), unconditionally;
  - Erdős 820: H(n) > exp(n^{c/log log n}) infinitely often for every c < log φ;
  - formal-conjectures `erdos_820.variants.log_log_exponent` (marked research open), complete in Lean. This combines
    Left to Solve's vendored reduction and upper bound with our GRH-based lower bound. The open LTS step R1.H1 is our part.
  See FanPollack/README.md for the exact credit and novelty notes.
- DONE (Astra target #2): least Elkies prime < (2 log 4q)² unconditionally (cubes/PrimeCubes/Elkies, Assembly/ElkiesUnconditional.lean;
  standard axioms, leanchecker OK). Uses vendored GPL senamakel explicit GRH sums (ported to 4.35).
- DONE: Ford–Luca (Carmichael λ has no singleton fibres). The Lean proof reuses explicit Dirichlet-GRH
  estimates and checks 5,164 Pocklington certificates. [Proof and credits](cubes/PrimeCubes/FordLuca/README.md)

## Round RH3

- DONE: Pomerance's 1974 sufficient condition for a singleton totient fibre never holds. For every n ≥ 1,
  there is a prime r with r−1 | φ(n) and r² ∤ n. Astra derived the result from Ford–Luca's Conjecture 2.
  The Lean theorem uses `propext`, `Classical.choice`, and `Quot.sound` and passed `leanchecker`.
  Astra's literature search found no earlier proof.
  [Proof notes](ASTRA_RH3_CARMICHAEL.md) · [Lean theorem](cubes/Assembly/PomeranceUnconditional.lean)
- **Ford–Luca Q1.** Every proper prime power `p^a` occurs as `F(q)` for a prime `q` with
  `p^a ∥ q − 1`. Lean checks 3,806 finite witnesses and discharges the analytic hypothesis with the
  Dirichlet-GRH theorem in `grh-compact`. The theorem passed `leanchecker` and uses `propext`,
  `Classical.choice`, and `Quot.sound`. The prior-art search found no public Lean proof of the exact statement.
  [Q1 blueprint](ASTRA_RH3_Q1.md) · [Lean theorem](cubes/Assembly/FordLucaQ1Unconditional.lean)
- **Quantitative Ford–Luca Q1.** If `M = p^a ≥ 2^78` and `b = ⌊log₂ M⌋`, there are more than `8 M b`
  exact witnesses below `M² (8b)²`. The standard Lake build and `leanchecker` passed for both Q1
  theorems, with the same three standard axioms. [Lean theorem](cubes/Assembly/FordLucaQ1Unconditional.lean)
- **Exclusion of the hypothesis of Subbarao–Yip's Theorem 5.8.** For every positive `n` there is an odd prime `r` such that
  `r − 2 ∣ Φ₂(n)` and `r² ∤ n`. The proof combines shifted prime chains, the explicit
  Dirichlet-GRH progression bound, and 7,025 kernel-checked Lucas certificates. The standard
  Lake build and `leanchecker` passed with the same three standard axioms.
  [Proof and reproduction notes](cubes/PrimeCubes/FordLuca/README.md#subbaraoyips-sufficient-condition) ·
  [Lean theorem](cubes/Assembly/SchemmelUnconditional.lean)
