# Ford–Luca: every value of Carmichael's λ is taken at least twice (Lean, unconditional via the GRH proof)

Claude + Astra, 2026-12-03. Lean / Mathlib v4.35.0. Not published.

## Result
`Assembly/FordLucaUnconditional.lean`, `carmichael_value_taken_twice : ∀ n > 0, ∃ m > 0, m ≠ n ∧ λ(m) = λ(n)`.
This is the conjecture of Banks–Friedlander–Luca–Pappalardi–Shparlinski (Acta Arith. 122, 2006). Ford–Luca
(Integers 11A, 2011) proved it under GRH for Dirichlet L-functions. The GRH input is grh-lean's
`LFunction_ne_zero_of_half_lt_re`.

## Status / credit
- The math result is not new. "Lean GRH proof + Ford–Luca ⇒ the conjecture" was recorded in prose on 2026-11-20
  (github.com/1337isnot1337/solved-conjectures issue #120), with no Lean.
- New here, as far as our searches go:
  1. A Lean formalization of the whole deduction.
  2. A different proof of Ford–Luca's Conjecture 2 under GRH. It avoids the Ford–Konyagin–Luca prime-chain theorem
     and Oesterlé's explicit GRH bound, and shrinks their 1.16M finite cases to 5164 Pocklington certificates.
     Astra reviewed the route (ASTRA_RH2_REVIEW.md) and found no gap.
- Vendored inputs:
  - explicit GRH sums from senamakel/erdos-985, ankeny-grh and bach-sorenson-grh (GPL-3.0; ported to 4.35);
  - PNT+ Hadamard files (Apache-2.0).

## Files (PrimeCubes/FordLuca)
| File | Content |
|---|---|
| Basic.lean | `F` (Pratt tree), `Conj1`, `Conj2`, Lemma 1.1 |
| Theorem1.lean | `conj2_imp_conj1` (their Theorem 1) |
| ClassSum.lean | GRH upper bound for weighted class sums |
| Chain.lean, PPSums.lean | Chain lemma, root sum, proper-prime-power sums: `Σ_{r ≤ T, F r ≥ Y} r⁻² ≤ (4/Y)(4/√Y + 4/⌊√Y⌋)` |
| Count.lean, Assembly.lean | `conj2_of_ineq`: an explicit inequality at `x` yields a prime `q`, `pᵃ ∣ q−1`, `F q < p^{a+1}` |
| Reduce.lean, GBound.lean | With `x = p^{2a+d}`, `v = p^{1/8}`, it suffices that `G(a,d,v) < 1/2` |
| Numerics.lean, LargeA.lean | `G < 1/2` for `a ≤ 119`, `p ≥ p₀(a)` (kernel `decide` on ℚ) and for all `a ≥ 120` (induction) |
| Pocklington.lean, TableData.lean, TableDefs.lean, TableCheck.lean | Pocklington's criterion; 5164 witnesses `q = k pᵃ + 1` for `a ≤ 119`, `p < p₀(a)` (kernel-checked, complete) |
| Final.lean | `conj2_of_GRH`, `conj1_of_GRH` |
| Pomerance.lean | `pomerance_of_conj2`, `pomerance_of_GRH` |

## Key idea (Conjecture 2 for `pᵃ`)
Count weighted primes `q < x = p^{2a+d}` with `pᵃ ∥ q − 1`: the GRH main term is `T/2` with `T = x/pᵃ`. If every such `q`
has `F(q) ≥ Y = p^{a+1}`, descent in the Pratt tree gives one of two cases:
- (A) a proper prime power `≥ Y` divides `q − 1`; there are `≤ 2T·Σ 1/n` such `q`.
- (B) a simple prime `r ∥ q − 1` has `F(r) ≥ Y`; there are `≤ 2T²·Σ_{F(r) ≥ Y} r⁻²` such `q`.

The chain lemma (each non-root bad `r = m r' + 1` with `m ≥ 2` even, and `Σ_{m even} m⁻² ≤ 1/2`) gives
`Σ_{F(r) ≥ Y} r⁻² ≪ Y^{-3/2}`. Choosing `d ≈ a/3` makes the errors `o(T)`. The finitely many remaining `(p, a)` are
covered by explicit witnesses.

## Pomerance's sufficient condition

For every positive integer `n`, there is a prime `r` with `r − 1 ∣ φ(n)` and `r² ∤ n`. This proves the
nonexistence statement in Pomerance's 1974 paper. The Lean argument follows Astra's derivation from
Ford–Luca's Conjecture 2. It reuses the existing Pratt-tree witnesses and needs no additional certificates.
**Prior art (found 2026-12-05):** the same statement, with the same least-missing-prime-power argument from
Ford–Luca's Conjecture 2, was written up in prose on 2026-11-20 in 1337isnot1337/solved-conjectures
(`research/rh-transfer/carmichael.md` §4, commit 683aba45f2; issues #126 and #129). Their note has no Lean proof.
Our contribution here is the Lean formalization only. Astra's 2026-12-03 search missed this note.
[Pomerance's paper](https://math.dartmouth.edu/~carlp/PDF/carmichaelconjecture.pdf) ·
[Astra's proof notes](../../../ASTRA_RH3_CARMICHAEL.md)

[`pomerance_condition_never_holds`](../../Assembly/PomeranceUnconditional.lean) discharges the
Dirichlet-GRH hypothesis with `LFunction_ne_zero_of_half_lt_re` from `grh-compact`.
In `cubes/Assembly`, build the theorem with `lake build PomeranceUnconditional`, print its axioms with
`lake env lean AxiomsPom.lean`, and replay it with `lake env leanchecker PomeranceUnconditional`.

## Ford–Luca Question 1

`ford_luca_question_one` gives a prime `q` with `F q = p^a` and `p^a ∥ q − 1` for every prime `p`
and `a ≥ 2`. The exact divisibility places `p^a` immediately below the root. Ford and Luca's Question 1
asks for the equality alone. [Ford and Luca, §1](https://www.ford126.web.illinois.edu/wwwpapers/lambda.pdf) ·
[Lean theorem](../../Assembly/FordLucaQ1Unconditional.lean)

`FordLuca.q1_of_GRH` assumes `Erdos985.DirichletLNonvanishingRightOfHalf`. The assembly supplies
`LFunction_ne_zero_of_half_lt_re` from `grh-compact`. [Conditional theorem](Q1.lean)

The proof follows Astra's blueprint. `Q1Finite.lean` uses 3,806 Pocklington witnesses for `p^a < 2^30`.
`Q1Middle.lean` uses a harmonic chain bound with `h = 256` throughout `2^30 ≤ p^a < 2^78`.
`Q1Large.lean` uses the inverse-square chain bound for `p^a ≥ 2^78`. The two progression moduli are
`p^a` and `p^(a+1)` throughout the analytic argument. The Pratt-tree cutoff is `p^a + 1`.
[Astra's Q1 blueprint and witness generator](../../../ASTRA_RH3_Q1.md)

### Local review and reproduction

Run these commands from `cubes/Assembly` using Lean 4.35.0 and Python 3.10 or later.

```powershell
python ../PrimeCubes/FordLuca/generate_q1_witnesses.py
lake build FordLucaQ1Unconditional
lake env lean AxiomsFLQ1.lean
lake env leanchecker FordLucaQ1Unconditional
```

The first command regenerates the table in memory and checks it against `Q1TableData.lean`.
Its CSV checksum is `7aced6e6b8f00e373c76959355528ba3509ba98646a2924633d2843857712b7c`.
The axiom audit should list `propext`, `Classical.choice`, and `Quot.sound`.
The standard build, axiom audit, and kernel replay passed on 2026-12-04 using an SSD copy of the workspace.
The assembly uses Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`, `grh-lean/grh-compact`
at `72fead102f663d5c7a407964a13dc0cf9d977207`, and `schoenfeld-rh-lean`
at `0e52d7b1a83fb548f6395546828a923a2e3d9627`. [Lake manifest](../../Assembly/lake-manifest.json)

1. Compare the paper's recursive definition of `F` with `F_eq`. In the analytic branch,
   `bad_card_le_sums` uses exact valuation to exclude the base `p` from the bad root powers.
   A bad simple child also differs from `p`, since `F p ≤ p − 1`. [Pratt-tree definition](Basic.lean) ·
   [Progression count](Assembly.lean)
2. Check the weighted class difference at moduli `p^a` and `p^(a+1)`. The count subtracts
   higher prime powers and the primes with `F q ≥ p^a + 1`. Exact valuation puts `p^a` in the tree,
   so the upper cutoff gives equality. [Analytic inequality](Q1Analytic.lean)
3. Check the reciprocal prime-power sum and the bounded harmonic recurrence in the middle range.
   The recurrence uses `K = 2^24`, checks the multiplier budget `256^2` and its quotients,
   and bounds the total coefficient by `440`. The large range uses the inverse-square count.
   [Prime-power sum](Q1Powers.lean) · [Harmonic certificate](Q1ChainBounds.lean) · [Large range](Q1Large.lean)
4. Check coverage and soundness separately for the finite range. Lean verifies the eligible `(p, a)`
   pairs and every modular certificate in 32 blocks. Each witness has `q = kp^a + 1` with `0 < k < p^a`
   and `p ∤ k`. [Coverage and certificate checks](Q1TableCheck.lean) · [Finite theorem](Q1Finite.lean)

Astra's proof notes record the prior-art search and the proof blueprint. The explicit prime-counting
inputs retain the vendor credits and license notices listed above. [Prior-art notes](../../../ASTRA_RH3_Q1.md#literature-and-the-other-questions)

### Quantitative bound

For `M = p^a ≥ 2^78` and `b = ⌊log₂ M⌋`, `ford_luca_question_one_many` gives more than `8 M b`
distinct witnesses below `M² (8b)²`. Membership in `q1Witnesses` is exactly primality, the interval
bound, `p^a ∥ q − 1`, and `F q = p^a`. [Lean theorems](../../Assembly/FordLucaQ1Unconditional.lean) ·
[Witness membership](Q1Analytic.lean)

The weighted count retains more than `M (8b)² / 4` after the losses. Each witness costs at most
`2b` in this count. The argument uses the large-range estimate and requires no additional certificates.
[Progression count](ProgressionCount.lean) · [Large-range bound](Q1Large.lean)

## Subbarao–Yip's sufficient condition

Theorem 5.8 of Subbarao and Yip gives a sufficient condition for the second Schemmel totient
to have a singleton fiber at a positive integer. The Lean theorem
`subbarao_yip_condition_never_holds` gives an odd prime `r` with
`r − 2 ∣ Φ₂(n)` and `r² ∤ n` for every positive `n`. The totient is defined by
`Φ₂(n) = ∏_{p^e ∥ n} p^(e−1) (p−2)`.
[Theorem 5.8](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Yip1989.pdf#page=9) ·
[Lean theorem](../../Assembly/SchemmelUnconditional.lean) · [Totient reduction](Schemmel/Totient.lean)

A shifted witness is a prime `q = k p^a + 2` with exact valuation `p^a ∥ q − 2`
and all proper prime-power parts in its shifted tree below `p^(a+1)`.
In the chain bound, the unit multiplier cannot occur on consecutive edges because
three primes greater than 3 cannot differ successively by 2. The sum over odd
multipliers at least 3 is bounded by `5/18`, giving an inverse-square bound of
`9/2` times the root sum. The analytic proof reuses the weighted progression estimate
for residue 2. [Shifted trees](Schemmel/Tree.lean) · [Chain bound](Schemmel/Chain.lean) ·
[Prime count](Schemmel/Analytic.lean)

The analytic cases cover `M = p^a ≥ 2^78`, `p³M ≥ 2^72`, or `a = 1` and `p ≥ 2^15`.
Every remaining pair has `p < 2^15`. The generator reproduces 7,025 witnesses with
`0 < k < p^(a+1)` in 143 blocks. Lean checks every pair and every Lucas certificate.
The generated CSV stream of `(p, a, k)` has SHA-256
`ef0c5a6c874704c9e50785d760435da09f3758ff253120fdc58662fe07203edb`.
[Numerical bounds](Schemmel/Numerics.lean) · [Generator](Schemmel/generate_witnesses.py) ·
[Finite coverage](Schemmel/Finite.lean)

For every cutoff `X`, the corollary `subbarao_yip_59_arbitrarily_large` gives an odd prime
`r ≥ X` such that `r − 2` divides the product of `s(s − 2)` over odd primes `s < r`.
Apply `subbarao_yip_condition_never_holds` to the product of the squares of the odd primes below `X`.
Its Schemmel totient is the corresponding product of `s(s − 2)`. Since `r²` does
not divide the input, `r ≥ X`, and enlarging the product preserves divisibility.

An analytic consequence of the Lean progression estimate concerns an individual prime
power `p^e ∥ r − 2`. If `p ≥ 2^13` and `e ≥ 3`, the earlier shifted primes alone
supply at least `e` copies of `p`. Set `b = ⌊log₂ p⌋`, `h = 2be` and `x = (ph)²`.
At `e = 3`, `36b² ≤ 2^b ≤ p` by induction from `b = 13`. Increasing `e` multiplies
`h` by at most `4/3 ≤ √p`, so `x ≤ p^e < r` for every `e ≥ 3`.
Also `ln p < (b + 1)ln 2 ≤ 0.75b`, so `L = ln x ≤ eb`.

Apply `exact_progression_card_ge` at exponent 1 and residue 2 with `B = 1.5b`.
The two terms of its loss are bounded by `(8.06 + 2b)/(6b) < 0.44` and
`(15.87 + 3eb + 6b)/(ph²) ≤ 6eb/(ph²) < 0.01`. Thus the count of primes
`s < x` with `p ∥ s − 2` exceeds `ph²/(20L) ≥ pbe/5 ≥ e`. These are distinct
odd primes, each supplying a factor of `p` in the ordered product. This argument
leaves the square case `e = 2` open when the multiplier `(r − 2)/p²` is small,
since then the cutoff `(ph)²` can exceed `r`. The exponent bound here is a
hand derivation from the [Lean progression estimate](ProgressionCount.lean).

For the exact square case, the theorem `subbarao_yip_square_cutoff` supplies
a prime `2 < s < (8p⌊log₂ p⌋)²` with `p ∣ s − 2` for every prime `p ≥ 8192`.
Thus when `r` reaches the cutoff, the factors `p` and `s − 2` in the earlier
product supply both copies. For the finite search, run
`python ../PrimeCubes/FordLuca/Schemmel/search_squares.py 1000000` from
`cubes/Assembly`. An Eratosthenes sieve found the least eligible `s` for
all 78,497 odd primes through one million. In every case `s < p² + 2`,
so no candidate `r = kp² + 2 ≤ s` arose. Together these results restrict
any square obstruction to `p > 1000000` and `p² + 2 ≤ r < (8p⌊log₂ p⌋)²`.

#### How many prime indices could fail Conjecture 5.9?

For every natural number `X`, Lean proves that at most `⌊√X⌋` odd primes
`r ≤ X` fail Conjecture 5.9. Lean also proves that their proportion among
all primes tends to zero, using Chebyshev's lower bound for the prime
count. The finite count uses elementary divisibility alone.

At a failure choose a missing power `p^e` dividing `r−2`. The odd prime
`p < r` already occurs in the product, so `e ≥ 2`. Assign the integer
`p^⌊e/2⌋` to this failure. Its square is at most `r−2`. Equality of two
assigned integers forces the same base prime by unique factorization. But if
the earlier failure has exponent `e`, its shifted factor supplies `p^e` to
the later product, alongside another factor of `p` from the earlier prime
`p` itself. The later missing exponent must be at least `e+2`, so the
assigned integers differ. This injects the exceptions into `[1, ⌊√X⌋]`.
[Lean proof](../../Assembly/SchemmelDensity.lean)

#### What the primality of the endpoint gives

Write `S(p)` for the least prime greater than 2 congruent to 2 modulo `p`.
Because the endpoint `r` itself qualifies, an exact square fails precisely
when `r = S(p)`. For `p > 3`, primality forces `k ≡ 3 or 5 (mod 6)`:
`k` is odd and `p² ≡ 1 (mod 3)` rules out `k ≡ 1 (mod 3)`.
In particular the smallest surviving multiplier is 3. The original authors
already identify the least-prime obstruction. [Subbarao–Yip, Remark 5.10](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Yip1989.pdf#page=10)

A sharper paper cutoff follows under Dirichlet GRH. Apply the explicit
least-prime bound to the reduced class `p+2 (mod 2p)`, whose primes are
exactly the odd primes congruent to 2 modulo `p`. Since `φ(2p) = p−1`,
`S(p) ≤ ((p−1) ln(2p))²`. At a failure this implies `k < ln²(2p)`.
The cited theorem still permits `S(p) = 3p²+2` at large bases.
[Lamzouri–Li–Soundararajan, Corollary 1.2](https://arxiv.org/pdf/1309.3595#page=3)

From `cubes/Assembly`:

```powershell
python ../PrimeCubes/FordLuca/Schemmel/generate_witnesses.py
lake build SchemmelUnconditional SchemmelDensity FordLuca.Schemmel.Forced
lake env lean AxiomsSchemmel.lean
lake env leanchecker SchemmelUnconditional
```

The standard build, axiom audit, and kernel replay passed on 2026-12-04 on the same SSD copy
used for Question 1. The axiom audit lists `propext`, `Classical.choice`, and `Quot.sound`.
The later Conjecture 5.9 corollary passed Lean compilation and kernel replay using the
existing dependencies staged on SSD. Its axiom audit lists the same three axioms.
The proof's starting point is Astra's shifted-chain argument.
[Proof notes](../../../ASTRA_RH3_HUNT.md)

#### The forced primes in the singleton question

A prime belongs to (5.1) exactly when its shifted tree has maximum proper
prime power at most 1. In increasing order, accept an odd prime `q` when
`q−2` is squarefree and every prime factor was previously accepted. All its
factors are smaller than `q`, and `3−2=1` starts the sequence. This gives the
least class generated by the rule. The equivalence with the shifted tree
bound is kernel-checked. [Lean characterization](Schemmel/Forced.lean)

The progression witness condition allows a larger tree bound depending on
the chosen base. For instance `p=5` and `q=167` satisfy `5 ∥ q−2` and the
tree maximum is `9 < 25`. Yet `q−2=3·5·11` uses 11, which is excluded
because `11−2=9`. Counting progression witnesses with that bound cannot by
itself certify a new member. A uniform extension needs a prime `2+d` with
`d` a divisor of the squarefree product of the current terms and `2+d`
larger than the current maximum.

An inclusive enumeration through 50,000,000 gives 49,745 forced primes.
Immediately after the paper's first 10,000 terms comes
`4,873,993 = 2 + 73·179·373`. The largest in this run is
`49,999,883 = 2 + 3·3079·5413`. A second sieve which strikes multiples of
excluded primes and squares of accepted primes in the shifted factors
reproduced the complete list. By Theorem 5.4 their squared product divides
any hypothetical singleton input. Exact integer comparison places this
product strictly between `10^702848` and `10^702849`. This computation is
finite and was performed in Python. Run `python Schemmel/forced_primes.py`
from this directory. [Enumeration](Schemmel/forced_primes.py) ·
[Subbarao–Yip, Theorems 5.4 and 5.6](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Yip1989.pdf#page=9)

#### Ford–Luca questions 2 and 3

Fix a bound `B` and take the primes `q` with `F(q) ≤ B`. For each prime
`p | q−1`, a simple factor transmits `F(p) ≤ F(q)`. A repeated factor with
exponent `e` gives `F(p) ≤ p−1 ≤ p^e ≤ F(q)`. This verifies the closure
hypothesis in Ford's thin-set theorem. The class omits a prime: for any
`2^a > B` with `a ≥ 2`, a prime congruent to 1 modulo `2^a` has `F(q) > B`.
Both inputs are formalized. [Lean lemmas](Sublevel.lean)

Applying Ford's published Theorem 1 gives
`#{q ≤ X prime : F(q) ≤ B} ≤ C_B X^(1−δ_B)` for some `δ_B > 0`.
This last deduction uses the paper theorem externally. It implies that
`F` grows beyond every fixed bound on a density-one set of primes in the
sense that every fixed sublevel has relative density zero. At `B=4` one
can take 17 as an omitted prime, since `17−1=16`. The estimate is compatible
with infinitely many primes of value 4. Proving that this fixed sublevel is
infinite would settle Q2 because the value 1 occurs only at 2, 3, 7 and 43.
[Ford, Theorem 1](https://www.ford126.web.illinois.edu/wwwpapers/recurs.pdf#page=2) ·
[Ford–Luca, Questions 2 and 3](https://arxiv.org/pdf/1010.5442#page=3)

There is a direct analogue of the forced-sequence extension test at this
fixed bound. Let `S` be the complete prefix of primes with `F ≤ 4` through
some cutoff `Y ≥ 2`. If another member exists, the least such member `q`
has `q−1 | 2·∏_{p∈S}p`. Every simple prime factor is in the prefix by
closure, and the only permitted repeated prime power is 4. Conversely,
if a divisor `d` of that finite product gives a prime `d+1 > Y`, its
simple factors all have `F ≤ 4` and its repeated factor, if present, is
exactly 4. Thus `F(d+1) ≤ 4`. An infinitude argument must supply an
extension for every complete prefix. The thin-set estimate gives an upper
bound for the number of members and leaves this extension question open.
[Lean extension theorem](FourPrefix.lean)

For every integer cutoff from 2 through 1000, an extension exists with
`q−1 = 2^a · ∏_{p∈S, p odd, p∉T} p`, where `a = 1 or 2` and the set
`T` omits at most two odd primes. A Python check enumerates the 58 distinct
prefixes by trial division and the defining recurrence for `F`. It finds a
prime beyond the last cutoff in each interval using the complete factorization
of `q−1` and the Lucas order test.

* At `Y=787`, all 100 candidates obtained by omitting zero or one odd
  prime are composite: each fails Fermat's congruence to base 2. Omitting
  3 and 71 and taking `a=2` gives a prime.
* At `Y=1000`, write `P = 2 · ∏_{p∈S}p`. The number `P/3+1` is a
  132-digit prime. Its predecessor is exactly divisible by 4, so the
  recurrence gives `F(P/3+1)=4`.

Run `python four_prefix_witness.py` here to reproduce the finite checks
and print both primes. The uniform two-omission claim beyond this range
remains unproved. [Witness search and verification](four_prefix_witness.py)

A different strategy would extend one current prime at each step by
`q ↦ m q + 1` with a periodic list of positive multipliers. Such a list
cannot give an infinite prime chain. Across one period the map is
`t ↦ A t + B`, with `A` the product of the multipliers. If all terms
were prime, take a period-boundary term `p > A`, possible because the
chain increases strictly. The period map permutes the residues modulo
`p`. Starting at residue zero, some positive number of periods returns
to zero. That later term exceeds `p` and is divisible by it. This also
rules out an eventually periodic choice of multipliers on a single branch.

#### Bernoulli denominators and the level-four question

Write `D(n)` for the positive denominator of the Bernoulli number `B_n` in
lowest terms, at a positive even index. The von Staudt–Clausen formula gives
`D(n) = ∏ p` over primes with `p−1 | n`. In particular the product is
squarefree, and divisibility of indices implies divisibility of denominators.
Kellner classifies the multiplier-one equation `n = D(n)`, whose unique
positive even solution is 1806. [Kellner, equation (1.1) and Theorem 2.1](https://www.bernoulli.org/~bk/denombneqn.pdf)

The Lean theorem `bounded_four_iff_bernoulli_fixed` proves that the primes
with `F ≤ 4` form a bounded set exactly when `n = 2 D(n)` has a positive
even solution. If the set is bounded, take twice the product of all its
members. A prime belongs to the set exactly when its predecessor divides
this product, by the prefix argument. Conversely, whenever `2 D(n) | n`,
induction on the prime shows that every level-four prime has predecessor
dividing `n`. Every doubled prefix product therefore divides `n`.
[Lean proof](BernoulliFixed.lean)

There is at most one solution. In fact the ratio `n/D(n)` is injective on
positive even indices. Suppose two indices give the same ratio and take the
least prime where their exponents differ. Whether its predecessor divides
either index depends entirely on smaller prime exponents, which agree.
The two denominators consequently have the same exponent at that prime.
Cross multiplication now forces the exponents of the indices to agree too.

For the complete prefix through 50,000,000 the doubled product exceeds
`10^731195`. Its 102,951 prime factors in the prefix were found by a sieve
and independently checked by factoring the predecessors. The last prime
is 49,998,103. Thus any positive even solution of `n = 2 D(n)` exceeds that
bound. Run `python four_fixed_bound.py` in this directory to reproduce the
finite calculation. [Enumeration](four_fixed_bound.py)

The full Q3 condition that every fixed sublevel is bounded is equivalent
to **every positive integer occurring as a ratio `n/D(n)`**. For a given
multiplier `k`, boundedness gives a finite set `S` of all primes with
`F ≤ k²+2`. Put `H=k·∏_{p∈S}p`. Every prime with predecessor dividing
`H` belongs to `S`: simple factors either come from `S` or divide `k`,
and repeated prime powers are at most `k²`. Thus `k D(H) | H`. The least
positive even `n` satisfying `k D(n) | n` obeys equality, since
`m=k D(n)` is itself even, divides `n`, and satisfies `k D(m) | m`.

In the reverse direction choose `k=B!` for a desired bound `B`. At an
index `n=k D(n)`, induction shows every prime `q` with `F(q) ≤ B` divides
`n`. Each repeated prime power in `q−1` divides `B!`, and each simple
factor divides `n` by induction. Hence `q−1 | n` and `q | D(n)`. This
proves the equivalence, while existence at multiplier two remains open in
this work. [Lean theorem](BernoulliFixed.lean) ·
[Ford–Luca, Questions 2 and 3](https://arxiv.org/pdf/1010.5442#page=3)

#### Generations of the multiplier-two iteration

Start at `N₀ = 4` and set `Nⱼ₊₁ = 2 D(Nⱼ)`. Each term divides the next,
by the denominator product formula. Every positive even solution of
`n = 2 D(n)` is divisible by 4 and hence by each iterate. An increasing
divisibility chain inside the divisors of a fixed integer eventually becomes
constant. Conversely, any equal consecutive terms give a solution immediately.

Say a prime is born in generation `j` if `j` is the first index with
`p | Nⱼ`. The prime 2 starts at generation zero. Every iterate has exactly
two factors of 2 and at most one of each odd prime. For an eligible odd
prime `q`, its generation is therefore one plus the maximum generation of
the odd factors of `q−1`, taking the empty maximum to be zero. This permits
exact birth dates without writing down enormous Bernoulli numbers.

Direct divisor enumeration gives 3, 8 and 86 prime factors in generations
1, 2 and 3, respectively, counting all factors accumulated so far. The
third iterate has largest prime factor 11,357,347; its calculation examines
all 384 divisors of `N₂ = 113,573,460`. Starting in generation 1, the
least newcomers through generation 11 are
`3, 7, 23, 47, 283, 1319, 13967, 58733, 149519, 1794229, 5638379`.
They were obtained by exact birth dating of all eligible primes through
50 million; once a generation is represented, this gives its global minimum.

Consider a restricted construction in which each predecessor `q−1` uses
at most one prime outside the fixed set `{2,3,5}`, with the same restriction
on all its ancestors. After the seed primes dividing `N₂`, every possible
child is `q=dp+1` with an even divisor `d` of 60 and a previously reached
prime `p>5`. Exhaustive branching gives exactly **1,704 primes** in total.
Generation 23 contains one prime, `7,539,774,004,393,445,286,331`, and no
child extends this restricted tree. The first eligible prime omitted by
this rule is `463 = 1 + 2·3·7·11`.

Allowing two factors outside the fixed set extends that last branch.
With `p` the generation-23 prime, `2·71·p+1` is prime and is born in
generation 24. At each following step, search the 1,701 previously
certified primes outside the fixed set in ascending order for a distinct
partner `r` such that `2pr+1` is prime. This reaches a **405-digit prime
of exact generation 100**. Each partner has generation at most 23; hence
the new prime first appears precisely one generation after its later
parent. Strict growth through generation 100 is a finite conclusion.

Run `python -B four_closure_steps.py` from this directory. Composite
candidates in the branching experiment have a failed Fermat congruence;
prime candidates pass the Lucas order test with the full known factorization
of their predecessor. Inconclusive tests raise an error. The proof for
arbitrary depth still needs a reason that at least one branch continues.
[Reproduce the iteration](four_closure_steps.py)

### Obstructions to a prime of the form $2pr+1$

Let $R_3$ be the complete set of 86 primes born through generation three.
Already in generation three, 19 of the 78 new primes have no strictly
earlier partner producing a prime. In generation four, take
`p = 544844558692122626437`. Its predecessor factors as
`4 · 3 · 157 · 211 · 373 · 2731 · 28183 · 47741`. Its odd factors
are all in $R_3$ and the latest first appear in generation three.
For every earlier partner, the candidate has a prime divisor at most 23.
The generation-four partner 22367 gives the prime 24373076488533413571032759.
Another generation-four parent, 47, does have an earlier partner, since
`2 · 47 · 3 + 1 = 283`.

There is also a uniform finite sieve result. Let $M=111546435$, the product
of the odd primes through 23. For a parent coprime to $M$, each possible
residue modulo a sieve prime determines which partners that prime eliminates.
The Chinese remainder theorem identifies simultaneous choices with unit
classes modulo $M$. Through 19 no choice eliminates all of $R_3$.
Through 23 exactly 66 of the 36,495,360 classes eliminate all 86 partners.
Adding 47, then 59, then 269 reduces the count to 8, then 1, then 0.
A zero parent residue eliminates no partners, so replacing it by any unit
residue can only eliminate more. The same conclusion therefore holds for
all parents. From generation five onward, every parent has a strictly
earlier partner giving a candidate coprime to $M$. Larger prime divisors
of that candidate remain possible.

Run `python -B four_pair_obstructions.py` for the exhaustive residue check
and primality certificates. [Reproduce the partner tests](four_pair_obstructions.py)

### Whole-generation pair counts

Counting unordered distinct pairs with at least one newly born parent gives
312 distinct prime children in generation four. Of the 78 generation-three
parents, 77 occur in a successful pair. The exception is 11357347, whose
larger admissible multiplier 84 gives the prime 954017149. Both factors 3
and 7 of 84 were present by generation two, and its factor 4 is allowed.

For both parents at most 100000, every parent in generations four through
eight has a successful pair within that size bound. Children are uncapped.
This bounded observation does not give a uniform estimate. In fact any
fixed finite partner list admits a congruence obstruction for unrestricted
integer parents: assign each partner r a different odd prime ell not dividing
2r, and impose 2rp = -1 modulo ell. The Chinese remainder theorem supplies
arbitrarily large positive p for which every candidate is composite. To
use a fixed list one must exploit which residue classes eligible parents
occupy, or let the list grow with the generation.

Run `python -B four_generation_pairs.py` to reproduce the counts at cutoffs
23, 97 and 997 and the exact primality checks. [Reproduce the survey](four_generation_pairs.py)

### A uniform lower bound through 10000

For each parent prime p born in generation four or later, at least
38,131,351,374 distinct admissible numbers of the form dp+1 have no prime
factor through 10000. From generation seven the bound is 297,497,018,465.
An admissible prime among these numbers would first appear exactly one
generation after p.

For the first bound, order the odd primes born through generation three
by size. Form d as twice the product of the first eight and any subset of
the next forty. The 2^40 choices are distinct by unique factorization.
All odd factors of dp are distinct and already present, including p itself.
For the second bound, include every eligible odd prime through 10000 and
use the next forty eligible primes as the optional factors. All have
appeared by generation six.

Fix a sieve prime ell. If it divides p or a mandatory factor, it rules
out zero candidates. Otherwise discard subsets containing ell from the
count of possible failures at ell. Among the remaining subsets, only one
product residue modulo ell can make dp+1 divisible by ell. Its frequency
is bounded by the largest entry of the subset-product histogram. Starting
with the empty product, each optional factor adds a multiplicatively
shifted copy of the old histogram. Subtracting the sum of the column
maxima over sieve primes from 2^40 gives the stated lower bounds.
[Run the exact integer calculation](four_multiplier_sieve.py)

There is a limitation even if primality of the parent is assumed. Given
any finite list of positive multipliers d and any prescribed reduced
class a modulo B, there are infinitely many primes p in that class for
which every dp+1 is composite. Choose a different prime ell for each d,
larger than B and every d+1. Impose dp = -1 modulo its assigned ell.
These conditions and p = a modulo B give a reduced class by the Chinese
remainder theorem. Dirichlet's theorem supplies arbitrarily large primes
there, so each assigned divisor is proper. Also p differs from 1 modulo
each assigned prime, so none of those divisors divides p-1. This argument
does not establish eligibility of these parents. It explains why a fixed
multiplier list together with finitely many congruence tests on the parent
cannot by itself guarantee a prime child.

### Multipliers built from the full predecessor

For an odd eligible p greater than 3, one admissible choice is
q = 1 + k p(p-1), with k = 3 when p is 2 modulo 3 and k = 1 otherwise.
The extra 3 is available from generation one and occurs only when 3 does
not divide p(p-1). In both cases every prime divisor of q is 1 modulo 3.
For k = 1, q divides p^3+1 and is coprime to p+1 (their gcd divides 3
and q is 1 modulo 3). Thus -p has order three modulo each prime divisor.
For k = 3, use q = p^3-(p-1)^3. The ratio p/(p-1) has order three
modulo each prime divisor, since p and p-1 differ by one. This removes a
whole residue class of prime divisors at every size. Nevertheless p = 131
gives q = 51091 = 19 · 2689. Neither prime factor is eligible: 9 divides
19-1 and 128 divides 2689-1. The parent 131 is eligible since its
predecessor is 2 · 5 · 13 and both odd factors are eligible.

More generally, even a fixed finite list of nonconstant integer polynomials
P(x) with P(0)=1 and positive leading coefficient can fail simultaneously
at prime parents in every prescribed reduced class. For each polynomial,
take L to be a multiple of B and all previously chosen sieve primes.
For a sufficiently large positive multiple x of L, P(x)>1 and P(x)
is 1 modulo L. Pick a prime divisor ell of P(x). It is new and does not
divide x, since P(0)=1. Imposing p = x modulo ell gives a unit residue
and forces ell to divide P(p). CRT and Dirichlet finish as above. This
includes both predecessor polynomials just considered. A proof exploiting
the recursive eligibility of parents would have to supply information
beyond their membership in a fixed reduced residue class.

### Accounting for large divisors over the complete third generation

For each of the 78 newly born primes p, take all even divisors d of
4 times the product of the distinct odd primes dividing 5(p-1).
All candidates dp+1 are admissible. They are distinct across parents
because p is the only generation-three factor in dp. Of 3488 candidates,
688 have no proper prime divisor through 997.

Here the remaining composite count has a rigorous upper bound of 205.
Group the survivors by size, each group lying between half its largest
member and that member X. For each group, take the product of its members.
Process disjoint blocks of primes between 997 and sqrt(X). Repeated gcds
extract the product H of all occurrences of block primes in the group
product, with multiplicity. If the smallest block prime is L, the block
accounts for at most floor(log base L of H) occurrences. Every composite
survivor contributes at least one occurrence to these blocks by its least
prime factor. Summing the bounds thus certifies at least 483 distinct
prime children. The implementation uses integer division for the floor.

Individual Lucas checks give exactly 502 prime children and at least one
for each parent. Reapplying the same multiplier rule to those children
extends 445 of them. For example, 1367 = 2·683+1 occurs among the 502
but all eight next candidates are composite. Allowing the earlier factor
7 gives the prime 19139 = 2·7·1367+1. The remaining issue for arbitrary
depth is a bound on the large-prime contribution without computing it
from the full generation product.
[Reproduce the large-divisor bound and certificates](four_divisor_budget.py)

### Counting prime chains from earlier factors

Start with the exact generation-two frontier 7, 11, 13, 31, 61. Let h
be the product of a nonempty subset, and let t divide 30. Consider
p = 2ht+1, q = dp+1 and w = 2q+1. Here d ranges over the even divisors
of 20h up to 60. If the three forms are prime, their birth generations
are exactly three, four and five. Factorization of p-1 recovers h and t
uniquely; q then recovers d.

Restrict to p > 31². In 61 triples all three entries avoid every prime
through 31. For each h and d, put the surviving parameters inside the
shortest interval containing them, retaining their common congruence
modulo the gcd of their differences. On that progression each entry has
the form Ak+B. A composite survivor must have a factor m > 31 with
m² <= Ak+B, with both m and the complementary factor coprime to the
product of primes through 31. Solve Ak = -B modulo m and count possible
hits on the whole progression, allowing even the omitted parameters.
Subtracting that upper bound within each group certifies at least five
distinct all-prime triples. Independent Lucas checks find six. This
interval bound uses the earlier factors and avoids forming any product
of candidate values. It still scans possible factors up to a square root.

### What a single line of ancestors can establish

The eligible prime 2848949 starts five successive prime steps p -> 2p+1,
ending at p = 91166399 with predecessor u = 45583199. All eight
candidates 1+cp and 1+cup, for c in {2,4,10,20}, are composite.
The least prime divisor of 1+10up is 586349. Bringing in the earlier
generation-three prime 547 instead gives the prime 2·547·p+1 = 99736040507.
[Reproduce both checks](four_chain_sieve.py)

There is also a general local obstruction. Let P_i(x) = 2^i(x+1)-1 for
0 <= i <= H, H >= 1, and fix any finite list of positive even c. For
every finite sieve cutoff z there is an arithmetic progression of seeds x
such that every terminal form 1+cP_H or 1+cP_H P_(H-1) has a fixed prime
divisor greater than z. Yet for each prime separately there are seeds on
the progression for which all H+1 ancestor forms avoid that prime.

To prove this, assign a fresh odd prime to each terminal form G in turn.
If P_i vanishes modulo an odd prime for i < H, the residues of P_H
and P_(H-1) are 2^(H-i)-1 and 2^(H-1-i)-1. Substituting these
nonnegative integers into G gives a fixed positive integer. Exclude all
its prime factors for every i < H, all primes through z, and all primes
already assigned. Choose y with P_H(y) zero modulo every excluded odd
prime; its leading coefficient is a power of two. Then G(y) is 1 modulo
each of those primes and is odd. Taking y large gives a new prime divisor
of G(y). No ancestor can vanish at y modulo that divisor, including P_H,
whose vanishing would make G equal to 1. Impose x = y modulo the new
divisor. Combine the assignments by CRT with x = -1 modulo every prime
through z. On the resulting progression every prime dividing its modulus
is avoided by all ancestors. At any other prime one can still choose
x = -1 locally. For sufficiently large positive seeds every assigned
divisor is proper.

This proves local compatibility of the ancestors with primality, not their
simultaneous primality or eligibility. It isolates a limitation of using
only a fixed line of ancestors and a fixed finite multiplier list. A result
about all parents in a generation could still use factors from other lines.

### Nineteen pairwise coprime candidates from earlier generations

For every eligible parent p born in generation six or later there is a
fixed list of 19 distinct admissible multipliers d for which the numbers
dp+1 are pairwise coprime. Hence if all 19 are composite, their least
prime divisors must be 19 different primes. The construction uses
information about which primes can divide p-1.

Take the 19 denominators r and the squarefree odd product in the linked
certificate. Put B equal to four times this product and d = B/r. Each r
divides B/2 and every odd prime of B has appeared by generation five.
Thus dp divides the generation's input and, if prime, dp+1 is born at
the next generation. For two distinct multipliers a,b a common prime
divisor ell of ap+1 and bp+1 must divide a-b and be coprime to a:
it cannot divide p, so subtract the two forms. The certificate checks
all 171 differences. After removing prime factors of a, only
17, 19, 73, 127 and 251 can remain. In each remaining case
a is -1 modulo ell. A collision would require p = 1 modulo ell, which
is impossible because each of these five primes is ineligible and an
eligible p has only eligible prime divisors of p-1.

For comparison, any fixed list of 17 admissible multipliers has two
equal residues modulo 17, since none is divisible by 17. There are
arbitrary positive integer parents p in the negative inverse residue
for which both children are divisible by 17. The bound of 16 for
families required to work for every integer parent can therefore be
exceeded when the parent is eligible. These 19 forms can still be
blocked by distinct divisors; the certificate gives no prime child
without a further estimate.
[Verify the multiplier list and all differences](four_coprime_children.py)

### Divisor reuse across parents

Write a candidate as Q(p,r) = 1+Bp/r with the common B and denominator
list above. A prime ell shared with Q(u,s) satisfies
ell | B(sp-ru), by subtracting the two equations after clearing
denominators. For distinct parents born in generation six or later,
sp-ru is nonzero: the prime p divides neither u nor r. Thus if all
parents are at most X, every shared prime outside B is at most 853X.
In contrast, 17 hits exactly one entry for *every* later parent. The
19 multipliers give each unit residue modulo 17 once, with three extra
copies of -1. An eligible later parent can be neither 0 nor 1 modulo 17.

For all 209 generation-six parents up to 100000, the 3971 entries give
105 certified prime children. A product and remainder tree computes the gcd
of each entry with the product of all other entries. Exactly 479 primes
are shared, the largest being 9244387. Removing all powers of shared
primes leaves a factor greater than one in every entry. Thus at least
4450 distinct primes occur. One shared prime itself extends the
iteration: 14683 divides the entries (p,r) = (55667,805) and (72383,295),
and 14683-1 = 2·3·2447 with 2447 born in generation six.

There is also a complete-generation limitation on arguments based on
divisor reuse alone. Let M be the squarefree product of the 86 primes
through generation three. For each newly born p consider 1+M/p or
1+2M/p. Both are admissible and both are composite for all 78 choices
of p. One can select one per p with all 78 pairwise coprime and coprime
to M. None is a prime power (checked by integer root tests for every
prime exponent up to the bit length). Hence at least 156 distinct prime
divisors outside the old support are available to block this family
without any sharing. Omitting 5 as well gives the prime 1+M/(5·463).
[Reproduce the complete certificate and the bounded census](four_divisor_reuse.py)

### A growth requirement for weighted differences

For every fixed C, only finitely many eligible primes of exact generation
j satisfy p <= C·2^j. This statement allows the iteration to stop.
To see it, follow an odd predecessor of exact previous generation from
each prime back to 3 or 5. Along the resulting path each edge has
q = dp+1 with d even. The ratio p/2^j strictly increases. Each d >= 4
at least doubles that ratio, initially at least 3/2. Under the proposed
bound there are consequently only finitely many such jumps per path,
uniformly in the path, and each coefficient d is at most 4C/3.

The intervening runs with d = 2 have a finite length from any given odd
prime p: after n steps the value is 2^n(p+1)-1. At n = p-1 it is a
proper multiple of p by Fermat's little theorem. Starting with the two
seeds, there are finitely many choices for the first run and the next
jump. Repeating this argument up to the uniform bound on jumps leaves
only finitely many possible paths.

There is a concrete threshold at C = 10000000. The last nonempty
generation below the bound is 17, with precisely 682019038997 and
795688878827. To reproduce it run
`python -B four_rank_envelope.py 10000000`. The search keeps all primes
below the bound, exhausts allowable cofactors using their factorization,
and checks primality using the known predecessor factors. Every ancestor
of a retained candidate is below the bound along a path of successive
ranks. Once a generation is empty in this search, all later generations
are empty below the same bound.
[Reproduce the rank bound](four_rank_envelope.py)

Consider a procedure starting from a finite frontier and generating the
next frontier solely from prime factors of nonzero differences sp-ru
between its current parents p,u with fixed positive weights at most W.
If it advances one true rank per step forever, it must infinitely often
produce a child q exceeding twice the current frontier maximum X.
Otherwise its later maxima are bounded by C·2^j for some constant C,
contrary to the rank bound. Orient the difference so sp > ru and write
sp-ru = kq. On each such growth step s > 2k since p <= X.
In particular W <= 2 cannot suffice. With W = 3, necessarily k = 1
and s = 3. Odd primality forces r = 2. Thus this case would require
infinitely many genuine primes q = 3p-2u > 2X. If the procedure can
continually import additional parents, the bound on its own maxima no
longer follows.

One growth step of exactly this shape occurs among the 209 generation-six
parents through 100000. Their maximum is 99733 and
3·71039 - 2·6317 = 200483 = 1 + 2·59·1699 is prime. The factor 1699
is itself in that generation-six pool.

With the 19 previously certified denominators as weights, start from those
same 209 parents and all lower-rank primes through 5000000. Retain a new
prime through 5000000 only when it divides a nonzero weighted difference
of two distinct current parents and all factors of its predecessor are
already available. The retained counts at ranks seven through ten are
1240, 408, 67 and 1. The last parent is 1794229, so the bounded procedure
has no further parent pair. The determinant condition certifies a shared
divisor of the original candidates only when the additional congruences
Bp = -r and Bu = -s modulo the prime both hold. Only 14683 passes this
stronger test in the four transitions. The capped search says nothing
about larger omitted parents.
[Reproduce the difference search](four_weighted_differences.py)

### Handoff, 2026-12-05 (Astra's session ended mid-run)

**Lean.** `RankGrowth.lean` formalizes the finiteness argument of the previous
section. `prime_chain_exceeds_doubling`: an infinite chain of odd primes with
steps `q = 2kp+1`, `k ≥ 1`, eventually exceeds `C·2^n` for every `C`
(runs of `k = 1` end by Fermat, as above). `prime_layers_eventually_exceed_doubling`:
if every member of layer `j+1` has a parent in layer `j` with an even multiplier,
then for each `C` every layer from some `J` on lies entirely above `C·2^j`
(Kőnig's lemma, `exists_seq_forall_proj_of_forall_finite`). Astra's draft had three
elaboration errors in the last theorem; Claude fixed them on 2026-12-05. From
`cubes/Assembly`, `lake env lean ../PrimeCubes/FordLuca/RankGrowth.lean` passes, and
both theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
It is now built by the `FordLucaQ2` target in `cubes/Assembly`, together with `BernoulliFixed`, `FourPrefix` and `Sublevel`, and audited by `AxiomsFLQ2.lean`. A full build and `leanchecker` replay passed on 2026-12-05.
Still to do: the statement uses an abstract `layer` predicate and is not yet
instantiated with the birth generation of the multiplier-two iteration. 

**Last computations, run inline and not yet in a script.**
- Pure `q = 3p − 2u` rule (the `W = 3` growth case), requiring a current parent
  to divide `q−1`, the predecessor support to be available, and admissibility.
  From the 78 generation-three primes: 78 → 75 → 12 → 0, and no child ever exceeds
  twice the frontier maximum. From the 209 generation-six parents ≤ 100000:
  209 → 45 → 0. Nine of those 45 exceed twice the maximum, the largest being
  270167; `four_weighted_differences.py` asserts the same nine. Without imported
  parents, this rule dies out within three steps.
- The collision test of `four_weighted_differences.py` without the
  predecessor-support filter, over all primes ≤ 5·10^6 of the next exact rank,
  gives ranks 7–11: 2065, 494, 69, 2, 0. With the filter the counts are
  1240, 408, 67, 1, as above.
- `python -B four_rank_envelope.py 1000000`: the last nonempty generation is 15,
  with primes 14208729979 and 28417459943. At `C = 10^7` it is 17.

**Where this leaves Q2.** Q2 is still open. It is equivalent to `n = 2D(n)` having no
positive even solution. The weighted-difference route needs a genuine child above
twice the frontier maximum infinitely often. With weights at most 3 this forces
`q = 3p − 2u`, and the capped runs above show that rule dying out unless new
parents keep arriving from the rest of the generation. Possible next steps:
(1) let the difference procedure import parents from the full generation and
rerun it with a larger cap; (2) instantiate `prime_layers_eventually_exceed_doubling`
with the birth-generation predicate in Lean. (Adding it to a build target is done.)

### Prior art for the level-four question (searched 2026-12-05)

The set of primes with `F ≤ 4` is in the OEIS as **A229289**: primes `2^k·m+1` with
`m` odd and squarefree, every prime factor of `m` in the sequence, and `k ≤ 2`.
Its definition matches ours; we have not compared its data file with our enumeration.
Its comment reads "It is conjectured that this sequence is infinite."
(Jianing Song, 2021). **A341858** lists the integers `n` with `λ(n²) = n`, that is,
`v₂(n) ≤ 2`, odd part squarefree, and `p−1 | n` for every `p | n`. Its first 40 terms agree
with ours. It asks "Is this sequence infinite?" and notes that a finite sequence would
have a largest term `4·∏p`. That largest term is exactly a solution of `n = 2D(n)`, so the
Bernoulli form of the question restates this open OEIS question via von Staudt–Clausen.
The extension step "if `k` is a term and `k+1` is prime then `k(k+1)` is a term" is
Ordowski's 2024 comment there. The multiplier-one case `{1,2,6,42,1806}` is A014117;
Alekseyev and Reble proved it finite.

Consequences for credit:
- Infinitude of A229289, an open OEIS conjecture, is equivalent to `F(q) = 4` for
  infinitely many primes `q`. Values 1 occur only at 2, 3, 7, 43. This would answer
  Ford–Luca Q2. None of the pages we read connects the two.
- The Lean equivalences in `BernoulliFixed.lean` formalize this restatement. Their
  multiplier-`k` generalization, which says Q3 holds iff every positive integer occurs
  as `n/D(n)`, did not turn up in the searches. Searching OEIS for `n/D(n)` is still
  worthwhile before claiming it.
- The A341858 b-file has terms below `10^11`. Our enumeration of all 102,951 primes
  with `F ≤ 4` below `5·10^7` is a different kind of finite check, not a larger one.
[A229289](https://oeis.org/A229289) · [A341858](https://oeis.org/A341858) ·
[A014117](https://oeis.org/A014117) · [Reble's note](https://oeis.org/A014117/a014117.pdf)

### Ordered shifted products and even Schemmel shifts (2026-12-05)

**Every shift `k ≥ 1`, almost all primes.** For a prime `r > k` put `P_k(r) = ∏ p(p−k)`
over primes `k < p < r`. Three ordered conjectures ask for `r − k ∣ P_k(r)`:
- `k = 1`, Pomerance (1974, p. 298); this is Barthel–Müller's Conjecture 10;
- `k = 2`, Subbarao–Yip Conjecture 5.9;
- general `k`, Subbarao–Yip Remark 5.11, which they note fails for `k = 3, 4`.

`ShiftedProduct.exceptions_card_le` proves that at most `⌊√X⌋ + k⌊log₂X⌋` primes `r ≤ X`
fail it. `exceptions_relative_density_zero` proves the failures have relative density zero.
Both are elementary, with no GRH.

The argument is the one in `SchemmelDensity`. A failure has a prime power `p^e ∥ r − k`
missing from `P_k(r)`. When `p > k`, `p` itself is in the product, so `e ≥ 2`, and the next
failure with the same base needs `e + 2`. When `p ≤ k`, the next failure needs `e + 1`.
Coding a failure by `p^⌊e/2⌋ ≤ √X`, or by `(p, e)`, is injective.
[ShiftDensity.lean](../../Assembly/ShiftDensity.lean)

**Pomerance, `k = 1`.** `PomeranceOrdered.lean` contains:
- the elementary bound `⌊√X⌋ + ⌊log₂X⌋`;
- density zero;
- the divisibility at arbitrarily large primes, from `pomerance_condition_never_holds` applied to `∏_{p<X} p²` (GRH);
- for every prime `p ≥ 8192`, a prime `≡ 1 (mod p)` below `(8p⌊log₂p⌋)²` (GRH).

*Prior art.* Koch's preprint of 2026-11-26 (Zenodo 10.5281/zenodo.24560310, Corollary 2) shows,
under GRH, that a failure at `p` happens exactly when `p` is the least prime `≡ 1 (mod q)`,
`q² ∥ p − 1` and `q > 45000`. That gives at most `π(√X)` failures up to `X`, which is stronger
than our bound. It is not in Lean; his preprint says "Lean formalization of the deduction ...
pending". Ours is elementary and in Lean. We found no prior statement of the general-`k`
density result for Remark 5.11.

**Even shifts.** The blueprint is [ASTRA_SCHEMMEL_K.md](../../../ASTRA_SCHEMMEL_K.md).
- `SchemmelShift.singleton_of_condition` is Theorem 5.8 for every shift. If every prime
  `r > k` with `r − k ∣ Φ_k(x)` has `r² ∣ x`, then `x` is the only preimage of `Φ_k(x)`.
- `SchemmelShift.phi78_singleton`: at `k = 78`, `Φ_78(x) = 979837 = 79²·157` only at
  `x = (79·157)²`. Here `k+1 = 79` and `2k+1 = 157` are both prime, which is Subbarao–Yip's §7
  family, where they suggested the Carmichael analogue "may hold". It fails at `k = 78`.
- The Python script [even_shift_singletons.py](Schemmel/even_shift_singletons.py) enumerates
  complete fibers with the support method. In the §7 family up to `k = 400` it finds singletons at
  `k = 18, 30, 78, 96, 138, 228`, using the values `u²v` and `u`. It finds none from those two
  values at `k = 6, 36, 156, 198, 210, 270, 306, 330, 336, 366, 378`. A brute-force sweep over every
  `x ≤ 300000` ([sweep_fibers.py](Schemmel/sweep_fibers.py)), with complete fibers of each value `Φ_k(x)`, found no singleton at `k = 6`
  (43,944 values) or `k = 36` (36,539 values).
- **`k = 6` (Lean, 2026-12-05).** `schemmel6_condition_fails` in [Schemmel6Unconditional.lean](../../Assembly/Schemmel6Unconditional.lean):
  every positive `x` with `Φ₆(x) ≠ 0` and `5 ∣ Φ₆(x)` has a prime `r > 6` with `r − 6 ∣ Φ₆(x)` and
  `r² ∤ x`. So the Theorem 5.8 condition fails for every such `x`. It uses Dirichlet GRH from grh-compact.
  The files are in [Schemmel6/](Schemmel6). `Tree` defines the shift-6 tree `F`.
  `Chain` proves the chain bound `Σ_bad r⁻² ≤ (100/11) Σ_roots r⁻²`: runs of `+6` prime steps are
  split by depth, and five primes `s, s+6, …, s+24` above 5 are impossible. `BadCount` and
  `Numerics` cover the analytic range `2^74 ≤ p^a`, `2^75 ≤ p^(a+3)` or `a = 1, p ≥ 2^15`. That
  range yields **two** distinct witnesses, which the base 5 needs. `Totient` is the descent with
  the small prime 5. The finite range `p < 2^15`, `p^(a+3) < 2^75` uses 8,386 pairs and 8,415
  Lucas-certified witnesses `q = c·p^a + 6`, two for `p = 5`. Regenerate them with
  `python -B Schemmel6/generate_witnesses6.py`; the CSV SHA-256 is
  `cac2d59270dec9b58f6b95e2d794b8c37ccfa5dd3134f5b9d42c0684d3189b17`. `lake build
  Schemmel6Unconditional` passes (the table's kernel check takes about 6 minutes). The axioms
  are `propext`, `Classical.choice` and `Quot.sound`, and `leanchecker` passes.
  The case `5 ∤ Φ₆(x)` remains open. Lemma 6 of the blueprint reduces it to a closure question
  of the same kind as A110358.
- *Prior art.* Newton's Zenodo preprint of October 2026 (record 23618242) already gives the
  singleton family with `k+1` prime and `2k+1` composite (`k = 4, 10, 46`). Subbarao–Yip 1991,
  Remark 2.2, points to Yip's 1989 Alberta thesis, which we have not read. Priority for the
  `k = 18, 30, 78, …` singletons is therefore uncertain.

Verification (2026-12-05, workspace drive): `lake build ShiftDensity PomeranceOrdered SchemmelShift`
succeeded. `AxiomsShift.lean` lists only `propext`, `Classical.choice` and `Quot.sound` for all eight theorems.
`leanchecker` passed on all three targets.

**openai/math manuscripts (checked 2026-12-05).** We read families 011 and 024 for terms
including Carmichael, Pomerance, Pratt, Schemmel, Subbarao, Luca, singleton and Bernoulli.
In 011 these are the Poisson–Dirichlet law for prime factors of p−1, the Erdős totient-fiber
conjecture, smooth shifted primes, and μ(p−1)=1. 024 is the asymptotic for the number V(x) of
totient values. 012 (joint Dickman) and 029 (Artin infinitude) are unrelated by their abstracts.
Every hit is a citation of Alford–Granville–Pomerance, Pomerance 1980 or FKL 2010. None touches
Pratt-tree witnesses, Pomerance's 1974 conditions, Schemmel totients, closed sets of primes, or
Bernoulli denominators. The PD paper states explicitly that FKL's recursive model for later
Pratt-tree generations needs additional hypotheses, so FKL Conjectures 1–3 on Pratt trees stay open.

**Yip's 1989 thesis (read 2026-12-05).** Lee-Wah Yip, *On Carmichael type problems for the Schemmel
totients and some related questions*, PhD, University of Alberta, 1989, open access at
https://doi.org/10.7939/R33N20K73. Scanned; the page images are read in the session scratchpad.
- Thm 2.4.9 and Remark 2.4.17: if `p = k+1` and `q = 2k+1` are prime and `q+k`, `pq+k`, `p²q+k` are
  composite, then `N_k(p²q) = 1`, with the unique solution `p²q²`. Example: `N₁₈(13357) = 1`. So **our
  singleton values at k = 18, 30, 78, 96, 138, 228 are instances of Yip's theorem.** `phi78_singleton`
  is only a Lean formalization of one instance.
- §2.4 lists the k in the §7 family up to 100: 6, 18, 30, 36, 78, 96. It also tabulates the length
  `ℓ_k` of the forced sequence up to `k ≤ 1000`: `ℓ_k = 2` for 18, 30, 78, 96, 138, 228, 438, 498, and so on.
- Conjecture 5.8.1: `ℓ₂ = ℓ₆ = ∞`, i.e. the Carmichael analogue for `k = 2` and `k = 6`. Conjecture
  5.8.4: `ℓ_k < ∞` implies a singleton exists. **Our k = 6 theorem addresses exactly Yip's
  conjectured case. It does not appear in the thesis, which has no GRH-based results.**
- Thm 2.2.8 is the `k = 2` sufficient condition, with Pomerance's argument. Our
  `SchemmelShift.singleton_of_condition` for general k is the same argument, so it is not new.
- Conjecture 2.2.10 is SY 5.9, and Remark 2.2.11 is the least-prime obstruction. The thesis has no
  density or exact-criterion results.

### Exact least-prime criterion for shifts 1 and 2 (Lean, 2026-12-05)

`ShiftCriterion.criterion` in [ShiftCriterion.lean](../../Assembly/ShiftCriterion.lean) uses the project's
Dirichlet GRH. For `k ∈ {1,2}` and a prime `r > k`:
`r − k ∤ P_k(r)` **iff** some prime `p ≥ 8192` has `p² ∣ r − k` and `r` is the least prime `s > k`
with `p ∣ s − k`. The corollaries are `pomerance_criterion` (k = 1) and `subbarao_yip_criterion` (k = 2).
- For k = 1 this is Koch's Corollary 2 (Zenodo, 2026-11-26), whose threshold is 45000 and which was not in Lean.
  For k = 2 (Subbarao–Yip 5.9) the exact criterion appears to be new. Subbarao–Yip, and Yip's thesis
  (Remark 2.2.11), state only the 'if' direction as an obstruction.
- Proof, blueprint [ASTRA_KOCH_SHIFT.md](../../../ASTRA_KOCH_SHIFT.md):
  - `pow_dvd_prior` and `not_sq_dvd_prior` are elementary product lemmas.
  - `supply_large` handles `p ≥ 8192, e ≥ 3`, and `supply_small` handles `p < 8192` with
    `(64e)² ≤ p^(e−2)`. Each applies `exact_progression_card_ge` once.
  - The finite table covers the remaining pairs: 2,055 chains and 4,306 Lucas-certified witnesses,
    with a kernel check of about 1 minute. Regenerate it with
    `python -B ../../Assembly/ShiftCriterion/generate_table.py`; the SHA-256 is
    `4e4e96b72ae66db326f0e2ecfb054f1d98b925957e4fc7471b06d6d7e682a16b`.
- Verification: `lake build ShiftCriterion` passes, `AxiomsCriterion.lean` lists `propext`,
  `Classical.choice` and `Quot.sound`, and `leanchecker` passes.
- Finite checks in Python: `Schemmel/search_squares.py` (k = 2) and `Schemmel/search_squares_shift1.py`
  (k = 1). For every prime `p ≤ 10^6` the least prime `≡ k (mod p)` is not `≡ k (mod p²)`. So a counterexample
  to Pomerance's ordered conjecture or to SY 5.9 needs a prime `p > 10^6` with that property.

### Exact criterion for every shift k ≤ 50 (Lean, 2026-12-05)

[ShiftCriterion/General.lean](../../Assembly/ShiftCriterion/General.lean) proves `criterion_general`.
For any `k ≥ 1`, assuming `FiniteSupply k` (chains for the bases `k < p < 8192`), it shows:
`r − k ∤ P_k(r)` iff either
- a prime `p ≤ k` is deficient, i.e. `v_p(P_k(r)) < v_p(r − k)`, or
- the case-1/2 condition holds with `p > k`.

`smallDeficient_lt` shows that deficiencies at primes `p ≤ k` occur only for
`r < (64k·max(24,k))²`. It uses one GRH progression count with residue `k mod p`.

[ShiftCriterion/AllK.lean](../../Assembly/ShiftCriterion/AllK.lean) discharges `FiniteSupply k` for every
`1 ≤ k ≤ 50`, giving `criterion_le_50`. It uses the kernel-checked `TableData50` (50,963 chains, 104,596 Lucas
certificates; `generate_table.py --kmax 50`; SHA-256 `d041a0c5…`).
- Run times: elaboration 322 s, kernel check 1050 s.
- Audit: `AxiomsAllK.lean` reports the three standard axioms, and `leanchecker` passes on `ShiftCriterion.AllK`,
  `ShiftCriterion.General` and `ShiftCriterion.TableCheck50`.

Astra's Python computation ([ASTRA_SHIFT_ALL_K.md](../../../ASTRA_SHIFT_ALL_K.md)) finds 406 small-base
exceptions `(k, r)` for `k ≤ 50`, the largest being `(43, 617)`. There are none for `k = 1, 2`.

### Exact criterion for every shift k ≥ 1 (Lean, 2026-12-05)

[ShiftCriterion/AllShifts.lean](../../Assembly/ShiftCriterion/AllShifts.lean) proves `criterion_all`, which is `criterion_le_50` without the bound on `k`.
- `finiteSupply_all` discharges `FiniteSupply k` for every `k ≥ 1`. It takes the least prime of the class `k mod p` below `p²`, then one Barthel–Müller prime (`BarthelMueller.core`) in each window `(p^t, p^(t+1))`, `2 ≤ t < e`.
- `least_below_sq` covers the least primes. For every prime `p < 8192` and `1 ≤ k < p` (3,907,613 pairs) there is a prime `j p + k` with `1 ≤ j ≤ min(p−1, 168)`, and in practice `j ≤ 135`.
  - [Mask.lean](../../Assembly/ShiftCriterion/Mask.lean) checks this with one certified prime bitmask. The bitmask is a balanced tree of 35,310 Lucas certificates (largest 1,029,349) combined by divide-and-conquer OR. A fold of big-number shifts per modulus then does the check.
  - Run times: `generate_mask.py` produces the data (SHA-256 `55842d75…`). Elaboration takes 596 s and the kernel check 570 s.
- Audit: `AxiomsAllShifts.lean` reports only the standard three axioms, and `leanchecker` passes.

### Barthel–Müller, Conjecture 2 for exponents t ≥ 2 (Lean, 2026-12-05)

The files are in [BarthelMueller/](BarthelMueller/), with the blueprint in [ASTRA_BARTHEL_MUELLER.md](../../../ASTRA_BARTHEL_MUELLER.md).
The assembly in [BarthelMuellerUnconditional.lean](../../Assembly/BarthelMuellerUnconditional.lean)
proves, for every `q ≥ 2`, every real `X ≥ q²` and every unit `a` mod `q`, a prime `X < p < qX`
with `p ≡ a (mod q)`. Hence there is a prime `q^t < p < q^(t+1)` in every reduced class, for every real
(and integer) `t ≥ 2`.
- `Window.lean`: two weighted class sums, at `Y = qn` and `Z = 2n` with weight `c = 2(1 − 1/q)`,
  isolate the open window. The GRH bounds then give
  `φ(q)·#primes·log Y ≥ (q−2)²n/(2q) − U√Y − 2V√Z`.
- `Tail.lean`: this lower bound is positive for all `q ≥ 1024`, `n ≥ q²`, and for `n ≥ H(q)` at each
  smaller modulus. `H(q)` is an explicit natural-number cutoff.
- `Table.lean`, `TableData.lean`, `TableCheck.lean`: the remaining range is `3 ≤ q < 1024`, `q² ≤ n < H(q)`.
  - Chains of Lucas-certified primes cover it: 338 moduli (largest 733), 68,892 classes and 69,308 witnesses
    (32,830 distinct, at most 1,086,331).
  - `generate_chains.py` reproduces these counts, and they match Astra's independent run. SHA-256 `c18daac4…`.
- `q = 2` is Bertrand's postulate.
- `Count.lean` proves Koch's count, `barthel_mueller_koch_count` in the assembly. For `q ≥ 45000` and `n ≥ q²` the window holds more than `2√(qn)` primes, so `(q^t, q^(t+1))` holds more than `q^((t+1)/2)` of them in each class, for real `t ≥ 2` (blueprint, Lemma 10). Its axioms are the standard three, and `leanchecker` passes.
- Verification (2026-12-05): `lake build BarthelMuellerUnconditional` passes. `AxiomsBM.lean` reports only `propext`, `Classical.choice` and `Quot.sound`. `leanchecker` passes on all seven modules, run one module per call; the table replay takes 724 s.

Prior art: Koch (Zenodo record 24560310, 2026-11-26) proves the integer-exponent statement in prose. He uses
GRH for `q ≥ 45000` and relies on Barthel–Müller's computation below that. Koch notes that a Lean formalization is pending.
Our contributions are:
- the Lean proof;
- the lower analytic threshold (1024);
- real exponents at the small moduli.

The integer-`t` statement itself is not new.

### Ford's Carmichael–Klee primes and the Bernoulli fixed point (Lean, 2026-12-06)

[CaseI.lean](CaseI.lean) proves `F_le_four_of_rule`. If `P − 1 = 2^a · 3 · k` with `a ∈ {1, 2}`, and `k` is squarefree with every prime factor above `3` of value `F ≤ 4`, then `F P ≤ 4`. The seeds `7, 13, 43` are checked as well.
- This is exactly the case (I) rule of the Carmichael–Klee search: adjoin `6k + 1` or `12k + 1`, where `k` is a product of distinct earlier primes other than `2, 3`. See Ford, *The distribution of totients*, Ramanujan J. 2 (1998), §7.3, arXiv:1104.3264, pp. 38–39.
- So every case (I) prime has `F ≤ 4`.
- `prod_dvd_bernoulli_fixed`: twice the product of any finite set of primes with `F ≤ 4` divides every positive even solution of `n = 2·denom(B_n)`.
- Ford found 126,520,174 case (I) primes, with product greater than `10^5,001,850,000`. Hence any such `n` exceeds `10^5,001,850,000`. Our sieve prefix had given `10^731195`.
- The numerical input is Ford's computation and is not re-checked here. Hughes's November 2026 preprint (unrefereed) reports a larger case (I) set, implying roughly `10^50,000,000,000`.
- Audit: the axioms are the standard three. Astra found the connection; see [ASTRA_FL_Q2_NEXT.md](../../../ASTRA_FL_Q2_NEXT.md).

