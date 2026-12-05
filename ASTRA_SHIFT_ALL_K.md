# The ordered shifted-prime product for arbitrary positive shifts

Let $k\ge1$ be an integer and $r>k$ a prime. Write $P_k(r)=\prod_{k<s<r,\ s\ {\rm prime}}s(s-k)$, including the empty product $1$. Define $E_k$ to be the set of primes $r>k$ with a deficient prime $p\le k$, meaning $v_p(P_k(r))<v_p(r-k)$. The analytic statements below use the same Dirichlet GRH input as the repository's criterion for shifts 1 and 2.

**Lemma 1 (primes dividing the shift).** If $p\mid k$ and $p\mid r-k$, then $p\mid r$, hence $p=r$. This contradicts $p\le k<r$.

**Lemma 2 (product valuations).** For each prime $p\mid r-k$, positivity gives $p\le r-k<r$. The unshifted factors contribute exactly $[p>k]$ to the valuation, since every index is prime. Hence
$$v_p(P_k(r))=[p>k]+\sum_{k<s<r,\ s\ {\rm prime}}v_p(s-k).$$
Thus $e=v_p(r-k)$ distinct earlier primes in the class suffice when $p\le k$, and $e-1$ suffice when $p>k$. If $p>k$ and there is no earlier prime in the class, the valuation is exactly one.

## The finite contribution from primes at most the shift

**Lemma 3 (a count with a movable lower endpoint).** Put $m=\max(24,k)$. For every prime $p\le k$ with $p\nmid k$ and every integer $n\ge m$, there are at least $n$ primes $k<s<(64pn)^2$ satisfying $p\mid s-k$.

Use $a=k\bmod p$, so $0<a<p$ and $\gcd(a,p)=1$. In `FordLuca.exact_progression_card_ge` take exponent parameter $1$, residue $a$, $h=64n$, $x=(ph)^2$, $T=ph^2$, $L=\log x$, and $B=2n$. The hypotheses hold since $2\le p\le k\le n$, $x\ge65536$ and $\log(p^2)\le2n$. The elementary bounds $\log p\le n$, $\log 64<5$, $\log n\le n$ give $0<L\le4n+10\le5n$. Thus
$
\frac{8.06+4B/3}{h}\le\frac{8.06+(8/3)n}{64n}<\frac1{16},\qquad
\frac{15.87+3L+4B}{T}\le\frac{15.87+23n}{8192n^2}<\frac1{16}.
$
The exact progression count $N$ satisfies $NL\ge(1/2-1/8)T=3T/8>10n^2\ge2nL$. At most $k$ of these primes are $\le k$ (they lie in $\{1,\ldots,k\}$). More than $2n-k\ge n$ remain. For any survivor, congruence to $a$ implies congruence to $k$ modulo $p$, giving the required divisibility by `Nat.modEq_iff_dvd'` with $k\le s$. **Only divisibility by $p$ transfers.** The excluded class modulo $p^2$ is relative to $a$ and need not be the excluded class relative to $k$.

**Lemma 4 (explicit cutoff).** Take
$R_k=(64k\max(24,k))^2.$
If $p\le k$ is deficient then $r<R_k$. Indeed, write $e=v_p(r-k)>0$. For $e\ge m$ use Lemma 3 with $n=e$. The bound $(64e)^2\le2^{e-2}\le p^{e-2}$ holds from $e=24$ by $2359296\le4194304$ and $(e+1)^2\le2e^2$. Hence every witness satisfies $s<(64pe)^2\le p^e\le r-k<r$. Lemma 2 supplies $p^e$. For $e<m$ and $r\ge R_k$, use Lemma 3 with $n=m$ to obtain $m$ witnesses strictly below $(64pm)^2\le R_k\le r$. Thus $E_k$ is computed by testing a bounded set of primes and comparing exact valuations. This proof makes no assumption about prime gaps immediately above $k$.

For a practical computation one can replace the cutoff by $1+\max_{p\le k,\ p\nmid k}s_{m-1}(k,p)$, taking $k$ for an empty maximum, where $s_i(k,p)$ is the $i$th prime $s>k$ in that class. Above each $s_{m-1}$ there are enough earlier witnesses for all $e<m$, while the high-exponent argument applies everywhere. Any verified list of $m-1$ such witnesses works. This strict endpoint convention requires testing $r=s_{m-1}$ itself.

## Primes larger than the shift

**Lemma 5 (analytic supply).** Suppose $0<k<p$, with $p$ prime. For $p\ge8192$ and $e\ge3$, there are at least $e-1$ earlier class witnesses below $p^e+k$. For $p<8192$ the same holds for $e\ge2$ whenever $(64e)^2\le p^{e-2}$. The estimates are exactly those of `ShiftCriterion.supply_large` and `supply_small`. In the former take $b=\lfloor\log_2p\rfloor\ge13$, $h=2be$, and use $36b^2\le2^b\le p$. In the latter take $h=64e$. In both take $x=(ph)^2\le p^e$, with residue $k$ itself. The only residue hypotheses are $k<p$ and $\gcd(k,p)=1$, the latter following from $0<k<p$. Membership in the exact progression forces $s>k$, since natural subtraction gives zero for $s\le k$ and $p^2\mid0$. All real inequalities are independent of $k$. The square cutoff $(8p\lfloor\log_2p\rfloor)^2$ also transfers by inserting the same residue hypotheses into the count, if desired. The equivalence below does not require that cutoff.

**Lemma 6 (finite moduli, every admissible shift).** For $k<p<8192$, $e\ge2$, there exist $e-1$ distinct primes $k<s<p^e+k$ with $p\mid s-k$. There is a short paper proof. Barthel–Müller, Lemmas 5 and 6, give a prime in the reduced class $k\bmod p$ in each $[p^t,p^{t+1})$ for $3\le p\le45000$ and every integral $t\ge1$. Take $t=1,\ldots,e-1$. These intervals are disjoint, start strictly above $k$, and end at most at $p^e$. For $p=2$ we have $k=1$ and Bertrand's postulate gives an odd prime in each $[2^t,2^{t+1})$ (take $3$ at $t=1$). An independent integer check below supplies a self-contained route to kernel certificates for the smaller range actually used. [Barthel–Müller, Lemmas 5–6 and Proposition 11](https://doi.org/10.1080/00029890.2022.2116250)

**Theorem 7 (exact criterion for every positive shift).** Let $L_k(p)$ denote the least prime $s>k$ with $p\mid s-k$. Then
$
r-k\nmid P_k(r)
\quad\Longleftrightarrow\quad
r\in E_k\quad\lor\quad
\exists\,p\text{ prime},\quad p\ge\max(8192,k+1),\quad p^2\mid r-k,\quad r=L_k(p).
$
A deficient prime exists by comparing prime valuations of the positive integers $r-k$ and $P_k(r)$. Lemmas 1–4 handle $p\le k$. For $p>k$, Lemma 2 handles $e=1$, Lemma 6 excludes $p<8192$, and Lemma 5 excludes $e\ge3$ for the remaining bases. For $e=2$ one earlier prime in the class suffices, hence deficiency forces leastness. Conversely $r\in E_k$ implies failure by definition. At a large least-prime obstruction Lemma 2 gives valuation exactly 1, while $p^2\mid r-k$. Lemma 5 then forces $v_p(r-k)=2$. At $r=k+1$ the divisor is 1 and both sides are false. Lean can express leastness by quantifying over all qualifying primes, since $r$ itself qualifies. The constant 8192 is uniform in $k$. Barthel–Müller also clear every $k<p\le45000$ on paper, but the smaller 8192 suffices with the local analytic lemmas and makes the reflected calculation shorter.

## Computed finite exceptions

These rows record only the finite sets $E_k$. A possible large least-prime obstruction is a separate term of the criterion. There are **406 pairs**, the greatest $r$ is **617 at $k=43$**, and the empty rows are **$k=1,2$**. At $r=7$, $P_3(7)=5(5-3)=10$ is deficient at 2 for the divisor 4, and $P_4(7)=5(5-4)=5$ is deficient at 3 for the divisor 3.

| $k$ | Count | All $r\in E_k$ |
|---:|---:|:---|
| 1 | 0 | empty |
| 2 | 0 | empty |
| 3 | 2 | 5, 7 |
| 4 | 2 | 7, 13 |
| 5 | 3 | 7, 11, 13 |
| 6 | 2 | 11, 31 |
| 7 | 3 | 11, 13, 17 |
| 8 | 4 | 11, 13, 17, 29 |
| 9 | 4 | 11, 13, 19, 23 |
| 10 | 3 | 13, 17, 19 |
| 11 | 5 | 13, 17, 19, 31, 53 |
| 12 | 4 | 17, 19, 23, 37 |
| 13 | 6 | 17, 19, 23, 31, 41, 79 |
| 14 | 5 | 17, 19, 23, 47, 53 |
| 15 | 5 | 17, 19, 29, 37, 41 |
| 16 | 7 | 19, 23, 29, 31, 41, 71, 137 |
| 17 | 6 | 19, 23, 31, 37, 43, 61 |
| 18 | 7 | 23, 29, 31, 43, 53, 67, 103 |
| 19 | 8 | 23, 29, 31, 37, 41, 47, 53, 71 |
| 20 | 7 | 23, 29, 31, 37, 41, 59, 191 |
| 21 | 7 | 23, 29, 31, 43, 47, 59, 89 |
| 22 | 7 | 29, 31, 37, 41, 47, 61, 73 |
| 23 | 9 | 29, 31, 37, 41, 43, 61, 67, 101, 193 |
| 24 | 7 | 29, 31, 37, 41, 43, 47, 79 |
| 25 | 8 | 29, 31, 47, 53, 59, 71, 101, 103 |
| 26 | 7 | 29, 31, 37, 43, 47, 83, 233 |
| 27 | 9 | 29, 31, 37, 41, 53, 61, 71, 73, 103 |
| 28 | 9 | 31, 37, 41, 43, 47, 53, 61, 79, 97 |
| 29 | 12 | 31, 37, 41, 43, 47, 59, 67, 73, 79, 97, 107, 167 |
| 30 | 8 | 37, 41, 43, 47, 53, 59, 79, 163 |
| 31 | 9 | 37, 41, 53, 59, 83, 89, 107, 167, 307 |
| 32 | 10 | 37, 41, 43, 53, 61, 71, 83, 89, 101, 311 |
| 33 | 10 | 37, 41, 43, 47, 59, 67, 71, 79, 149, 157 |
| 34 | 11 | 37, 41, 43, 47, 53, 59, 67, 83, 103, 127, 179 |
| 35 | 10 | 37, 41, 43, 61, 73, 79, 97, 103, 127, 151 |
| 36 | 10 | 41, 43, 47, 53, 59, 61, 67, 101, 131, 181 |
| 37 | 11 | 41, 43, 47, 59, 71, 79, 83, 89, 113, 211, 223 |
| 38 | 11 | 41, 43, 47, 59, 61, 67, 71, 89, 103, 131, 149 |
| 39 | 11 | 41, 43, 53, 59, 61, 73, 97, 101, 113, 131, 191 |
| 40 | 11 | 43, 47, 53, 59, 67, 71, 73, 109, 127, 151, 193 |
| 41 | 12 | 43, 47, 61, 67, 79, 83, 103, 107, 109, 157, 179, 263 |
| 42 | 12 | 47, 53, 59, 61, 67, 71, 73, 79, 83, 107, 157, 211 |
| 43 | 14 | 47, 53, 59, 61, 71, 89, 101, 109, 157, 167, 173, 179, 191, 617 |
| 44 | 13 | 47, 53, 59, 61, 67, 73, 79, 83, 101, 137, 167, 173, 229 |
| 45 | 13 | 47, 53, 59, 67, 71, 79, 83, 103, 107, 127, 131, 137, 193 |
| 46 | 13 | 53, 59, 61, 71, 73, 79, 83, 89, 97, 103, 139, 191, 251 |
| 47 | 15 | 53, 59, 61, 67, 73, 97, 109, 113, 139, 149, 163, 199, 211, 269, 563 |
| 48 | 15 | 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 167, 193, 233, 263, 283 |
| 49 | 15 | 53, 59, 61, 67, 71, 83, 101, 107, 131, 163, 173, 197, 233, 307, 331 |
| 50 | 14 | 53, 59, 61, 67, 71, 73, 79, 89, 97, 107, 173, 179, 383, 577 |

At $(43,617)$, $617-43=2\cdot7\cdot41$. No prime $43<s<617$ is $43\bmod41$, and the index $s=41$ is excluded, so even the first copy of 41 is missing.

### Exact Python reproduction

This stand-alone computation traverses a common endpoint of 20,071, checks the witness count that makes the endpoint sufficient, and tests before inserting the current prime. For $r$ in the prefix, $(r-k)/\gcd(r-k,P_k(r))$ contains exactly the missing prime powers. All primality tests here use trial division. The value of `P` is an ordinary Python integer.

~~~python
from hashlib import sha256
from math import gcd, isqrt

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

primes = [n for n in range(2, 20_072) if prime(n)]
rows = {}
for k in range(1, 51):
    bases = [p for p in primes if p <= k and k % p]
    needed = max(24, k) - 1
    for p in bases:
        assert sum(s > k and (s-k) % p == 0 for s in primes) >= needed
    P, rows[k] = 1, []
    for r in primes:
        if r <= k:
            continue
        missing = (r-k) // gcd(r-k, P)
        if any(missing % p == 0 for p in bases):
            rows[k].append(r)
        P *= r * (r-k)

payload = ''.join(f'{k},{r}\n' for k, rs in rows.items() for r in rs)
assert sum(map(len, rows.values())) == 406
assert sha256(payload.encode()).hexdigest() == (
    'bf30d783c3ad11e25927273e5ecf477627cb8487da52ccf40308ce279470e3fa'
)
~~~

A second computation used an Eratosthenes sieve and accumulated $v_p(s-k)$ separately for each eligible $p$. For each $k$ it tested primes through the largest $(m-1)$st class witness, inclusive. The maximum such endpoint over the 50 shifts was 20,071. The ordered pairs and digest agreed. This is an exhaustive computation of $E_k$ by Lemma 4. The project separately reports checking the large-base obstruction for $k=1,2$ for every prime $p\le4\cdot10^9$, with least multiplier $j$ in $k+jp$ at most 418 over that search. That computation concerns **base primes** and was not repeated here. [Project results](RESULTS.md)

## Sources and scope of the literature search

- Pomerance posed the shift-1 conjecture in 1974. Subbarao–Yip give the shift-2 conjecture in 5.9, a sufficient least-prime obstruction in Remark 5.10, and the arbitrary-shift formula with both failures at 7 in Remark 5.11, printed p. 937. [Pomerance](https://doi.org/10.1090/S0002-9939-1974-0340161-0) · [Subbarao–Yip, p. 937](https://www.math.ualberta.ca/subbarao/documents/Subbarao_Yip1989.pdf#page=10)
- Yip’s thesis §2.2 gives the ordered shift-2 conjecture as 2.2.10 on printed p. 16. Remark 2.2.11 continues onto p. 17 with the least-prime observation, then the display $(p_{n+1}-k)\mid\prod_{i\le n,\ p_i>k}p_i(p_i-k)$ and both counterexamples. The display precedes the §2.3 heading on that page. Theorem 2.3.1 concerns infinitely many singleton values of $\Phi_k$ for odd $k>1$, a separate conclusion from ordered divisibility. [Yip, thesis scan, printed pp. 16–17 (PDF pp. 26–27)](https://ualberta.scholaris.ca/bitstreams/20da3a77-0811-4d40-a457-0a57ea8b399a/download#page=27)
- Barthel–Müller's verification already covers **all reduced residues** for moduli through 45,000. Its application to arbitrary $k<p$ in Lemma 6 is immediate. Koch's November 26, 2026 preprint proves a large-modulus count for every reduced residue for $t\ge2$ under the Dirichlet GRH input. Corollary 2 states the exact criterion for shift 1 with base $q>45000$. The same interval argument carries the $p>k$ part to any positive $k<p$. The missing unshifted factor when $p\le k$ is the additional issue here. [Barthel–Müller](https://doi.org/10.1080/00029890.2022.2116250) · [Koch, Corollary 2](https://zenodo.org/records/24560310)
- OEIS A035095 gives $L_1(p)$ for successive primes $p$. A279756 gives $L_2(p)$ for odd prime bases (its initial term uses base 2). A110358 gives the recursively forced primes for the second Schemmel totient, another object in §2.2. I found no indexed table for the two-parameter sets $E_k$ in these searches. [A035095](https://oeis.org/A035095) · [A279756](https://oeis.org/A279756) · [A110358](https://oeis.org/A110358)
- For January 2025 through December 5, 2026, arXiv and Zenodo metadata searches used “Schemmel totient”, “geometric intervals” with “primes”, and “Pomerance” with “Carmichael”. Mandal's 2025 paper studies divisibility for other arithmetic functions. Newton's 2026 preprint studies Schemmel iteration and inverse trees. The December 5 project deposit explicitly records exact criteria for shifts 1 and 2 and a density-zero theorem for all shifts. I found no earlier statement in that search giving the small-base classification and the all-shift equivalence together. The all-residue results above supply much of its proof. [Mandal, arXiv:2508.11660](https://arxiv.org/abs/2508.11660) · [Newton, Zenodo](https://zenodo.org/records/23618242) · [Project deposit, Zenodo](https://zenodo.org/records/24864429)

## Lean implementation plan

1. **Separate the prime ranges at assembly.** Keep `ShiftedProduct.earlier`, `priorProduct`, `pow_dvd_prior`, `not_sq_dvd_prior` and the positivity argument. The two product lemmas already take general $k$. Add the $p^{|S|}$ version of `pow_dvd_prior` using just the product of the shifted factors. Replace the special-case `hbig` in `criterion` with $p<r$ and $p\nmid k$ from Lemma 1, then branch on $p\le k$. The present leastness predicate and converse can be reused when $p>k$. Use `Nat.factorization_le_iff_dvd` and `Nat.ordProj_dvd` as in the existing assembly. [Current assembly](cubes/Assembly/ShiftCriterion.lean)
2. **Generalize the progression input and prove Lemmas 3–4.** Replace `coprime_shift` by the prime coprimality criterion and the inequality $0<k<p$. Pass $k<p$ explicitly to `supply_large` and use it at the residue-bound and coprimality arguments in both supply lemmas. `supply_of_count` already has general residue $k$ for this branch. For $p\le k$ use $a=k\bmod p$ and filter the counted set by $k<s$, bounding the discarded cardinality by $k$. This branch needs the stronger $n$-witness conclusion of Lemma 3. Define the computable finite set using `Finset.range R_k`, primality, $k<r$, and a bounded existential over $p\le k$. Prove equivalence with unrestricted small-base deficiency once. For the 50 tabulated rows, use the shorter prefix of 20,071, prove the witness quotas, then reflect a valuation scan with its before-update invariant. [Analytic supply](cubes/Assembly/ShiftCriterion/Analytic.lean) · [Exact progression API](cubes/PrimeCubes/FordLuca/ProgressionCount.lean)
3. **Choose the scale of the finite proof.** The current generator assumes $k=1,2$ in its loops, block names, coverage lemma, and case split. Its row predicate and chain invariant already capture $k<s<p^e+k$, increasing witnesses, and prefix reuse. The finite exponents are exactly $e\ge2$ with $p^{e-2}<(64e)^2$, an initial segment ending before 24. I sieved primes through 4,000,000, then for each prime $p<8192$ and each $1\le k<p$ advanced $s=k+jp$, starting at $j=1$, to the next prime for each successive finite exponent. Every strict upper-bound check passed. The largest witness was 1,248,977 at $(p,k,e)=(7433,233,3)$, also attaining the maximum $j=168$. The general analytic count at $e=2$ has no useful square-endpoint margin from merely taking $p$ large compared with $k$; already $k=1$ leaves the large-base least-prime question. The published small-modulus proof itself includes a computation. [Generator](cubes/Assembly/ShiftCriterion/generate_table.py) · [Chain invariant](cubes/Assembly/ShiftCriterion/Table.lean)

   | Shifts allowed | $(k,p)$ chains | Individual witness entries | Largest witness |
   |:---|---:|---:|---:|
   | $1\le k\le2$ | 2,055 | 4,306 | 607,837 |
   | $1\le k\le10$ | 10,253 | 21,256 | 848,131 |
   | $1\le k\le50$ | 50,963 | 104,596 | 946,669 |
   | Every $1\le k<p<8192$ | 3,907,613 | 7,821,660 | 1,248,977 |

   Incrementing $K$ adds one chain for each prime $K<p<8192$ when the new shift is $K$. Using a one-minute replay for the existing **two-shift** table as the reference, a linear extrapolation by entries gives about 5 minutes for $K=10$, 24 minutes for $K=50$, and 30 hours for all residues. Multiply these estimates by the actual baseline in minutes on the target machine. These are unmeasured projections for repeated Lucas certificates. They exclude elaboration, memory effects, and checking the $E_k$ rows.

4. **Target a uniform theorem with a shared prime sieve.** For $p<256$ use the existing chain method for all $k<p$ (6,027 chains, 18,488 entries). For $256\le p<8192$, only $e=2,3$ need finite proof: at $e=4$ the analytic test is $256^2\le p^2$ and the test persists. The following stronger property was independently checked by bit operations for all 974 prime moduli in this range. For every $1\le k<p$, at least two distinct $1\le j\le168$ give a prime $jp+k$. Since $168<p$, both are below $k+p^2$. This single property covers both exponents. Use a shared primality bit vector through $169\cdot8191=1,384,279$, whose set bits are justified by a proved Eratosthenes sieve or by a separately certified sound table. For each modulus let mask $D_j$ have bit $k-1$ set exactly when $jp+k$ is flagged prime. In increasing $j$, replace $B$ by $B\lor(A\land D_j)$ **before** replacing $A$ by $A\lor D_j$, starting with both zero. By induction $A$ records one hit and $B$ two distinct hits. Check that $B=2^{p-1}-1$ by $j=168$. Early stopping took 91,338 mask updates in total. A source-slice bounds proof, a set-bit primality theorem and coverage of every prime modulus make this a kernel-verifiable specification. Its Lean replay time is unmeasured. The finite input stops growing at $k=8191$, since larger shifts have no $k<p<8192$ branch.
5. **Stage the delivery.** Prove the uniform analytic and assembly lemmas first with Lemma 6 as an explicit hypothesis. A first fully checked specialization through **$K=50$** can reuse the existing generator and verifies every row above. Benchmark the shared-sieve proof on representative modulus blocks before scaling it. Discharging Lemma 6 once with the two-range checker gives Theorem 7 for every $k\ge1$, with no further certificates indexed by an unbounded shift. The new all-shift proof, compressed checker, and finite exception rows in this document are a mathematical blueprint with exact Python checks. The existing Lean theorems for shifts 1 and 2 remain the formal baseline.
