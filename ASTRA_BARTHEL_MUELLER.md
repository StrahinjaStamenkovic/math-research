# Barthel–Müller for exponents at least two

**Proposed result.** Every reduced class modulo an integer $q\ge 2$ contains a prime strictly between $X$ and $qX$ for every real $X\ge q^2$. The existing Lean bounds for two weighted sums in the same class give this for **all $q\ge 1024$** directly. For smaller moduli they give a computable tail. An exact sieve run covered the remainder with **69,308 prime witnesses across 338 moduli**, also covering nonintegral exponents. The explicit formula and character theory are already present.

## Statements and endpoints

**1. Integer and real targets.** Barthel–Müller, Conjecture 2, equation (1), takes **positive integers** $q\ge 2, 1\le a<q, t\ge 1$ with $\gcd(a,q)=1$, and asks for $q^t\le p<q^{t+1}$. Here we take $t\ge 2$. At integral $t\ge 2$ both endpoints are composite, so the open interval implies either half-open convention. Negative representatives of a class are allowed by using a unit in `ZMod q`. [Barthel–Müller, author manuscript, Conjecture 2](https://orbilu.uni.lu/bitstream/10993/53879/1/Primes_in_AP__MAA___Version_3_.pdf)

Koch’s Theorem 1 states existence for **integer** $q,t\ge 2$. For $q\ge 45000$ and **real** $t\ge 2$ it gives $\pi(q^{t+1};q,a)-\pi(q^t;q,a)>q^{(t+1)/2}$, counting $q^t<p\le q^{t+1}$. For $3\le q<45000$ it invokes Barthel–Müller’s integer-exponent computation and tail. Barthel–Müller’s own verified modulus range includes 45000. The real-exponent existence assertion at small moduli requires the coverage argument in Lemma 7 below. Koch explicitly describes Lean formalization as pending in the cited version. [Koch, Theorem 1 and Verification, 26 November 2026](https://zenodo.org/records/24560310/files/Barthel_Mueller.pdf)

The following Lean interfaces take `hGRH : Erdos985.DirichletLNonvanishingRightOfHalf` until final assembly.

```lean
-- Core. All interval arithmetic and all certificates use natural endpoints.
∀ (q n : ℕ) (a : ZMod q), 2 ≤ q → q^2 ≤ n → IsUnit a →
  ∃ p : ℕ, p.Prime ∧ n < p ∧ p < q*n ∧ (p : ZMod q) = a

-- Real-window wrapper. Coerce q and p to ℝ explicitly.
∀ (q : ℕ) (a : ZMod q) (X : ℝ), 2 ≤ q → (q : ℝ)^2 ≤ X → IsUnit a →
  ∃ p : ℕ, p.Prime ∧ X < (p : ℝ) ∧ (p : ℝ) < (q : ℝ)*X ∧ (p : ZMod q) = a

-- Direct version of the requested part of Conjecture 2.
∀ (q t a : ℕ), 2 ≤ q → 2 ≤ t → a.Coprime q →
  ∃ p : ℕ, p.Prime ∧ q^t ≤ p ∧ p < q^(t+1) ∧ Nat.ModEq q p a
```

Take $n=\lfloor X\rfloor _{+}$. Since $q^2$ is an integer, $n\ge q^2$, and $n<p$ implies $X<n+1\le p$. Also $p<qn\le qX$. For the real-exponent version substitute $X=(q:\mathbb R)^t$, use monotonicity in $t$ for base $q>1$, and `Real.rpow_add` to identify $qX$ with $q^{t+1}$. For the natural exponent version take $n=q^t$ directly. These arguments also give the requested $q^t<p\le q^{t+1}$.

## What the local analytic library proves

**2. General-modulus inputs already available.** Write $f=\varphi (q)$, $\omega =q.\mathrm{primeFactors.card}$, and $a$ for a unit of `ZMod q`. For a natural $u$ define

$$
T(u)=\sum_{m<u,\ m\equiv a\ (q)} \Lambda (m)(1-m/u),\qquad
 B(q,u)=(\sqrt u+2+3/u)\tfrac{2}{3}(\log q+5/3)+\log u+1.6 .
$$

Division in the analytic inequalities is real division. 

| Declaration | Usable statement or role |
|---|---|
| `Conjectures.Goldbach.GrhProgressionError` | Assuming every zero with $0<\Re s<1$ of every Dirichlet $L$-function has real part $1/2$, there is a single $C>0$ such that for all natural $q,a,X$, $q>0, a.\mathrm{Coprime}\ q, X\ge 2$, the absolute error $\lvert \psi (X;q,a)-X/f\rvert$ is at most $C\sqrt X\log^2(2qX)$. The actual sum is over `(Finset.range (X+1)).filter (fun k => k % q = a % q)`, including $X$. |
| `Goldbach.uniform_smoothed_dirichlet_estimate`, `GoldbachProgression.progressionBound_of_smoothedTwistedBound`, `GoldbachProgression.progressionBound_of_twistedBound` | The twisted smoothed estimate yields a sharp twisted estimate and character orthogonality yields the general progression discrepancy. The final theorem exports an existential constant. It supplies no numerical $Q_1$ on its own. |
| `Erdos985.Analytic.bach_principal_of_GRH` | The triangular unrestricted sum differs from $u/2$ by at most $\sqrt u/20+3$ for $u\ge 1$. |
| `Erdos985.Analytic.bach_nonprincipal_of_GRH`, `Ankeny.norm_bachSum_le` | The former packaged theorem takes a prime modulus. The latter already reassembles `explicit_formula`, `zeroSum_le` and the zero, gamma and logarithmic-derivative bounds for any primitive nonprincipal character of a positive conductor, with bound $B(N,u)$ for $u\ge 1$. |
| `BachSorenson.norm_bachSum_le_charBound` | For every positive modulus, every nonprincipal character, and $u\ge 144$, $\lVert\mathrm{bachSum}\ \chi \ u\rVert\le B(q,u)$. For the primitive character of conductor $d\mid q$, the discarded contributions lie over primes dividing $q$ but not $d$. Their estimate uses $\log d+\sum\log p\le \log q$. |
| `BachSorenson.classSum_orthogonality`, `BachSorenson.totient_mul_classSum_ge`, `FordLuca.totient_mul_classSum_le` | For $q>0$ (`[NeZero q]`), `IsUnit a`, $u\ge 144$, the lower and upper bounds are exactly $u/2-\sqrt u/20-3-\omega \log u-(f-1)B(q,u)\le  fT(u)\le u/2+\sqrt u/20+3+(f-1)B(q,u)$. All $f$ characters occur in the orthogonality identity. The loss $\omega \log u$ belongs only to the lower bound. |
| `BachSorenson.ppSum`, `FordLuca.ppSum_le_sqrt`, `FordLuca.charBound_le` | The unweighted sum of $\Lambda (m)$ over all nonprimes $m<u$ is at most $5.73\sqrt u$ for $u\ge 65536$. The character envelope replaces $\sqrt u+2+3/u$ by $\sqrt u+3$ for $u\ge 3$ and allows any upper bound on $\log q$. |

Source files include the [sharp ψ bound](./cubes/PrimeCubes/FanPollack/GrhProgressionError.lean), [primitive character bound](./cubes/PrimeCubes/Ankeny/Analytic.lean), [imprimitive reduction](./cubes/PrimeCubes/BachSorenson/Character.lean), [orthogonality and lower bound](./cubes/PrimeCubes/BachSorenson/Orthogonality.lean), [upper bound](./cubes/PrimeCubes/FordLuca/ClassSum.lean), [numerical envelopes](./cubes/PrimeCubes/FordLuca/Reduce.lean).

**Where the prime power and the square enter Ford–Luca.** `FordLuca.exact_progression_card_ge` subtracts the class $r\bmod p^{a+1}$ from $r\bmod p^a$ at the *same* endpoint. Its private `class_difference_upper` compares nested classes for general $m_1\mid m_2$. The exact theorem uses $p$ prime and $a\ge 1$ to obtain $\omega (p^a)=1$, unit conditions from $\gcd(r,p)=1$, and $1/\varphi (p^a)-1/\varphi (p^{a+1})=1/p^a$. The normalization $u=(Mh)^2, M=p^a$ gives $\sqrt u=Mh$ and converts the main term to $Mh^2/2$, so its `progressionLoss` has powers of $1/h$. The base class-sum and higher-prime-power estimates require neither restriction. The direct imports trace through Bach–Sorenson and Ankeny into Erdős 985. The separate Fan–Pollack sharp ψ theorem is unnecessary for this argument. [Exact count proof](./cubes/PrimeCubes/FordLuca/ProgressionCount.lean) · [Imports of its reduction](./cubes/PrimeCubes/FordLuca/Assembly.lean)

## An explicit lower bound for the open interval

**3. Two weighted sums isolate the interval.** Fix $q\ge 3, n>0$, put $Y=qn, Z=2n, c=2(1-1/q)$ and let $P$ be the set of primes $n<p<Y, p\equiv a\pmod q$. Then

$$
T(Y)-cT(Z)\le \mathrm{ppSum}(Y)+|P|\log Y. \tag{A}
$$

For $0\le m\le n$ the difference of the two weights is $(1-2/q)(m/n-1)\le 0$, including equality at $m=n$. For $n<m<Y$ the difference, extending the second weight by zero for $m\ge Z$, is at most 1. Multiply by $\Lambda (m)\ge 0$. A prime contributes at most $\log Y$, and the sum of the remaining contributions is bounded by the unrestricted `ppSum Y`. To formalize, extend both filtered sums to `range Y` using an indicator for $m<Z$, then apply `Finset.sum_le_sum`. Using `Finset.card` on the filtered `Finset.range Y` implements $|P|$ directly.

**4. Explicit interval estimate.** Assume $n\ge 32768$, so $Z,Y\ge 65536$. Write $L=\log q$ and set

$$
U=(3L/4+7)f+q/8,\qquad V=(3L/4+3/2)f.
$$

Under `Erdos985.DirichletLNonvanishingRightOfHalf`, the open-interval count satisfies (B).

$$
\boxed{\quad f|P|\log Y\ \ge\ \frac{(q-2)^2}{2q}n-U\sqrt{Y}-2V\sqrt{Z}.\quad} \tag{B}
$$

For $u\ge 65536$ put $s=\sqrt u\ge 256$. Using $\log2<7/10$ and $\log(s/256)\le s/256-1$ gives $\log u=16\log2+2\log(s/256)\le s/16$. Since $s\ge256$ one has $s/20+3\le s/16$. The character term satisfies

$$
B(q,u)/s\le (259/256)(2/3)(L+5/3)+1/16+1.6/256\le 3L/4+5/4 .
$$

The error at $Y$, including removal of all proper prime powers, is at most $U\sqrt Y$. Indeed $5/4+5.73\le 7$, $\omega \le q$ since the prime factors belong to `Finset.Icc 1 q`, and $(1+\omega )/16\le q/8$. The upper-bound error at $Z$ is at most $V\sqrt Z$, using $f\ge 1$. Apply the lower estimate at $Y$, subtract $c$ times the upper estimate at $Z$, subtract $f\,\mathrm{ppSum}(Y)$, and apply (A). The main term is $Y/2-cZ/2=n(q-2)^2/(2q)$. Use $c\le 2$ **only on the error**. Replacing $c$ by 2 in the main term loses the result at $q=3,4$.

**5. Uniform cutoff $Q_1=1024$.** Let $q\ge 1024, n\ge q^2, s=\sqrt q, w=\sqrt{n/q}\ge s\ge 32$. Divide (B) by $q\sqrt Y$. Using $f\le q$ and $2\sqrt{2/q}\le 1/8$ bounds the normalized error by

$$
K=(3L/4+7+1/8)+(3L/4+3/2)/8=(27/32)L+117/16.
$$

The normalized main term is $(1-2/q)^2 w/2 \ge 15w/32$. From $L=10\log2+2\log(s/32)\le 7+2(s/32-1)\le s/4$ obtain $K\le (27/128+117/512)w=(225/512)w<(15/32)w$. Thus (B) is strictly positive for the whole infinite range and $P$ is nonempty. The coefficient margin is $15/512$.

**6. Tail at any fixed small modulus.** For $3\le q<1024$, set $k=1+\lfloor\log_2 q\rfloor, r=\lceil \sqrt q\rceil $ and define the following natural numbers. All divisions in the pseudocode are Euclidean.

```text
f = totient(q)
u = q * (((21*k+280)*f + 5*q)*r + 3*(21*k+60)*f)
v = 20*(q-2)^2
H(q) = max(32768, (u div v + 1)^2)
```

For every $n\ge H(q)$, (B) gives a prime. Divide its right side by $\sqrt n$. It suffices that $\sqrt n>2q(U\sqrt q+2V\sqrt 2)/(q-2)^2$. The right side is at most $u/v$, by $L\le 7k/10, \sqrt q\le r, 2\sqrt2\le 3$. The integer $(u\mathbin{\mathrm{div}}v)+1$ is strictly larger than $u/v$, including when $v\mid u$. Implement $k=\mathrm{Nat.log}\ 2\ q+1$ and $r=\mathrm{Nat.sqrt}(q-1)+1$. Working entirely with naturals in the finite cutoff avoids a decision procedure for real logarithms. The same GRH estimate therefore handles arbitrarily large $t$ at each small $q$.

## Finite verification

**7. Coverage lemma for selected primes.** For each reduced representative $0\le a<q$, start at $b=q^2$. While $b<H(q)$, supply a prime $p\equiv a\pmod q$ with $b<p<qb$, and replace $b$ by $p$. For every integer $b\le n<p$ that prime satisfies $n<p<qb\le qn$. Induction on the list covers all $q^2\le n<H(q)$ when the final $b\ge H(q)$. Equality at $n=p$ passes to the next link or the analytic tail. If $q^2\ge H(q)$ the empty list suffices. The coverage proof uses only the checked inequalities between successive selected witnesses.

**8. Measured certificate size.** I ran the following deterministic reference search, with integer endpoints and an Eratosthenes sieve. It found a witness on every iteration. A second implementation enumerated coprime residues by gcd, evaluated the cutoff with exact rational arithmetic, and selected witnesses with SymPy primality tests. It reproduced the modulus, class, occurrence and distinct-prime counts and both reported maxima. For each $3\le q<1024$ with $q^2<H(q)$, loop over all $1\le a<q$ with $\gcd(a,q)=1$.

```text
b = q*q
while b < H(q):
    hi = min(q*b - 1, 2*H(q))
    p = hi - ((hi-a) mod q)
    while p > b and sieve[p] == composite: p = p-q
    assert p > b and p < q*b and p mod q == a and sieve[p] == prime
    record p
    b = p
```

| Quantity | Exact reference-run count |
|---|---:|
| Moduli requiring witnesses | 338, largest 733 |
| Reduced classes requiring a chain | 68,892 |
| Prime occurrences / distinct prime values | 69,308 / 32,830 |
| Largest $H$ among moduli needing witnesses | 543,169 at $q=733$ |
| Largest witness | 1,086,331 |
| Classes with 1, 2, 3, 4, 5, 6, 9 links respectively | 68,570 / 266 / 36 / 12 / 4 / 2 / 2 |

For comparison, the simpler integer-exponent enumeration requires $\sum \varphi (q)\#\{t\ge 2:q^t<H(q)\}=69,288$ residue/exponent slots with these same cutoffs, and its largest required exponent is 10. The chain calculation covers the continuum of real endpoints for 20 additional witness occurrences. Example tail cutoffs are $H(3)=84,100, H(4)=H(5)=32,768, H(257)=198,916$.

**9. The modulus two.** For $n\ge 4$, `Nat.exists_prime_lt_and_le_two_mul` in `Mathlib.NumberTheory.Bertrand` gives $n<p\le 2n$. The endpoint $2n$ is composite, and $p>2$ is odd, so $p$ belongs to the unique unit class modulo 2. This proves the same open-window theorem. [Mathlib statement in this checkout](./cubes/PrimeCubes/.lake/packages/mathlib/Mathlib/NumberTheory/Bertrand.lean)

## Quantitative clause in Koch

**10. The same estimates also give Koch’s prime count.** For $q\ge 45000, X\ge q^2$, put $n=\lfloor X\rfloor _{+}, Y=qn, s=\sqrt q\ge 200, w=\sqrt{n/q}\ge s$. The normalized estimate in Lemma 5 implies

$$
|P|\log Y\ge \sqrt Y\,(15w/32-K).
$$

Indeed its left side before loosening is $(f/q)|P|\log Y$. As $200<256$, $L=2\log200+2\log(s/200)\le (7/125)s$, by $\log2<7/10$ and $\log v\le v-1$. We also have $2\log Y=6L+4\log(w/s)\le 6L+w/50$. Thus

$$
K+2\log Y \le  \left[\tfrac{219}{32}\tfrac{7}{125}+\tfrac{117}{3200}+\tfrac{1}{50}\right]w < 15w/32 .
$$

It follows that $|P|>2\sqrt Y>\sqrt{qX}$, since $X<n+1\le 2n$. Every prime counted by $P$ lies in $(X,qX)$, which yields the published $>q^{(t+1)/2}$ for $X=q^t$. This optional corollary uses no further computation. Both targets follow directly from Dirichlet GRH via the weighted character sums.

## Lean implementation order and verification

| Stage | Dependency and implementation | Estimated handwritten Lean |
|---|---|---:|
| 1 | Define the open natural prime finset. Prove Lemma 3 by splitting the sum on $m\le n$, $m<Z$, primality and class membership. Import `FordLuca.Reduce`. | 80–150 lines |
| 2 | Prove Lemmas 4–5. First package the scalar bounds for $u\ge 65536$, then normalize by positive $q\sqrt Y$. Use `Real.log_two_lt_d9`, `Real.log_le_sub_one_of_pos`, positivity, `Real.sq_sqrt` and rational arithmetic. | 140–240 lines |
| 3 | Implement $H$ and prove Lemma 6 with integer square-root and binary-log inequalities. Keep `Nat.div` in the cutoff definition separate from real division in the estimate. | 70–130 lines |
| 4 | Prove Lemma 7 for lists. Make a reflected checker iterate every relevant modulus and residue, test `Nat.Coprime`, and require an explicit chain or the analytic cutoff. Deduplicate primes and reuse `Schemmel.LucasCert.prime_of_valid`. Validate blocks using kernel reduction and combine their coverage theorems. | 100–210 lines plus generated data |
| 5 | Combine Lemmas 5–9, handle `q=2`, cast to the real window, specialize both exponents, and discharge GRH. Add Lemma 10 if the quantitative theorem is wanted. | 55–110 lines, plus 40–90 for Lemma 10 |

Use the separate assembly import `Main` and the existing adapter `fun N _ χ s h₁ h₂ => LFunction_ne_zero_of_half_lt_re N χ s h₁ h₂`. The input is nonvanishing for $\Re s>1/2$ with the principal pole excluded. The weighted lemmas consume that input directly. Their proof does not require a fresh conversion to Fan–Pollack’s critical-strip formulation. The repository pins Lean 4.35.0 for PrimeCubes. [GRH predicate](./cubes/PrimeCubes/Erdos985/Statement.lean) · [compact GRH declaration](./cubes/grh-lean/grh-compact/src/Main.lean) · [assembly pattern in this checkout](./cubes/Assembly/FordLucaQ1Unconditional.lean) · [Lucas checker](./cubes/PrimeCubes/FordLuca/Schemmel/Lucas.lean)

**Risks and acceptance.** A finite-table proof must check all expected keys, including the decision to skip a modulus. Use canonical modulus/residue order, shard by modulus, and certify each distinct prime once. Large `Finset` expressions under kernel reduction can dominate runtime. At the supplied project rate of 100,000 rows in roughly 25 minutes, proportional scaling gives about 17 minutes for 69,308 occurrences before generation, elaboration and coverage overhead. The actual check requires measurement. For the analytic proof the sensitive steps are retaining $c$ on the main term, removing all nonprime powers, distinguishing `range Y` from `range (Y+1)`, and using $\lfloor X\rfloor <p$ to get the strict real lower endpoint. For delivery of an implementation, build both projects at their pinned revisions and run `#print axioms` on the conditional, finite and assembled theorems. This document contains the mathematical deductions and finite dry-run results. Lean elaboration, certificate generation and kernel checking remain implementation work. Priority would require a separate literature and repository check.
