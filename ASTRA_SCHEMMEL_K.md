# Singleton fibers of the Schemmel totient at even shifts

**Theorem 5.8 generalizes to every shift. Its hypothesis can actually hold at even shifts, including $k=78$, where both primes required in §7 exist.** The §7 forced-square theorem also generalizes. At $k=18,30$ its sequence stops after two primes, and both shifts have explicit singleton fibers. For $k=6$ the analytic argument below excludes every positive input with $5\mid\Phi_6(x)$. The unrestricted exclusion for $k=6,18,30$ remains unresolved by this blueprint.

Throughout, inputs and preimages are **positive integers**, $\Phi_k(1)=1$, and $k$ is a positive integer. Write $S(z)$ for the prime support of $z$, $m=\Phi_k(x)>0$, and
$$
 A_k(m)=\{k+d:d\mid m,\ d>0,\ k+d\text{ prime}\},\qquad
 H_k(x)\ \Longleftrightarrow\ \forall r\in A_k(m),\ r^2\mid x .
$$

## 1. The singleton criterion

**Lemma 1 (support and cancellation).** For every $k$, $H_k(x)$ implies $N_k(m)=1$.

*Proof.* If $\Phi_k(z)=m$, each $p\in S(z)$ exceeds $k$, since a smaller prime gives a zero factor. Also $p-k\mid m$. In particular $S(y)\subseteq A_k(m)\subseteq S(x)$ for every preimage $y$, and $a_p=v_p(x)\ge2$ for every $p\in S(x)$. Set $S=S(x),\,U=S(y),\,b_p=v_p(y)$. Cancel the positive product $\prod_{p\in U}(p-k)$ in the two factorizations to obtain
$$
 \prod_{p\in S}p^{a_p-1}\ \prod_{p\in S\setminus U}(p-k)
 =\prod_{p\in U}p^{b_p-1}.
$$
Any $p\in S\setminus U$ divides the left and cannot divide the right. Thus $U=S$. Unique factorization gives $a_p=b_p$ for every $p$, hence $x=y$. Empty support is included. In Lean, prove uniqueness as an $\exists!$ on positive inputs before introducing a fiber cardinality. ∎

In Theorem 6.2 of Subbarao–Yip, the singleton has the form $x=q^2p$ with $k=q-1$ and $p\ne q$. The prime $p$ itself witnesses failure of $H_k$. In their Example 6.3, $53-46=7\mid329$ and $53^2\nmid47^2\cdot53$. At the **same shift**, $x=47^2$ satisfies $H_{46}$ by Lemma 2. [1989 paper, §§5–7](https://www.math.ualberta.ca/subbarao/documents/Subbarao_Yip1989.pdf#page=11)

**Lemma 2 (counterexamples to the proposed exclusion).** If $k+1$ is composite, take $x=m=1$. Its candidate set is empty. This includes $k=8$ and every $k=6j+2,\ j\ge1$. If $u=k+1$ is prime and $2k+1$ is composite, take $x=u^2,\ m=u$. The only divisors to test are $1,u$, giving $A_k(m)=\{u\}$. This includes $k=4,\ x=25$ and $k=10,\ x=121$.

Even the two-prime §7 family fails uniformly. At $k=78$, put $u=79,\ v=157,\ x=(uv)^2=153834409,\ m=u^2v=979837$. The six divisors $1,u,v,u^2,uv,u^2v$ give the primes $79,157$ and respectively the four composites
$$
 235=5\cdot47,\quad6319=71\cdot89,\quad
 12481=7\cdot1783,\quad979915=5\cdot195983 .
$$
Thus $H_{78}(x)$ and Lemma 1 gives the singleton. This refutes a universal exclusion inside the family. The 1989 paper only suggests that *some* even shifts might have no singletons.

## 2. What can be forced from a singleton

**Lemma 3 (exchange of prime factors).** Suppose $q>k$ is prime, $d=q-k$ is squarefree, and $s^2\mid x$ for each prime $s\mid d$. If $x$ is the unique preimage of $m$, then $q^2\mid x$.

*Proof.* Every $s\mid d$ differs from $q$, and $d\mid x$. Removing one copy of each $s$ preserves its support and divides the totient by $d$. Adding one copy to a number already containing each $s$ multiplies its totient by $d$. Both assertions follow from the prime-power formula. If $v_q(x)=0$, then $y=q(x/d)$ has totient $(q-k)m/d=m$. If $v_q(x)=1$, then $y=d(x/q)$ has totient $d\,m/(q-k)=m$. The $q$-exponent changes in each case. This also proves the base case $d=1$. ∎

**Theorem 4 (§7, finite-prefix form).** Let $k$ be even, $k>2$, with primes $q_1=k+1,\ q_2=2k+1$. After $q_n$, $n\ge2$, take the least prime $q>q_n$ satisfying $q-k\mid\prod_{i=1}^nq_i$, if it exists. For every **defined** term and every singleton preimage $x$, $q_i^2\mid x$. In fact the squared prefix product divides $x$.

*Proof.* Apply Lemma 3 with $d=1$, then $d=q_1$. At each subsequent step $d$ divides a product of distinct previously forced primes and hence is squarefree. Apply Lemma 3 again and combine pairwise coprime squares. Minimality specifies the published sequence and plays no role in the divisibility proof. An infinite sequence rules out every positive singleton, since $x$ has finite support. The zero fiber also has multiple preimages, for example $2,4$. A Lean prefix can be any strictly increasing finite list satisfying the divisibility rule, avoiding a total successor with a fictitious default prime. [Subbarao–Yip, §7, p. 939](https://www.math.ualberta.ca/subbarao/documents/Subbarao_Yip1989.pdf#page=12)

**Example 5 (two of the proposed test shifts).** At $k=18,30$, write $u=k+1,\ v=2k+1$. In each row the four displayed candidates together with $u,v$ exhaust $A_k(u^2v)$ before the primality filter.

| $k$ | $u,v$ | $k+v$ | $k+uv$ | $w=k+u^2$ | $k+u^2v$ | $(x,m)=((uv)^2,u^2v)$ |
|---|---|---|---|---|---|---|
| 18 | 19, 37 | $5\cdot11$ | $7\cdot103$ | 379 prime | $5\cdot2675$ | (494209, 13357) |
| 30 | 31, 61 | $7\cdot13$ | $17\cdot113$ | 991 prime | $89\cdot659$ | (3575881, 58621) |

The squarefree rule stops at $u,v$ since $k+v,k+uv$ are composite. For any preimage of $u^2v$, only $u,v,w$ can occur. Their shifts are $1,u,u^2$, respectively. Only the prime-power contribution from $v$ can supply the single factor $v$, so $v_v(y)=2$. Cancelling $\Phi_k(v^2)=vu$ leaves $u$. This excludes $w$ and forces $v_u(y)=2$. Thus each fiber is a singleton. Each $x$ fails $H_k$ at $w$. In particular, eliminating $H_k$ at either shift would still be compatible with its explicit singleton.

## 3. The small-prime obstruction and an exact alternative

**Lemma 6 (closure equivalent to the unrestricted question).** For a finite set $S$ of primes $>k$ set $X(S)=\prod_{s\in S}s^2,\ M(S)=\prod_{s\in S}s(s-k)$. Start at $S_0=\varnothing$ and put $S_{i+1}=S_i\cup A_k(M(S_i))$. Then a positive input satisfying $H_k$ exists **if and only if** this sequence stabilizes.

*Proof.* A fixed point gives $H_k(X(S_i))$ directly. Conversely, if $H_k(x)$, induction gives $X(S_i)\mid x$, since $M(S_i)=\Phi_k(X(S_i))\mid m$ by the prime-power formula. All new candidates must therefore have their squares in $x$. A strictly increasing chain of subsets of $S(x)$ has at most $|S(x)|$ strict steps. ∎

Every prime of $M(S_i)$ is $1\bmod k$ for $k\ge2$. Inductively every divisor $d$ of the old product is $1\bmod k$, an admitted prime $q=k+d$ is $1\bmod k$, and the prime factors of its shift $d$ already belonged to the old support. In particular no prime $\ell\le k$ ever enters these products. The first rounds at $k=6$ give $\{7\}$, then $\{7,13\}$, then add $19,97,643$ from $M=637$. At $k=18,30$, the third round adds respectively $379,991$. Finite growth proves divisibility requirements. Proving growth in *every* round would prove the unrestricted exclusion.

**Lemma 7 (descent with small primes included).** For even $k$, every nonzero $m$ is coprime to $k$ and odd. Indeed $s>k$ prime implies $\gcd(s,k)=\gcd(s-k,k)=1$. Define
$$
 D_k=\prod_{\ell\le k,\ \ell\ {\rm prime},\ \ell\nmid k}\ell .
$$
Assume $H_k(x)$. Let $Y=p^e$ be the least prime power coprime to $k$ that fails to divide $m$, with $e\ge1$. Existence follows by taking a sufficiently high power of any prime not dividing $k$. Every positive $d<Y$ coprime to $k$ divides $m$, by combining its coprime prime-power parts.

* If $p>k$, then $p-k\mid m$, so $p^2\mid x$ and $p\mid m$. Thus $e\ge2$.
* If $p\le k$ and $e=1$, the rule has no implication at $p$. This is an actual obstruction, already at $k=4,x=25,m=5,Y=3$. Lemma 6 explains why even the iteration for $k=6$ can never force $5\mid m$. The side condition $D_k\mid m$ eliminates precisely this exponent-one obstruction.
* Write $a=e-1\ge1$. For $p>k$, one prime $q>k$ with $p^a\mid q-k$ and $q-k\mid m$ suffices. Indeed $q>p$, and $p^2q^2\mid x$ yields $p(q-k)\mid m$. For $p\le k$, use **two distinct** such primes $q_1,q_2$. Their squares divide $x$, so $(q_1-k)(q_2-k)\mid m$ and $p^{2a}\mid m$, contradicting $e=a+1\le2a$. This multiplication uses separate prime-power factors of $x$.

To certify $q-k\mid m$, define $F_k(s)=s$ for primes $s\le k$. For a prime $s>k$, factor $s-k$ and take the maximum of $1$, each exact part $r^j$ with $j\ge2$, and $F_k(r)$ for the parts with $j=1$. Then $F_k(s)\le s$, and $F_k(s)<Y$ implies $s-k\mid m$ for $s>k$. Induct on $s$. A proper power or a small simple leaf divides $m$ by minimality. A large simple child $r$ has $r-k\mid m$ by induction, so $r^2\mid x$ and $r\mid m$. Combine the distinct parts. In the finite range there is a shortcut. Given $q=c p^a+k$ prime, $1\le c<Y,\ p\nmid c$, the factors $c,p^a$ divide $m$ directly and are coprime. Here $\gcd(c,k)=1$ follows from $q>k$.

## 4. An effective analytic range for the restricted theorem

**Lemma 8 (inverse-square chain bound).** Let $t$ be the least prime not dividing the even integer $k$. Consider bad primes $s\le T$ with $F_k(s)\ge Y>k$, where $Y\ge t$. Roots have a proper prime-power part $\ge Y$ in $s-k$. Then
$$
 \sum_{\rm bad}s^{-2}\ \le C_t\sum_{\rm roots}s^{-2},\qquad
 C_t=\frac{t-1}{1-(t-1)(t+2)/(2t^2)}<2t .
$$
For $t=3,5,7$ the constants are $9/2,100/11,147/11$, respectively.

*Proof.* Choose one bad simple child at every nonroot. Every bad vertex is $>t$, because it exceeds $k$ and $F_k(s)\le\max(1,s-k)$ there. A reverse edge has the form $r=cs+k$ with $c$ odd and coprime to $k$. If $c>1$, then $c\ge t$, and the total child weight over these edges from $s$ is at most $s^{-2}S$, where
$$
 S\le\sum_{j\ge0}(t+2j)^{-2}\le t^{-2}+(2t)^{-1}.
$$
For a finite-sum proof bound each term $j\ge1$ by $(1/(t+2j-2)-1/(t+2j))/2$. Unit edges give a single arithmetic progression. Among $t$ consecutive terms one is divisible by $t$, so a block has at most $t-1$ vertices, including its start. The exceptional run $5,11,17,23,29$ at $k=6$ starts at $t$, which the strict vertex bound excludes. Partition the chosen finite forest into unit blocks starting at a root or at the end of a nonunit edge. If $B,R$ are total bad and root weights, $B\le(t-1)(R+SB)$; rearranging proves the claim. ∎

**Lemma 9 (two good primes in the large range).** Use the same Dirichlet $L$-function nonvanishing input as the project's assembly theorem. Write $M=p^a,\ Y=pM,\ b=\lfloor\log_2 M\rfloor,\ h=8b,\ X=(Mh)^2,\ T=Mh^2,\ L=\log X$. Require $p\nmid k,\ a\ge1,\ M>k,\ b\ge15$. There are at least two distinct primes $q<X$ with $p^a\parallel q-k,\ q>k,\ F_k(q)<Y$ if either
$$
 p\ge64b^2,\qquad\text{or}\qquad
 (432b)^2\le pM\ \ \text{and}\ \ (108160\,t\,b^3)^2\le p^3M .
$$

*Proof.* Apply $\mathrm{exact\_progression\_card\_ge}$ with residue $k<M$ and logarithmic modulus bound $2\log M$. Then $X\ge65536$ and the prime count multiplied by $L$ is at least $T(1/2-0.33)$. The elementary estimates in $\mathrm{shifted\_analytic\_bounds}$ preceding its chain estimate give, for every $b\ge15$, the inequalities $L\le2.2b$ and the two terms of progressionLoss are at most $0.32,0.01$. The exact-divisibility filter excludes every $q\le k$ using truncated subtraction.

In the first case $q-k=cM,\ p\nmid c,\ c<T=Mh^2\le Y$. Every exact part of $c$ is $<Y$. A simple child has $F_k(r)\le r$, and the part from $p^a$ also lies below $Y$.

In the second case, put $E=12/\sqrt Y$. The number of bad progression primes is at most
$$
 T\big(E+T(2C_t/Y)E\big).
$$
For details, a root $q$ has a proper prime-power divisor $d\ge Y$ of $q-k$. Its base differs from $p$ by exactness. Thus $dM\mid q-k$ costs at most $T/d$ candidates. The sum of $1/d$ over these prime powers is at most $E$ by the project's $\mathrm{PP\_sum\_inv\_le}$ and $\mathrm{EY\_le}$. At a nonroot, a bad simple child $r\ne p$ gives the same bound $T/r$. For these $r\le T$, use $1/r\le T/r^2$ and Lemma 8. The root weight is at most $2E/Y$, by grouping $s=k+jd$, using $\sum_{j\ge1}j^{-2}\le2$, and using $1/d^2\le1/(Yd)$. This is the argument of $\mathrm{BadCount.lean}$ with its factor 9 replaced by $2C_t$. Here $Y>k$ and $Y\ge t$, since $t\le k+1$ by any prime factor of $k+1$.

After multiplication by $L/T$ the bad contribution is at most
$$
 \frac{27b}{\sqrt{pM}}+\frac{6760t\,b^3}{\sqrt{p^3 M}}\le\frac1{16}+\frac1{16}.
$$
In either case the good count times $L$ is at least $(1/2-0.33-1/8)T=0.045T>L$. Therefore the integral good count is at least two. ∎

**Lemma 10 (finite certificate domain).** For general even $k$, choose $B_k$ as the least even $B\ge16$ with $2^B>k$ and $8(27+6760t)B^3\le2^{B/2}$. This is a terminating integer definition, since $2^{b/2}/b^3$ increases by a factor at least $\sqrt2(16/17)^3>1$ for $b\ge16$. For $b\ge B_k$ the last analytic loss display is at most $1/8$ directly, by replacing both square roots by $\sqrt M\ge2^{b/2}$. Use this additional large-range branch even if the two separate tests of Lemma 9 fail.

The residual domain consists of primes $p\nmid k$ and exponents $a\ge1$ with $b<B_k$ for which either $M\le k$, or $b<15$, or both alternatives of Lemma 9 fail. Loop over $p\le\max(k,32768,64B_k^2)$ and $a$ with $p^a<2^{B_k}$. Use one witness per pair for $p>k$, two for $p\le k$. This is a finite test for the **$D_k\mid m$ theorem**. No finite list of these positive-exponent pairs addresses a missing small prime of exponent one.

**Finite check for the six requested shifts.** The common cutoff $B=80$ satisfies Lemma 10 for every shift below. Since $b\le79$, the omitted primes $p\ge400000$ satisfy the cofactor test. For each required pair search odd $1\le c<\min(pM,4096)$ in increasing order, skip $p\mid c$, and accept $q=k+cM$ if the existing Lucas generator returns a certificate. Keep the first one or two as prescribed. I ran this search in memory using the project's sieve and recursive Lucas certificates. It covered every pair. The numbers are a reproducible finite proof recipe. Lean replay of these new rows is pending.

| $k$ | $D_k$ in factored form | pairs | accepted witnesses | largest accepted $c$ |
|---|---|---:|---:|---:|
| 4 | 3 | 5249 | 5292 | 199 |
| 6 | 5 | 5567 | 5596 | 247 |
| 8 | $3\cdot5\cdot7$ | 5249 | 5342 | 209 |
| 10 | $3\cdot7$ | 5221 | 5286 | 199 |
| 18 | $5\cdot7\cdot11\cdot13\cdot17$ | 5567 | 5668 | 197 |
| 30 | $7\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29$ | 5777 | 5889 | 169 |

For an independent check of the most useful row, sort by ascending $p,a,c$ and hash ASCII lines of the form `p,a,c\n`, with decimal integers and a single LF. At $k=6$ the SHA-256 is `48838d91440d8280a540599784fe663fc6e405d42f8b5f57ed1c0ec3a819c1ed`. All six runs returned certificates with $q<2^{80}$.

**Corollary 11.** For each listed shift, every $x>0$ with $0<\Phi_k(x)$ and $D_k\mid\Phi_k(x)$ admits a prime $r>k$ with $r-k\mid\Phi_k(x)$ and $r^2\nmid x$, on the project's analytic input. Lemmas 7–10 exhaust the least missing power. At $k=6$, any input satisfying $H_6$ must have $5\nmid\Phi_6(x)$. For a formalization, prioritize Lemmas 1–6 and the $k=6$ corollary. For the remaining $5\nmid m$ case, Lemma 6 gives a precise infinitude target. Counting primes in the unrestricted progression permits the small leaves that obstruct the descent. The counterexamples settle the all-even and the whole §7-family formulations.

## 5. Prior art through 5 December 2026

1. Subbarao–Yip (1989), pp. 935–939, contains the $k=2$ sufficient condition, the example at 46, and the general forced-sequence statement in §7. In the 1991 paper, Conjecture 2.1 concerns prescribed multiplicity $n>1$. Remark 2.2 (p. 402) explicitly discusses extending Carmichael’s conjecture to some even shifts and points to references [6] and [7], the 1989 paper and Yip’s 1989 Alberta thesis. Theorem 3.1 assumes Schinzel’s Hypothesis H and has odd shift $k=p_0^\alpha-2\ge3$. Remark 3.3 attributes infinitely many singleton values for every odd $k>1$ to the same two references. Reference [7] on p. 404 confirms the thesis title, *On Carmichael Type Problems for the Schemmel Totients and Some Related Questions*. Its full text remains unexamined. The authors’ publication list and targeted title searches did not identify a separate joint paper resolving §7. [1989 paper](https://www.math.ualberta.ca/subbarao/documents/Subbarao_Yip1989.pdf) · [1991 paper, pp. 402–404](https://doi.org/10.4153/CMB-1991-064-3) · [Subbarao’s publication list](https://www.math.ualberta.ca/~subbarao/publications.html)
2. Tony Newton’s October 2026 Zenodo preprint overlaps in three specific places. The proof of Theorem 6.1 (pp. 5–6) enumerates the whole fiber above a prime $u=k+1$. If $2k+1$ is composite, the only preimage is $u^2$. Thus the prime-$u$ singleton family in Lemma 2, including $k=4,10,46$, already follows explicitly there. Lemma 7.2 (p. 6) gives the least-prime-not-dividing-$k$ bound for runs of primes spaced by $k$, the unit-edge step in Lemma 8. The inverse-square estimate here additionally sums the nonunit edges. Theorem 8.1 (pp. 7–8) gives all preimages greater than 1. For a nonempty candidate support $U\subseteq A_k(m)$ and $B_U=\prod_{p\in U}(p-k)$, test $B_U\mid m$ and $S(m/B_U)\subseteq U$, using $S(z)$ for prime support. The unique preimage with that support is $(m/B_U)\prod_{p\in U}p$. Include the empty support for $x=1,m=1$ under the present convention. Theorem 8.2 gives the exchange $\Phi_k(q^{a+1})=\Phi_k(q(q^a+k))$ when $q>k$ and $q^a+k$ are both prime. Table 1 (p. 9) includes $k=18,30$ and records maximum inputs at each tabulated iteration depth. Those numbers do not give the multiplicities in Example 5. [Newton, §§6–9](https://zenodo.org/records/23618242)

   The 2025 polynomial-pattern totient preprint concerns local counting formulas. Defant’s arXiv papers concern omitted values, sparsely totient numbers, and iteration. Searches of arXiv and Zenodo for Schemmel totients found no independent proof of the restricted exclusion in Corollary 11. [2025 polynomial-pattern paper](https://zenodo.org/records/17032251) · [Defant on nontotients](https://arxiv.org/abs/1412.3089) · [sparsely totient numbers](https://arxiv.org/abs/1412.3080) · [iterates](https://arxiv.org/abs/1506.05426)

3. OEIS A110358 gives the shift-two forced sequence and lists infinitude as conjectural. For the named GitHub repository I checked the complete recursive path listing and the contents index at commit `f80374b50ee926c3324ab5b2e51ea6b87f142292` for “Schemmel” and “Subbarao”, plus the issue search for “Schemmel”. These searches found no matching entry. The workspace’s shift-two result is explicitly about Theorem 5.8, with 7,025 finite witnesses for residue 2. [OEIS A110358](https://oeis.org/A110358) · [GitHub contents at the inspected revision](https://github.com/1337isnot1337/solved-conjectures/blob/f80374b50ee926c3324ab5b2e51ea6b87f142292/CONTENTS.md) · [workspace theorem](./cubes/Assembly/SchemmelUnconditional.lean)

## Implementation plan for Lean

1. Parameterize the prime-power product, multiplicativity, divisor monotonicity, positivity, and support lemmas from [Totient.lean](./cubes/PrimeCubes/FordLuca/Schemmel/Totient.lean). Prove Lemma 1 and check the divisor lists in Lemma 2 and Example 5.
2. Prove the one-copy exponent changes and Lemma 3. Lift to arbitrary finite forced prefixes, then specialize to §7. Adapt the inductive definition in [Forced.lean](./cubes/PrimeCubes/FordLuca/Schemmel/Forced.lean). Implement Lemma 6 independently using finite divisor sets.
3. Generalize [Tree.lean](./cubes/PrimeCubes/FordLuca/Schemmel/Tree.lean) with small simple leaves and prove Lemma 7, including the two-witness branch. Reuse `FordLuca.dvd_of_parts`.
4. Generalize [Chain.lean](./cubes/PrimeCubes/FordLuca/Schemmel/Chain.lean) by the unit-block argument, then [BadCount.lean](./cubes/PrimeCubes/FordLuca/Schemmel/BadCount.lean). Reuse [ProgressionCount.lean](./cubes/PrimeCubes/FordLuca/ProgressionCount.lean) unchanged and extract the $0.33$ and $2.2b$ estimates from [Numerics.lean](./cubes/PrimeCubes/FordLuca/Schemmel/Numerics.lean).
5. Generate the $k=6$ table first, retain certificate distinctness for $p=5$, and verify pair coverage in both directions against the integer tests. Reuse [Lucas.lean](./cubes/PrimeCubes/FordLuca/Schemmel/Lucas.lean) and the block-check pattern in [Finite.lean](./cubes/PrimeCubes/FordLuca/Schemmel/Finite.lean). Assemble Corollary 11 with the same nonvanishing theorem as [the shift-two assembly](./cubes/Assembly/SchemmelUnconditional.lean).
