# The remaining case for the sixth Schemmel totient

**Partial result.** Every positive singleton image $m=\Phi_6(x)$ must satisfy

$$7^{5479}\,13^{3929}\,19^{3824}\mid m,\qquad x>10^{339926}.$$

This gives an unconditional exclusion in the $5\nmid m$ branch whenever any one of the three valuations is too small. For the Theorem 5.8 square condition there is a further exclusion when $1\le v_{11}(m)\le1634$, irrespective of the first three valuations. These are finite computations with independent trial-division checks. The case of unrestricted valuations and Yip’s infinitude conjecture remain open here.

## The singleton criterion and the role of 5

Write $m=\Phi_6(x)>0$, and let $H(x)$ mean that every prime $r>6$ with $r-6\mid m$ satisfies $r^2\mid x$. The paper's Theorem 5.8 states its sufficient condition at shift 2. The repository proves the implication from $H(x)$ to a singleton at shift 6. A proof that $H(x)$ fails leaves the possibility of a singleton with a different explanation. [Subbarao–Yip, Theorem 5.8](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Yip1989.pdf#page=9) · [General shift theorem](./cubes/Assembly/SchemmelShift.lean)

In `condition_fails_of_witnesses`, assume $H(x)$ and take $P=p^e$ least among the prime powers coprime to 6 which fail to divide $m$. Every smaller positive integer coprime to 6 divides $m$, by combining its exact prime-power parts. If $e=1$ and $p\ge7$, this gives $p-6\mid m$, hence $p^2\mid x$ and $p\mid\Phi_6(p^2)\mid m$. The only other possible base is 5. The Lean proof invokes `h5` precisely in this branch of `he2`. If $5\nmid m$, then $P=5$ for every such input, so $a=e-1=0$. The GRH exact progression count and the finite Lucas table (8,386 pairs) furnish the two branches of the witness theorem. Both require $a\ge1$. Even two witnesses with $5^0\mid q-6$ supply no factor of 5. The unit-run bound $100/11$ uses that five terms spaced by 6 meet every residue modulo 5. It is valid independently of $m$. [Descent](./cubes/PrimeCubes/FordLuca/Schemmel6/Totient.lean) · [Chain estimate](./cubes/PrimeCubes/FordLuca/Schemmel6/Chain.lean) · [Witness ranges](./cubes/PrimeCubes/FordLuca/Schemmel6/Main.lean)

## Restrictions on a putative singleton

For $x>0$ the prime-power formula gives the following equivalence, including the empty product at $x=1$.

$$m>0,\quad 5\nmid m\quad\Longleftrightarrow\quad
  \text{every prime }p\mid x\text{ exceeds }6\text{ and }p\bmod5\in\{2,3,4\}.$$

Indeed $p=2,3,5$ gives a zero factor at every positive exponent. For $p>6$, the factor $p^{a-1}$ is a unit modulo 5, and $p-6$ vanishes modulo 5 exactly when $p\equiv1\bmod5$. Even one copy of such a prime is excluded. Under $H(x)$ every prime dividing $x$ must in addition occur at least twice, since its shift divides $m$. Also $7^2\mid x$ since $7-6=1$, hence $7\mid m$. Thus excluding $H$ throughout the branch $7\mid m$, $5\nmid m$ would settle the whole remaining case.

**Why forcing a prime $r\equiv1\bmod5$ cannot be the next step.** Every divisor $d\mid m$ is a unit modulo 5, so $r=6+d$ cannot have that residue. Adjoining such an $r$ to the forced squares contributes $r(r-6)=rd$, which is again a unit modulo 5. The obstruction persists under iteration. Changing the unit-run modulus to 7 or 11 only changes a chain-length bound. Discarding the base 5 from the least-power search also loses the inference $p-6\mid m$. Already $p=11$ has $p-6=5$, and even an allowed input prime such as 17 has shift 11, a prime that cannot divide $x$ in this branch.

**For every bound $B$ there exists a positive $x_B$ whose image is positive and coprime to 5 and which satisfies the square condition for every prime $6<r\le B$.** Start with $S=\varnothing$, put $M(S)=\prod_{s\in S}s(s-6)$ and adjoin all primes $6<r\le B$ such that $r-6\mid M(S)$. The preceding invariant keeps $M(S)$ coprime to 5, and the bounded set stabilizes in finitely many steps. Take $x_B=\prod_{s\in S}s^2$. For $B\ge7$ this construction already has $7\mid\Phi_6(x_B)$. It can even start with $S=\{17\}$ to impose $11\mid\Phi_6(x_B)$ as well. Thus no fixed finite list of candidate primes can witness failure for all these inputs. A witness bound depending on $x$ remains possible.

## What the forced primes imply at 7, 13, 19 and 11

Yip’s recurrence starts at 7 and admits a prime $q$ when $q-6$ is a squarefree product of earlier terms, including the empty product at 7. In a singleton preimage every admitted $q$ satisfies $q^2\mid x$. To see the induction, put $d=q-6$. If $q\nmid x$, replacing $x$ by $qx/d$ preserves the image. If $q$ occurs once, replacing $x$ by $dx/q$ also preserves it. The changes of exponent at primes dividing $d$ preserve their presence because their squares already divide $x$. Both alternatives change the exponent at $q$. [Yip, Theorem 2.4.7 and Corollary 2.4.8, pp. 27–28](https://ualberta.scholaris.ca/bitstreams/20da3a77-0811-4d40-a457-0a57ea8b399a/download#page=37)

For the terms $Q$ through $10^{12}$, set $D=\prod_{q\in Q}q^2$ and $L=\Phi_6(D)=\prod_{q\in Q}q(q-6)$. Thus $D\mid x$ and $L\mid m$. The latter follows prime by prime from $D\mid x$. Each shift is squarefree, so for $p\in Q$ its valuation in $L$ is $1+\#\{q\in Q:p\mid q-6\}$. The enumeration gave

| Cutoff | Terms | Last term | $v_7(L)$ | $v_{13}(L)$ | $v_{19}(L)$ | Decimal digits of $D$ |
|---:|---:|---:|---:|---:|---:|---:|
| $10^7$ | 179 | 9,959,797 | 75 | 45 | 46 | 2,053 |
| $10^{12}$ | 15,630 | 999,909,066,433 | 5,479 | 3,929 | 3,824 | 339,927 |

**An independent test at 11.** Suppose $H(x)$ and $11\mid m$. Since $H(x)$ implies a singleton, every $q\in Q$ divides $m$. All terms satisfy $q\equiv1\bmod6$ by induction, hence are coprime to 11. For $c\in\{1\}\cup Q$, therefore, $11c\mid m$. Whenever $r=6+11c$ is prime, $H(x)$ forces $r^2\mid x$. Each such prime contributes a separate factor of 11 to $m$. There are exactly **1,635** of them, starting with $17,83,149$, with largest $10,943,184,085,829$. This proves the exclusion in the opening paragraph. The same deduction from $11\mid m$ for an arbitrary singleton would require a separate argument.

**Reproducing the finite certificate.** For $B=10^{12}$ first scan primes $q\le\sqrt B$ in order, accepting $q>6$ when the factorization of $q-6$ is squarefree and supported on previously accepted primes. This gives 75 small primes. Form the sorted set $T$ of all their squarefree products up to $B-6$, including 1 (38,734 products). Seed a queue with all primes $6+d>\sqrt B$ for $d\in T$. For each large prime $s$ dequeued, enqueue each new prime $6+sd\le B$ with $d\in T$. This exhausts the recurrence because any product below $B$ contains at most one factor above $\sqrt B$. The 300th term, $36,480,253$, agrees with the last entry in Yip’s Appendix II. The SHA-256 of the 15,630 increasing decimal primes, each followed by a single LF, is **be8ff3b286ec57ea84c03d63e8474df2d1e2a69118843eeff92946ced74d0cab**. A separate trial-division pass verified primality and the squarefree earlier-factor condition on every row, and a second sieve checked every $6+11c$. For Lean, replaying these row conditions is sufficient for the divisibility bounds. Exhaustiveness is only needed to identify the full prefix. [Yip, Appendix II, p. 99](https://ualberta.scholaris.ca/bitstreams/20da3a77-0811-4d40-a457-0a57ea8b399a/download#page=109) · [Repository primality routine](./cubes/PrimeCubes/FordLuca/Schemmel/even_shift_singletons.py)

## Frequency and complete small fibers

The denominator counts $1\le x\le X$ coprime to 30. For the numerator, sieve out additionally every multiple of each prime $p\equiv1\bmod5$. Both counts include $x=1$.

| $X$ | $\Phi_6(x)>0$ | $\Phi_6(x)>0$ and $5\nmid\Phi_6(x)$ | Share |
|---:|---:|---:|---:|
| 1,000 | 266 | 185 | 69.55% |
| 10,000 | 2,666 | 1,734 | 65.04% |
| 100,000 | 26,666 | 16,490 | 61.84% |
| 1,000,000 | 266,666 | 157,899 | 59.21% |
| 10,000,000 | 2,666,666 | 1,522,171 | 57.08% |

The limiting share is zero. For any finite set $E$ of primes $1\bmod5$, the Chinese remainder theorem bounds the upper relative density by $\prod_{p\in E}(1-1/p)$. The reciprocal sum in that progression diverges, so these products tend to zero. [Dirichlet’s theorem in reciprocal-sum form, §18.4](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec18.pdf#page=7)

Separately, I enumerated **complete fibers by output** for $1\le m\le10^6$, $5\nmid m$. Exactly **107,726** such values were attained, **73,365** had exactly two preimages, and **none** had one. For example the full fibers at 7 and 49 are $\{13,49,91\}$ and $\{343,637\}$, respectively. Starting at the empty product, append allowed primes in strictly increasing order and try every exponent $a\ge1$ for which multiplying the current output by $p^{a-1}(p-6)$ stays within the cap. The factor 1 at $p=7,a=1$ is included. Every remaining factor is at least 1, so pruning is exact even for preimages above $10^6$. An independent count multiplying the prime-power contributions for each allowed prime reproduced all three totals. The repository’s divisor-based routine reproduced both example fibers. [Support enumeration](./cubes/PrimeCubes/FordLuca/Schemmel/even_shift_singletons.py)

## Consequences and open questions

Remove the bound $B$ from the closure construction and start with the empty set. A finite fixed point gives an actual $H(x)$ example with $5\nmid m$. Conversely, if *any* $H(x)$ exists with positive image, every stage’s squared prime product divides that $x$ by induction and totient divisibility, so the increasing sets stabilize. Thus the remaining case is exactly the question of unbounded growth of this closure. The full closure can use repeated prime factors in a shift (already $643-6=7^2\cdot13$), while Yip’s sequence requires squarefree shifts. Infinitude of the latter would exclude **all singletons**, by Yip’s theorem. Infinitude of the former suffices to exclude $H$. The exact progression estimate counts primes with a prescribed exact prime power in $q-6$. To prove growth here one would still have to control **all** the other factors of $q-6$ so their product divides the available $M(S)$. The count and chain estimate currently give no such guarantee for a 5-free stage. [Closure lemma](./ASTRA_SCHEMMEL_K.md) · [Exact progression count](./cubes/PrimeCubes/FordLuca/ProgressionCount.lean) · [Shift-36 valuation argument](./ASTRA_SCHEMMEL_NEXT.md)

Historical sources are M. V. Subbarao and L. W. Yip, *Carmichael’s conjecture and some analogues* (1989), Theorem 5.8 and §7, and Lee-Wah Yip, *On Carmichael type problems for the Schemmel totients and some related questions* (University of Alberta PhD thesis, 1989), recurrence (2.4.5), Theorem 2.4.7 and Conjecture 5.8.1, which states $\ell_2=\ell_6=\infty$. [Subbarao–Yip, §7](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Yip1989.pdf#page=12) · [Yip, p. 82](https://ualberta.scholaris.ca/bitstreams/20da3a77-0811-4d40-a457-0a57ea8b399a/download#page=92)
