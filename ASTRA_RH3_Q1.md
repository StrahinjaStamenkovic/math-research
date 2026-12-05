# Ford–Luca’s questions on the largest proper prime power

**Result.** For every prime $p$ and integer $a\ge2$, the supplied Dirichlet-GRH estimates give a prime $q$ with $v_p(q-1)=a$ and $F(q)=p^a$. The winning node occurs immediately below the root. A short bound for squares in eight residue classes reduces the finite proof to **3,806 Pocklington rows**, all checked below. The report also gives an independently checked 83,639-row route using the existing reciprocal prime-power estimate as written. The definition makes a prime value of $F$ impossible. The natural cutoff is $Y=p^a+1$.

Write $M=p^a$, $x=M^2 H$, $T=x/M$. After division by $T$ the character error is of order $(1+\log M)/\sqrt H$ and the inverse-square chain error is of order $H\log x/\sqrt M$. Both go to zero for $H\asymp M^{1/3}$. Nonintegral $a/3$ is an issue when one insists on an integer exponent $d$, especially for $a=2$. The existing counting argument accepts an arbitrary natural endpoint $x$.

[Ford and Luca, §1](https://arxiv.org/pdf/1010.5442)

Both versions use the existing inverse-square tail for $M\ge2^{78}$ and a short integer recurrence in the middle interval. The first pass starts that interval at $2^{40}$. The sharper bound below starts it at $2^{30}$ and keeps the finite base primes below $2^{15}$.

## Statement and the two moduli

Assuming the weighted Dirichlet-GRH inequalities in the local development, for each prime $p$ and natural $a\ge2$ there exists a prime $q$ such that
$$p^a\mid q-1,\qquad p^{a+1}\nmid q-1,\qquad F(q)=p^a.$$
This answers Q1 affirmatively under that input. The paper defines “proper” as exponent at least two, and $F=1$ for an empty maximum. For a different prime $s$, equality $s^b=p^a$ is impossible by unique factorization. A simple divisor $r$ of $q-1$ can itself exceed $M$. Its entire contribution is $F(r)$.

In **Assembly.conj2_of_ineq**, retain $m_1=M,m_2=pM$ in both progression sums, their difference and the test for exact valuation. Replace the tree cutoff alone by $Y=M+1$ in Bad, IsRoot, PP, descent, EY and both reciprocal sums. Return $q<x$ and exact valuation from the class difference. If a root witness $s^v\ge Y$ had $s=p$, then $v>a$, contradicting exactness. If the bad child were $p$, **Count.F_le** gives $F(p)\le p-1<Y$. Thus all CRT product divisibilities in the existing proof hold. Use **Basic.F_ge_of_proper** at $p$ for the reverse inequality $M\le F(q)$. The new mathematical work is entirely after the weighted class-sum estimates.

For $x=M^2h^2$, $T=Mh^2$, $U=\log M$, $L=\log x$, an upper bound on the analytic error divided by $T$, including higher von Mangoldt powers, is
$$A=\frac{8.06+2U}{h}+\frac{15.87+3L+6U}{Mh^2}.$$
Indeed, in **Reduce.conj2_of_clean** retain its pre-specialization identity $x/M=T$ and use $(a+1)\log p\le 3U/2$. The normalized GRH main term is $1/2$. For any bound $D$ on the number of bad primes divided by $T$, positivity follows from $A+LD<1/2$. All analytic ranges below have $x\ge65536$.

### Large powers using the original chain lemma

The old count gives $D\le24/\sqrt M+96h^2/\sqrt M$. For $b=\lfloor\log_2 M\rfloor\ge78$ use $h=8b$. Then $U<0.71b$, $L\le2b$ (use $\log(8b)\le0.2b$ from $b=78$ and monotonicity). The first term in $A$ is below $0.191$, the second below $0.001$. The bad error is at most $2b(24+6144b^2)/2^{b/2}<0.011$ at 78 and decreases thereafter, since $(79/78)^3<\sqrt2$. Thus even $A+LD<1/4$. With the raw polynomial choice $h^2\asymp M^{1/3}$, the two dominant losses both decay like $M^{-1/6}$ times a logarithm. For $x=p^{2a+d}$ one needs $0<d<a/2$ for power savings and balances at $d=a/3$. There is **no** integer $d$ in the open interval when $a=2$. The bit-length choice implements an effective real $d=2\log h/\log p$ with an integer endpoint.

### Intermediate powers using bounded multiplier strings

For $H=h^2$ define $W(t)=1+\sum_{2\mid e,\ 2\le e\le t}W(\lfloor t/e\rfloor)/e$ for positive integers $t$. This is the sum of reciprocal products over all ordered strings of positive even multipliers with product at most $t$, including the empty string. Set
$$J(H)=1+\sum_{j=1}^H W(\lfloor H/j\rfloor)/j.$$
Then $D\le J(H)E(Y)$, where $E(Y)=4/\sqrt Y+4/\lfloor\sqrt Y\rfloor$ is already proved in **PPSums.PP_sum_inv_le**.

To prove it, a bad prime in the progression has either an offending power $n\ge Y$ directly, or an offending simple prime $r\mid(q-1)/M$. For the direct event each $n$ gives at most $T/n$ primes by counting **positive** multipliers. For the second event descend from $r$ to a root $r_0=jn+1$. In ascending order all subsequent prime steps have form $r_i=e_i r_{i-1}+1$ with $e_i$ positive even. Both endpoints are odd because $F(2)=1$. The product $j\prod e_i$ is at most $T/n\le H$. Fixing $n,j$ and the ordered string determines $r$ uniquely. At most $T/r\le T/(nj\prod e_i)$ primes occur at the top since $Mr\mid q-1$ and $q>1$. Overcounting repeated paths only increases this upper bound. This proves the displayed estimate by summing over the existing finite set of powers $n\le T$. One can formalize the path sum by induction on the multiplier budget, with the empty path as its first term. Including the progression member $q=1$ would spoil the count. For $M\ge2^{40}$, $\lfloor\sqrt{M+1}\rfloor\ge\sqrt M-1$ gives $E(Y)<8.01/\sqrt M$.

| Range $2^i\le M<2^j$ | $h$ | Integer upper bound on $J$ | Upper bound on $A+LD$ |
|---|---:|---:|---:|
| $(i,j)=(40,41)$ | 256 | 440 | 0.484 |
| $(41,44)$ | 256 | 440 | 0.443 |
| $(44,50)$ | 256 | 440 | 0.372 |
| $(50,78)$ | 384 | 643 | 0.323 |

Use $U<0.694j$, $L<2(0.694j)+11.1$ for 256 and $L<2(0.694j)+12$ for 384, $M\ge 2^i$. The four entries are rounded upwards. For a pure integer check of the $J$ column take $K=2^{24}$, replace the base term 1 in $W$ by $K$, and replace each division in the recurrence and outer sum by ceiling integer division. The outer base term is also $K$. Induction shows that the resulting integer dominates $KJ$.

```python
from functools import cache
K = 2**24
@cache
def V(t):
    return K + sum((V(t//e)+e-1)//e for e in range(2,t+1,2))
for h in (256,384):
    H = h*h
    print(K + sum((V(H//j)+j-1)//j for j in range(1,H+1)))
```

### Finite coverage and reproduction

For every $M<2^{40}$ I found $0<k<M$ coprime to $p$ with $q=kM+1$ prime and a one-factor Pocklington certificate. All other exact prime-power parts of $q-1$ divide $k$, and a simple child $r\mid k$ satisfies $F(r)<r\le k$. Hence $F(q)=M$ by the recursion. The strict size test also gives $q<(M+1)^2$ for Pocklington. This avoids evaluating any Pratt trees. Existing **TableDefs.validRow** already checks these stronger size conditions. Strengthen **Pocklington.F_lt_of_witness** and **TableCheck.validRow_sound** at the conclusion. Replace the range-16384 coverage test and its 200-divisor fuel by a complete sieve up to $2^{20}$, with blocks for kernel evaluation. The original **powMod96** suffices throughout.

| Rows | Square rows | Largest $k$ | Largest base $b$ | Largest $q$ |
|---:|---:|---:|---:|---:|
| 83,639 | 82,025 | 276 | 19 | 219,531,834,532,291 |

The following standalone Python enumerates the rows in prime-major, ascending-exponent order and checks the modular conditions without a probabilistic primality assumption. The SHA-256 of the ASCII row stream is **0c59ae7a2a44a2971f5142cb604c17877944518f2340e416ef87130b898da1f3**. Add a write of the same row bytes to export them. I ran this finite check. The new analytic and coverage lemmas have not been replayed in Lean.

```python
from math import gcd, isqrt
from hashlib import sha256
N = 2**40
sieve = bytearray([1]) * (isqrt(N) + 1)
sieve[:2] = bytes(2)
for i in range(2, isqrt(len(sieve)-1) + 1):
    if sieve[i]:
        sieve[i*i::i] = bytes(len(sieve[i*i::i]))
digest = sha256()
rows = squares = max_k = max_b = max_q = 0
for p in range(2,len(sieve)):
    if not sieve[p]:
        continue
    a, M = 2, p*p
    while M < N:
        for k in range(1,M):
            q = k*M+1
            if k%p == 0 or any(q%t == 0 and q != t for t in (2,3,5,7,11,13,17,19,23,29,31)):
                continue
            if pow(2,q-1,q) != 1:
                continue
            for b in range(2,65):
                if pow(b,q-1,q) == 1 and gcd(pow(b,(q-1)//p,q)-1,q) == 1:
                    break
            else:
                continue
            break
        else:
            raise ValueError((p,a))
        digest.update(f"{p},{a},{k},{b}\n".encode("ascii"))
        rows += 1
        squares += (a == 2)
        max_k,max_b,max_q = max(k,max_k),max(b,max_b),max(q,max_q)
        a,M = a+1,M*p
print(rows,squares,max_k,max_b,max_q,digest.hexdigest())
```

## Literature and the other questions

I found no previous answer to Q1, Q2 or pointwise Q3. Ford–Luca’s Theorem 2 proves the weaker cutoff $p^{a+1}$, and their Theorem 3 gives an effective large-power version of that weaker statement without GRH. Their §2 methods are close enough to Q1 that a claim of fundamentally new analytic machinery would be unwarranted. In Ford–Konyagin–Luca the function also written $f(p)$ counts **nodes**, a different statistic. Its divergence questions cannot be cited as answers about the largest prime power. [Ford–Luca](https://arxiv.org/pdf/1010.5442) · [Ford–Konyagin–Luca](https://arxiv.org/abs/0904.0473)

The DOI record for the 2011 paper returned zero forward citations in OpenAlex and its arXiv record returned zero in Semantic Scholar. I screened the titles of 24 forward records for the 2010 prime-chain paper, including Ford’s missing-primes paper and work on totient iterates, tree heights, chain counts and branching random walks. These indices have incomplete coverage. Searches by both titles, the arXiv number, “largest proper prime power”, “Pratt tree” and “Ford” in arXiv/web searches, GitHub repository READMEs and Zenodo yielded no matching proof. The Zenodo joint query returned zero records and the GitHub broad two-term search returned mostly algorithm collections. The separately inspected GitHub issue #120 concerns $\lambda$-multiplicity. Google Scholar did not expose usable search results and returned HTTP 403 on retry. A negative search does not establish priority. [2011 DOI](https://doi.org/10.1515/integ.2011.029) · [2010 forward records](https://api.openalex.org/works?filter=cites:W2026158180&per_page=100) · [prior GitHub deduction](https://github.com/1337isnot1337/solved-conjectures/issues/120)

**Q2 and Q3 are logical opposites.** Only $2,3,7,43$ have $F=1$, as Ford–Luca prove. Any infinite sequence with bounded $F$ has a repeated proper prime power by the finite pigeonhole principle. Infinitely many primes with a fixed $F$ conversely disprove divergence. The existing descent gives upper bounds on the bad set when $Y$ grows. With $Y$ fixed it gives no lower bound on the thin surviving family as $x\to\infty$. A prime-pair construction would require correlations beyond the class-sum inputs. No equivalence with twin primes is known from this argument.

There is a substantial unconditional *almost-all* result. For fixed $B\ge1$, the prime set $\{q:F(q)\le B\}$ is closed under prime divisors of $q-1$, since a repeated factor $s^v\le B$ implies $F(s)<s\le B$. It omits a prime $q\equiv1\bmod 2^j$ for $2^j>B$, by Dirichlet. Ford’s Theorem 1 therefore bounds its counting function by $O_B(x^{1-\delta_B})$ for some $\delta_B>0$. This allows an infinite exceptional set. [Ford, *Sieving by very thin sets of primes, and Pratt trees with missing primes*](https://arxiv.org/abs/1212.3498)


## Smaller kernel workload using the prime bases of squares

**Use this range for the formalization.** The intermediate argument uses $E(Y)$ only as a bound on $\sum_{n\in\mathrm{PP}(M+1,T)}1/n$. Replace that occurrence by $0.362/\sqrt M$ for $M\ge2^{30}$. Keep the existing large-range proof unchanged.

To prove the new bound, first sum squares. Write $t=\sqrt M\ge32768$. Every prime $s>t$ lies in one of the eight reduced classes modulo 30. In each class the tail of $\sum 1/s^2$ is at most $1/t^2+1/(30t)$ by the decreasing-sum integral test (the first denominator exceeds $t$ and successive integers in the class are 30 apart). The square contribution is at most $(8/32768+8/30)/\sqrt M$.

For exponents $b\ge3$, put $u=M^{1/3}\ge1024$. There are at most $u$ bases $s\le u$ and each geometric tail above $M$ costs at most $2/M$. For integer bases $s>u$ their entire tails cost at most $\sum_{s>u}2/s^3\le1/\lfloor u\rfloor^2$ by integral comparison. Since $\lfloor u\rfloor\ge(1023/1024)u$, the total for higher exponents is less than $3.003/M^{2/3}$. Finally $M^{1/6}\ge32$ and $8/32768+8/30+3.003/32<0.362$. Counting composite bases in the latter part only increases the bound.

| $2^i\le M<2^j$ | $h$ | $J(h^2)$ at most | Certified upper target for $A+LD$ |
|---|---:|---:|---:|
| $(30,32)$ | 256 | 440 | 0.476 |
| $(32,40)$ | 256 | 440 | 0.412 |
| $(40,78)$ | 384 | 643 | 0.331 |

Use the same rounded logarithms as above and substitute $D\le0.362J(h^2)/2^{i/2}$. The two exact integer outputs of the recurrence with $K=2^{24}$ are **7,378,112,874** and **10,776,922,475**. For $M<2^{30}$ rerun the printed Pocklington check with the single replacement `N = 2**30` (two to the thirtieth power). I obtained **3,806 rows**, including **3,512 squares**, maximum $k=190$, maximum $b=19$, and maximum $q=196278337391$. The row digest is **7aced6e6b8f00e373c76959355528ba3509ba98646a2924633d2843857712b7c**. In this version the existing **TableCheck.noSmallDiv_of_prime** already covers every possible base $p<32768<40000$. Change the separate 16384 cap in **TableDefs.tableOK** to 32768 and use the exact numerical bound $p^a<2^{30}$ when checking per-exponent coverage. The 96-bit modular exponentiation checker has ample headroom.


## An unconditional eventual comparison with the original paper

The large-power version of Q1 also follows, with an unspecified effective threshold, by adapting Ford–Luca’s *unconditional* §2 argument. This helps delimit the priority claim. Take $x=M^K$ with fixed effective $K\ge3$ large enough for their Lemma 2.1. For $M$ sufficiently large that lemma gives at least a constant times $T/(\sqrt p\,\log p\,\log x)$ primes of exact valuation. Repeat the **proof** of their Lemma 2.4 with $Y=M+1$, using the distinctness from $p$ proved above. Their general Lemma 2.3 for $F(r)\ge Y$, partial summation and (2.4) give
$$\#\mathrm{bad}\ll_\epsilon\frac{T}{\sqrt M\log M}\left(1+(T/M)^\epsilon\right).$$
Since $a\ge2$, $\sqrt p\le M^{1/4}$. With $\epsilon=1/(8K)$ the bad count divided by the lower bound is $O_K(M^{-1/8}\log M)$, which tends effectively to zero. The authors state their Theorem 3 for the larger cutoff. This calculation is a deduction from their lemmas for the exact cutoff. The explicit GRH tail and completed finite checks above give the universal statement. [Ford–Luca, Lemmas 2.1–2.4](https://www.ford126.web.illinois.edu/wwwpapers/lambda.pdf)

