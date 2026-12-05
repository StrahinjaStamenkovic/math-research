# An exact least-prime criterion for shifts 1 and 2

**1. Theorem.** Assume the Dirichlet GRH hypothesis of `FordLuca.exact_progression_card_ge`. Fix $k\in\{1,2\}$, a prime $r>k$, and $Q_0=8192$. Write $P=P_k(r)=\prod_{k<s<r,\ s\text{ prime}}s(s-k)$. Write $r=L_k(p)$ when $r$ is the least prime $s>k$ with $p\mid s-k$. Then

$$
r-k\nmid P\quad\Longleftrightarrow\quad
\exists\text{ prime }p\ge8192,\quad p^2\parallel r-k\quad\text{and}\quad r=L_k(p).
$$

More precisely, for **each** prime $p$, the conjunction on the right after fixing $p$, including $p\ge8192$, is equivalent to $v_p(P)<v_p(r-k)$. The two valuations at such a base are exactly 1 and 2, respectively. One can replace $p^2\parallel r-k$ in the criterion by $p^2\mid r-k$. Specializing $k=1$ gives Pomerance's criterion and $k=2$ gives the Subbarao–Yip 5.9 criterion. Koch's Corollary 2 states the shift-1 result with $p>45000$. The proof below uses the project's progression count and finite integer certificates. [Koch, Corollary 2 and proof](https://doi.org/10.5281/zenodo.24560310)

**2. Elementary product lemma.** Suppose the prime $p\mid r-k$. Then $k<p\le r-k<r$. For $k=2$, this uses that $r$ is odd, so $p=2$ is impossible. Split $P=A D$ into the product of the earlier primes and the product of their shifts. The factor at $s=p$ gives $v_p(A)=1$, since every other index is a different prime. Every earlier $s$ with $p\mid s-k$ contributes at least one copy in $D$. In particular, $e-1$ distinct such indices suffice for $p^e\mid P$. If the class has no earlier index, then $v_p(P)=1$.

For $k=1$, retain $s=2$ in the product. Its factor is $2(2-1)=2$, providing the base copy when $p=2$. For $k=2$, exclude $s=2$ both in the product and when defining the least prime. At $r=k+1$ the divisor is 1. All factors are positive. In Lean use `ShiftedProduct.earlier`, `priorProduct`, and `Finset.prod_mul_distrib`. For an exponent-only proof, take the product of the divisibilities $p\mid s-k$ over the witness finset, then enlarge the product and multiply by $p\mid A$.

**3. Large bases, all exponents $e\ge3$.** Suppose $p\ge8192$ and $p^e\mid r-k$. Set $b=\lfloor\log_2 p\rfloor\ge13$, $a=1$, residue $k$, $h=2be$, $x=(ph)^2$, $B=3b/2$, $T=ph^2$, and $L=\log x$ (natural logarithm). Then $65536\le x\le p^e<r$. Indeed, $36\cdot13^2=6084\le2^{13}$, and $(b+1)^2\le2b^2$ propagates $36b^2\le2^b\le p$. This gives $h^2\le p^{e-2}$ at $e=3$. For the induction step use $(e+1)^2\le2e^2\le pe^2$.

Since $p<2^{b+1}$ and $\log 2<0.694$, $\log p<0.694(b+1)\le0.75b$. Hence $\log(p^2)\le B$ and $0<L\le e\log p\le eb$. The two summands of `progressionLoss` satisfy

$$
\frac{8.06+4B/3}{h}\le\frac{8.06+2b}{6b}<0.44,
\qquad
\frac{15.87+3L+4B}{T}\le\frac{6eb}{T}=\frac{1.5}{pbe}<0.01 .
$$

Here $8.06<0.64b$ and $15.87+6b\le3eb$. For $N=\#\operatorname{exactProgression}(p,p^2,x,k)$, the progression lemma gives $NL>T/20=p b^2 e^2/5\ge eL$. Thus at least $e$ distinct earlier primes satisfy $p\parallel s-k$. The residue hypotheses are $k<p$ and $\gcd(k,p)=1$. In all uses of the count, $s\le k$ would give `s - k = 0` in Lean, contradicting $p^2\nmid s-k$.

**4. Large bases, the square window.** For $p\ge8192$ set $C=(8pb)^2$. At $a=1$, residue $k$, $h=8b$, $x=C$, $B=3b/2$, the same lemma gives a prime $k<s<C$ with $p\mid s-k$. Explicitly $L\le2(0.75b+h)\le18b$ by $\log h\le h$. The first loss term is at most $(8.06+2b)/(8b)<0.34$, and the second at most $(15.87+60b)/(64pb^2)\le62/(64pb)<0.01$. The main term is positive. Lean can invoke `pomerance_square_cutoff` or `subbarao_yip_square_cutoff` directly.

If $p^2\parallel r-k$ and $r\ge C$, this $s<r$ supplies the second copy. In the remaining window $p^2+k\le r<C$, $r$ itself is in the class. Lemma 2 gives $p^2\nmid P\iff r=L_k(p)$ throughout the window, including its lower endpoint. This step requires no count inside the window.

**5. Small bases, analytic range.** For $k<p<8192$, $e\ge2$, and $p^e\mid r-k$, take $a=1$, residue $k$, $h=64e$, $x=(ph)^2$, $B=20$. Apply the count whenever $h^2\le p^{e-2}$. Then $65536\le x\le p^e<r$, since $p\ge2$ and $h\ge128$. Also $\log p<13\log2<10$, so $\log(p^2)<B$ and $0<L\le20+2h\le3h$. With $T=ph^2$ the two loss bounds are

$$
\frac{8.06+80/3}{h}<0.28,
\qquad
\frac{15.87+3L+80}{T}\le\frac{155.87+6h}{2h^2}\le\frac4h<0.04.
$$

Therefore $NL>0.18T>T/6\ge3eh\ge eL$, where $h=64e$ and $p\ge2$. This supplies at least $e$ earlier primes. The analytic range includes every $e\ge24$ uniformly, since $(64\cdot24)^2=2359296\le2^{22}$, and $(e+1)^2\le2e^2$ propagates the inequality.

**6. Finite certificate specification.** For each shift take precisely the primes $k<p<8192$ and exponents $2\le e\le23$ for which $p^{e-2}<(64e)^2$. For a fixed $p$ these form an initial segment starting at 2. The test fails to enter the analytic range at 2 and 3 for every such $p$, and once it enters at $e\ge3$, $(e+1)^2\le pe^2$ keeps it there. At each finite pair use the first $e-1$ primes $s>k$ with $p\mid s-k$. Only divisibility is needed. Record **one new prime per exponent**, check that it exceeds the preceding entry and is strictly below $p^e+k\le r$, and reuse the earlier entries by monotonicity. No leastness certificate is needed for these witnesses.

| Shift | Prime bases | Witness entries, with prefix reuse | Largest witness |
|---|---:|---:|---:|
| 1 | 1,028 | 2,164 | 527,591 |
| 2 | 1,027 | 2,142 | 607,837 |

The following generator uses trial division through the integer square root for `isprime`.

```python
for k in (1, 2):
    for p in range(k + 1, 8192):
        if not isprime(p):
            continue
        s = k
        for e in range(2, 24):
            if (64 * e)**2 <= p**(e - 2):
                break
            s += p
            while not isprime(s):
                s += p
            assert s < p**e + k
            emit(k, p, e, s)
```

Both trial division and an independent sieve verified every row. The 4,306 entries use 3,781 distinct witness primes. Recursively adjoining all prime divisors of $s-1$ for each certificate node down to 2 gives **4,156** distinct Lucas nodes, hence **8,462** witness entries plus shared primality nodes in total. Every Lucas node above 2 admits a generator at most 37 in these data. Alternatively, trial division for all witness primes only needs divisors through 779. For kernel verification check coverage over all $p<8192$ and $2\le e\le23$ against the displayed predicate, as well as primality, congruence, strict increase and the endpoint at each row. A sorted list of witnesses alone does not establish coverage.

**7. Assembly and converse.** Divisibility of positive naturals is equivalent to comparing all prime valuations. A deficient prime divides $r-k$. Lemma 2 rules out exponent 1, Lemmas 5–6 cover every small base, and Lemma 3 rules out every exponent at least 3 for large bases. Thus a deficient prime has $p\ge8192$, $v_p(r-k)=2$, and by Lemma 4 it has $r=L_k(p)$. Conversely, suppose $r=L_k(p)$ and $p^2\mid r-k$. No shifted factor in $D$ is divisible by $p$, while $A$ contains $p$ exactly once. Thus $v_p(P)=1<2\le v_p(r-k)$, proving failure elementarily. The preceding bounds force $v_p(r-k)=2$. In Lean the leastness predicate can simply assert that every qualifying prime $s>k$ satisfies $r\le s$, together with qualification of $r$ itself.
