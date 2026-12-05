# Carmichael’s totient conjecture and Pomerance’s sufficient condition

The existing **FordLuca.Conj2** implies that every positive integer $n$ admits a prime $r$ with $r-1\mid\varphi(n)$ and $r^2\nmid n$. This rules out the construction in Pomerance’s 1974 paper. It requires no new numerical rows and is independent of the stronger cutoff in Part 1. The implication gives no general second preimage of $\varphi(n)$.

[Pomerance, *On Carmichael’s conjecture*](https://math.dartmouth.edu/~carlp/PDF/carmichaelconjecture.pdf)

## A stronger finite divisibility statement

Assume Ford–Luca Conjecture 2, which the local library exports from its Dirichlet-GRH input. For $m\ge1$ form
$$C(m)=\{r\text{ prime}: r-1\mid m\},\qquad B(m)=\prod_{r\in C(m)}r(r-1).$$
Then **$B(m)\nmid m$ for every $m\ge1$**. The set is finite since $r\le m+1$.

**Proof.** Suppose $B(m)\mid m$. Take the smallest prime power $P=p^e$ of positive exponent not dividing $m$; for instance some power of 2 exceeds $m$. Every positive integer below $P$ divides $m$, by taking its coprime full prime-power parts. In particular $p-1\mid m$, so $p\in C(m)$ and $p\mid B(m)\mid m$. Thus $e=a+1$ with $a\ge1$.

Every prime $s$ with $F(s)<P$ lies in $C(m)$. Prove this by strong induction on $s$. Each full part $t^v\parallel s-1$ of exponent $v\ge2$ satisfies $t^v\le F(s)<P$, hence divides $m$. If $v=1$, then $F(t)\le F(s)<P$. Induction gives $t\in C(m)$; consequently $t\mid B(m)\mid m$. The parts are pairwise coprime, proving $s-1\mid m$. This also handles $s=2$ by the empty product.

Apply Conjecture 2 at $p^a$ to obtain $q$ prime with $p^a\mid q-1$ and $F(q)<P$. Now $q\in C(m)$ and $q>p$. Two **distinct** entries of $B(m)$ supply the factor $p$ from $p(p-1)$ and $p^a$ from $q(q-1)$. Hence $P=p^{a+1}\mid B(m)\mid m$, a contradiction. The proof works for $m=1$ and for $p=2$. It requires neither a least counterexample $n$ nor a special 2-adic exponent. ∎

If Pomerance’s sufficient condition held for $n\ge1$, set $m=\varphi(n)$. Every $r\in C(m)$ would have $r^2\mid n$, so $\prod_{r\in C(m)}r^2\mid n$. Euler’s totient respects divisibility on positive integers and is multiplicative on coprime factors. Therefore
$$B(m)=\varphi\!\left(\prod_{r\in C(m)}r^2\right)\mid\varphi(n)=m,$$
contradicting the theorem. Equivalently, **every positive $n$ admits an $r$ with $r-1\mid\varphi(n)$ and $r^2\nmid n$**. Pomerance’s abstract explicitly conjectures that the sufficient condition is never met. His stronger conjecture that $p_k-1$ divides $\prod_{i<k}p_i(p_i-1)$ is ordered by prime size. The present proof can use an admissible prime $q$ larger than an earlier problematic prime and does not prove that stronger conjecture. [Pomerance, pp. 297–298](https://math.dartmouth.edu/~carlp/PDF/carmichaelconjecture.pdf) · [Barthel–Müller, §3](https://doi.org/10.1080/00029890.2022.2116250)

**Blueprint.** For the simplest formal statement, skip $B(m)$ and assume directly that every $r\in C(\varphi(n))$ has $r^2\mid n$. Then $r\mid\varphi(n)$ by $\varphi(r^2)=r(r-1)$ and totient divisibility. At the final step use $(pq)^2\mid n$ and multiplicativity to get $p^{a+1}\mid\varphi((pq)^2)\mid\varphi(n)$. This uses a product of two distinct primes even if $p\mid q-1$. In **Theorem1.conj2_imp_conj1**, the local steps **hPex, hPmin, hsmall, hp1** and the strong induction **hs5** already do the relevant work. Reuse **dvd_of_parts**, **F_ge_of_proper**, **F_ge_of_simple** and **Final.conj2_of_GRH**. For the reusable $B(m)$ version filter primes in $[2,m+1]$, and remove the two entries $p,q$ before multiplying their divisibilities. No additional analytic estimates are needed for either qualitative theorem. [Local argument](./cubes/PrimeCubes/FordLuca/Theorem1.lean) · [GRH interface](./cubes/PrimeCubes/FordLuca/Final.lean)

### How weak an input suffices?

The proof uses the tree-witness statement by itself. It even suffices to assume the witness only at the specific $p^{e-1}$ where $p^e$ is the first missing power of a hypothetical $m$ with $B(m)\mid m$, $e\ge2$. Ford–Luca’s **unconditional** Theorem 3 already supplies all sufficiently large such inputs with an effective absolute threshold $K$. Thus any failure of the universal product theorem would yield $p^{e-1}\le K$ and a failure of the original tree-witness assertion there. This is a finite reduction in prime-power parameters, with no claim that $n$ is bounded by $K$. Their paper does not give a practically evaluated $K$ for this computation. [Ford–Luca, Theorems 2–3](https://arxiv.org/pdf/1010.5442)

### A small prime witness for each input

The same argument localizes. If $P=p^e$ is the least power missing from $m=\varphi(n)$ and $e=1$, the prime $p$ itself works since $p^2\mid n$ would force $p\mid m$. If $e\ge2$, let $q$ be any good witness for $p^{e-1}$ from Conjecture 2. Assume the square condition just for primes in $C(m)$ **at most $q$**. Then $p^2\mid n$, and the entire induction for $s=q$ uses primes at most $q$; it gives $q^2\mid n$ and the same contradiction. Thus some exceptional prime is at most $q$.

The existing proof infrastructure alone gives $q\le P^3$. In the analytic branch, the good prime lies below $p^{2a+d}$; the implemented side condition $8d+1\le4a+11$ gives $2a+d\le3(a+1)$. In the finite branch, $q=k p^a+1$ with $k<p^a$ gives the same bound. This location must be retained in the statement of the assembly, which currently erases it.

Part 1 improves this to a uniform bound $r\le[8P(1+\log_2 P)]^2$. For $e=2$, the existing $a=1$ numerical row has $d=1$, hence $q<p^3$ in the analytic branch and $q\le p^2$ in the finite branch. For $e\ge3$, use Part 1 at $M=P/p$. Its finite rows have $q\le M^2$, and each analytic choice of $h$ satisfies $h\le8(1+\log_2 P)$, including both intermediate bands.

To express this in terms of the input, set $N=P-1$. Since $\operatorname{lcm}(1,\ldots,N)\mid m$, the binomial estimate $2^N\le(N+1)\operatorname{lcm}(1,\ldots,N)$ gives $m\ge2^{N/2}$ for $N\ge6$, as $N+1\le2^{N/2}$ there. Therefore $P\le A=\max(6,1+2\log_2 m)$. The original proof gives an exceptional prime at most $A^3$, and Part 1 improves this to $[8A(1+\log_2 A)]^2$. In particular the prime can be sought in a range polynomial in the input bit length. The current Mathlib version already contains the needed binomial estimate. [Mathlib Chebyshev file, two_pow_le_mul_lcmUpto](./cubes/Assembly/.lake/packages/mathlib/Mathlib/NumberTheory/Chebyshev.lean)

## What remains for a genuine singleton

The corrected Carmichael–Klee lemma in Ford’s §7.3 has concrete divisibility hypotheses. Given a unique preimage $n$, write $d\mid n$ with $\gcd(d,n/d)=1$, require $\operatorname{rad}(\varphi(d))\mid n$ and $e\mid(n/d)/\operatorname{rad}(n/d)$. If $r=1+e\varphi(d)$ is prime, then $r^2\mid n$. At $d=1$ one gets the forcing condition $r-1\mid n/\operatorname{rad}(n)$. The extra hypotheses in the corrected version matter when $d>1$. [Ford, corrected Lemma 7.2](https://arxiv.org/pdf/1104.3264)

Combining this lemma with the preceding theorem gives a necessary condition on every singleton input. For $m=\varphi(n)$ at least one of the small primes $r$ above must satisfy **all three** conditions
$$r-1\mid m,\qquad r^2\nmid n,\qquad r-1\nmid n/\operatorname{rad}(n).$$
Indeed a failure of the third condition would trigger Ford’s lemma at $d=1$. A full proof from this point would need a valid exchange, e.g. a choice of the coprime block $d$ and of $e$ in the general lemma for one of the exceptional primes. The GRH counts and tree maximum do not record the prime-power blocks of $n$ that pay for $r-1$. For example $n=7$ gives $3-1\mid\varphi(7)=6$ but $2\nmid7/\operatorname{rad}(7)=1$. This illustrates the divisibility gap even in a small fiber where a partner exists.

There is a second published route. The two recursive prime sets in Ford’s missing-primes paper arise from the cases $3^2\parallel n$ and $3^3\mid n$. Infinitude of **both** sets would rule out every singleton. Both omit 5 and have power-saving upper bounds. A progression lower bound allows arbitrary extra factors of $q-1$. The forcing rule here requires those factors to lie in a prescribed sparse set and restricts their exponents. A bound on large proper powers alone does not enforce either condition. [Ford, introduction](https://arxiv.org/pdf/1212.3498)

## Bounds and prior work

Ford’s published $m>10^{10^{10}}$ bound is Theorem 6 of *The distribution of totients* (1998). The 1999 Annals paper cites that result while proving Sierpiński’s conjecture on every multiplicity $k\ge2$. Ford’s dichotomy for multiplicity one concerns a positive proportion **among totient values**. The published computation used 126,520,174 and 104,942,148 forced primes in its two branches. Producing unrestricted primes in many progressions does not extend those lists. [Ford 1998, revised text](https://arxiv.org/pdf/1104.3264) · [Ford 1999](https://www.ford126.web.illinois.edu/wwwpapers/sierp.pdf)

There is a more recent benchmark. Tyler B. Hughes reports $n,\varphi(n)>10^{100000160994}$ using external Lucas certificates for about 1.965 billion primes together with formal transfer theorems. The project distinguishes that result from its standalone kernel bounds $n>10^{10119}$ and $\varphi(n)>10^{10118}$. The same repository already formalizes the **sufficiency** of Pomerance’s condition. I did not replay the external certificates or that Lean build. I obtained no improved numerical lower bound over the published Ford result or the larger recent claim. [Hughes, project and preprint](https://mathdiscoveries.org/results/carmichael-totient) · [pinned source](https://github.com/mathdiscoveries/carmichael-totient/tree/925cd5429033d0a27633d5f38956536305db1858)

Barthel–Müller prove implications from a conjecture about primes in individual geometric intervals. Koch’s November 2026 preprint reduces the stronger ordered-prime conjecture to an obstruction involving the least prime $1\bmod p$. The arithmetic theorem above uses the weaker unordered tree witness and rules out the sufficient condition itself. Searches in the author papers, GitHub, Zenodo, and the supplied settlement map found no earlier deduction of this particular implication from Ford–Luca. That is a bounded priority finding. The new arguments here are mathematical blueprints and the project’s GRH input was taken as supplied. [Barthel–Müller, Proposition 11](https://doi.org/10.1080/00029890.2022.2116250) · [Koch, primary deposit](https://zenodo.org/records/24560310)

