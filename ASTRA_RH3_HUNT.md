# Open targets for the progression and prime-chain estimates

The named target with a complete route is Ford–Luca’s first question, addressed in the companion Q1 report. This report compares further targets against the supplied exclusion lists and distinguishes named questions from quantitative strengthenings suggested by the proof.

## Ranked choices

| Rank | Statement to pursue | Evidence and estimated work from the current library |
|---:|---|---|
| 1 | No positive integer satisfies Pomerance’s 1974 sufficient condition for a singleton Euler totient | Short deduction from **FordLuca.Conj2** already in the project. About 1–3 focused days including review. Zero new witness rows. |
| 2 | Every proper prime power occurs as the largest proper prime power in a Pratt tree | Named Ford–Luca Q1. The sharpened estimate needs 3,806 verified rows. An independently checked 83,639-row route reuses the old prime-power sum. About 1–2 weeks, mostly the bounded-chain estimate and its certificates. |
| 3 | No positive odd integer satisfies the sufficient condition in Subbarao–Yip’s Theorem 5.8 for a singleton second Schemmel totient | The shifted chain proof below gives a separate result and a finite check with 26,513 rows. About 2–4 weeks. The analogy requires a new contraction proof. |
| 4 | A quantitative strengthening of Q1 at the scale $q\ll M^2\log^2 M$ | Immediate extra theorem with the Q1 count. At most 1–2 additional days, and no finite check for the stated tail. An author-proposed refinement. |

Effort estimates are for one formalizer familiar with this development. Rank 1 addresses a question explicitly conjectured in Pomerance’s abstract. Rank 3 eliminates a particular construction proposed in the published Schemmel work. The full two totient multiplicity conjectures remain open on these arguments.

**1. Pomerance.** For every positive $n$ there is a prime $r$ with $r-1\mid\varphi(n)$ and $r^2\nmid n$. Given a putative exception, take the least prime power missing from the divisors of $\varphi(n)$. The same tree induction as Ford–Luca forces a square for each admissible prime. Two different factors of $\varphi(n)$ then supply too many copies of the missing base. The full proof is in Part 3. Pomerance gives a sufficient condition in one direction and a different prime-product conjecture as one route to the converse nonexistence. Barthel–Müller’s Proposition 11 uses the stronger prime-product conjecture. Koch gives a new least-prime obstruction for that stronger conjecture. Hughes formalizes the original sufficient condition. I found no prior proof of the displayed nonexistence from Dirichlet GRH. [Pomerance](https://math.dartmouth.edu/~carlp/PDF/carmichaelconjecture.pdf) · [Barthel–Müller](https://doi.org/10.1080/00029890.2022.2116250) · [Koch’s November preprint](https://zenodo.org/records/24560310) · [Hughes’s formalization](https://github.com/mathdiscoveries/carmichael-totient/tree/925cd5429033d0a27633d5f38956536305db1858)

**2 and 4. Exact-value witnesses.** Part 1 gives the novelty checks and the universal result. For an extra quantitative statement take $M=p^a\ge2^{78}$, $a\ge2$, $b=\lfloor\log_2 M\rfloor$, $x=M^2(8b)^2$. There are **more than $8Mb$** distinct primes $q<x$ with $p^a\parallel q-1$ and $F(q)=M$. Indeed the surviving weighted mass exceeds $T/4$, $T=64Mb^2$, and every prime costs at most $\log x\le2b$. The existing bound in the cited paper concerns the larger cutoff $pM$. Retaining the surviving mass is a small change to the proof. This is a lower bound for a growing sequence of target values. [Ford–Luca, §§1–3](https://arxiv.org/pdf/1010.5442)

### 3. Subbarao–Yip’s proposed construction for the second Schemmel totient

Define $\Phi_2(1)=1$ and extend multiplicatively from $\Phi_2(r^v)=r^{v-1}(r-2)$ for odd primes $r$, with $\Phi_2(2^v)=0$ for $v\ge1$. The proposed theorem is that for every odd $n\ge1$ there exists an odd prime $r$ with $r-2\mid\Phi_2(n)$ and $r^2\nmid n$. For even positive $n$ the same conclusion is immediate from $\Phi_2(n)=0$ by taking an odd prime not dividing $n$. The reference conjectures the much broader absence of singleton fibers, gives an explicit sufficient condition for one in Theorem 5.8 and proposes the stronger ordered-prime divisibility criterion in Conjecture 5.9. Searches for “Schemmel”, “Subbarao Yip”, “Theorem 5.8”, “Pomerance”, exact divisibility and GRH found no earlier exclusion of the sufficient condition. [Subbarao–Yip, §§5–6](https://www.math.ualberta.ca/subbarao/documents/Subbarao_Yip1989.pdf)

Use the odd-prime tree given by exact prime power factors of $r-2$, starting with $F_2(3)=1$. Define its maximum by the same recursion as $F$. The auxiliary claim needed for **all odd primes** $p$ and $a\ge1$ is the existence of an odd prime $q>2$ with $p^a\parallel q-2$ and $F_2(q)<p^{a+1}$. The Part 3 proof transfers verbatim after restricting the least missing power to odd bases and replacing $r-1$ with $r-2$. The distinct factors $\Phi_2(p^v)$ and $\Phi_2(q^w)$ in the product supply $p^{a+1}$. For a missing odd prime $p$, every exact factor of $p-2$ is smaller than $p$, including the empty factorization at $p=3$.

Here is the proof of the auxiliary claim. Put $M=p^a$, $Y=pM$. Both progression moduli are odd so 2 is a unit. Count the difference of the two class sums in residue 2. Its prime terms give the claimed exact valuation; the prime 2 itself cancels. A bad root power and a bad simple descendant distinct from $p$ give the same product divisibilities in $q-2$ as in the first report. For odd primes $q>2$ the count with $Md\mid q-2$ is at most $T/d$ by counting positive multipliers.

A simple edge now has $r'=er+2$ with $e$ positive odd. The choice $e=1$ can occur, but two adjacent such edges would give three primes $r,r+2,r+4$, one divisible by 3. All vertices above a bad root exceed 3 because $Y\ge9$. Let $S$ be the inverse-square mass of odd multipliers $e\ge3$. Integral comparison gives $S\le1/9+\int_1^\infty(2t+1)^{-2}dt=5/18$. With $k$ non-unit multipliers the $k+1$ slots can each contain at most one unit, so the total inverse-square weight of all admissible ordered strings is at most $\sum_{k\ge0}2^{k+1}S^k\le9/2$. Each initial root $jn+2$ over a power $n\ge Y$ costs at most $2/n^2$ summed over $j$. Unique reconstruction from $n,j$ and the string proves
$$\sum_{\substack{r\le T\\ F_2(r)\ge Y\\r\ \mathrm{prime,\ odd}}}r^{-2}\le9E(Y)/Y.$$
The direct root case and the simple-child count together give, for $x=M^2h^2$, the normalized bad count
$$D\le12/\sqrt{pM}+108h^2/\sqrt{p^3 M}.$$
Here $T=Mh^2$ and $1/r\le T/r^2$ on the truncated sum. All constants in the existing prime-power mass estimate continue to apply.

Write $b=\lfloor\log_2M\rfloor$, $h=8b$, $L=\log x$, $U=\log M$. The normalized analytic error is at most $(8.06+8U/3)/h+(15.87+3L+8U)/T$, because $(a+1)\log p\le2U$. For $b\ge78$ use $L\le2b$ and $U<0.71b$ as in Part 1. The analytic error is below $0.253$, and $LD<0.013$ using $p\ge1$ and the same cubic-over-exponential monotonicity. For $b<78$ and $p^3M\ge2^{72}$, $b\ge18$ since $M\ge p$. Use $U<0.694(b+1)$, $L<2.2b<170$, $h\le616$, $\sqrt{pM}\ge2^{18}$ and $\sqrt{p^3M}\ge2^{36}$. Then the analytic error is below $0.302$ and $LD<0.111$. Both ranges give positive surviving mass. The logarithm inequalities can be checked at 18 and by monotonicity of $\log(8b)/b$.

In the remaining range $p<2^{18}$ and $p^3M<2^{72}$, I checked **26,513** exact witnesses. They have $q=kM+2$, $k$ positive odd, $p\nmid k$, $k<pM$. Thus a proper part coming from $k$ and every simple branch it supplies are below $Y$, as is the prescribed part $M$ (the simple $p$ branch when $a=1$ has $F_2(p)<p$). The largest $k$ was 177 and the largest $q$ was 7,768,748,228,337,377,503,841. Pocklington using just $M$ would be incorrect here since $M$ divides $q-2$. The following reproducible check instead uses the fully factored **$q-1$**, with recursive Lucas proofs. Sorting primes and exponents as in the code gives SHA-256 **a9152c8e845277c154a45ece0778552bd16c722b8200c65762c4831b348647e5**. The probable-prime filter only rejects candidates. Every accepted prime outside the small sieve passes the Lucas criterion, including primes used in factorizations. This is computational and mathematical verification. The shifted tree and certificates have not been formalized here.

<details><summary>Reproduce the shifted witness check</summary>

```python
from math import gcd, isqrt
from functools import cache
from hashlib import sha256
P = 2**18
sieve = bytearray([1])*(P+1)
sieve[:2] = bytes(2)
for i in range(2,isqrt(P)+1):
    if sieve[i]:
        sieve[i*i::i] = bytes(len(sieve[i*i::i]))
small = [p for p in range(2,100) if sieve[p]]
def probable(n):
    if n<2 or any(n%p==0 and n!=p for p in small):
        return False
    if n in small:
        return True
    s,d=0,n-1
    while d%2==0:
        s,d=s+1,d//2
    for b in (2,3,5,7,11,13,17):
        v=pow(b,d,n)
        if v in (1,n-1):
            continue
        for _ in range(s-1):
            v=v*v%n
            if v==n-1:
                break
        else:
            return False
    return True
def split(n):
    for p in small:
        if n%p==0:
            return p
    c=1
    while True:
        x,y,d=2,2,1
        while d==1:
            x=(x*x+c)%n
            y=(y*y+c)%n
            y=(y*y+c)%n
            d=gcd(x-y,n)
        if d<n:
            return d
        c+=1
@cache
def factors(n):
    if n==1: return ()
    if prime(n): return (n,)
    d=split(n)
    return factors(d)+factors(n//d)
@cache
def prime(n):
    if n<100: return n in small
    if not probable(n): return False
    fs=factors(n-1)
    for r in set(fs):
        if not any(pow(b,n-1,n)==1 and gcd(pow(b,(n-1)//r,n)-1,n)==1 for b in range(2,100)):
            return False
    return True
count=largest_q=largest_k=0
dg=sha256()
for p in range(3,P,2):
    if not sieve[p]: continue
    a,M=1,p
    while M<2**78 and p**3*M<2**72:
        for k in range(1,p*M,2):
            if k%p and prime(k*M+2):break
        else:raise ValueError((p,a))
        count+=1
        largest_q=max(largest_q,k*M+2)
        largest_k=max(largest_k,k)
        dg.update(f"{p},{a},{k}\n".encode("ascii"))
        a,M=a+1,M*p
print(count,largest_k,largest_q,dg.hexdigest())
```

</details>


## Other named problems screened

| Source and target | Status found and obstacle |
|---|---|
| Ford’s missing-prime Conjecture 2, infinitude of the primes whose ordinary Pratt tree omits each prescribed odd prime $r$ | The primary paper proves a power-saving upper bound; the OEIS entry for $r=3$ still lists infinitude as conjectural. A lower bound requires $p-1$ supported on a recursively thin prime set. One fixed forbidden prime is a different constraint from bounding the largest repeated power as the cutoff grows. No proof route with these estimates. [Ford, §1](https://arxiv.org/pdf/1212.3498) · [OEIS A220813](https://oeis.org/A220813) |
| Ford–Konyagin–Luca Conjecture 4, arbitrarily long prime chains $p_{i+1}=mp_i+1$ with the **same** multiplier and infinitely many tuples for each length | Their paper states that even three terms are difficult. Repeated AP existence chooses independent multipliers. The string count deliberately discards their equality and gives an upper bound. I found no proof in the title/keyword and citing-paper search. No credible effort estimate for the full result. [Ford–Konyagin–Luca, §1.3](https://arxiv.org/pdf/0904.0473) |
| Adleman–Pomerance–Rumely’s predicted maximal-order constant $\log 2$ for the shifted-prime divisor count | Fan–Pollack’s published GRH lower constant is $\log((1+\sqrt5)/2)$. Our divisor-averaging method pays for an endpoint quadratic in the modulus. Improving that exponent for individual general divisors, or replacing it with a suitable average over the selected divisors, would change the optimization. No new estimate of that kind here. [Fan–Pollack](https://www.pollack-math.net/maxomegastar.pdf) |
| Barthel–Müller geometric intervals and Pomerance’s ordered-prime conjecture | Barthel–Müller already give GRH results for higher exponents. Koch claims all integer $t\ge2$ and reduces the ordered-prime obstruction to the first prime $1\bmod r$ also being $1\bmod r^2$. A prescribed good prime somewhere below $O(r^2\log^2r)$ cannot determine that first prime. Exclude the known partial result. Rank 1 bypasses the ordering altogether. [Original, Remark 7 and §3](https://doi.org/10.1080/00029890.2022.2116250) · [Koch](https://zenodo.org/records/24560310) |
| Erdős 820, whether $H(n)=3$ infinitely often | Equivalent to $\gcd(2^n-1,3^n-1)=1$ infinitely often. This requires simultaneous multiplicative-order restrictions at every common prime divisor. A large shifted-prime divisor count supplies lower bounds in the opposite direction. No feasible route here. [Problem discussion](https://www.erdosproblems.com/forum/thread/820) · [formal statements](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/820.lean) |
| Erdős 821, infinitely many totients $m$ with more than $m^{1-\epsilon}$ preimages for each $\epsilon>0$ | An older search snapshot labels it open, but the live formal-conjectures file marks it solved and links an external formal proof. Exclude. The 2026 prime-predecessor Poisson–Dirichlet claim likewise makes FKL Conjecture 5 a poor novelty target. [Formal-conjectures 821](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/821.lean) · [formal proof](https://github.com/cadamcat/totient-fibers-lean4/blob/dfce35707a67fce7362cb2bd95af8b80a0b0373e/Erdos821/Theorem.lean) · [prime-predecessor manuscript](https://ameskandari.github.io/ai4math/family/011/) |

**Scope of the audit.** I screened the supplied settlement list and the 171-record JSON paper map by title and searched specific claim text and all three exclusion files by subject and names. The map’s relevant entries concern progression variance, moments, the distribution of $\lambda$, and shifted-prime divisors. The list explicitly includes Ford–Luca’s original GRH implication. None of the ranked statements occurs as a target in the three exclusion files. Other sources checked include the Ford–Luca and FKL citation indices, literature on totient multiplicities and missing primes, the indexed Erdős pages and the current formal statements, GitHub and Zenodo. Direct access to certain Erdős catalogue pages returned 403; the official formal statements and linked manuscripts resolve the important duplicate. No external repository was built. Search coverage and the observed prior-art distinctions support issuing the results as proposed theorems for review. [Settlement list](./landscape/settled_list.txt) · [paper map](./landscape/map_data.json) · [exclusion list one](./landscape/senamakel_conjectures_README.md) · [two](./landscape/further.md) · [three](./landscape/next_targets.md)

