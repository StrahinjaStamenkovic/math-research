# Subbarao–Yip 5.9 and the first prime above 2

The project's GRH estimates leave the square obstruction open. For a prime $p>3$, a prime $s\equiv2\bmod p$ with $2<s<3p^2+2$ would already rule out $p$ as an obstruction. The explicit GRH bound places the first eligible prime below roughly $p^2\log^2 p$. A proof can allow a larger prime if it still comes before the first prime above 2 in the square class.

## What row 11 requires

Write $P_2(r)=\prod_{2<s<r,\ s\ {\rm prime}}s(s-2)$ and $S(p)=\min\{s>2:s\ {\rm prime},\ s\equiv2\bmod p\}$. If $p\mid r-2$ for an odd prime $r$, then $2<p<r$, so $p$ itself contributes one copy to the product. Row 11's supply theorem handles all $p<8192$ and every exponent $e=v_p(r-2)\ge3$. At $e=2$, a second copy is present exactly when some earlier prime $s>2$ has $p\mid s-2$. The endpoint $r$ qualifies in that class. Thus failure is equivalent to $r=S(p)$ and $p^2\mid r-2$ for some prime $p\ge8192$. Rows 5 and 9 bound the frequency of failures, while rows 11b and 11c extend the criterion to other shifts. For shift 2 the computation reports zero failures through $4\cdot10^9$ and maximum $j=403$ in $S(p)=2+jp$ ($418$ is the shift-1 maximum). [Lean criterion](cubes/Assembly/ShiftCriterion.lean) · [Results, rows 5, 5b, 9 and 11–11c](RESULTS.md) · [Recorded computation](compute/RESULTS_4e9.txt)

Let $A(p)$ be the least prime $s>2$ with $p\mid s-2$ and $p^2\nmid s-2$, and $B(p)$ the least prime $s>2$ with $p^2\mid s-2$. Both exist by Dirichlet's theorem. Since $S(p)=\min(A(p),B(p))$, the exact target is **$A(p)<B(p)$ for every remaining base**. Equivalently, every prime endpoint $r=2+mp^2$ must have an earlier prime $2+jp$ with $1\le j<mp$. It suffices to check this at the first such endpoint, where every earlier qualifying prime automatically has $p\nmid j$. A lower bound on the number of exact-valuation primes below a common cutoff $X>B(p)$ allows all of them to occur after $B(p)$. [Subbarao–Yip, Conjecture 5.9 and Remark 5.10](https://www.math.ualberta.ca/subbarao/documents/Subbarao_Yip1989.pdf#page=10) · [Project discussion](cubes/PrimeCubes/FordLuca/README.md)

## What the weighted estimate must show

A sufficient square test is a prime $2+jp$ with $1\le j<p$, equivalently $2<S(p)<p^2$ for $p>2$. Write $x=p^2$, $w(n)=1-n/x$ and $W_p(x)=\sum_{n<x,\ n\equiv2\bmod p}\Lambda(n)w(n)$. The sum of $(\log s)w(s)$ over the desired primes equals $W_p(x)-(\log2)w(2)-R_p(x)$, where $R_p$ counts higher prime powers in the same class with the same weights. Strict positivity is necessary and sufficient. At this cutoff the entire subclass $2\bmod p^2$ contributes just $n=2$.

There is a modest sharpening here. If $\ell^a<x$, $a\ge2$, then $\ell<p$. The congruence $\ell^a\equiv2\bmod p$ has at most $a$ roots in the field, and each contributes at most $\log x/a$. Summing over exponents gives $R_p(x)\le\lfloor\log_2 x\rfloor\log x$. Thus a lower bound $W_p(p^2)>(\log2)w(2)+\lfloor\log_2 x\rfloor\log x$ would suffice. The smoothed main term is $x/(2(p-1))\sim p/2$. A uniform one-sided error at most $(1/2-\eta)p$ for some fixed $0<\eta<1/2$ would deliver the prime for all sufficiently large $p$. The cost of discarding higher powers is already $o(p)$.

In the project's exact count take $h$ a positive integer, $x=(ph)^2$, and the smallest permitted logarithmic bound $2\log p$. If $N$ counts primes $s<x$ with $p\parallel s-2$, the proved inequality becomes

$$
N\log x\ \ge\ \frac{ph^2}{2}
 -ph\left(8.06+\tfrac83\log p\right)
 -\left(15.87+3\log x+8\log p\right).
$$

Row 5b uses $h=8\lfloor\log_2 p\rfloor$ and obtains a witness for every prime $p\ge8192$. At $h=1$ the displayed right side is negative. Even the first loss alone requires $h>16.12+\tfrac{16}{3}\log p$ for positivity. Taking $h=\lceil D\log p\rceil$ works eventually for $D>16/3$, but gives a cutoff of order $p^2\log^2 p$. Removing the global prime-power allowance and evaluating the single term in the subclass exactly still leaves the character-sum error for modulus $p$. [Exact progression count and loss](cubes/PrimeCubes/FordLuca/ProgressionCount.lean)

The usual unsmoothed GRH bound illustrates the scales separately. For an error allowance $C\sqrt{x}\log^2(px)$ against $x/(p-1)$ at $x=c p^2(\log p)^k$, their ratio is asymptotic to $(9C/\sqrt c)(\log p)^{2-k/2}$ for fixed $c>0,k$. This comparison gives eventual positivity for $k>4$, or at $k=4$ with $\sqrt c>9C$. At $k=0$ the ratio grows without bound. Smoothing saves a logarithm in the error and lowers the cutoff exponent from four to two. Neither estimate yields a positive lower bound at any fixed multiple of $p^2$. This calculation limits the estimates used here. Whether a different argument from GRH could suffice remains open. [Lee, explicit prime number theorem in arithmetic progressions](https://doi.org/10.1093/qmath/haad031)

## The range still to be settled

Parity gives $S(p)=P(p+2,2p)$, where $P(a,q)$ denotes the ordinary least prime in a reduced class. This choice removes the prime 2 from the start. Lamzouri, Li and Soundararajan give the explicit GRH inequality $S(p)\le((p-1)\log(2p))^2$. Fourier optimization improves the asymptotic leading constant to below $8/9$ on the same scale. At a failure $S(p)=2+mp^2$, so $m<\log^2(2p)$. Also $m$ is odd and $m\not\equiv1\bmod3$, since $p^2\equiv1\bmod3$. Thus $m\equiv3,5\bmod6$, and the first possible endpoint is $3p^2+2$. Even this fixed multiplier stays within both upper bounds as $p$ grows. [Lamzouri–Li–Soundararajan, Corollary 1.2](https://arxiv.org/pdf/1309.3595#page=3) · [Fourier optimization, Theorem 3](https://arxiv.org/html/2404.08380v2#S1.SS2)

The $t=1$, $q=p$, $a=2$ case of Barthel–Müller Conjecture 2 predicts a prime in $(p,p^2)$ for this class and directly supplies the square test. Chowla's uniform least-prime conjecture $P(a,q)\ll_\varepsilon q^{1+\varepsilon}$ also suffices by taking $q=2p$ and any $0<\varepsilon<1$. Even $P(p+2,2p)\le C(2p)^{2-\delta}$ puts $S(p)<p^2$ once $p^\delta>C2^{2-\delta}$. Explicit constants matter for joining this range to the finite check. The relevant least-prime modulus is $2p$ here. An upper bound for the first square-class prime instead bounds $B(p)$ from above. [Barthel–Müller, Conjecture 2](https://doi.org/10.1080/00029890.2022.2116250) · [Banks–Pomerance, §2, on least-prime conjectures](https://math.dartmouth.edu/~carlp/CarmAPs6.pdf#page=2)

Subbarao–Yip themselves invoke Schinzel's hypothesis $H_2$ in Remark 5.10. Their §4 formulation promises a prime in every reduced column of $1,\ldots,n^2$. In column 2 modulo $p$, the prime 2 already fulfills that promise. Using column $p+2$ modulo $2p$ removes 2 but gives only $S(p)<4p^2$, leaving the candidate $3p^2+2$. The Barthel–Müller interval above avoids this endpoint issue explicitly. [Subbarao–Yip, statement of $H_2$](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Yip1989.pdf#page=7) · [Remark 5.10](https://www.math.ualberta.ca/~subbarao/documents/Subbarao_Yip1989.pdf#page=10)

The narrower route would prove an earlier prime only when $2+mp^2$ is prime, for the surviving multipliers $m<\log^2(2p)$. This endpoint condition could replace a uniform subquadratic theorem. The current counts use the modulus and the cutoff without exploiting the primality of that endpoint. I found no pointwise GRH theorem that supplies this comparison, even for $m=3$.
