# Reciprocals and prime gaps in MathOverflow 139058

For a pair of primes with lower endpoint $p$ and gap $D$, the next pair consists of the first two primes congruent to $p^{-1}$ modulo $D$. This follows by substituting $m=s-n$ in the Bézout identity. Write $D_n$ for the gap at iterate $n$, with $n=0$ at the input. [Original question and code, yberman (2013)](https://mathoverflow.net/questions/139058)

## Orbit structure and finite-gap certificates

## Computational experiments

## Successively doubled moduli

## Analytic bounds and remaining question

**A genuine orbit can start with an arbitrarily late first prime.** Fix a prime $p\ge5$ and an integer $K\ge1$. Infinitely many primes $q=p+D$ have $6\mid D$ and first reciprocal-class prime greater than $KD$. The input is already the least prime in its own class once $D>p$.

To see this, prescribe $D\equiv0\pmod6$ and $D\equiv-1\pmod p$. The least positive inverse is $r=(D+1)/p$. For each $0\le j<K$, choose a distinct prime $\ell_j>p(1+pK)+6$ and impose $D\equiv-(1+pj)^{-1}\pmod{\ell_j}$. The Chinese remainder theorem gives one progression for $q=p+D$. Its residue is a unit at every modulus factor: at $2,3$ it equals $p$, at $p$ it equals $-1$, and at $\ell_j$ its numerator after multiplying by $1+pj$ is $p(1+pj)-1\ne0\pmod{\ell_j}$. Dirichlet therefore gives arbitrarily large prime $q$. Since $p(r+jD)=1+(1+pj)D$, each $r+jD$ for $j<K$ has the proper divisor $\ell_j$ for sufficiently large $q$. The next candidate exceeds $KD$. One may prescribe $D\equiv6\pmod{12}$ in place of $6\mid D$, so this obstruction already occurs for gaps congruent to $2$ modulo $4$. The construction controls the first prime's location. It gives no lower bound on the difference between the first two primes.
