# Erdős 931 and the prime between two blocks

## Formal target and known results

The prime-between-blocks variant remains open. The project’s supplied prime-interval theorem covers a wider range than the one obtained by applying it to the two starting points alone. A counterexample would have to put the *whole second block* inside the same prime gap as the first. Write $n=n_1$, $d=n_2-n_1$, $a=k_1$, and $b=k_2$, so $3\le b\le a\le d$.

The local formal-conjectures source gives the following declaration inside `namespace Erdos931`. Both endpoints are included. [Formal Conjectures, problem 931](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/931.lean)

```lean
theorem erdos_931.variants.exists_prime (k₁ k₂ n₁ n₂ : ℕ) (h₁ : k₂ ≤ k₁) (h₂ : 3 ≤ k₂)
    (h₃ : n₁ + k₁ ≤ n₂) (h₄ : (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors) :
    ∃ (p : ℕ), p.Prime ∧ n₁ ≤ p ∧ p ≤ n₂ := by
  sorry
```

## Consequences of matching prime divisors

If $q$ were a prime entry of the second block, equality of supports would make $q$ divide a positive entry of the first block, all of which are smaller than $q$. Thus any prime in $[n,n+d+b]$ already proves the conclusion. In particular the project's supplied bound rules out $d+b\ge 3n^{2/3}$ for $n\ge4096$.

A common prime divides some positive difference $d+j-i$. Consequently all common primes are at most $D=d+b-1$. More precisely, every prime dividing $n+d+j$ is at most $d+j-1$, and every prime dividing $n+i$ divides some integer in $[d+1-i,d+b-i]$. These assertions use equality of supports alone. Sylvester–Schur supplies a prime greater than $a$ in the first block if $n+1>a$, but $D$ can be much larger than $a$.

Laishram and Shorey's Theorem 1(a) supplies a prime exceeding $2a$ as soon as $n+1>\max(a+13,279a/262)$. Hence in that range equal supports require $d+b\ge 2a+2$. In particular this eliminates adjacent blocks ($d=a$) and many configurations with an intervening gap. In the remaining RH-close range with $n\ge4096$ we have $a\le d<3n^{2/3}\le 3n/16$, which ensures the theorem's numerical hypotheses. [Laishram and Shorey, *Acta Arithmetica* 120 (2005), Theorem 1](https://www.isid.ac.in/~shanta/PAPERS/ActaPCons.pdf)

## Finite computation

## Remaining cases
