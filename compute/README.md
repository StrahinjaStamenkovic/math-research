# Computations (C, OpenMP)

Build with `gcc -O3 -march=native -fopenmp <file>.c -o <name> -lm`. The runs below used gcc 13
on 16 threads under WSL Ubuntu 24.04. Results are in [RESULTS_4e9.txt](RESULTS_4e9.txt).

## `leastprime.c`: the least prime in the class `k (mod p)`, k = 1, 2

For every prime `p ≤ N`, the program finds the least prime `s > k` with `s = k + j p` and flags
`p | j`, that is, `s ≡ k (mod p²)`.
- A candidate is rejected only when trial division or a failed base-2 strong-probable-prime test
  proves it composite.
- Every least prime found is confirmed by a deterministic 12-base Miller–Rabin test.
- `leastprime_check.py` is an independent Python reference; the two agree on every statistic at N = 10^5.

**Result, N = 4·10^9 (189,961,812 primes, 132 s):** no failures for k = 1 or k = 2. The
largest j needed is 418 for k = 1 and 403 for k = 2.

Combined with the Lean theorem `ShiftCriterion.criterion`, any counterexample to Pomerance's
ordered conjecture (`p_n − 1 ∣ ∏_{i<n} p_i(p_i − 1)`) or to Subbarao–Yip's Conjecture 5.9 must
come from a prime `p > 4·10^9`.

## `forced.c`: Yip's forced sequences

The terms are the primes `q` such that `q − k` is a product of distinct earlier terms.
- k = 2 is OEIS A110358. If `Φ₂(x) = m` has a unique solution, then `q_n² | x` for every term
  (Subbarao–Yip Thm 5.4).
- k = 6 is Yip's `q_{6,n}`. The same divisibility holds by Yip's thesis, Thm 2.4.7.

**Result, N = 4·10^9:**
- k = 2: 1,049,720 terms. A singleton input of `Φ₂` would exceed `10^18855295`, compared with
  `10^120000` in the literature. The first 49,745 terms agree with the earlier Python enumeration.
- k = 6: 1,887 terms, written to `../oeis/forced_k6.txt`. A singleton input of `Φ₆` would exceed
  `10^31985`. The first 179 terms agree with the Python enumeration.
