# OEIS submission drafts (prepared 2026-12-05; submit from the user's OEIS account)

Everything below was computed locally. Each extension agrees exactly with every term already in
the OEIS b-file. Nothing has been submitted yet.

## 1. A229289: extend the b-file and add two comments

- **b-file:** `b229289_full.txt` has terms 1..102951, all terms < 5·10^7, 1.5 MB.
  `b229289_10000.txt` has terms 1..10000, 121 KB, if a smaller file is preferred. The current
  b-file has 1000 terms (Ray Chandler, 2017).
- **Method:** a sieve with the defining rule, cross-checked by factoring p−1.
  The code is `cubes/PrimeCubes/FordLuca/four_fixed_bound.py`.
- **Comment draft:**
  > The terms are exactly the primes q for which the largest proper prime power occurring in the
  > Pratt tree of q (Ford–Luca's f(q)) is at most 4. Since f(q) = 1 only for q = 2, 3, 7, 43,
  > infinitude of this sequence would answer Question 2 of Ford and Luca (2011), "Is there a
  > prime power p^a so that there are infinitely many primes q with f(q) = p^a?", with p^a = 4.
  > The sequence is finite if and only if n = 2*A027642(n) has a solution in positive even n
  > (A027642: denominators of Bernoulli numbers). Such a solution is unique, and twice the product
  > of the terms below 5*10^7 divides it, so it exceeds 10^731195. (Proved in Lean 4.)
- **Links:** Ford–Luca, "The number of solutions of λ(x) = n", Integers 11 (2011), arXiv:1010.5442.

## 2. A341858: add one comment

  > This sequence is finite if and only if the equation n = 2*A027642(n) (A027642 = denominators
  > of Bernoulli numbers) has a solution in positive even n. In that case the solution is unique
  > and is the largest term. More generally, for every k >= 1 the numbers n with n = k*A027642(n)
  > are at most one. All fixed sublevels of Ford–Luca's f are finite if and only if every
  > positive integer k occurs as n/A027642(n). (Proved in Lean 4.)

This reuses von Staudt–Clausen: A027642(n) = ∏ p over primes p with p−1 | n, for even n > 0.

## 3. A110358: extend the b-file, add a comment and a reference

- **b-file:** `b110358_full.txt` has terms 1..49745, all terms < 5·10^7, 714 KB. The current
  b-file has 10000 terms (Giovanni Resta). Two independent sieves agree; the code is
  `cubes/PrimeCubes/FordLuca/Schemmel/forced_primes.py`.
- **Comment draft:**
  > Using all 1049720 terms below 4*10^9, the bound in Subbarao and Yip's comment improves:
  > if Phi_2(x) = m has a unique solution, then x > 10^18855295.
- **Reference to add:** Lee-Wah Yip, *On Carmichael type problems for the Schemmel totients and
  some related questions*, Ph.D. thesis, University of Alberta, 1989, https://doi.org/10.7939/R33N20K73.

## 4. New sequence: Yip's forced sequence for the shift k = 6

- **Name:** Primes q_n with q_1 = 7, q_2 = 13, and q_{n+1} the smallest prime > q_n such that
  q_{n+1} − 6 divides q_1*q_2*...*q_n.
- **Data** (1887 terms below 4*10^9; full list in `forced_k6.txt`; C enumeration `compute/forced.c`):
  7, 13, 19, 97, 103, 109, 139, 727, 733, 739, 769, 1423, 1429, 2647, 5179, 9613, 9619, 9967,
  9973, 10009, 12907, 13933, 14323, 14503, 18493, 18583, 25447, 25453, 27043, 67339, …
- **Comment draft:**
  > Analog of A110358 for the Schemmel totient Phi_6 (A058026 is Phi_2). If Phi_6(x) = m has a
  > unique solution, then q_n^2 divides x for every n (Yip, Theorem 2.4.7). Yip conjectured the
  > sequence is infinite (Conjecture 5.8.1), which would give the analog of Carmichael's
  > conjecture for Phi_6. Under Dirichlet GRH, now a theorem, no x with 5 | Phi_6(x) > 0 satisfies
  > the analog of Pomerance's sufficient condition for a unique preimage (Lean 4 proof).
- Before submitting, extend the data further and check the definition against Yip's (2.4.5).
  Our closure enumeration is equivalent: each term depends only on smaller terms.

## Before any of these
- Lean proofs are public at https://github.com/StrahinjaStamenkovic/math-research. Add that link
  to the LINKS section wherever a comment says "(Proved in Lean 4)".
- OEIS style puts editorial comments in the comment field, signed with your name and date.
