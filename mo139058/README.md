# MathOverflow 139058: repeating orbits of the prime-pair map

The question was posed by yberman in 2013 (<https://mathoverflow.net/questions/139058>); its Left to Solve id is `mo-139058`.

Start with distinct primes `p < q` and put `D = q − p`. Then `A(p, q) = {m + n : mp + nq = 1}` is the residue class `p⁻¹ (mod D)`, and `f(p, q)` is the pair of its two least primes. The question asks whether iterating `f` always reaches a repetition. The author shows that any repetition is a fixed point or a 2-cycle.

## Computations (2026-12-05)

`orbits.py LIMIT` follows every pair of primes `p < q < LIMIT` until it repeats.

**Below 2000:**
- All 45,753 pairs repeat.
- The longest transient is 317 steps, from `(1597, 1951)`.
- Gaps can explode before the orbit settles: `(487, 1549)` passes through a pair whose gap has about 440 digits.
- 24,044 distinct terminal cycles occur.

In the long transients the gap doubles at each step. This is the regime that the upstream reduction R2 isolates. Above about 10²⁴ the primality test is a 12-base strong-probable-prime test, so those extreme orbits are not proven.

## Bounded gaps, for primes of any size

`f(p, p + D)` depends only on `D` and on `p⁻¹ mod D`. So for a fixed gap bound `B`, every pair of primes at distance at most `B` maps in one step to one of finitely many explicit pairs. These are the two least primes of each unit class `r mod D` with `D ≤ B`. Following those finitely many orbits therefore covers every pair, however large `p` is. `bounded_gap.py B` does this:

| B | residue starts | largest number in any orbit | longest transient |
|---|---:|---:|---:|
| 30 | 278 | 15 digits | 23 |
| 58 | 1,028 | 16 digits, all below 2⁸⁰ | 23 |
| 100 | 3,044 | 57 digits | 59 |

**Claim (computational, to be certified in Lean):** every pair of primes at distance at most 58 has a repeating orbit.

The bound 58 is the largest for which every number in the orbits stays below 2⁸⁰, the range of the project's kernel-checkable Lucas certificates. Gap 59 already reaches 24 digits.

This extends the classical case of gaps 1, 2 and 4, which is LTS R1.H1.

## The first prime can be arbitrarily late (Astra)

**Statement:** fix a prime `p ≥ 5` and `K ≥ 1`. Then there are infinitely many primes `q = p + D`, with `6 ∣ D`, such that every element of the class `p⁻¹ (mod D)` below `K·D` is composite.

**Proof:**
1. Impose `D ≡ −1 (mod p)`. Then `r = (D + 1)/p` is the least positive inverse of `p` mod `D`, and `p(r + jD) = 1 + (1 + pj)D`.
2. For each `j < K`, pick a distinct prime `ℓ_j > p(1 + pK) + 6` and impose `D ≡ −(1 + pj)⁻¹ (mod ℓ_j)`. Then `ℓ_j ∣ r + jD`, so `r + jD` is a proper multiple of `ℓ_j` once `D` is large.
3. The conditions mod 6, `p` and the `ℓ_j` combine into one residue class for `q`. It is a unit class: `q ≡ p` mod 2 and 3, `q ≡ −1` mod `p`, and `q ≢ 0` mod `ℓ_j` because `ℓ_j > p(1 + pj) − 1`.
4. Dirichlet's theorem gives infinitely many primes `q` in that class.

The condition `D ≡ 6 (mod 12)` can be imposed as well.

**Consequence:** no argument of the form "the first prime of the class is below `C·D`" can bound the gap growth. The construction controls where the first prime lands, not the distance to the second.

## Status

The general question stays open. A non-repeating orbit would have to double its gap forever (R2). Ruling that out means showing that an infinite chain of primality conditions on modular inverses cannot all hold. That is a prime-pattern problem, and no covering-congruence obstruction to it is known.
