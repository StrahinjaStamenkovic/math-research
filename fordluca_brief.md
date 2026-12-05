# Ford–Luca under GRH without the Ford–Konyagin–Luca prime-chain theorem — Claude's proposed route (2026-12-03)

Goal: Conj2 (every prime power pᵃ, a ≥ 1, has a prime q with pᵃ | q−1 and F(q) < p^{a+1}), where F is the largest
proper prime power in the Pratt tree. In Lean F follows Ford–Luca's recursive definition: simple primes r ∥ q−1
contribute F(r), and proper parts s^b ∥ q−1 (b ≥ 2) contribute s^b. Already proved in Lean: Conj2 ⇒ Conj1 (their
Theorem 1) and Lemma 1.1.

Available explicit GRH inputs (Lean, kernel-checked):
- φ(q)·classSum(q,a,x) ≥ x/2 − √x/20 − 3 − ω(q) log x − (φ(q)−1)·B(q,x) for (a,q) = 1, x ≥ 144, where
  classSum = Σ_{n<x, n≡a (q)} Λ(n)(1−n/x) and B(q,x) = (√x+2+3/x)(2/3)(log q + 5/3) + log x + 1.6.
- The same ingredients give the matching upper bound φ(q)·classSum ≤ x/2 + √x/20 + 3 + (φ(q)−1)·B(q,x).
- ppSum(x) = Σ_{n<x, n not prime} Λ(n) ≤ log4·(√x + x^{1/3} + x^{1/4} log x/log 2).

Route:
- R1 (x = p^{2a+1}). A prime q < x with pᵃ ∥ q−1 has F(q) < p^{a+1} by their (1.1). The weighted count
  classSum(pᵃ) − classSum(p^{a+1}) − ppSum is positive when √p ≫ a log p.
- R2 (x = p^{ua}, u ≈ 2.05–2.4, Y = p^{a+1}). For q < x with pᵃ ∥ q−1, F(q) ≥ Y forces one of:
  - (A) a proper prime power n = s^b ≥ Y with n ∥ q−1. The number of such q is ≤ Σ_{n ≥ Y} (x/(pᵃ n) + 1).
  - (B) a simple prime r ∥ q−1 with F(r) ≥ Y.

  Chain lemma: let D(r₁) be the primes with r₁ in their tree via simple edges (r₁ ≥ 5 odd). Then
  Σ_{r ∈ D(r₁)} r⁻² ≤ 2 r₁⁻². Proof: each r ≠ r₁ is m r' + 1 with r' ∈ D, m ≥ 2 even, and Σ_{m even} m⁻² ≤ 1/2.
  F(r) ≥ Y ⇒ r ∈ D(r₁) for some prime r₁ with a proper prime power n ≥ Y, n ∥ r₁ − 1. Hence
  Σ_{bad r} r⁻² ≤ 2·ζ(2)·Σ_{n ≥ Y proper pp} n⁻² ≈ Y^{−3/2}, and #(B) ≤ Σ_{r ≤ T bad} (x/(pᵃ r) + 1) ≤ (x/pᵃ + 1)·T·Σ_bad r⁻²
  with T = x/pᵃ.
- Numerically (Claude's quick model), R1 ∪ R2 covers every (p, a) except 1146 pairs: p ≤ 3917, pᵃ ≤ 2^45
  (e.g. p = 2: a ≤ 45; p = 3: a ≤ 28; p ≥ 79: a ≤ 4). Those get explicit witnesses q = k pᵃ + 1, k < pᵃ, p ∤ k, each with a
  Pocklington certificate. The kernel checks ~2000 modexps per 7 s.
