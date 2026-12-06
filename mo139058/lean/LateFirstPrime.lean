import Mathlib

/-!
# MathOverflow 139058: the first prime of the reciprocal class can be arbitrarily late

For distinct primes `p < q`, `A(p, q)` is the class `{s : s p ≡ 1 (mod q - p)}`, and the map of the
question takes its two least primes. Fix a prime `p ≥ 5` and any `K`. Then there are arbitrarily
large primes `q` with `6 ∣ q - p` for which **no** member `s < K (q - p)` of that class is prime.
So no bound of the form "first prime `< C (q - p)`" holds.

**Construction** (Astra, ASTRA_MO139058.md):
1. Take `K` distinct primes `ℓ_j > p (1 + p K) + 6`.
2. By the Chinese remainder theorem choose `D ≡ 0 (mod 6)`, `D ≡ -1 (mod p)` and
   `D ≡ -(1 + p j)⁻¹ (mod ℓ_j)`.
3. Dirichlet's theorem gives a prime `q` in the induced unit class, with `D = q - p`.
4. Then `r = (D + 1)/p` is the inverse of `p` mod `D`, and `p (r + j D) = 1 + (1 + p j) D` is
   divisible by `ℓ_j`. So every `r + j D`, `j < K`, is a proper multiple of `ℓ_j`.

Build: from `cubes/PrimeCubes`, `lake env lean ../../mo139058/lean/LateFirstPrime.lean`.
-/

namespace MO139058

/-- Increasing primes above `B`. -/
noncomputable def ell (B : ℕ) : ℕ → ℕ
  | 0 => Nat.find (Nat.exists_infinite_primes (B + 1))
  | j + 1 => Nat.find (Nat.exists_infinite_primes (ell B j + 1))

lemma ell_prime (B j : ℕ) : (ell B j).Prime := by
  cases j with
  | zero => exact (Nat.find_spec (Nat.exists_infinite_primes (B + 1))).2
  | succ j => exact (Nat.find_spec (Nat.exists_infinite_primes (ell B j + 1))).2

lemma ell_lt_succ (B j : ℕ) : ell B j < ell B (j + 1) :=
  Nat.lt_of_succ_le (Nat.find_spec (Nat.exists_infinite_primes (ell B j + 1))).1

lemma ell_strictMono (B : ℕ) : StrictMono (ell B) := strictMono_nat_of_lt_succ (ell_lt_succ B)

lemma lt_ell (B j : ℕ) : B < ell B j := by
  induction j with
  | zero => exact Nat.lt_of_succ_le (Nat.find_spec (Nat.exists_infinite_primes (B + 1))).1
  | succ j ih => exact ih.trans (ell_lt_succ B j)

/-- The residue `-(1 + p j)⁻¹ mod ℓ`. -/
noncomputable def cres (p ℓ j : ℕ) : ℕ := (-((1 + p * j : ℕ) : ZMod ℓ)⁻¹).val

/-- Moduli `6, p, ℓ_0, ℓ_1, …` indexed by `0, 1, 2, …`. -/
noncomputable def modulus (p B : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 6 else if i = 1 then p else ell B (i - 2)

/-- Residues `0, p - 1, cres …`. -/
noncomputable def residue (p B : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else if i = 1 then p - 1 else cres p (ell B (i - 2)) (i - 2)

lemma coprime_six {n : ℕ} (hn : n.Prime) (h5 : 5 ≤ n) : Nat.Coprime 6 n := by
  refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hn).2 fun h => ?_)
  have := Nat.le_of_dvd (by norm_num) h
  rcases (by omega : n = 5 ∨ n = 6) with rfl | rfl
  · norm_num at h
  · norm_num at hn

lemma pairwise_coprime {p B : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hB : p + 6 ≤ B) (K : ℕ) :
    (List.range (K + 2)).Pairwise (Function.onFun Nat.Coprime (modulus p B)) := by
  refine (List.nodup_range).pairwise_of_forall_ne fun i _ j _ hij => ?_
  have hl : ∀ k, (ell B k).Prime ∧ p + 6 < ell B k := fun k => ⟨ell_prime B k, by have := lt_ell B k; omega⟩
  -- all moduli are pairwise distinct primes, except 6 which is coprime to all of them
  have key : ∀ a b, a ≠ b → Nat.Coprime (modulus p B a) (modulus p B b) := by
    intro a b hab
    unfold modulus
    rcases Nat.lt_trichotomy a 1 with ha | rfl | ha <;> rcases Nat.lt_trichotomy b 1 with hb | rfl | hb
    · omega
    · have : a = 0 := by omega
      subst this; simpa using coprime_six hp hp5
    · have : a = 0 := by omega
      subst this
      simp only [if_true, show b ≠ 0 by omega, show b ≠ 1 by omega, if_false]
      exact coprime_six (hl _).1 (by have := (hl (b - 2)).2; omega)
    · have : b = 0 := by omega
      subst this; simpa using (coprime_six hp hp5).symm
    · exact absurd rfl hab
    · simp only [show (1 : ℕ) ≠ 0 by omega, if_false, if_true, show b ≠ 0 by omega,
        show b ≠ 1 by omega]
      exact (Nat.coprime_primes hp (hl _).1).2 (by have := (hl (b - 2)).2; omega)
    · have : b = 0 := by omega
      subst this
      simp only [show a ≠ 0 by omega, show a ≠ 1 by omega, if_false, if_true]
      exact (coprime_six (hl _).1 (by have := (hl (a - 2)).2; omega)).symm
    · simp only [show a ≠ 0 by omega, show a ≠ 1 by omega, if_false, show (1 : ℕ) ≠ 0 by omega,
        if_true]
      exact (Nat.coprime_primes (hl _).1 hp).2 (by have := (hl (a - 2)).2; omega)
    · simp only [show a ≠ 0 by omega, show a ≠ 1 by omega, show b ≠ 0 by omega,
        show b ≠ 1 by omega, if_false]
      exact (Nat.coprime_primes (hl _).1 (hl _).1).2
        ((ell_strictMono B).injective.ne (by omega))
  exact key i j hij

/-- **Late first prime.** -/
theorem late_first_prime {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (K N : ℕ) :
    ∃ q : ℕ, q.Prime ∧ N < q ∧ p < q ∧ 6 ∣ q - p ∧
      ∀ s : ℕ, s < K * (q - p) → s * p ≡ 1 [MOD q - p] → ¬ s.Prime := by
  set B := p * (1 + p * K) + 6 with hBdef
  have hpB : p + 6 ≤ B := by
    have : p ≤ p * (1 + p * K) := Nat.le_mul_of_pos_right p (by positivity)
    omega
  set l := List.range (K + 2) with hl
  obtain ⟨D0, hD0⟩ := Nat.chineseRemainderOfList (residue p B) (modulus p B) l
    (pairwise_coprime hp hp5 hpB K)
  set M := (l.map (modulus p B)).prod with hM
  have hmem : ∀ i, i < K + 2 → i ∈ l := fun i hi => List.mem_range.2 hi
  have hdvdM : ∀ i, i < K + 2 → modulus p B i ∣ M := fun i hi =>
    List.dvd_prod (List.mem_map.2 ⟨i, hmem i hi, rfl⟩)
  have hmod_pos : ∀ i, 0 < modulus p B i := by
    intro i; unfold modulus; split_ifs
    · norm_num
    · exact hp.pos
    · exact (ell_prime B _).pos
  have hM0 : M ≠ 0 := by
    rw [hM]; refine List.prod_ne_zero ?_
    intro h; obtain ⟨i, _, hi⟩ := List.mem_map.1 h; exact (hmod_pos i).ne' hi
  have hl_lt : ∀ j, j < K → 1 + p * j < ell B j ∧ p * (1 + p * j) < ell B j := by
    intro j hj
    have h1 := lt_ell B j
    have h2 : p * (1 + p * j) ≤ p * (1 + p * K) := Nat.mul_le_mul_left _ (by nlinarith)
    constructor <;> nlinarith
  -- the unit class
  have hcop : Nat.Coprime (p + D0) M := by
    rw [hM, Nat.coprime_list_prod_right_iff]
    intro m hm
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    have hi' := List.mem_range.1 hi
    have hres := hD0 i hi
    have hshift : p + D0 ≡ p + residue p B i [MOD modulus p B i] := Nat.ModEq.add_left p hres
    rw [Nat.Coprime, hshift.gcd_eq]
    unfold modulus residue
    split_ifs with h0 h1
    · simpa using (coprime_six hp hp5).symm
    · rw [show p + (p - 1) = (p - 1) + 1 * p by omega, Nat.gcd_add_mul_right_left]
      have : Nat.Coprime (p - 1) p := by
        have := Nat.coprime_self_add_left.2 (Nat.coprime_one_left (p - 1))
        rw [show p - 1 + 1 = p by have := hp.two_le; omega] at this
        exact this.symm
      exact this
    · set j := i - 2
      have hj : j < K := by omega
      have hℓ := ell_prime B j
      haveI := Fact.mk hℓ
      rw [← Nat.Coprime, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hℓ, ← ZMod.natCast_eq_zero_iff]
      push_cast
      unfold cres
      rw [ZMod.natCast_zmod_val]
      intro hz
      have hne : ((1 + p * j : ℕ) : ZMod (ell B j)) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]
        exact fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by have := (hl_lt j hj).1; omega)
      have : ((p * (1 + p * j) - 1 : ℕ) : ZMod (ell B j)) = 0 := by
        have h1 : (p : ZMod (ell B j)) = ((1 + p * j : ℕ) : ZMod (ell B j))⁻¹ := by
          rw [← sub_eq_zero, ← hz]; ring
        have h2 : 1 ≤ p * (1 + p * j) := Nat.one_le_iff_ne_zero.2 (by positivity)
        rw [Nat.cast_sub h2, Nat.cast_mul, h1, inv_mul_cancel₀ hne]; simp
      rw [ZMod.natCast_eq_zero_iff] at this
      have hpos : 0 < p * (1 + p * j) - 1 := by
        have : 2 ≤ p * (1 + p * j) := by nlinarith [hp.two_le]
        omega
      exact absurd (Nat.le_of_dvd hpos this) (by have := (hl_lt j hj).2; omega)
  -- Dirichlet
  obtain ⟨q, hqN, hq, hqmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (N + p + p * (ell B K + 1)) hM0 hcop
  set D := q - p with hD
  have hqD : q = p + D := by omega
  have hDM : D ≡ D0 [MOD M] := by
    rw [hqD] at hqmod; exact Nat.ModEq.add_left_cancel' p hqmod
  have hDi : ∀ i, i < K + 2 → D ≡ residue p B i [MOD modulus p B i] := fun i hi =>
    (Nat.ModEq.of_dvd (hdvdM i hi) hDM).trans (hD0 i (hmem i hi))
  have h6 : D ≡ 0 [MOD 6] := by simpa [modulus, residue] using hDi 0 (by omega)
  have hpD : D ≡ p - 1 [MOD p] := by simpa [modulus, residue] using hDi 1 (by omega)
  have hDbig : p * (ell B K + 1) < D := by omega
  refine ⟨q, hq, by omega, by omega, Nat.modEq_zero_iff_dvd.1 h6, ?_⟩
  intro s hs hsp hsprime
  -- `p ∣ D + 1` and `r = (D + 1)/p`
  have hp1 : p ∣ D + 1 := by
    have := Nat.ModEq.add_right 1 hpD
    rw [show p - 1 + 1 = p by have := hp.two_le; omega] at this
    exact (Nat.modEq_zero_iff_dvd.1 (this.trans (Nat.modEq_zero_iff_dvd.2 dvd_rfl)))
  obtain ⟨r, hr⟩ := hp1
  have hcopD : Nat.Coprime D p := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    have : p ∣ 1 := by
      have h := (Nat.dvd_add_right hd).1 ⟨r, hr⟩
      exact h
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  have hrp : r * p ≡ 1 [MOD D] := by
    rw [show r * p = D + 1 by rw [hr]; ring]
    show (D + 1) % D = 1 % D
    exact Nat.add_mod_left D 1
  have hsr : s ≡ r [MOD D] := Nat.ModEq.cancel_right_of_coprime hcopD (hsp.trans hrp.symm)
  have hrD : r < D := by
    have : p * r = D + 1 := hr.symm
    nlinarith
  have hrbig : ell B K < r := by nlinarith
  obtain ⟨j, hs_eq⟩ : ∃ j, s = r + D * j := by
    refine ⟨s / D, ?_⟩
    have := Nat.mod_add_div s D
    rw [show s % D = r from by rw [hsr]; exact Nat.mod_eq_of_lt hrD] at this
    exact this.symm
  have hjK : j < K := by
    by_contra hjK
    push Not at hjK
    have : D * K ≤ D * j := Nat.mul_le_mul_left D hjK
    nlinarith
  have hℓ := ell_prime B j
  haveI := Fact.mk hℓ
  -- `ℓ_j ∣ p s`
  have hDj := hDi (j + 2) (by omega)
  simp only [modulus, residue, show j + 2 ≠ 0 by omega, show j + 2 ≠ 1 by omega, if_false,
    show j + 2 - 2 = j by omega] at hDj
  have hdiv : ell B j ∣ p * s := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hDz : (D : ZMod (ell B j)) = -((1 + p * j : ℕ) : ZMod (ell B j))⁻¹ := by
      rw [(ZMod.natCast_eq_natCast_iff _ _ _).2 hDj]
      unfold cres; rw [ZMod.natCast_zmod_val]
    have hne : ((1 + p * j : ℕ) : ZMod (ell B j)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by have := (hl_lt j hjK).1; omega)
    have hps : p * s = 1 + (1 + p * j) * D := by rw [hs_eq]; nlinarith [hr]
    rw [hps]; push_cast
    rw [show ((1 : ZMod (ell B j)) + (1 + (p : ZMod (ell B j)) * j) * D)
        = 1 + ((1 + p * j : ℕ) : ZMod (ell B j)) * D by push_cast; ring, hDz, mul_neg,
      mul_inv_cancel₀ hne]
    ring
  have hℓs : ell B j ∣ s := by
    rcases (Nat.Prime.dvd_mul hℓ).1 hdiv with h | h
    · exact absurd (Nat.le_of_dvd hp.pos h) (by have := lt_ell B j; omega)
    · exact h
  have hsℓ : ell B j < s := by
    have : ell B j < ell B K := ell_strictMono B hjK
    omega
  exact absurd ((Nat.prime_dvd_prime_iff_eq hℓ hsprime).1 hℓs) (by omega)

end MO139058
