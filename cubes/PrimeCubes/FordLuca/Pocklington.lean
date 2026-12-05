import FordLuca.Count

/-!
# Witnesses for small prime powers: Pocklington's criterion and the Pratt-tree bound

A witness for `(p, a)` is `q = k pᵃ + 1` with `0 < k < pᵃ`, `p ∤ k`, and a base `b` with
`b^(q−1) ≡ 1 (mod q)`, `gcd(b^((q−1)/p) − 1, q) = 1`. Then `q` is prime (Pocklington; the factor `pᵃ ≥ √q`) and
`F q ≤ max (p^a) k`.
-/

open Finset

namespace FordLuca

/-- Pocklington's criterion with a prime-power factor `pᵃ` of `q − 1` and `q < (pᵃ + 1)²`. -/
theorem pocklington {q p a b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hq2 : 2 ≤ q) (hF : p ^ a ∣ q - 1)
    (hsq : q < (p ^ a + 1) ^ 2) (hb1 : b ^ (q - 1) % q = 1) (hb2 : Nat.gcd (b ^ ((q - 1) / p) - 1) q = 1) :
    q.Prime := by
  by_contra hnp
  set r := q.minFac with hr
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have hrq : r ∣ q := Nat.minFac_dvd q
  have hr2 : r ^ 2 ≤ q := Nat.minFac_sq_le_self (by omega) hnp
  haveI : Fact r.Prime := ⟨hrp⟩
  -- `b^(q-1) = 1` in `ZMod r`
  have hmodq : b ^ (q - 1) ≡ 1 [MOD q] := by
    unfold Nat.ModEq; rw [hb1, Nat.mod_eq_of_lt (by omega)]
  have hmodr : b ^ (q - 1) ≡ 1 [MOD r] := Nat.ModEq.of_dvd hrq hmodq
  have hb1r : ((b : ZMod r)) ^ (q - 1) = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmodr
    push_cast at this; exact this
  have hb0 : (b : ZMod r) ≠ 0 := by
    intro h; rw [h, zero_pow (by omega)] at hb1r; exact zero_ne_one hb1r
  -- `b^((q-1)/p) ≠ 1` in `ZMod r`
  have hbpos : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · rw [h, zero_pow (by omega), Nat.zero_mod] at hb1; omega
    · exact h
  have hb2r : ((b : ZMod r)) ^ ((q - 1) / p) ≠ 1 := by
    intro h
    have h' : ((b ^ ((q - 1) / p) : ℕ) : ZMod r) = ((1 : ℕ) : ZMod r) := by push_cast; exact h
    rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm] at h'
    have hd : r ∣ b ^ ((q - 1) / p) - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ hbpos)).mp h'
    have := Nat.dvd_gcd hd hrq
    rw [hb2] at this
    exact hrp.one_lt.ne' (Nat.dvd_one.mp this)
  set o := orderOf (b : ZMod r) with ho
  have hoq : o ∣ q - 1 := orderOf_dvd_of_pow_eq_one hb1r
  have hnot : ¬ o ∣ (q - 1) / p := fun h => hb2r (orderOf_dvd_iff_pow_eq_one.mp h)
  -- hence `pᵃ ∣ o`
  have hpq1 : p ∣ q - 1 := (dvd_pow_self p (by omega)).trans hF
  have hq1 : q - 1 ≠ 0 := by omega
  have hpa : p ^ a ∣ o := by
    by_contra hpa
    apply hnot
    have ho0 : o ≠ 0 := by
      intro h; rw [h] at hoq; exact hq1 (Nat.eq_zero_of_zero_dvd hoq)
    have hdiv0 : (q - 1) / p ≠ 0 := by
      have := Nat.le_of_dvd (by omega) hpq1
      exact (Nat.div_pos this hp.pos).ne'
    rw [← Nat.factorization_le_iff_dvd ho0 hdiv0, Nat.factorization_div hpq1]
    intro ℓ
    have hle := (Nat.factorization_le_iff_dvd ho0 hq1).mpr hoq ℓ
    have hsub : ((q - 1).factorization - p.factorization) ℓ = (q - 1).factorization ℓ - p.factorization ℓ :=
      Finsupp.tsub_apply _ _ _
    rw [hsub, hp.factorization]
    by_cases hℓ : ℓ = p
    · subst hℓ
      have hlt : o.factorization ℓ < a := by
        by_contra h; push Not at h
        exact hpa ((hp.pow_dvd_iff_le_factorization ho0).mpr h)
      have haq : a ≤ (q - 1).factorization ℓ := (hp.pow_dvd_iff_le_factorization hq1).mp hF
      rw [Finsupp.single_eq_same]
      omega
    · rw [Finsupp.single_apply, if_neg (Ne.symm hℓ)]
      omega
  have hor : o ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one hb0
  have hr2' := hrp.two_le
  have hpar : p ^ a ≤ r - 1 := Nat.le_of_dvd (by omega) (hpa.trans hor)
  have : (p ^ a + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- Each contribution to the maximum comes from the prescribed power or a prime factor of `k`. -/
theorem F_le_of_witness {p a k q : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hq : q = k * p ^ a + 1) (hk : 0 < k)
    (hpk : ¬ p ∣ k) : F q ≤ max (p ^ a) k := by
  have hq2 : 2 ≤ q := by
    have := Nat.one_le_pow a p hp.pos
    rw [hq]; nlinarith
  have hY : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.pos
  rw [F_eq hq2]
  apply max_le (hY.trans (le_max_left _ _))
  rw [Finset.sup_le_iff]
  rintro ⟨r, hr⟩ _
  show (if 2 ≤ (q - 1).factorization r then r ^ (q - 1).factorization r else F r) ≤ max (p ^ a) k
  have hq1 : q - 1 = k * p ^ a := by omega
  have hrp := Nat.prime_of_mem_primeFactors hr
  have hrd := Nat.dvd_of_mem_primeFactors hr
  rw [hq1] at hrd ⊢
  have hk0 : k ≠ 0 := by omega
  have hpa0 : p ^ a ≠ 0 := pow_ne_zero _ hp.ne_zero
  by_cases hrpe : r = p
  · subst hrpe
    have hv : (k * r ^ a).factorization r = a := by
      rw [Nat.factorization_mul hk0 hpa0, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpk,
        hrp.factorization_pow, Finsupp.single_eq_same, zero_add]
    rw [hv]
    split_ifs with h2
    · exact le_max_left _ _
    · have hrpow : r ≤ r ^ a := Nat.le_self_pow (by omega) r
      exact (F_le r hrp.two_le).trans ((by omega : r - 1 ≤ r ^ a).trans (le_max_left _ _))
  · have hrk : r ∣ k := by
      rcases (Nat.Prime.dvd_mul hrp).mp hrd with h | h
      · exact h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hrp hp).mp (hrp.dvd_of_dvd_pow h)) hrpe
    have hv : (k * p ^ a).factorization r = k.factorization r := by
      rw [Nat.factorization_mul hk0 hpa0, Finsupp.add_apply, hp.factorization_pow,
        Finsupp.single_apply, if_neg (Ne.symm hrpe), add_zero]
    rw [hv]
    split_ifs with h2
    · exact (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd k r)).trans (le_max_right _ _)
    · have hrle : r ≤ k := Nat.le_of_dvd hk hrk
      exact ((F_le r hrp.two_le).trans (by omega : r - 1 ≤ k)).trans (le_max_right _ _)

theorem F_lt_of_witness {p a k q : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hq : q = k * p ^ a + 1) (hk : 0 < k)
    (hpk : ¬ p ∣ k) (hkY : k < p ^ (a + 1)) : F q < p ^ (a + 1) :=
  (F_le_of_witness hp ha hq hk hpk).trans_lt
    (max_lt (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _)) hkY)

/-- Modular exponentiation with fuel (kernel-friendly). -/
def powModAux (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | k + 1, b, e, acc => powModAux m k (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)

lemma powModAux_spec (m : ℕ) : ∀ k b e acc, e < 2 ^ k →
    powModAux m k b e acc % m = acc * b ^ e % m := by
  intro k
  induction k with
  | zero =>
    intro b e acc he
    simp only [pow_zero, Nat.lt_one_iff] at he
    subst he; simp [powModAux]
  | succ k ih =>
    intro b e acc he
    simp only [powModAux]
    rw [ih _ _ _ (by rw [pow_succ] at he; omega)]
    have hsplit : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    have hbb : (b * b % m) ^ (e / 2) ≡ (b ^ 2) ^ (e / 2) [MOD m] :=
      Nat.ModEq.pow _ (by rw [sq]; exact Nat.mod_modEq _ _)
    split_ifs with h
    · have h1 : acc * b % m ≡ acc * b [MOD m] := Nat.mod_modEq _ _
      have := Nat.ModEq.mul h1 hbb
      show _ ≡ _ [MOD m]
      refine this.trans ?_
      have : acc * b * (b ^ 2) ^ (e / 2) = acc * b ^ e := by
        conv_rhs => rw [hsplit, h, pow_succ, pow_mul]
        ring
      rw [this]
    · have h0 : e % 2 = 0 := by omega
      have := Nat.ModEq.mul_left acc hbb
      show _ ≡ _ [MOD m]
      refine this.trans ?_
      have : acc * (b ^ 2) ^ (e / 2) = acc * b ^ e := by
        conv_rhs => rw [hsplit, h0, add_zero, pow_mul]
      rw [this]

def powMod (b e m : ℕ) : ℕ := powModAux m 256 (b % m) e 1 % m

lemma powMod_eq {b e m : ℕ} (he : e < 2 ^ 256) : powMod b e m = b ^ e % m := by
  unfold powMod
  rw [powModAux_spec m 256 _ _ _ he, one_mul, ← Nat.pow_mod]

end FordLuca
