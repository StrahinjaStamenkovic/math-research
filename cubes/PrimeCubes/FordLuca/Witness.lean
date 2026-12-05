import FordLuca.Pocklington

/-! # Common Pocklington witness checks -/

namespace FordLuca

/-- Trial division with early exit: `nsd n d f` checks `d, d+1, …` while `d² ≤ n` (fuel `f`). -/
def nsd (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, f + 1 => if n < d * d then true else if n % d = 0 then false else nsd n (d + 1) f

def noSmallDiv (n : ℕ) : Bool := nsd n 2 200

def powMod96 (b e m : ℕ) : ℕ := powModAux m 96 (b % m) e 1 % m

/-- A witness row is valid. -/
def validRow (a p k b : ℕ) : Bool :=
  0 < k && k % p != 0 && k < p ^ a && decide (k * p ^ a < 2 ^ 96) &&
    powMod96 b (k * p ^ a) (k * p ^ a + 1) == 1 &&
    Nat.gcd ((powMod96 b (k * p ^ a / p) (k * p ^ a + 1) + k * p ^ a) % (k * p ^ a + 1)) (k * p ^ a + 1) == 1

lemma nsd_of_prime {n : ℕ} (hn : n.Prime) : ∀ f d, 2 ≤ d → n < (d + f) * (d + f) → nsd n d (f + 1) = true := by
  intro f
  induction f with
  | zero =>
    intro d _ h
    rw [Nat.add_zero] at h
    rw [nsd, if_pos h]
  | succ f ih =>
    intro d hd h
    rw [nsd]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero h2
      rcases Nat.Prime.eq_one_or_self_of_dvd hn d hdvd with h3 | h3
      · omega
      · subst h3; push Not at h1; nlinarith [hn.two_le]
    · exact ih (d + 1) (by omega) (by rw [show d + 1 + f = d + (f + 1) by ring]; exact h)

lemma noSmallDiv_of_prime {n : ℕ} (hn : n.Prime) (hlt : n < 40000) : noSmallDiv n = true :=
  nsd_of_prime hn 199 2 le_rfl (by omega)

lemma powMod96_eq {b e m : ℕ} (he : e < 2 ^ 96) : powMod96 b e m = b ^ e % m := by
  unfold powMod96
  rw [powModAux_spec m 96 _ _ _ he, one_mul, ← Nat.pow_mod]

/-- A valid row gives a prime with the specified exact exponent in its predecessor. -/
theorem validRow_prime {a p k b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (h : validRow a p k b = true) :
    (k * p ^ a + 1).Prime ∧ (k * p ^ a).factorization p = a ∧ 0 < k ∧ k < p ^ a ∧ ¬ p ∣ k := by
  simp only [validRow, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hk, hkp⟩, hkpa⟩, hbig⟩, hb1⟩, hb2⟩ := h
  set q := k * p ^ a + 1 with hq
  have hq1 : q - 1 = k * p ^ a := by omega
  have hpa0 : 0 < p ^ a := pow_pos hp.pos a
  have hq2 : 2 ≤ q := by have : 1 ≤ k * p ^ a := Nat.mul_pos hk hpa0; omega
  have hpe : k * p ^ a / p = (q - 1) / p := by rw [hq1]
  have hpk : ¬ p ∣ k := fun hd => hkp (Nat.mod_eq_zero_of_dvd hd)
  have hfac : (k * p ^ a).factorization p = a := by
    rw [Nat.factorization_mul hk.ne' hpa0.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpk,
      hp.factorization_pow, Finsupp.single_eq_same, zero_add]
  refine ⟨?_, hfac, hk, hkpa, hpk⟩
  apply pocklington hp ha hq2 ⟨k, by rw [hq1, mul_comm]⟩
  · -- `q < (pᵃ + 1)²`
    have : k * p ^ a + 1 < (p ^ a + 1) ^ 2 := by nlinarith
    exact this
  · -- `b^(q−1) % q = 1`
    rw [powMod96_eq hbig] at hb1
    rw [hq1]; exact hb1
  · -- the gcd condition
    rw [powMod96_eq (by
      have : k * p ^ a / p ≤ k * p ^ a := Nat.div_le_self _ _
      omega)] at hb2
    rw [← hpe]
    set e := k * p ^ a / p
    have hb0 : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with h0 | h0
      · rw [powMod96_eq hbig, h0, zero_pow (by have := Nat.mul_pos hk hpa0; omega), Nat.zero_mod] at hb1
        omega
      · exact h0
    have hX : 1 ≤ b ^ e := Nat.one_le_pow _ _ hb0
    -- `(b^e − 1) ≡ (b^e % q + (q − 1)) [MOD q]`
    have hmod : (b ^ e - 1) % q = (b ^ e % q + (q - 1)) % q := by
      have h1 : (b ^ e - 1 + q) % q = (b ^ e - 1) % q := Nat.add_mod_right _ _
      have h2 : b ^ e - 1 + q = b ^ e + (q - 1) := by omega
      rw [← h1, h2]
      exact (Nat.mod_add_mod _ _ _).symm
    rw [Nat.gcd_comm, Nat.gcd_rec, hmod]
    rw [← hq1] at hb2
    exact hb2

end FordLuca
