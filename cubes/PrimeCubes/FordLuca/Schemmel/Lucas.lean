import FordLuca.Witness
import Mathlib.NumberTheory.LucasPrimality

/-! # Kernel-reducible Lucas certificates for the shifted witnesses -/
namespace Schemmel

mutual
  inductive LucasCert where
    | small (n : ℕ)
    | step (n base : ℕ) (factors : LucasFactors)

  inductive LucasFactors where
    | nil
    | cons (certificate : LucasCert) (exponent : ℕ) (rest : LucasFactors)
end

def LucasCert.value : LucasCert → ℕ
  | .small n | .step n _ _ => n

def LucasFactors.product : LucasFactors → ℕ
  | .nil => 1
  | .cons c e rest => c.value ^ e * rest.product

/-- Match on an intermediate result so kernel reduction passes its evaluated value to the next step. -/
private def withValue {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  match n with
  | 0 => f 0
  | k + 1 => f (k + 1)

private lemma withValue_eq {α : Type} (n : ℕ) (f : ℕ → α) : withValue n f = f n := by
  cases n <;> rfl

private def modPowAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
      if e = 0 then acc else
        withValue (b * b % n) fun square =>
        withValue (e / 2) fun half =>
        withValue (if e % 2 = 1 then acc * b % n else acc) fun next =>
          modPowAux n fuel square half next

private lemma original_modPowAux_zero (n : ℕ) (fuel : ℕ) (b acc : ℕ) :
    FordLuca.powModAux n fuel b 0 acc = acc := by
  induction fuel generalizing b with
  | zero => rfl
  | succ fuel ih => simpa [FordLuca.powModAux] using ih (b * b % n)

private lemma modPowAux_eq (n fuel b e acc : ℕ) :
    modPowAux n fuel b e acc = FordLuca.powModAux n fuel b e acc := by
  induction fuel generalizing b e acc with
  | zero => rfl
  | succ fuel ih =>
    by_cases he : e = 0
    · subst e
      rw [original_modPowAux_zero]
      simp [modPowAux]
    · simp only [modPowAux, ite_eq_right he, withValue_eq, FordLuca.powModAux, ih]

private def modPow (b e n : ℕ) : ℕ :=
  modPowAux n 80 (b % n) e 1 % n

private lemma modPow_eq (b e n : ℕ) (he : e < 2 ^ 80) : modPow b e n = b ^ e % n := by
  unfold modPow
  rw [modPowAux_eq, FordLuca.powModAux_spec n _ _ _ _ he, one_mul, ← Nat.pow_mod]

private lemma zmod_pow_eq_one_iff {b e n : ℕ} (hn : 2 ≤ n) (he : e < 2 ^ 80) :
    (b : ZMod n) ^ e = 1 ↔ modPow b e n = 1 := by
  rw [modPow_eq b e n he, ← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]
  change b ^ e % n = 1 % n ↔ b ^ e % n = 1
  rw [Nat.mod_eq_of_lt (by omega : 1 < n)]

private lemma no_divisor_of_nsd {n r : ℕ} (hr : r * r ≤ n) :
    ∀ f d, d ≤ r → FordLuca.nsd n d f = true → ¬ r ∣ n := by
  intro f
  induction f with
  | zero => intro d _ h; simp [FordLuca.nsd] at h
  | succ f ih =>
    intro d hd h
    have hsq : d * d ≤ n := (Nat.mul_le_mul hd hd).trans hr
    rw [FordLuca.nsd, ite_eq_right hsq.not_gt] at h
    by_cases hmod : n % d = 0
    · simp [hmod] at h
    · rw [ite_eq_right hmod] at h
      rcases eq_or_lt_of_le hd with rfl | hlt
      · exact fun hdvd => hmod (Nat.mod_eq_zero_of_dvd hdvd)
      · exact ih (d + 1) hlt h

private lemma prime_of_small_check {n : ℕ} (hn : 2 ≤ n) (h : FordLuca.noSmallDiv n = true) :
    n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hn, fun m hm hms => ?_⟩
  exact no_divisor_of_nsd (Nat.le_sqrt.mp hms) 200 2 hm h

mutual
  private def LucasCert.validFuel : ℕ → LucasCert → Bool
    | 0, _ => false
    | _ + 1, .small n => decide (2 ≤ n) && FordLuca.noSmallDiv n
    | fuel + 1, .step n b fs => decide (2 ≤ n) && decide (n < 2 ^ 80) &&
        (fs.product == n - 1) && (modPow b (n - 1) n == 1) && fs.validFuel fuel n b
  termination_by structural fuel _ => fuel

  private def LucasFactors.validFuel : ℕ → ℕ → ℕ → LucasFactors → Bool
    | 0, _, _, _ => false
    | _ + 1, _, _, .nil => true
    | fuel + 1, n, b, .cons c _ rest => c.validFuel fuel &&
        (modPow b ((n - 1) / c.value) n != 1) && rest.validFuel fuel n b
  termination_by structural fuel _ _ _ => fuel
end

mutual
  private theorem LucasCert.prime_of_validFuel : (c : LucasCert) → (fuel : ℕ) →
      c.validFuel fuel = true → c.value.Prime
    | _, 0, h => by simp [LucasCert.validFuel] at h
    | .small n, fuel + 1, h => by
        simp only [LucasCert.validFuel, Bool.and_eq_true, decide_eq_true_eq] at h
        exact prime_of_small_check h.1 h.2
    | .step n b fs, fuel + 1, h => by
        simp only [LucasCert.validFuel, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
        obtain ⟨⟨⟨⟨hn, hcap⟩, hprod⟩, hpow⟩, hfs⟩ := h
        have he : n - 1 < 2 ^ 80 := (Nat.sub_le n 1).trans_lt hcap
        apply lucas_primality n (b : ZMod n) ((zmod_pow_eq_one_iff hn he).mpr hpow)
        intro d hd hdvd hz
        have hed := (Nat.div_le_self (n - 1) d).trans_lt he
        exact fs.ne_one_of_validFuel fuel n b hfs d hd (by rw [hprod]; exact hdvd)
          ((zmod_pow_eq_one_iff hn hed).mp hz)
  termination_by structural c _ _ => c

  private theorem LucasFactors.ne_one_of_validFuel : (fs : LucasFactors) → (fuel n b : ℕ) →
      fs.validFuel fuel n b = true →
      ∀ d : ℕ, d.Prime → d ∣ fs.product → modPow b ((n - 1) / d) n ≠ 1
    | _, 0, _, _, h, _, _, _ => by simp [LucasFactors.validFuel] at h
    | .nil, _ + 1, _, _, _, _, hp, hd => (hp.ne_one (Nat.dvd_one.mp hd)).elim
    | .cons c e rest, fuel + 1, n, b, h, d, hp, hd => by
        simp only [LucasFactors.validFuel, Bool.and_eq_true, bne_iff_ne] at h
        obtain ⟨⟨hc, hpow⟩, hrest⟩ := h
        rcases hp.dvd_mul.mp hd with hhead | htail
        · have hcv := c.prime_of_validFuel fuel hc
          have heq := (Nat.prime_dvd_prime_iff_eq hp hcv).mp (hp.dvd_of_dvd_pow hhead)
          simpa only [heq] using hpow
        · exact rest.ne_one_of_validFuel fuel n b hrest d hp htail
  termination_by structural fs _ _ _ _ _ _ _ => fs
end

def LucasCert.valid (c : LucasCert) : Bool := c.validFuel 80

theorem LucasCert.prime_of_valid (c : LucasCert) (h : c.valid = true) : c.value.Prime :=
  c.prime_of_validFuel 80 h

end Schemmel
