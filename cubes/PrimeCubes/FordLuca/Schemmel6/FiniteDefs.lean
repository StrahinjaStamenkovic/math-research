import FordLuca.Schemmel6.Tree
import FordLuca.Schemmel.Lucas
import FordLuca.Witness

/-! # Finite witness rows for the shift-6 Schemmel totient -/

namespace Schemmel6

open Schemmel (LucasCert)

structure Row where
  p : ℕ
  a : ℕ
  multiplier : ℕ
  cert : LucasCert
  extra : Option (ℕ × LucasCert)

/-- `cert` certifies the prime `c · p^a + 6` with a small cofactor `c` prime to `p`. -/
def witnessOK (p a c : ℕ) (cert : LucasCert) : Bool :=
  decide (0 < c) && (c % p != 0) && decide (c < p ^ (a + 1)) && cert.valid &&
    (cert.value == c * p ^ a + 6)

def Row.valid (row : Row) : Bool :=
  witnessOK row.p row.a row.multiplier row.cert &&
    match row.extra with
    | none => row.p != 5
    | some (c₂, cert₂) => witnessOK row.p row.a c₂ cert₂ && (c₂ != row.multiplier)

def pairs (block : ℕ) : List (ℕ × ℕ) :=
  let primes := List.range' (if block < 16 then block * 16 else (block - 15) * 256)
    (if block < 16 then 16 else 256)
  (primes.filter (fun p => decide (5 ≤ p) && FordLuca.noSmallDiv p)).flatMap fun p =>
    (List.range' 1 (Nat.log p (2 ^ 75 - 1) - 3)).map fun a => (p, a)

def blockOK (rows : ℕ → List Row) (block : ℕ) : Bool :=
  (rows block).all Row.valid && ((rows block).map (fun row => (row.p, row.a)) == pairs block)

lemma witnessOK_sound {p a c : ℕ} {cert : LucasCert} (hp : p.Prime) (hp₅ : 5 ≤ p) (ha : 1 ≤ a)
    (hv : witnessOK p a c cert = true) : Good p a (c * p ^ a + 6) := by
  simp only [witnessOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨hc, hmod⟩, hcap⟩, hcert⟩, hval⟩ := hv
  have hprime := cert.prime_of_valid hcert
  rw [hval] at hprime
  have hpc : ¬ p ∣ c := fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
  have hpa : 0 < p ^ a := pow_pos hp.pos _
  have hmul := Nat.mul_pos hc hpa
  refine ⟨hprime, by omega, ?_, ?_, F_lt_of_small_cofactor hp hp₅ ha hc hpc hcap⟩
  · rw [Nat.add_sub_cancel]; exact dvd_mul_left _ _
  · rw [Nat.add_sub_cancel, hp.pow_dvd_iff_le_factorization hmul.ne',
      Nat.factorization_mul hc.ne' hpa.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpc, hp.factorization_pow, Finsupp.single_eq_same, zero_add]
    omega

lemma Row.sound {row : Row} (hp : row.p.Prime) (hp₅ : 5 ≤ row.p) (ha : 1 ≤ row.a)
    (hv : row.valid = true) :
    ∃ q₁ q₂, Good row.p row.a q₁ ∧ Good row.p row.a q₂ ∧ (row.p = 5 → q₁ ≠ q₂) := by
  obtain ⟨p, a, c, cert, extra⟩ := row
  dsimp only at hp hp₅ ha ⊢
  simp only [Row.valid, Bool.and_eq_true] at hv
  obtain ⟨h₁, h₂⟩ := hv
  have g₁ := witnessOK_sound hp hp₅ ha h₁
  cases extra with
  | none =>
    simp only [bne_iff_ne, ne_eq] at h₂
    exact ⟨_, _, g₁, g₁, fun h => absurd h h₂⟩
  | some w =>
    obtain ⟨c₂, cert₂⟩ := w
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h₂
    obtain ⟨h₃, hne⟩ := h₂
    refine ⟨_, _, g₁, witnessOK_sound hp hp₅ ha h₃, fun _ heq => hne ?_⟩
    have hpa : 0 < p ^ a := pow_pos hp.pos _
    have := Nat.eq_of_mul_eq_mul_right hpa (by omega : c₂ * p ^ a = c * p ^ a)
    exact this

end Schemmel6
