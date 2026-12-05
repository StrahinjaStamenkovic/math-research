import FordLuca.Schemmel.Tree
import FordLuca.Schemmel.Lucas
import FordLuca.Witness

namespace Schemmel

structure ShiftedRow where
  p : ℕ
  a : ℕ
  multiplier : ℕ
  cert : LucasCert

def ShiftedRow.valid (row : ShiftedRow) : Bool :=
  decide (0 < row.multiplier) && (row.multiplier % row.p != 0) &&
    decide (row.multiplier < row.p ^ (row.a + 1)) && row.cert.valid &&
    (row.cert.value == row.multiplier * row.p ^ row.a + 2)

def shiftedPairs (block : ℕ) : List (ℕ × ℕ) :=
  let primes := List.range' (if block < 16 then block * 16 else (block - 15) * 256)
    (if block < 16 then 16 else 256)
  (primes.filter (fun p => decide (3 ≤ p) && FordLuca.noSmallDiv p)).flatMap fun p =>
    (List.range' 1 (Nat.log p (2 ^ 72 - 1) - 3)).map fun a => (p, a)

def shiftedBlockOK (rows : ℕ → List ShiftedRow) (block : ℕ) : Bool :=
  (rows block).all ShiftedRow.valid && ((rows block).map (fun row => (row.p, row.a)) == shiftedPairs block)

lemma ShiftedRow.sound {row : ShiftedRow} (hp : row.p.Prime) (hp₃ : 3 ≤ row.p)
    (ha : 1 ≤ row.a) (hv : row.valid = true) :
    ∃ q, q.Prime ∧ 3 ≤ q ∧ row.p ^ row.a ∣ q - 2 ∧ ¬ row.p ^ (row.a + 1) ∣ q - 2 ∧
      F q < row.p ^ (row.a + 1) := by
  obtain ⟨p, a, k, cert⟩ := row
  change (decide (0 < k) && (k % p != 0) && decide (k < p ^ (a + 1)) &&
    cert.valid && (cert.value == k * p ^ a + 2)) = true at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at hv
  obtain ⟨⟨⟨⟨hk, hmod⟩, hcap⟩, hc⟩, hval⟩ := hv
  have hprime := cert.prime_of_valid hc
  rw [hval] at hprime
  have hpk : ¬ p ∣ k := fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
  have hpa : 0 < p ^ a := pow_pos hp.pos _
  have hmul := Nat.mul_pos hk hpa
  refine ⟨k * p ^ a + 2, hprime, by omega, ?_, ?_, F_lt_of_small_cofactor hp hp₃ ha hk hpk hcap⟩
  · rw [Nat.add_sub_cancel]; exact dvd_mul_left _ _
  · change ¬ p ^ (a + 1) ∣ k * p ^ a + 2 - 2
    rw [Nat.add_sub_cancel, hp.pow_dvd_iff_le_factorization hmul.ne',
      Nat.factorization_mul hk.ne' hpa.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hpk, hp.factorization_pow, Finsupp.single_eq_same, zero_add]
    omega

end Schemmel
