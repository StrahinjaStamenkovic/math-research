import FordLuca.Schemmel.FiniteCheck

/-! # Coverage of the finite range of shifted witnesses -/

namespace Schemmel

attribute [local irreducible] shiftedRows

set_option maxHeartbeats 1000000 in
theorem shifted_of_small {p a : ℕ} (hp : p.Prime) (hp₃ : 3 ≤ p) (ha : 1 ≤ a)
    (hcap : p < 2 ^ 15) (hY : p ^ (a + 3) < 2 ^ 72) :
    ∃ q, q.Prime ∧ 3 ≤ q ∧ p ^ a ∣ q - 2 ∧ ¬ p ^ (a + 1) ∣ q - 2 ∧ F q < p ^ (a + 1) := by
  have hloga : a + 3 ≤ Nat.log p (2 ^ 72 - 1) :=
    Nat.le_log_of_pow_le hp.one_lt (by omega)
  have hp32768 : p < 32768 := hcap
  let block := if p < 256 then p / 16 else p / 256 + 15
  have hblock : block < 143 := by dsimp [block]; split <;> omega
  have hpair : (p, a) ∈ shiftedPairs block := by
    rw [shiftedPairs, List.mem_flatMap]
    refine ⟨p, ?_, ?_⟩
    · rw [List.mem_filter]
      refine ⟨?_, by simp [hp₃, FordLuca.noSmallDiv_of_prime hp (by omega)]⟩
      by_cases h : p < 256
      · have hlt : p / 16 < 16 := by omega
        simp only [block, ite_eq_left h, ite_eq_left hlt, List.mem_range']
        exact ⟨p % 16, Nat.mod_lt _ (by decide), by omega⟩
      · have hge : ¬ p / 256 + 15 < 16 := by omega
        simp only [block, ite_eq_right h, ite_eq_right hge, List.mem_range']
        have he : (p / 256 + 15) - 15 = p / 256 := by omega
        rw [he]
        exact ⟨p % 256, Nat.mod_lt _ (by decide), by omega⟩
    · apply List.mem_map_of_mem
      rw [List.mem_range']
      exact ⟨a - 1, by omega, by omega⟩
  have hok := shifted_table_checked hblock
  simp only [shiftedBlockOK, Bool.and_eq_true, beq_iff_eq] at hok
  rw [← hok.2, List.mem_map] at hpair
  obtain ⟨⟨r, e, k, cert⟩, hrow, heq⟩ := hpair
  change (r, e) = (p, a) at heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  exact ShiftedRow.sound hp hp₃ ha (List.all_eq_true.mp hok.1 _ hrow)

end Schemmel
