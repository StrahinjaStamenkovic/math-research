import FordLuca.TableDefs

/-! # Soundness of the witness table -/

namespace FordLuca

theorem validRow_sound {a p k b : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (h : validRow a p k b = true) :
    ∃ q, q.Prime ∧ p ^ a ∣ q - 1 ∧ F q < p ^ (a + 1) := by
  obtain ⟨hq, _, hk, hkpa, hkp⟩ := validRow_prime hp ha h
  refine ⟨k * p ^ a + 1, hq, ⟨k, by simp [mul_comm]⟩, ?_⟩
  exact F_lt_of_witness hp ha rfl hk hkp (hkpa.trans_le (Nat.pow_le_pow_right hp.pos (by omega)))

theorem table_witness {r : ℕ × ℕ × ℕ × ℕ} (hr : r ∈ smallParams) {p : ℕ} (hp : p.Prime) (hpr : p < r.2.2.2)
    (ha : 1 ≤ r.1) : ∃ q, q.Prime ∧ p ^ r.1 ∣ q - 1 ∧ F q < p ^ (r.1 + 1) := by
  have hok := List.all_eq_true.mp table_ok r hr
  simp only [tableOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨_, hvalid⟩, hcomplete⟩ := hok
  have hmem : p ∈ (List.range r.2.2.2).filter (fun n => 2 ≤ n && noSmallDiv n) := by
    rw [List.mem_filter, List.mem_range]
    refine ⟨hpr, ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hp.two_le, noSmallDiv_of_prime hp (by omega)⟩
  rw [hcomplete, List.mem_map] at hmem
  obtain ⟨t, ht, rfl⟩ := hmem
  exact validRow_sound hp ha (List.all_eq_true.mp hvalid t ht)

end FordLuca
