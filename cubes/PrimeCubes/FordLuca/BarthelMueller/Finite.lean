import FordLuca.BarthelMueller.TableCheck

/-! # Barthel–Müller: the kernel-checked finite range as a theorem -/

namespace BarthelMueller

/-- For `3 ≤ q < 1024` there are `k, r` with `q < 2^k`, `q ≤ r²` such that every reduced class
has a prime in `(n, q n)` for all `q² ≤ n < H(q)`. -/
theorem finite_cover {q : ℕ} (h3 : 3 ≤ q) (hq : q < 1024) : ∃ k r, q < 2 ^ k ∧ q ≤ r * r ∧
    ∀ a < q, Nat.Coprime a q → ∀ n, q * q ≤ n → n < cutoff q k r →
      ∃ p, p.Prime ∧ n < p ∧ p < q * n ∧ p % q = a := by
  have hb : q / 32 < 32 := by omega
  have hok := table_checked hb
  simp only [blockOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hok
  obtain ⟨hall, hmap⟩ := hok
  have hmem : q ∈ (rows (q / 32)).map MRow.q := by
    rw [hmap, List.mem_filter, List.mem_range'_1]
    exact ⟨⟨by omega, by omega⟩, by simpa using h3⟩
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hmem
  obtain ⟨hk, hr, hcov⟩ := MRow.valid_sound (hall m hm)
  exact ⟨m.k, m.r, hk, hr, hcov⟩

end BarthelMueller
