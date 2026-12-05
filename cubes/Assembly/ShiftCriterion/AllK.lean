import ShiftCriterion.General
import ShiftCriterion.TableCheck50

/-!
# The exact criterion for every shift `1 ≤ k ≤ 50`

`FiniteSupply k` is discharged for `1 ≤ k ≤ 50` by the kernel-checked chain table
`TableData50` (50,963 chains, 104,596 Lucas-certified primes; `generate_table.py --kmax 50`)
together with the analytic `supply_small`. This gives `criterion_le_50`.
Small-base deficiencies (the finite exceptional sets `E_k`) occur only below `(64 k max(24,k))²`
(`smallDeficient_lt`); for `k ≤ 50` there are exactly 406 of them (Python, ASTRA_SHIFT_ALL_K.md).
-/

open Finset ShiftedProduct

namespace ShiftCriterion

lemma table50_supply {k p e : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 50) (hp : p.Prime) (hkp : k < p)
    (hcap : p < 8192) (he2 : 2 ≤ e) :
    analytic p e ∨ ∃ S : Finset ℕ, S.card = e - 1 ∧ Supply k p e 0 S := by
  let b := p / 256
  have hb : b < 32 := by dsimp [b]; omega
  have hpair : (k, p) ∈ blockPairs k b := by
    rw [blockPairs, List.mem_map]
    refine ⟨p, ?_, rfl⟩
    rw [List.mem_filter, List.mem_range'_1]
    refine ⟨⟨by dsimp [b]; omega, by dsimp [b]; omega⟩, ?_⟩
    simp [hkp, hp.two_le, FordLuca.noSmallDiv_of_prime hp (by omega)]
  have hok := table50_checked hk1 hk hb
  simp only [blockOK, Bool.and_eq_true, beq_iff_eq] at hok
  rw [← hok.2, List.mem_map] at hpair
  obtain ⟨row, hrow, heq⟩ := hpair
  obtain ⟨rk, rp, certs⟩ := row
  change (rk, rp) = (k, p) at heq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
  have hv := List.all_eq_true.mp hok.1 _ hrow
  rcases chainOK_sound hp.two_le certs 2 0 le_rfl hv e he2 with ha | ⟨S, hcard, hS⟩
  · exact Or.inl ha
  · exact Or.inr ⟨S, by rw [hcard]; omega, hS⟩

theorem finiteSupply_le_50 {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 50) : FiniteSupply k := by
  intro p e hp hkp hcap he2
  rcases table50_supply hk1 hk hp hkp hcap he2 with ha | ⟨S, hcard, hS⟩
  · exact supply_small (by omega) hp hkp hcap he2 ha
  · exact ⟨S, hcard.ge, fun s hs => by
      obtain ⟨h1, h2, h3, h4, _⟩ := hS s hs; exact ⟨h1, h2, h3, h4⟩⟩

/-- **Exact criterion for every shift `1 ≤ k ≤ 50`.** `r - k ∤ P_k(r)` iff a prime `p ≤ k` is
deficient (then `r < (64 k max(24,k))²`), or some prime `p ≥ 8192`, `p > k`, has `p² ∣ r - k`
and `r` is the least prime `s > k` with `p ∣ s - k`. -/
theorem criterion_le_50 {k r : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 50) (hr : r.Prime) (hkr : k < r) :
    ¬ r - k ∣ priorProduct k r ↔
      (SmallDeficient k r ∧ r < (64 * k * max 24 k) ^ 2) ∨
      ∃ p, p.Prime ∧ 8192 ≤ p ∧ k < p ∧ p ^ 2 ∣ r - k ∧
        ∀ s, s.Prime → k < s → p ∣ s - k → r ≤ s := by
  rw [criterion_general (by omega) (finiteSupply_le_50 hk1 hk) hr hkr]
  constructor
  · rintro (h | h)
    · exact Or.inl ⟨h, smallDeficient_lt (by omega) hr hkr h⟩
    · exact Or.inr h
  · rintro (⟨h, _⟩ | h)
    · exact Or.inl h
    · exact Or.inr h

end ShiftCriterion
