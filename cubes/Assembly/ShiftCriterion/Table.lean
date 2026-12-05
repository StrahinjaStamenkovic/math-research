import FordLuca.Schemmel.Lucas
import FordLuca.Witness

/-! # Finite witness chains for the exact least-prime criterion (shifts 1 and 2) -/

namespace ShiftCriterion

open Schemmel (LucasCert)

/-- The analytic range for a base `p < 8192`: `(64e)² ≤ p^(e-2)`. -/
def analytic (p e : ℕ) : Prop := (64 * e) ^ 2 ≤ p ^ (e - 2)

instance (p e : ℕ) : Decidable (analytic p e) := by unfold analytic; infer_instance

structure CRow where
  k : ℕ
  p : ℕ
  certs : List LucasCert

/-- Witness `e` (from 2 on): a certified prime `s`, larger than the previous one, above `k`,
with `p ∣ s - k` and `s < p^e + k`; the list ends exactly when the analytic range starts. -/
def chainOK (k p : ℕ) : ℕ → ℕ → List LucasCert → Bool
  | e, _, [] => decide (analytic p e)
  | e, prev, c :: cs =>
      decide (¬ analytic p e) && c.valid && decide (prev < c.value) && decide (k < c.value) &&
        ((c.value - k) % p == 0) && decide (c.value < p ^ e + k) && chainOK k p (e + 1) c.value cs

def CRow.valid (row : CRow) : Bool := chainOK row.k row.p 2 0 row.certs

def blockPairs (k b : ℕ) : List (ℕ × ℕ) :=
  ((List.range' (b * 256) 256).filter (fun p => decide (k < p) && decide (2 ≤ p) &&
    FordLuca.noSmallDiv p)).map fun p => (k, p)

def blockOK (rows : ℕ → ℕ → List CRow) (k b : ℕ) : Bool :=
  (rows k b).all CRow.valid && ((rows k b).map (fun row => (row.k, row.p)) == blockPairs k b)

/-- Once analytic, always analytic (for `p ≥ 2`). -/
lemma analytic_succ {p e : ℕ} (hp : 2 ≤ p) (he2 : 2 ≤ e) (h : analytic p e) : analytic p (e + 1) := by
  unfold analytic at *
  have he : 3 ≤ e := by
    by_contra! he
    interval_cases e; simp at h
  have hpow : p ^ (e + 1 - 2) = p * p ^ (e - 2) := by
    rw [show e + 1 - 2 = (e - 2) + 1 by omega, pow_succ, mul_comm]
  rw [hpow]
  have h2 : (64 * (e + 1)) ^ 2 ≤ 2 * (64 * e) ^ 2 := by nlinarith
  calc (64 * (e + 1)) ^ 2 ≤ 2 * (64 * e) ^ 2 := h2
    _ ≤ p * (64 * e) ^ 2 := Nat.mul_le_mul_right _ hp
    _ ≤ p * p ^ (e - 2) := Nat.mul_le_mul_left _ h

lemma analytic_mono {p e e' : ℕ} (hp : 2 ≤ p) (he2 : 2 ≤ e) (h : analytic p e) (he : e ≤ e') :
    analytic p e' := by
  induction e', he using Nat.le_induction with
  | base => exact h
  | succ n hn ih => exact analytic_succ hp (he2.trans hn) ih

/-- What a witness chain provides. -/
def Supply (k p e lo : ℕ) (S : Finset ℕ) : Prop :=
  ∀ s ∈ S, s.Prime ∧ k < s ∧ p ∣ s - k ∧ s < p ^ e + k ∧ lo < s

lemma chainOK_sound {k p : ℕ} (hp : 2 ≤ p) :
    ∀ (cs : List LucasCert) (e prev : ℕ), 2 ≤ e → chainOK k p e prev cs = true →
      ∀ e', e ≤ e' → analytic p e' ∨ ∃ S : Finset ℕ, S.card = e' - e + 1 ∧ Supply k p e' prev S := by
  intro cs
  induction cs with
  | nil =>
    intro e prev he2 h e' he'
    simp only [chainOK, decide_eq_true_eq] at h
    exact Or.inl (analytic_mono hp he2 h he')
  | cons c cs ih =>
    intro e prev he2 h e' he'
    simp only [chainOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨_, hc⟩, hprev⟩, hk⟩, hmod⟩, hlt⟩, hrest⟩ := h
    have hprime := c.prime_of_valid hc
    have hdvd : p ∣ c.value - k := Nat.dvd_of_mod_eq_zero hmod
    rcases Nat.eq_or_lt_of_le he' with rfl | hlt'
    · refine Or.inr ⟨{c.value}, by simp, ?_⟩
      intro s hs
      rw [Finset.mem_singleton] at hs
      subst hs
      exact ⟨hprime, hk, hdvd, hlt, hprev⟩
    · rcases ih (e + 1) c.value (by omega) hrest e' hlt' with ha | ⟨S, hcard, hS⟩
      · exact Or.inl ha
      · have hnot : c.value ∉ S := fun hm => (lt_irrefl _ (hS _ hm).2.2.2.2)
        refine Or.inr ⟨insert c.value S, by rw [Finset.card_insert_of_notMem hnot, hcard]; omega, ?_⟩
        intro s hs
        rcases Finset.mem_insert.mp hs with rfl | hm
        · refine ⟨hprime, hk, hdvd, lt_of_lt_of_le hlt ?_, hprev⟩
          have : p ^ e ≤ p ^ e' := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        · obtain ⟨h1, h2, h3, h4, h5⟩ := hS s hm
          exact ⟨h1, h2, h3, h4, hprev.trans h5⟩

end ShiftCriterion
