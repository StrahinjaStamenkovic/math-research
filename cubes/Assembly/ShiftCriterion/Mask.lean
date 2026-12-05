import FordLuca.Schemmel.Lucas
import FordLuca.Witness

/-!
# A certified prime bitmask and the least prime in every class below `p²`

`PTree` is a balanced tree of Lucas certificates in increasing order. `PTree.rel` is the bitmask
of its primes relative to the smallest one, built by divide and conquer, so the whole mask costs
`O(N log n)` bit operations. `cover A p` checks, with big-number shifts on the absolute mask `A`,
that every class `k mod p` with `1 ≤ k < p` contains a certified prime `j p + k` with
`1 ≤ j ≤ min(p - 1, 168)`. Soundness: `cover_sound` gives a prime `k < s < p²` with `p ∣ s - k`.
-/

namespace ShiftCriterion

open Schemmel (LucasCert)

inductive PTree where
  | leaf (c : LucasCert)
  | node (l r : PTree)

/-- The smallest certified value (the leftmost leaf). -/
def PTree.lo : PTree → ℕ
  | .leaf c => c.value
  | .node l _ => l.lo

/-- The bitmask of the certified values, shifted down by `lo`. -/
def PTree.rel : PTree → ℕ
  | .leaf _ => 1
  | .node l r => l.rel ||| (r.rel <<< (r.lo - l.lo))

def PTree.valid : PTree → Bool
  | .leaf c => c.valid
  | .node l r => l.valid && r.valid && decide (l.lo ≤ r.lo)

/-- The absolute bitmask. -/
def PTree.mask (t : PTree) : ℕ := t.rel <<< t.lo

lemma PTree.rel_sound : ∀ (t : PTree), t.valid = true → ∀ i, t.rel.testBit i = true → (t.lo + i).Prime
  | .leaf c, h, i, hi => by
    simp only [PTree.valid] at h
    simp only [PTree.rel, Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
    subst hi
    simpa [PTree.lo] using c.prime_of_valid h
  | .node l r, h, i, hi => by
    simp only [PTree.valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hl, hr⟩, hlo⟩ := h
    simp only [PTree.rel, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at hi
    rcases hi with hi | ⟨hge, hi⟩
    · simpa [PTree.lo] using PTree.rel_sound l hl i hi
    · have := PTree.rel_sound r hr _ hi
      have e : l.lo + i = r.lo + (i - (r.lo - l.lo)) := by omega
      show (l.lo + i).Prime
      rw [e]; exact this

lemma PTree.mask_sound {t : PTree} (h : t.valid = true) {n : ℕ} (hn : t.mask.testBit n = true) :
    n.Prime := by
  simp only [PTree.mask, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hn
  have := PTree.rel_sound t h _ hn.2
  rwa [Nat.add_sub_cancel' hn.1] at this

/-- Every class `k mod p`, `1 ≤ k < p`, holds a flagged `j p + k` with `1 ≤ j ≤ min(p-1, 168)`. -/
def cover (A p : ℕ) : Bool :=
  (List.range' 1 (min (p - 1) 168)).foldl
    (fun acc j => acc ||| ((A >>> (j * p + 1)) &&& (2 ^ (p - 1) - 1))) 0 == 2 ^ (p - 1) - 1

lemma testBit_foldl_or (g : ℕ → ℕ) (i : ℕ) :
    ∀ (l : List ℕ) (init : ℕ), (l.foldl (fun acc j => acc ||| g j) init).testBit i = true →
      init.testBit i = true ∨ ∃ j ∈ l, (g j).testBit i = true := by
  intro l
  induction l with
  | nil => intro init h; exact Or.inl h
  | cons a l ih =>
    intro init h
    rcases ih _ h with h | ⟨j, hj, hg⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨a, List.mem_cons_self .., h⟩
    · exact Or.inr ⟨j, List.mem_cons_of_mem _ hj, hg⟩

lemma cover_sound {A p : ℕ} (hA : ∀ n, A.testBit n = true → n.Prime) (h : cover A p = true)
    {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < p) : ∃ s, s.Prime ∧ k < s ∧ s < p ^ 2 ∧ p ∣ s - k := by
  unfold cover at h
  rw [beq_iff_eq] at h
  have hbit : (2 ^ (p - 1) - 1).testBit (k - 1) = true := by
    rw [Nat.testBit_two_pow_sub_one]; simp; omega
  rw [← h] at hbit
  rcases testBit_foldl_or _ _ _ _ hbit with h0 | ⟨j, hj, hg⟩
  · simp at h0
  · rw [List.mem_range'_1] at hj
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at hg
    have hs := hA _ hg.1
    refine ⟨j * p + 1 + (k - 1), hs, by nlinarith, ?_, ?_⟩
    · have : j ≤ p - 1 := by omega
      have : j * p ≤ (p - 1) * p := Nat.mul_le_mul_right p this
      have : (p - 1) * p + p = p ^ 2 := by
        cases p with
        | zero => omega
        | succ p => simp [sq, Nat.succ_mul]
      omega
    · exact ⟨j, by rw [show j * p + 1 + (k - 1) - k = j * p by omega, mul_comm]⟩

/-- The moduli `p < 8192` handled in block `b` (primes in `[256 b, 256 b + 256)`). -/
def maskBlockOK (A b : ℕ) : Bool :=
  (List.range' (b * 256) 256).all fun p => !(decide (2 ≤ p) && FordLuca.noSmallDiv p) || cover A p

end ShiftCriterion
