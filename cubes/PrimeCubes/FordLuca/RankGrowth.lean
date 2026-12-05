import Mathlib.Order.KonigLemma
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith

namespace FordLuca

private lemma large_step_after (f : ℕ → ℕ) (prime : ∀ n, (f n).Prime)
    (oddPrime : ∀ n, 2 < f n)
    (step : ∀ n, ∃ k : ℕ, 0 < k ∧ f (n+1) = 2*k*f n+1) (i : ℕ) :
    ∃ j ≥ i, 4*f j ≤ f (j+1) := by
  by_contra! noJump
  have doubles (j : ℕ) (hj : i ≤ j) : f (j+1) = 2*f j+1 := by
    obtain ⟨k, hk, eq⟩ := step j
    have lt := noJump j hj
    have : k = 1 := by
      by_contra! ne
      have := Nat.mul_le_mul_right (f j) (show 4 ≤ 2*k by omega)
      omega
    simpa [this] using eq
  have formula (n : ℕ) : f (i+n)+1 = 2^n*(f i+1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show i+n.succ = (i+n)+1 by omega, doubles _ (by omega), pow_succ]
      nlinarith
  let p := f i
  have hp : p.Prime := prime i
  have hsize : 2 < p := oddPrime i
  have co : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr
    (fun h => by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)).symm
  have fermat := Nat.pow_card_sub_one_sub_one_mod_card hp co
  have power : 1 < (2:ℕ)^(p-1) := one_lt_pow₀ (by decide) (by omega)
  have eq : f (i+(p-1))+1 = 2^(p-1)*(p+1) := formula _
  have split : f (i+(p-1)) = 2^(p-1)*p + (2^(p-1)-1) := by
    rw [Nat.mul_add, Nat.mul_one] at eq
    omega
  have dvd : p ∣ f (i+(p-1)) := by
    rw [split]
    exact dvd_add (dvd_mul_left _ _) (Nat.dvd_of_mod_eq_zero fermat)
  have hlarge : p < f (i+(p-1)) := by nlinarith
  rcases (Nat.dvd_prime (prime _)).mp dvd with h | h <;> omega

/-- An infinite prime chain with positive even edge multipliers exceeds
every fixed multiple of the doubling scale. -/
theorem prime_chain_exceeds_doubling (f : ℕ → ℕ) (prime : ∀ n, (f n).Prime)
    (oddPrime : ∀ n, 2 < f n)
    (step : ∀ n, ∃ k : ℕ, 0 < k ∧ f (n+1) = 2*k*f n+1) (C : ℕ) :
    ∃ n, C*2^n < f n := by
  have propagate (c n : ℕ) (h : c*2^n < f n) :
      ∀ m ≥ n, c*2^m < f m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h
    | succ m hm ih =>
      obtain ⟨k,hk,eq⟩ := step m
      have := Nat.mul_le_mul_right (f m) (show 2 ≤ 2*k by omega)
      rw [pow_succ, ← Nat.mul_assoc, eq]
      omega
  have amplifies (c : ℕ) (hc : 0 < c) (h : ∃ n, c*2^n < f n) :
      ∃ n, (c+1)*2^n < f n := by
    obtain ⟨i, hi⟩ := h
    obtain ⟨j,hj, jump⟩ := large_step_after f prime oddPrime step i
    have hbase := propagate c i hi j hj
    have hcoef := Nat.mul_le_mul_right (2^j) (show c+1 ≤ 2*c by omega)
    refine ⟨j+1, ?_⟩
    rw [pow_succ]
    nlinarith
  induction C with
  | zero => exact ⟨0, by have := oddPrime 0; simp; omega⟩
  | succ c ih =>
    by_cases hc : c = 0
    · exact ⟨0, by have := oddPrime 0; simp [hc]; omega⟩
    · exact amplifies c (by omega) ih

private def ancestor {A : ℕ → Type} (parent : ∀ i, A (i+1) → A i)
    {i j : ℕ} (h : i ≤ j) : A j → A i :=
  Nat.leRecOn (C := fun n => A n → A i) h (fun {n} g x => g (parent n x)) id

private lemma ancestor_comp {A : ℕ → Type} (prev : ∀ i, A (i+1) → A i)
    {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) (x : A k) :
    ancestor prev h (ancestor prev h' x) = ancestor prev (h.trans h') x := by
  induction k, h' using Nat.le_induction with
  | base => simp [ancestor, Nat.leRecOn_self]
  | succ k hk ih =>
    simpa only [ancestor, Nat.leRecOn_succ hk, Nat.leRecOn_succ (h.trans hk)]
      using ih (prev k x)

/-- In prime layers admitting an immediately preceding parent with an even
multiplier, every fixed doubling bound eventually misses the whole layer. -/
theorem prime_layers_eventually_exceed_doubling (layer : ℕ → ℕ → Prop)
    (pr : ∀ j p, layer j p → p.Prime ∧ 2 < p)
    (back : ∀ j q, layer (j+1) q →
      ∃ p, layer j p ∧ ∃ k : ℕ, 0 < k ∧ q = 2*k*p+1)
    (C : ℕ) : ∃ J, ∀ j ≥ J, ∀ p, layer j p → C*2^j < p := by
  classical
  let A (j : ℕ) := {p : Fin (C*2^j+1) // layer j p.val}
  have pick (i : ℕ) (q : A (i+1)) :
      ∃ p : A i, ∃ k : ℕ, 0 < k ∧ q.val.val = 2*k*p.val.val+1 := by
    obtain ⟨p,hp,k,hk,eq⟩ := back i _ q.property
    have cap : q.val.val < C*2^i*2+1 :=
      calc q.val.val < C*2^(i+1)+1 := q.val.isLt
        _ = C*2^i*2+1 := by ring
    have := Nat.mul_le_mul_right p (show 2 ≤ 2*k by omega)
    exact ⟨⟨⟨p, by omega⟩, hp⟩, k, hk, eq⟩
  let prev (i : ℕ) (q : A (i+1)) := (pick i q).choose
  obtain ⟨J, empty⟩ : ∃ J, IsEmpty (A J) := by
    by_contra! all
    have _inst (i : ℕ) : Nonempty (A i) := all i
    obtain ⟨g,hg⟩ := exists_seq_forall_proj_of_forall_finite
      (α := A) (ancestor prev) (by intros; simp [ancestor, Nat.leRecOn_self])
      (fun _ _ _ h h' x => ancestor_comp prev h h' x) (fun _ _ => Set.toFinite _)
    let f (i : ℕ) := (g i).val.val
    have parentEq (i : ℕ) : prev i (g (i+1)) = g i := by
      simpa [ancestor, Nat.leRecOn_succ'] using hg (Nat.le_succ i)
    have ⟨n,hn⟩ := prime_chain_exceeds_doubling f
      (fun n => (pr n _ (g n).property).1) (fun n => (pr n _ (g n).property).2)
      (fun n => by
        have h := (pick n (g (n+1))).choose_spec
        change ∃ k, 0 < k ∧ (g (n+1)).val.val = 2*k*(prev n (g (n+1))).val.val+1 at h
        simpa only [f, parentEq] using h) C
    have := (g n).val.isLt
    change C*2^n < (g n).val.val at hn
    omega
  refine ⟨J, fun j hj p hp => ?_⟩
  by_contra! le
  exact empty.false (ancestor prev hj (⟨⟨p, by omega⟩, hp⟩ : A j))

end FordLuca
