import FordLuca.PPSums

/-! # Small counting facts for the Ford–Luca assembly -/

open Finset

namespace FordLuca

/-- `F n ≤ n − 1` for `n ≥ 2`. -/
lemma F_le (n : ℕ) (hn : 2 ≤ n) : F n ≤ n - 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [F_eq hn]
    apply max_le (by omega)
    apply Finset.sup_le
    rintro ⟨r, hr⟩ _
    have hrle := Nat.le_of_mem_primeFactors hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    show (if 2 ≤ (n - 1).factorization r then r ^ (n - 1).factorization r else F r) ≤ n - 1
    split_ifs with h2
    · exact Nat.le_of_dvd (by omega) (Nat.ordProj_dvd _ _)
    · have := ih r (by omega) hrp.two_le
      omega

/-- `#{q < x : d ∣ q − 1, q ≥ 1} ≤ x/d + 1`. -/
lemma card_dvd_sub_one_le (x d : ℕ) (hd : 0 < d) :
    (((range x).filter (fun q => 1 ≤ q ∧ d ∣ q - 1)).card : ℝ) ≤ (x : ℝ) / d + 1 := by
  have hsub : (range x).filter (fun q => 1 ≤ q ∧ d ∣ q - 1) ⊆
      (range ((x - 1) / d + 1)).image (fun j => d * j + 1) := by
    intro q hq
    simp only [mem_filter, mem_range] at hq
    obtain ⟨hqx, hq1, j, hj⟩ : q < x ∧ 1 ≤ q ∧ ∃ j, q - 1 = d * j := ⟨hq.1, hq.2.1, hq.2.2⟩
    rw [mem_image]
    refine ⟨j, ?_, by omega⟩
    rw [mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd]
    have : d * j ≤ x - 1 := by omega
    linarith [mul_comm d j]
  have hcard := (card_le_card hsub).trans card_image_le
  rw [card_range] at hcard
  have h1 : (((x - 1) / d : ℕ) : ℝ) ≤ (x : ℝ) / d := by
    rw [le_div_iff₀ (by exact_mod_cast hd)]
    have := Nat.div_mul_le_self (x - 1) d
    have h2 : ((x - 1) / d) * d ≤ x := by omega
    exact_mod_cast h2
  calc (((range x).filter (fun q => 1 ≤ q ∧ d ∣ q - 1)).card : ℝ) ≤ (((x - 1) / d + 1 : ℕ) : ℝ) := by
        exact_mod_cast hcard
    _ ≤ (x : ℝ) / d + 1 := by push_cast; linarith

end FordLuca
