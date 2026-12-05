import FordLuca.Basic

/-!
# The chain lemma: primes with a large Pratt-tree prime power are sparse

`B` = primes `r ≤ T` with `F r ≥ Y`, `R ⊆ B` = "roots" (`r − 1` has a proper prime-power part `≥ Y`).
Every non-root `r ∈ B` is `m r' + 1` with `r' ∈ B` a simple prime factor of `r − 1` and `m ≥ 2` even, so
`Σ_B r⁻² ≤ Σ_R r⁻² + (Σ_{m even} m⁻²) Σ_B r'⁻² ≤ Σ_R r⁻² + ½ Σ_B r⁻²`, i.e. `Σ_B r⁻² ≤ 2 Σ_R r⁻²`.
This replaces the Ford–Konyagin–Luca prime-chain theorem in Ford–Luca's argument.
-/

open Finset

namespace FordLuca

/-- `r − 1` has a proper prime-power part `≥ Y`. -/
def IsRoot (Y r : ℕ) : Prop :=
  ∃ s ∈ (r - 1).primeFactors, 2 ≤ (r - 1).factorization s ∧ Y ≤ s ^ (r - 1).factorization s

lemma F_two : F 2 = 1 := by
  rw [F_eq (le_refl 2)]
  simp

/-- Descent: a large `F r` comes either from a proper prime power of `r − 1` or from a simple prime factor. -/
lemma descent {Y r : ℕ} (hY : 2 ≤ Y) (hr : 2 ≤ r) (hF : Y ≤ F r) :
    IsRoot Y r ∨ ∃ r' ∈ (r - 1).primeFactors, (r - 1).factorization r' < 2 ∧ Y ≤ F r' := by
  rw [F_eq hr] at hF
  have hsup : Y ≤ (r - 1).primeFactors.attach.sup fun x =>
      if 2 ≤ (r - 1).factorization x.1 then x.1 ^ (r - 1).factorization x.1 else F x.1 := by
    rcases le_max_iff.mp hF with h | h
    · omega
    · exact h
  obtain ⟨⟨s, hs⟩, _, hle⟩ := (Finset.le_sup_iff (by rw [Nat.bot_eq_zero]; omega : (⊥ : ℕ) < Y)).mp hsup
  by_cases h2 : 2 ≤ (r - 1).factorization s
  · left
    simp only [if_pos h2] at hle
    exact ⟨s, hs, h2, hle⟩
  · right
    simp only [if_neg h2] at hle
    exact ⟨s, hs, by omega, hle⟩

/-- `Σ_{j=1}^{J} 1/j² ≤ 2`. -/
lemma sum_inv_sq_le_two (J : ℕ) : ∑ j ∈ range J, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 2 / ((J : ℝ) + 1) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ]
    have hJ : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h : (1 : ℝ) / ((J : ℝ) + 1) ^ 2 ≤ 2 / ((J : ℝ) + 1) - 2 / ((J + 1 : ℕ) + 1 : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at h ⊢
    linarith

/-- `Σ_{m ∈ S} 1/m² ≤ 1/2` for any finite set `S` of positive even numbers. -/
lemma sum_even_inv_sq_le (S : Finset ℕ) (hS : ∀ m ∈ S, Even m ∧ 0 < m) :
    ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 1 / 2 := by
  -- `S ⊆ image (fun j => 2 (j + 1)) (range J)`
  set J := S.sup id + 1 with hJ
  have hsub : S ⊆ (range J).image (fun j : ℕ => (2 * (j + 1) : ℕ)) := by
    intro m hm
    obtain ⟨⟨k, hk⟩, hpos⟩ := hS m hm
    rw [mem_image]
    refine ⟨k - 1, ?_, by omega⟩
    have : m ≤ S.sup id := Finset.le_sup (f := id) hm
    rw [mem_range]; omega
  calc ∑ m ∈ S, (1 : ℝ) / (m : ℝ) ^ 2 ≤ ∑ m ∈ (range J).image (fun j : ℕ => (2 * (j + 1) : ℕ)), (1 : ℝ) / (m : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ range J, (1 : ℝ) / ((2 * (j + 1) : ℕ) : ℝ) ^ 2 := by
        rw [sum_image]; intro a _ b _ h; simp only at h; omega
    _ = (1 / 4) * ∑ j ∈ range J, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
        rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; push_cast; field_simp; ring
    _ ≤ (1 / 4) * 2 := by
        have := sum_inv_sq_le_two J
        have : (0 : ℝ) ≤ 2 / ((J : ℝ) + 1) := by positivity
        nlinarith
    _ = 1 / 2 := by norm_num

open scoped Classical in
/-- **Chain lemma.** -/
theorem chain_lemma (Y T : ℕ) (hY : 2 ≤ Y) :
    ∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r), (1 : ℝ) / (r : ℝ) ^ 2 ≤
      2 * ∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r ∧ IsRoot Y r), (1 : ℝ) / (r : ℝ) ^ 2 := by
  classical
  set B := (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r) with hB
  set R := (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r ∧ IsRoot Y r) with hR
  have hRB : R ⊆ B := fun r hr => by
    simp only [hR, hB, mem_filter] at hr ⊢; exact ⟨hr.1, hr.2.1, hr.2.2.1⟩
  -- a parent for each non-root
  have hpar : ∀ r ∈ B \ R, ∃ r' ∈ B, r' ∣ r - 1 ∧ r' < r ∧ Even ((r - 1) / r') ∧ 0 < (r - 1) / r' := by
    intro r hr
    simp only [hB, hR, mem_sdiff, mem_filter, mem_range, not_and] at hr
    obtain ⟨⟨hrT, hrp, hFr⟩, hnot⟩ := hr
    have hr2 : 2 ≤ r := hrp.two_le
    rcases descent hY hr2 hFr with hroot | ⟨r', hr', _, hFr'⟩
    · exact absurd hroot (hnot hrT hrp hFr)
    · have hr'p := Nat.prime_of_mem_primeFactors hr'
      have hdvd := Nat.dvd_of_mem_primeFactors hr'
      have hle := Nat.le_of_mem_primeFactors hr'
      -- `r ≠ 2` and `r' ≠ 2` since `F 2 = 1 < Y`
      have hr'2 : r' ≠ 2 := by rintro rfl; rw [F_two] at hFr'; omega
      have hrn2 : r ≠ 2 := by rintro rfl; rw [F_two] at hFr; omega
      have hrodd : Odd r := hrp.odd_of_ne_two hrn2
      have hr'odd : Odd r' := hr'p.odd_of_ne_two hr'2
      obtain ⟨m, hm⟩ := hdvd
      have hmeven : Even m := by
        have he : Even (r - 1) := by
          obtain ⟨k, hk⟩ := hrodd; exact ⟨k, by omega⟩
        rw [hm] at he
        exact (Nat.even_mul.mp he).resolve_left (Nat.not_even_iff_odd.mpr hr'odd)
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · rw [h, mul_zero] at hm; omega
        · exact h
      refine ⟨r', ?_, ⟨m, hm⟩, by omega, ?_, ?_⟩
      · simp only [hB, mem_filter, mem_range]; exact ⟨by omega, hr'p, hFr'⟩
      · rw [hm, Nat.mul_div_cancel_left _ hr'p.pos]; exact hmeven
      · rw [hm, Nat.mul_div_cancel_left _ hr'p.pos]; exact hm0
  choose! par hparB hpardvd hparlt hpareven hparpos using hpar
  -- split `B` into `R` and `B \ R`
  rw [← sum_sdiff hRB]
  -- fibre the non-roots by their parent
  have hmaps : ∀ r ∈ B \ R, par r ∈ B := hparB
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ r' ∈ B, ∑ r ∈ (B \ R).filter (fun r => par r = r'), (1 : ℝ) / (r : ℝ) ^ 2 ≤
      (1 / 2) * ((1 : ℝ) / (r' : ℝ) ^ 2) := by
    intro r' hr'
    have hr'pos : 0 < r' := by
      simp only [hB, mem_filter] at hr'; exact hr'.2.1.pos
    set G := (B \ R).filter (fun r => par r = r') with hG
    -- `1/r² ≤ (1/r'²) · 1/m²` with `m = (r − 1)/r'`
    have hstep : ∀ r ∈ G, (1 : ℝ) / (r : ℝ) ^ 2 ≤ (1 / (r' : ℝ) ^ 2) * (1 / (((r - 1) / r' : ℕ) : ℝ) ^ 2) := by
      intro r hr
      simp only [hG, mem_filter] at hr
      obtain ⟨hrBR, hpr⟩ := hr
      have hd := hpardvd r hrBR
      have hpos := hparpos r hrBR
      rw [hpr] at hd hpos
      have hm : ((r - 1) / r') * r' = r - 1 := Nat.div_mul_cancel hd
      have hrr : (((r - 1) / r' : ℕ) : ℝ) * r' ≤ r := by
        have : ((r - 1) / r') * r' ≤ r := by omega
        exact_mod_cast this
      have hmpos : (0 : ℝ) < (((r - 1) / r' : ℕ) : ℝ) := by exact_mod_cast hpos
      have hr'R : (0 : ℝ) < r' := by exact_mod_cast hr'pos
      rw [one_div_mul_one_div, ← mul_pow, mul_comm]
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ (by positivity) hrr 2
    calc ∑ r ∈ G, (1 : ℝ) / (r : ℝ) ^ 2
        ≤ ∑ r ∈ G, (1 / (r' : ℝ) ^ 2) * (1 / (((r - 1) / r' : ℕ) : ℝ) ^ 2) := sum_le_sum hstep
      _ = (1 / (r' : ℝ) ^ 2) * ∑ m ∈ G.image (fun r => (r - 1) / r'), (1 : ℝ) / (m : ℝ) ^ 2 := by
          rw [← mul_sum, sum_image]
          intro a ha b hb hab
          simp only [hG, Finset.mem_coe, mem_filter] at ha hb
          have hda := hpardvd a ha.1
          have hdb := hpardvd b hb.1
          rw [ha.2] at hda; rw [hb.2] at hdb
          have hma := Nat.div_mul_cancel hda
          have hmb := Nat.div_mul_cancel hdb
          simp only at hab
          have ha1 : 1 ≤ a := by
            have := hparlt a ha.1; omega
          have hb1 : 1 ≤ b := by
            have := hparlt b hb.1; omega
          have : a - 1 = b - 1 := by rw [← hma, ← hmb, hab]
          omega
      _ ≤ (1 / (r' : ℝ) ^ 2) * (1 / 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply sum_even_inv_sq_le
          intro m hm
          rw [mem_image] at hm
          obtain ⟨r, hr, rfl⟩ := hm
          simp only [hG, mem_filter] at hr
          have he := hpareven r hr.1
          have hp := hparpos r hr.1
          rw [hr.2] at he hp
          exact ⟨he, hp⟩
      _ = (1 / 2) * ((1 : ℝ) / (r' : ℝ) ^ 2) := by ring
  have hsumfib := sum_le_sum hfib
  rw [← mul_sum] at hsumfib
  have hBsplit : ∑ r ∈ B, (1 : ℝ) / (r : ℝ) ^ 2 =
      ∑ r ∈ B \ R, (1 : ℝ) / (r : ℝ) ^ 2 + ∑ r ∈ R, (1 : ℝ) / (r : ℝ) ^ 2 := (sum_sdiff hRB).symm
  have hfib' : ∑ r ∈ B \ R, (1 : ℝ) / (r : ℝ) ^ 2 =
      ∑ r' ∈ B, ∑ r ∈ (B \ R).filter (fun r => par r = r'), (1 : ℝ) / (r : ℝ) ^ 2 :=
    (sum_fiberwise_of_maps_to hmaps _).symm
  linarith

end FordLuca
