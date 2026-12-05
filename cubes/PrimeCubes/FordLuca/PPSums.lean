import FordLuca.Chain

/-!
# Sums over proper prime powers `n ≥ Y`, and the root sum

* `PP Y T` = proper prime powers `n = s^b` (`b ≥ 2`) with `Y ≤ n ≤ T`.
* `PP_sum_inv_le`: `Σ_{n ∈ PP Y T} 1/n ≤ 12/√Y` (for `Y ≥ 4`).
* `root_sum_le`: `Σ_{r ≤ T prime root} 1/r² ≤ 2 Σ_{n ∈ PP Y T} 1/n² ≤ (2/Y) Σ_{PP} 1/n`.
-/

open Finset
open scoped Classical

namespace FordLuca

/-- Proper prime powers in `[Y, T]`. -/
noncomputable def PP (Y T : ℕ) : Finset ℕ :=
  (range (T + 1)).filter (fun n => Y ≤ n ∧ ∃ s b, s.Prime ∧ 2 ≤ b ∧ s ^ b = n)

/-- `Σ_{m=M}^{N} 1/m² ≤ 2/M` (`M ≥ 1`). -/
lemma sum_Icc_inv_sq_le (M N : ℕ) (hM : 1 ≤ M) :
    ∑ m ∈ Icc M N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / M := by
  have key : ∀ N, ∑ m ∈ Icc M N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 / M - (if M ≤ N then 1 / (N : ℝ) else 0) := by
    intro N
    induction N with
    | zero =>
      rw [Icc_eq_empty (by omega)]
      simp only [sum_empty, if_neg (by omega : ¬ M ≤ 0), sub_zero]
      positivity
    | succ N ih =>
      by_cases hMN : M ≤ N
      · rw [sum_Icc_succ_top (by omega), if_pos (by omega)]
        rw [if_pos hMN] at ih
        have hN : (1 : ℝ) ≤ N := by exact_mod_cast (le_trans hM hMN)
        have h : (1 : ℝ) / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
          push_cast
          rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      · have hNM : N + 1 = M ∨ N + 1 < M := by omega
        rcases hNM with h | h
        · rw [h, Icc_self, sum_singleton, if_pos le_rfl]
          have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
          rw [div_le_iff₀ (by positivity)]
          field_simp
          nlinarith
        · rw [Icc_eq_empty (by omega), if_neg (by omega)]
          simp only [sum_empty, sub_zero]; positivity
  have := key N
  have h0 : (0 : ℝ) ≤ if M ≤ N then 1 / (N : ℝ) else 0 := by split_ifs <;> positivity
  linarith

/-- Geometric tail: for `x ∈ [0, 1/2]`, the sum of `x^b` over any finite set of exponents `b` is at most
`2 x^{min}`. -/
lemma geom_set_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (S : Finset ℕ) (hS : S.Nonempty) :
    ∑ b ∈ S, x ^ b ≤ 2 * x ^ (S.min' hS) := by
  set m := S.min' hS
  set N := S.max' hS + 1
  have hsub : S ⊆ Ico m N := fun b hb => mem_Ico.mpr ⟨S.min'_le b hb, Nat.lt_succ_of_le (S.le_max' b hb)⟩
  calc ∑ b ∈ S, x ^ b ≤ ∑ b ∈ Ico m N, x ^ b := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ x ^ m / (1 - x) := geom_sum_Ico_le_of_lt_one hx0 (by linarith)
    _ ≤ 2 * x ^ m := by
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ x ^ m := by positivity
        nlinarith

/-- `Σ_{n ∈ PP Y T} 1/n ≤ 4/√Y + 4/⌊√Y⌋` (for `Y ≥ 1`). -/
theorem PP_sum_inv_le (Y T : ℕ) (hY : 1 ≤ Y) :
    ∑ n ∈ PP Y T, (1 : ℝ) / n ≤ 4 / √(Y : ℝ) + 4 / (Nat.sqrt Y : ℝ) := by
  set Dom := (Nat.primesLE T ×ˢ Icc 2 T).filter (fun sb : ℕ × ℕ => Y ≤ sb.1 ^ sb.2 ∧ sb.1 ^ sb.2 ≤ T) with hDom
  have hsub : PP Y T ⊆ Dom.image (fun sb => sb.1 ^ sb.2) := by
    intro n hn
    simp only [PP, mem_filter, mem_range] at hn
    obtain ⟨hnT, hYn, s, b, hs, hb, rfl⟩ := hn
    rw [mem_image]
    refine ⟨(s, b), ?_, rfl⟩
    simp only [Dom, mem_filter, mem_product, Nat.mem_primesLE, mem_Icc]
    have hsle : s ≤ s ^ b := Nat.le_self_pow (by omega) s
    have hble : b ≤ s ^ b := (Nat.lt_pow_self hs.one_lt).le
    exact ⟨⟨⟨by omega, hs⟩, hb, by omega⟩, hYn, by omega⟩
  have hinj : Set.InjOn (fun sb : ℕ × ℕ => sb.1 ^ sb.2) Dom := by
    intro x hx y hy hxy
    simp only [Dom, coe_filter, Set.mem_setOf_eq, mem_product, Nat.mem_primesLE, mem_Icc] at hx hy
    have hx1 : x.2 = x.2 - 1 + 1 := by omega
    have hy1 : y.2 = y.2 - 1 + 1 := by omega
    simp only at hxy
    rw [hx1, hy1] at hxy
    obtain ⟨h1, h2⟩ := Nat.Prime.pow_inj hx.1.1.2 hy.1.1.2 hxy
    exact Prod.ext h1 (by omega)
  calc ∑ n ∈ PP Y T, (1 : ℝ) / n
      ≤ ∑ n ∈ Dom.image (fun sb => sb.1 ^ sb.2), (1 : ℝ) / n :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ sb ∈ Dom, (1 : ℝ) / ((sb.1 ^ sb.2 : ℕ) : ℝ) := sum_image hinj
    _ = ∑ s ∈ Nat.primesLE T, ∑ b ∈ (Icc 2 T).filter (fun b => Y ≤ s ^ b ∧ s ^ b ≤ T),
          (1 / (s : ℝ)) ^ b := by
        rw [hDom, sum_filter, sum_product]
        refine sum_congr rfl fun s _ => ?_
        rw [sum_filter]
        refine sum_congr rfl fun b _ => ?_
        split_ifs <;> simp [one_div_pow]
    _ ≤ ∑ s ∈ Nat.primesLE T, (if s ^ 2 < Y then 2 / (Y : ℝ) else 2 / (s : ℝ) ^ 2) := by
        refine sum_le_sum fun s hs => ?_
        have hsp := (Nat.mem_primesLE.mp hs).2
        have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hsp.two_le
        set S := (Icc 2 T).filter (fun b => Y ≤ s ^ b ∧ s ^ b ≤ T)
        by_cases hne : S.Nonempty
        · have hx0 : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
          have hx : 1 / (s : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          refine (geom_set_le hx0 hx S hne).trans ?_
          have hmin := S.min'_mem hne
          simp only [S, mem_filter, mem_Icc] at hmin
          obtain ⟨⟨hb2, _⟩, hYm, _⟩ := hmin
          set m := S.min' hne
          have hsm : (0 : ℝ) < (s : ℝ) ^ m := by positivity
          rw [one_div_pow]
          split_ifs with h
          · have : (Y : ℝ) ≤ (s : ℝ) ^ m := by exact_mod_cast hYm
            rw [mul_one_div, div_le_div_iff₀ hsm (by exact_mod_cast hY)]
            nlinarith
          · have : (s : ℝ) ^ 2 ≤ (s : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hb2
            rw [mul_one_div, div_le_div_iff₀ hsm (by positivity)]
            nlinarith
        · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
          split_ifs <;> positivity
    _ ≤ 4 / √(Y : ℝ) + 4 / (Nat.sqrt Y : ℝ) := by
        rw [sum_ite]
        have hYR : (1 : ℝ) ≤ Y := by exact_mod_cast hY
        have hsq : 1 ≤ Nat.sqrt Y := Nat.le_sqrt.mpr (by omega)
        have hsqR : (1 : ℝ) ≤ (Nat.sqrt Y : ℝ) := by exact_mod_cast hsq
        -- first part: at most `√Y + 1` primes with `s² < Y`, each `2/Y`
        have h1 : ∑ s ∈ (Nat.primesLE T).filter (fun s => s ^ 2 < Y), (2 : ℝ) / Y ≤ 4 / √(Y : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
          have hcard : ((Nat.primesLE T).filter (fun s => s ^ 2 < Y)).card ≤ Nat.sqrt Y + 1 := by
            calc ((Nat.primesLE T).filter (fun s => s ^ 2 < Y)).card ≤ (range (Nat.sqrt Y + 1)).card := by
                  apply card_le_card
                  intro s hs
                  simp only [mem_filter] at hs
                  rw [mem_range, Nat.lt_succ_iff]
                  exact Nat.le_sqrt'.mpr hs.2.le
              _ = Nat.sqrt Y + 1 := card_range _
          have hcardR : (((Nat.primesLE T).filter (fun s => s ^ 2 < Y)).card : ℝ) ≤ (Nat.sqrt Y : ℝ) + 1 := by
            exact_mod_cast hcard
          have hsqrt : (Nat.sqrt Y : ℝ) ≤ √(Y : ℝ) := Real.nat_sqrt_le_real_sqrt
          have hsY : √(Y : ℝ) * √(Y : ℝ) = Y := Real.mul_self_sqrt (by positivity)
          have hs1 : (1 : ℝ) ≤ √(Y : ℝ) := by rw [Real.one_le_sqrt]; exact hYR
          calc (((Nat.primesLE T).filter (fun s => s ^ 2 < Y)).card : ℝ) * (2 / Y)
              ≤ ((√(Y : ℝ)) + 1) * (2 / Y) := by gcongr; linarith
            _ = ((√(Y : ℝ)) + 1) * 2 / Y := by ring
            _ ≤ 4 / √(Y : ℝ) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
        -- second part: `Σ_{s ≥ ⌊√Y⌋} 2/s² ≤ 4/⌊√Y⌋`
        have h2 : ∑ s ∈ (Nat.primesLE T).filter (fun s => ¬ s ^ 2 < Y), (2 : ℝ) / (s : ℝ) ^ 2 ≤
            4 / (Nat.sqrt Y : ℝ) := by
          calc ∑ s ∈ (Nat.primesLE T).filter (fun s => ¬ s ^ 2 < Y), (2 : ℝ) / (s : ℝ) ^ 2
              ≤ ∑ s ∈ Icc (Nat.sqrt Y) T, (2 : ℝ) / (s : ℝ) ^ 2 := by
                apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
                intro s hs
                simp only [mem_filter, Nat.mem_primesLE, not_lt] at hs
                rw [mem_Icc]
                refine ⟨?_, hs.1.1⟩
                by_contra h
                push Not at h
                have : s ^ 2 < Y := by
                  have := Nat.sqrt_le' Y
                  have h' : s + 1 ≤ Nat.sqrt Y := h
                  nlinarith
                omega
            _ = 2 * ∑ s ∈ Icc (Nat.sqrt Y) T, (1 : ℝ) / (s : ℝ) ^ 2 := by
                rw [mul_sum]; refine sum_congr rfl fun _ _ => by ring
            _ ≤ 2 * (2 / (Nat.sqrt Y : ℝ)) := by gcongr; exact sum_Icc_inv_sq_le _ _ hsq
            _ = 4 / (Nat.sqrt Y : ℝ) := by ring
        linarith

end FordLuca

namespace FordLuca

/-- `Σ_{j ∈ S} 1/j² ≤ 2` for any finite set of positive integers. -/
lemma sum_pos_inv_sq_le (S : Finset ℕ) (hS : ∀ j ∈ S, 0 < j) : ∑ j ∈ S, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2 := by
  set J := S.sup id + 1
  have hsub : S ⊆ (range J).image (fun j : ℕ => j + 1) := by
    intro j hj
    rw [mem_image]
    refine ⟨j - 1, ?_, by have := hS j hj; omega⟩
    have : j ≤ S.sup id := Finset.le_sup (f := id) hj
    rw [mem_range]; omega
  calc ∑ j ∈ S, (1 : ℝ) / (j : ℝ) ^ 2 ≤ ∑ j ∈ (range J).image (fun j : ℕ => j + 1), (1 : ℝ) / (j : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ j ∈ range J, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 := by
        rw [sum_image (fun a _ b _ h => by simpa using h)]; push_cast; rfl
    _ ≤ 2 := by
        have := sum_inv_sq_le_two J
        have : (0 : ℝ) ≤ 2 / ((J : ℝ) + 1) := by positivity
        linarith

/-- Root sum: `Σ_{r ≤ T prime root} 1/r² ≤ 2 Σ_{n ∈ PP Y T} 1/n²`. -/
theorem root_sum_le (Y T : ℕ) :
    ∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r ∧ IsRoot Y r), (1 : ℝ) / (r : ℝ) ^ 2 ≤
      2 * ∑ n ∈ PP Y T, (1 : ℝ) / (n : ℝ) ^ 2 := by
  set R := (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r ∧ IsRoot Y r)
  have hroot : ∀ r ∈ R, ∃ n ∈ PP Y T, n ∣ r - 1 := by
    intro r hr
    simp only [R, mem_filter, mem_range] at hr
    obtain ⟨hrT, hrp, _, s, hs, hv, hY⟩ := hr
    refine ⟨s ^ (r - 1).factorization s, ?_, Nat.ordProj_dvd _ _⟩
    have hdvd := Nat.ordProj_dvd (r - 1) s
    have hle := Nat.le_of_dvd (by have := hrp.two_le; omega) hdvd
    simp only [PP, mem_filter, mem_range]
    exact ⟨by omega, hY, s, _, Nat.prime_of_mem_primeFactors hs, hv, rfl⟩
  choose! nn hnnPP hnndvd using hroot
  rw [← sum_fiberwise_of_maps_to hnnPP, mul_sum]
  refine sum_le_sum fun n hn => ?_
  have hn0 : 0 < n := by
    simp only [PP, mem_filter] at hn
    obtain ⟨_, _, s, b, hs, _, rfl⟩ := hn
    exact pow_pos hs.pos _
  set G := R.filter (fun r => nn r = n)
  have hstep : ∀ r ∈ G, (1 : ℝ) / (r : ℝ) ^ 2 ≤ (1 / (n : ℝ) ^ 2) * (1 / (((r - 1) / n : ℕ) : ℝ) ^ 2) := by
    intro r hr
    simp only [G, mem_filter] at hr
    have hd := hnndvd r hr.1
    rw [hr.2] at hd
    have hrp : r.Prime := by simp only [R, mem_filter] at hr; exact hr.1.2.1
    have hq : ((r - 1) / n) * n = r - 1 := Nat.div_mul_cancel hd
    have hqpos : 0 < (r - 1) / n := by
      rcases Nat.eq_zero_or_pos ((r - 1) / n) with h | h
      · rw [h, zero_mul] at hq; have := hrp.two_le; omega
      · exact h
    have hrr : (((r - 1) / n : ℕ) : ℝ) * n ≤ r := by
      have : ((r - 1) / n) * n ≤ r := by omega
      exact_mod_cast this
    have hqR : (0 : ℝ) < (((r - 1) / n : ℕ) : ℝ) := by exact_mod_cast hqpos
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [one_div_mul_one_div, ← mul_pow, mul_comm]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hrr 2)
  calc ∑ r ∈ G, (1 : ℝ) / (r : ℝ) ^ 2
      ≤ ∑ r ∈ G, (1 / (n : ℝ) ^ 2) * (1 / (((r - 1) / n : ℕ) : ℝ) ^ 2) := sum_le_sum hstep
    _ = (1 / (n : ℝ) ^ 2) * ∑ j ∈ G.image (fun r => (r - 1) / n), (1 : ℝ) / (j : ℝ) ^ 2 := by
        rw [← mul_sum, sum_image]
        intro a ha b hb hab
        simp only [G, Finset.mem_coe, mem_filter] at ha hb
        have hda := hnndvd a ha.1; have hdb := hnndvd b hb.1
        rw [ha.2] at hda; rw [hb.2] at hdb
        have ha2 : 2 ≤ a := by simp only [R, mem_filter] at ha; exact ha.1.2.1.two_le
        have hb2 : 2 ≤ b := by simp only [R, mem_filter] at hb; exact hb.1.2.1.two_le
        simp only at hab
        have : a - 1 = b - 1 := by rw [← Nat.div_mul_cancel hda, ← Nat.div_mul_cancel hdb, hab]
        omega
    _ ≤ (1 / (n : ℝ) ^ 2) * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_pos_inv_sq_le
        intro j hj
        rw [mem_image] at hj
        obtain ⟨r, hr, rfl⟩ := hj
        simp only [G, mem_filter] at hr
        have hd := hnndvd r hr.1
        rw [hr.2] at hd
        have hrp : r.Prime := by simp only [R, mem_filter] at hr; exact hr.1.2.1
        apply Nat.div_pos (Nat.le_of_dvd (by have := hrp.two_le; omega) hd) hn0
    _ = 2 * ((1 : ℝ) / (n : ℝ) ^ 2) := by ring

/-- **Sparsity of primes with a large Pratt-tree prime power**:
`Σ_{r ≤ T prime, F r ≥ Y} 1/r² ≤ (4/Y)(4/√Y + 4/⌊√Y⌋)`. -/
theorem sum_bad_inv_sq_le (Y T : ℕ) (hY : 2 ≤ Y) :
    ∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r), (1 : ℝ) / (r : ℝ) ^ 2 ≤
      4 / Y * (4 / √(Y : ℝ) + 4 / (Nat.sqrt Y : ℝ)) := by
  have h1 := chain_lemma Y T hY
  have h2 := root_sum_le Y T
  have h3 : ∑ n ∈ PP Y T, (1 : ℝ) / (n : ℝ) ^ 2 ≤ (1 / (Y : ℝ)) * ∑ n ∈ PP Y T, (1 : ℝ) / n := by
    rw [mul_sum]
    refine sum_le_sum fun n hn => ?_
    simp only [PP, mem_filter] at hn
    have hYn : (Y : ℝ) ≤ n := by exact_mod_cast hn.2.1
    have hY0 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    rw [one_div_mul_one_div, pow_two]
    exact one_div_le_one_div_of_le (mul_pos hY0 (lt_of_lt_of_le hY0 hYn)) (mul_le_mul_of_nonneg_right hYn (by positivity))
  have h4 := PP_sum_inv_le Y T (by omega)
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have h5 : (1 / (Y : ℝ)) * ∑ n ∈ PP Y T, (1 : ℝ) / n ≤ (1 / (Y : ℝ)) * (4 / √(Y : ℝ) + 4 / (Nat.sqrt Y : ℝ)) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  have : 4 / (Y : ℝ) * (4 / √(Y : ℝ) + 4 / (Nat.sqrt Y : ℝ)) =
      4 * ((1 / (Y : ℝ)) * (4 / √(Y : ℝ) + 4 / (Nat.sqrt Y : ℝ))) := by ring
  linarith

end FordLuca
