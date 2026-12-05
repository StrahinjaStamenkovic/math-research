import FordLuca.PPSums

/-! # Reciprocal sums over proper prime powers above the Question 1 cutoff -/

open Finset Real
open scoped Classical

namespace FordLuca

private lemma square_progression_tail (s : ℝ) (N : ℕ) (hs : 30 < s) :
    ∑ i ∈ range N, (1 : ℝ) / (s + 30 * i) ^ 2 ≤
      (1 / (s - 30) - 1 / (s - 30 + 30 * N)) / 30 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hz : (0 : ℝ) < s + 30 * (N : ℝ) - 30 := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have hzp : (0 : ℝ) < s + 30 * (N : ℝ) := by linarith
    have hterm : (1 : ℝ) / (s + 30 * (N : ℝ)) ^ 2 ≤
        (1 / (s + 30 * (N : ℝ) - 30) - 1 / (s + 30 * (N : ℝ))) / 30 := by
      rw [div_sub_div _ _ hz.ne' hzp.ne', div_div,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    have e₁ : s - 30 + 30 * (N : ℝ) = s + 30 * (N : ℝ) - 30 := by ring
    have e₂ : s - 30 + 30 * ((N : ℝ) + 1) = s + 30 * (N : ℝ) := by ring
    rw [e₁] at ih
    rw [e₂]
    linarith

private lemma prime_square_sum (M T : ℕ) (hM : 2 ^ 30 ≤ M) :
    ∑ s ∈ (Nat.primesLE T).filter (fun s => M < s ^ 2), (1 : ℝ) / (s : ℝ) ^ 2 ≤
      0.267 / √(M : ℝ) := by
  let S := √(M : ℝ)
  let P := (Nat.primesLE T).filter (fun s => M < s ^ 2)
  let residues := (range 30).filter (fun s => s.Coprime 30)
  have hS : (32768 : ℝ) ≤ S := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32768)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by norm_num at hM ⊢; exact hM : 32768 ^ 2 ≤ M))
  have hsp : ∀ s ∈ P, S < (s : ℝ) := by
    intro s hs
    have h := (mem_filter.mp hs).2
    have hr : (M : ℝ) < (s : ℝ) ^ 2 := by exact_mod_cast h
    have := Real.sqrt_lt_sqrt (by positivity) hr
    rwa [Real.sqrt_sq (by positivity)] at this
  have hres : ∀ s ∈ P, s % 30 ∈ residues := by
    intro s hs
    have hp := (Nat.mem_primesLE.mp (mem_filter.mp hs).1).2
    have hs30r : (30 : ℝ) < s := lt_of_le_of_lt (by linarith) (hsp s hs)
    have hs30 : 30 < s := by exact_mod_cast hs30r
    have hcop := hp.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hs30) (Nat.le_of_dvd (by decide) hd))
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by decide)), ?_⟩
    change Nat.gcd (s % 30) 30 = 1
    rw [← Nat.gcd_rec]
    exact hcop.symm
  have hterm : ∀ c ∈ residues,
      ∑ s ∈ P.filter (fun s => s % 30 = c), (1 : ℝ) / (s : ℝ) ^ 2 ≤ 1 / (30 * (S - 30)) := by
    intro c _
    let G := P.filter (fun s => s % 30 = c)
    change (∑ s ∈ G, (1 : ℝ) / (s : ℝ) ^ 2) ≤ _
    by_cases hne : G.Nonempty
    · let s₀ := G.min' hne
      have hs₀ := G.min'_mem hne
      have hsmall := hsp s₀ (mem_filter.mp hs₀).1
      have hf : G ⊆ (range (T + 1)).image (fun i => s₀ + 30 * i) := by
        intro s hs
        have hle := G.min'_le s hs
        have hmodeq : s₀ ≡ s [MOD 30] := (mem_filter.mp hs₀).2.trans (mem_filter.mp hs).2.symm
        obtain ⟨i, hi⟩ := (Nat.modEq_iff_dvd' hle).mp hmodeq
        have hsT := (Nat.mem_primesLE.mp (mem_filter.mp (mem_filter.mp hs).1).1).1
        exact mem_image.mpr ⟨i, mem_range.mpr (by omega), by omega⟩
      calc
        _ ≤ ∑ s ∈ (range (T + 1)).image (fun i => s₀ + 30 * i), (1 : ℝ) / (s : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hf (fun _ _ _ => by positivity)
        _ ≤ _ := by
          rw [sum_image (fun a _ b _ h => by omega)]
          push_cast
          refine (square_progression_tail (s₀ : ℝ) (T + 1) (by linarith)).trans ?_
          have hn : 0 ≤ 1 / ((s₀ : ℝ) - 30 + 30 * ((T + 1 : ℕ) : ℝ)) := by
            have h₀ : (0 : ℝ) < (s₀ : ℝ) - 30 := by linarith
            positivity
          have hd := one_div_le_one_div_of_le (show 0 < S - 30 by linarith)
            (show S - 30 ≤ (s₀ : ℝ) - 30 by linarith)
          calc
            _ ≤ (1 / (S - 30)) / 30 := div_le_div_of_nonneg_right (by linarith) (by norm_num)
            _ = _ := by rw [div_div, mul_comm (S - 30)]
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      have h₀ : 0 < S - 30 := by linarith
      positivity
  change (∑ s ∈ P, (1 : ℝ) / (s : ℝ) ^ 2) ≤ _
  rw [← sum_fiberwise_of_maps_to hres]
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, nsmul_eq_mul, show residues.card = 8 by decide]
  have h₀ : 0 < S - 30 := by linarith
  change (8 : ℝ) * (1 / (30 * (S - 30))) ≤ 0.267 / S
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
  linarith

private lemma sum_Icc_inv_cube (B T : ℕ) (hB : 1 ≤ B) :
    ∑ s ∈ Icc (B + 1) T, (2 : ℝ) / (s : ℝ) ^ 3 ≤ 1 / (B : ℝ) ^ 2 := by
  have hmain : ∀ N : ℕ, B ≤ N → ∑ s ∈ Icc (B + 1) N, (2 : ℝ) / (s : ℝ) ^ 3 ≤
      1 / (B : ℝ) ^ 2 - 1 / (N : ℝ) ^ 2 := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => rw [Icc_eq_empty (by omega), sum_empty, sub_self]
    | succ N hN ih =>
      rw [sum_Icc_succ_top (by omega), Nat.cast_succ]
      have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hB.trans hN
      have hterm : (2 : ℝ) / ((N : ℝ) + 1) ^ 3 ≤ 1 / (N : ℝ) ^ 2 - 1 / ((N : ℝ) + 1) ^ 2 := by
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg (N : ℝ)]
      linarith
  by_cases hT : B ≤ T
  · exact (hmain T hT).trans (sub_le_self _ (by positivity))
  · rw [Icc_eq_empty (by omega), sum_empty]
    positivity

private lemma higher_power_sum (M T : ℕ) (hM : 2 ^ 30 ≤ M) :
    (∑ s ∈ Nat.primesLE T, ∑ b ∈ (Icc 3 T).filter (fun b => M < s ^ b ∧ s ^ b ≤ T),
      (1 / (s : ℝ)) ^ b) ≤ 0.0945 / √(M : ℝ) := by
  let B := M.sqrt / 32
  let S := √(M : ℝ)
  have hS : (32768 : ℝ) ≤ S := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 32768)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by norm_num at hM ⊢; exact hM : 32768 ^ 2 ≤ M))
  have hS0 : 0 < S := by linarith
  have hSsq : S ^ 2 = (M : ℝ) := Real.sq_sqrt (by positivity)
  have hBu : (B : ℝ) ≤ S / 32 := by
    have h := Nat.div_mul_le_self M.sqrt 32
    have hc : (B : ℝ) * 32 ≤ M.sqrt := by exact_mod_cast h
    linarith [Real.nat_sqrt_le_real_sqrt (a := M)]
  have hBl : S / 32 - 1 ≤ (B : ℝ) := by
    have hn : M.sqrt + 1 ≤ (B + 1) * 32 := by
      have h := Nat.mod_add_div M.sqrt 32
      have ht := Nat.mod_lt M.sqrt (by decide : 0 < 32)
      dsimp [B]
      omega
    have hc : (M.sqrt : ℝ) + 1 ≤ ((B : ℝ) + 1) * 32 := by exact_mod_cast hn
    linarith [Real.real_sqrt_le_nat_sqrt_succ (a := M)]
  have hB0 : (0 : ℝ) < B := by linarith
  have hB1 : 1 ≤ B := by exact_mod_cast hB0
  have hpoint : ∀ s ∈ Nat.primesLE T,
      ∑ b ∈ (Icc 3 T).filter (fun b => M < s ^ b ∧ s ^ b ≤ T), (1 / (s : ℝ)) ^ b ≤
        if s ≤ B then 2 / ((M : ℝ) + 1) else 2 / (s : ℝ) ^ 3 := by
    intro s hs
    have hp := (Nat.mem_primesLE.mp hs).2
    have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hp.two_le
    let E := (Icc 3 T).filter (fun b => M < s ^ b ∧ s ^ b ≤ T)
    change (∑ b ∈ E, (1 / (s : ℝ)) ^ b) ≤ _
    by_cases hne : E.Nonempty
    · have hv := (mem_filter.mp (E.min'_mem hne))
      have e₁ : (M : ℝ) + 1 ≤ (s : ℝ) ^ E.min' hne := by exact_mod_cast (Nat.succ_le_of_lt hv.2.1)
      have e₂ : (s : ℝ) ^ 3 ≤ (s : ℝ) ^ E.min' hne := pow_le_pow_right₀ (by linarith) (mem_Icc.mp hv.1).1
      have hhalf : 1 / (s : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hs2
      refine (geom_set_le (by positivity) hhalf E hne).trans ?_
      rw [one_div_pow, mul_one_div]
      split_ifs
      · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) e₁
      · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) e₂
    · rw [not_nonempty_iff_eq_empty.mp hne, sum_empty]
      split_ifs <;> positivity
  refine (sum_le_sum hpoint).trans ?_
  rw [sum_ite, sum_const, nsmul_eq_mul]
  have hcard : ((Nat.primesLE T).filter (fun s => s ≤ B)).card ≤ B := by
    calc
      _ ≤ (Icc 1 B).card := by
        apply card_le_card
        intro s hs
        exact mem_Icc.mpr ⟨(Nat.mem_primesLE.mp (mem_filter.mp hs).1).2.pos, (mem_filter.mp hs).2⟩
      _ = B := by simp
  have hsmall : (((Nat.primesLE T).filter (fun s => s ≤ B)).card : ℝ) * (2 / ((M : ℝ) + 1)) ≤
      0.0625 / S := by
    calc
      _ ≤ (B : ℝ) * (2 / ((M : ℝ) + 1)) := by gcongr
      _ ≤ (S / 32) * (2 / ((M : ℝ) + 1)) := by gcongr
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hS0]
        nlinarith
  have htail : ∑ s ∈ (Nat.primesLE T).filter (fun s => ¬ s ≤ B), (2 : ℝ) / (s : ℝ) ^ 3 ≤ 0.032 / S := by
    refine (sum_le_sum_of_subset_of_nonneg (t := Icc (B + 1) T) ?_ (fun _ _ _ => by positivity)).trans
      ((sum_Icc_inv_cube B T hB1).trans ?_)
    · intro s hs
      exact mem_Icc.mpr ⟨by have := (mem_filter.mp hs).2; omega,
        (Nat.mem_primesLE.mp (mem_filter.mp hs).1).1⟩
    · rw [div_le_div_iff₀ (by positivity) hS0]
      have hb : (1023 / 32768 : ℝ) * S ≤ B := by linarith
      have hp := pow_le_pow_left₀ (show 0 ≤ (1023 / 32768 : ℝ) * S by positivity) hb 2
      rw [mul_pow] at hp
      nlinarith [mul_nonneg (sub_nonneg.mpr hS) hS0.le]
  linarith [show (0.0625 : ℝ) / S + 0.032 / S = 0.0945 / S by ring]

theorem PP_sum_inv_le_q1 (M T : ℕ) (hM : 2 ^ 30 ≤ M) :
    ∑ n ∈ PP (M + 1) T, (1 : ℝ) / n ≤ 0.362 / √(M : ℝ) := by
  let Dom := (Nat.primesLE T ×ˢ Icc 2 T).filter (fun sb : ℕ × ℕ => M < sb.1 ^ sb.2 ∧ sb.1 ^ sb.2 ≤ T)
  have hsub : PP (M + 1) T ⊆ Dom.image (fun sb => sb.1 ^ sb.2) := by
    intro n hn
    simp only [PP, mem_filter, mem_range] at hn
    obtain ⟨hnT, hMn, s, b, hs, hb, rfl⟩ := hn
    refine mem_image.mpr ⟨(s, b), ?_, rfl⟩
    simp only [Dom, mem_filter, mem_product, Nat.mem_primesLE, mem_Icc]
    have hsle : s ≤ s ^ b := Nat.le_self_pow (by omega) s
    have hble : b ≤ s ^ b := (Nat.lt_pow_self hs.one_lt).le
    exact ⟨⟨⟨by omega, hs⟩, hb, by omega⟩, by omega, by omega⟩
  have hinj : Set.InjOn (fun sb : ℕ × ℕ => sb.1 ^ sb.2) Dom := by
    intro x hx y hy hxy
    simp only [Dom, coe_filter, Set.mem_setOf_eq, mem_product, Nat.mem_primesLE, mem_Icc] at hx hy
    have hx1 : x.2 = x.2 - 1 + 1 := by omega
    have hy1 : y.2 = y.2 - 1 + 1 := by omega
    simp only at hxy
    rw [hx1, hy1] at hxy
    obtain ⟨h₁, h₂⟩ := Nat.Prime.pow_inj hx.1.1.2 hy.1.1.2 hxy
    exact Prod.ext h₁ (by omega)
  have hsum : ∑ n ∈ PP (M + 1) T, (1 : ℝ) / n ≤
      ∑ s ∈ Nat.primesLE T, ∑ b ∈ (Icc 2 T).filter (fun b => M < s ^ b ∧ s ^ b ≤ T),
        (1 / (s : ℝ)) ^ b := by
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans_eq ?_
    rw [sum_image hinj]
    dsimp only [Dom]
    rw [sum_filter, sum_product]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_filter]
    refine sum_congr rfl fun b _ => ?_
    split_ifs <;> simp [one_div_pow]
  refine hsum.trans ?_
  have hsplit : ∀ s ∈ Nat.primesLE T,
      (∑ b ∈ (Icc 2 T).filter (fun b => M < s ^ b ∧ s ^ b ≤ T), (1 / (s : ℝ)) ^ b) ≤
        (if M < s ^ 2 then (1 : ℝ) / (s : ℝ) ^ 2 else 0) +
          ∑ b ∈ (Icc 3 T).filter (fun b => M < s ^ b ∧ s ^ b ≤ T), (1 / (s : ℝ)) ^ b := by
    intro s _
    by_cases hs : 2 ≤ T
    · rw [← insert_Icc_add_one_left_eq_Icc hs, filter_insert]
      split_ifs with hpow hsq hsq
      · rw [sum_insert (by simp)]
        simp [one_div_pow]
      · exact (hsq hpow.1).elim
      · have hnonneg : 0 ≤ (1 : ℝ) / (s : ℝ) ^ 2 := by positivity
        linarith
      · simp
    · have hT₂ : Icc 2 T = ∅ := Icc_eq_empty (by omega)
      have hT₃ : Icc 3 T = ∅ := Icc_eq_empty (by omega)
      simp [hT₂, hT₃]
      split_ifs <;> positivity
  refine (sum_le_sum hsplit).trans ?_
  rw [sum_add_distrib, ← sum_filter]
  have h := add_le_add (prime_square_sum M T hM) (higher_power_sum M T hM)
  refine h.trans ?_
  have hpos : 0 < √(M : ℝ) := by positivity
  rw [← add_div]
  apply div_le_div_of_nonneg_right (by norm_num) hpos.le

end FordLuca
