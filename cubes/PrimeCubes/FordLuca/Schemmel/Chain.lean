import FordLuca.Schemmel.Tree
import FordLuca.PPSums

/-! # Sparsity of large prime powers in shifted prime chains -/

open Finset

namespace Schemmel

private noncomputable def weight (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 2

private lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity

private lemma weight_antitone {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : weight n ≤ weight m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hmR.le hmnR 2)

private lemma fiber_weight {G : Finset ℕ} {s : ℕ} {k : ℕ → ℕ} {C : ℝ} (hs : 0 < s)
    (hk : ∀ r ∈ G, 0 < k r ∧ r = k r * s + 2)
    (hc : ∑ j ∈ G.image k, weight j ≤ C) : ∑ r ∈ G, weight r ≤ C * weight s := by
  calc
    _ ≤ ∑ r ∈ G, weight s * weight (k r) := by
      apply sum_le_sum
      intro r hr
      obtain ⟨hpos, heq⟩ := hk r hr
      have h := weight_antitone (Nat.mul_pos hpos hs) (show k r * s ≤ r by omega)
      unfold weight at *
      have hsR : (0 : ℝ) < s := by exact_mod_cast hs
      have hkR : (0 : ℝ) < k r := by exact_mod_cast hpos
      push_cast at h
      rw [one_div_mul_one_div, ← mul_pow, mul_comm]
      exact h
    _ = weight s * ∑ j ∈ G.image k, weight j := by
      rw [← mul_sum, sum_image]
      intro u hu v hv huv
      rw [(hk u hu).2, (hk v hv).2, huv]
    _ ≤ weight s * C := mul_le_mul_of_nonneg_left hc (weight_nonneg _)
    _ = _ := mul_comm ..

private lemma sum_odd_tail (J : ℕ) :
    ∑ j ∈ range J, weight (2 * j + 5) ≤ 1 / 6 - 1 / (2 * (2 * (J : ℝ) + 3)) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ]
    have hd : (1 : ℝ) / (2 * (J : ℝ) + 5) ^ 2 ≤
        1 / (2 * (2 * (J : ℝ) + 3)) - 1 / (2 * (2 * (J : ℝ) + 5)) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    unfold weight at ih ⊢
    push_cast at ih ⊢
    rw [show 2 * ((J : ℝ) + 1) + 3 = 2 * (J : ℝ) + 5 by ring]
    linarith

private lemma sum_odd_weight (K : Finset ℕ) (hK : ∀ k ∈ K, Odd k ∧ 3 ≤ k) :
    ∑ k ∈ K, weight k ≤ 5 / 18 := by
  let J := K.sup id + 1
  have hsub : K \ {3} ⊆ (range J).image (fun j => 2 * j + 5) := by
    intro k hk
    obtain ⟨hmem, hne⟩ := mem_sdiff.mp hk
    obtain ⟨⟨j, hj⟩, hge⟩ := hK k hmem
    have hle : k ≤ K.sup id := Finset.le_sup (f := id) hmem
    simp only [mem_singleton] at hne
    exact mem_image.mpr ⟨j - 2, mem_range.mpr (by dsimp [J]; omega), by omega⟩
  have htail : ∑ k ∈ K \ {3}, weight k ≤ 1 / 6 := by
    calc
      _ ≤ ∑ k ∈ (range J).image (fun j => 2 * j + 5), weight k :=
        sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => weight_nonneg k)
      _ ≤ _ := by
        rw [sum_image (by intro a _ b _ h; dsimp at h; omega)]
        have := sum_odd_tail J
        linarith [show (0 : ℝ) ≤ 1 / (2 * (2 * (J : ℝ) + 3)) by positivity]
  have hhead : ∑ k ∈ K ∩ {3}, weight k ≤ 1 / 9 := by
    have h := sum_le_sum_of_subset_of_nonneg (s := K ∩ {3}) (t := {3})
      inter_subset_right (f := weight) (fun k _ _ => weight_nonneg k)
    norm_num [weight] at h ⊢
    exact h
  have hsub' : K ∩ {3} ⊆ K := inter_subset_left
  have hsplit := sum_sdiff (f := weight) hsub'
  have he : K \ (K ∩ {3}) = K \ {3} := by
    ext k
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [he] at hsplit
  linarith

open scoped Classical in
noncomputable def badSet (Y T : ℕ) : Finset ℕ :=
  (range (T + 1)).filter fun r => r.Prime ∧ Y ≤ F r

private noncomputable def roots (Y T : ℕ) : Finset ℕ := by
  classical
  exact (badSet Y T).filter fun r => IsRoot Y r

private lemma large_prime {r Y : ℕ} (hY : 2 ≤ Y) (hr : Y ≤ F r) : Y + 2 ≤ r := by
  rcases le_max_iff.mp (hr.trans (F_le r)) with h | h
  · omega
  · omega

private lemma not_three_linked_primes {r : ℕ} (hr : 3 < r) (h₀ : r.Prime)
    (h₂ : (r + 2).Prime) (h₄ : (r + 4).Prime) : False := by
  have hnot : ∀ n : ℕ, 3 < n → n.Prime → n % 3 ≠ 0 := by
    intro n hlt hprime hd
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp (Nat.dvd_of_mod_eq_zero hd)
    omega
  have := hnot r hr h₀
  have := hnot (r + 2) (by omega) h₂
  have := hnot (r + 4) (by omega) h₄
  omega

private theorem chain_bound (Y T : ℕ) (hY : 2 ≤ Y) :
    let B := badSet Y T
    let R := roots Y T
    ∑ r ∈ B, weight r ≤ (9 / 2) * ∑ r ∈ R, weight r := by
  classical
  dsimp only
  set B := badSet Y T
  set R := roots Y T
  have hR : R ⊆ B := filter_subset _ _
  have hB : ∀ r ∈ B, r ≤ T ∧ r.Prime ∧ Y ≤ F r := by
    intro r hr
    simpa [B, badSet, Nat.lt_succ_iff] using hr
  have hpar : ∀ r ∈ B \ R, ∃ s ∈ B, ∃ k, Odd k ∧ 0 < k ∧ r = k * s + 2 := by
    intro r hr
    obtain ⟨hrB, hnr⟩ := mem_sdiff.mp hr
    obtain ⟨hrT, hrp, hrF⟩ := hB r hrB
    have hr₃ := large_prime hY hrF
    rcases descent hY (by omega) hrF with hroot | ⟨s, hs, _, hsF⟩
    · exact (hnr (mem_filter.mpr ⟨hrB, hroot⟩)).elim
    · have hsp := Nat.prime_of_mem_primeFactors hs
      have hsle := Nat.le_of_mem_primeFactors hs
      obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors hs
      have hro := odd_sub_two (by omega) (hrp.odd_of_ne_two (by omega))
      have hko : Odd k := hro.of_dvd_nat ⟨s, by rw [hk, mul_comm]⟩
      have hk₀ : 0 < k := by
        rcases k with _ | k
        · simp at hk; omega
        · omega
      refine ⟨s, ?_, k, hko, hk₀, by rw [mul_comm, ← hk]; omega⟩
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hsp, hsF⟩
  choose! par hparB k hko hk₀ hkeq using hpar
  let N := (B \ R).filter (fun r => k r ≠ 1)
  let U := (B \ R).filter (fun r => k r = 1)
  have hNsub : N ⊆ B \ R := filter_subset _ _
  have hUsub : U ⊆ B := (filter_subset _ _).trans sdiff_subset
  have hN : ∑ r ∈ N, weight r ≤ (5 / 18) * ∑ r ∈ B, weight r := by
    have hmaps : ∀ r ∈ N, par r ∈ B := fun r hr => hparB r (hNsub hr)
    rw [← sum_fiberwise_of_maps_to hmaps, mul_sum]
    apply sum_le_sum
    intro s hs
    have hspos := (hB s hs).2.1.pos
    apply fiber_weight hspos
    · intro r hr
      obtain ⟨hrN, heq⟩ := mem_filter.mp hr
      have h := hkeq r (hNsub hrN)
      exact ⟨hk₀ r (hNsub hrN), heq ▸ h⟩
    · apply sum_odd_weight
      intro j hj
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
      have hrN := (mem_filter.mp hr).1
      have ho := hko r (hNsub hrN)
      obtain ⟨j, hj⟩ := ho
      have hne := (mem_filter.mp hrN).2
      exact ⟨⟨j, hj⟩, by omega⟩
  have hunit : ∀ r ∈ U, r = par r + 2 := by
    intro r hr
    obtain ⟨hrBR, hk⟩ := mem_filter.mp hr
    simpa [hk] using hkeq r hrBR
  have hunitB : ∀ r ∈ U, par r ∈ B := fun r hr => hparB r (mem_filter.mp hr).1
  have hunitSub : U.image par ⊆ B \ U := by
    intro s hs
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hs
    refine mem_sdiff.mpr ⟨hunitB r hr, fun hu => ?_⟩
    have h₁ := hunit r hr
    have h₂ := hunit (par r) hu
    have h₀ := hB _ (hunitB _ hu)
    apply not_three_linked_primes (large_prime hY h₀.2.2 |>.trans' (by omega)) h₀.2.1
    · rw [← h₂]; exact (hB _ (hunitB r hr)).2.1
    · rw [show par (par r) + 4 = r by omega]; exact (hB _ (hUsub hr)).2.1
  have hU : ∑ r ∈ U, weight r ≤ ∑ r ∈ B \ U, weight r := by
    calc
      _ ≤ ∑ r ∈ U, weight (par r) := by
        apply sum_le_sum
        intro r hr
        exact weight_antitone (hB _ (hunitB r hr)).2.1.pos (by have := hunit r hr; omega)
      _ = ∑ s ∈ U.image par, weight s := by
        rw [sum_image]
        intro u hu v hv he
        have := hunit u hu
        have := hunit v hv
        omega
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hunitSub (fun r _ _ => weight_nonneg r)
  have hsplit₁ := sum_sdiff (f := weight) hUsub
  have hsplit₂ := sum_sdiff (f := weight) hR
  have hsplit₃ : ∑ r ∈ B \ R, weight r = ∑ r ∈ U, weight r + ∑ r ∈ N, weight r :=
    (sum_filter_add_sum_filter_not (s := B \ R) (p := fun r => k r = 1) _).symm
  linarith

open scoped Classical in
theorem sum_bad_inv_sq_le (Y T : ℕ) (hY : 2 ≤ Y) :
    ∑ r ∈ badSet Y T, (1 : ℝ) / (r : ℝ) ^ 2 ≤
      9 / Y * (4 / Real.sqrt Y + 4 / (Nat.sqrt Y : ℝ)) := by
  classical
  let R := roots Y T
  have hroot : ∀ r ∈ R, ∃ s ∈ FordLuca.PP Y T, s ∣ r - 2 := by
    intro r hr
    simp only [R, roots, badSet, mem_filter, mem_range] at hr
    obtain ⟨⟨hrT, _, hrF⟩, s, hs, hv, hYs⟩ := hr
    have hr₃ := large_prime hY hrF
    have hd := Nat.ordProj_dvd (r - 2) s
    have hle := Nat.le_of_dvd (by omega) hd
    refine ⟨s ^ (r - 2).factorization s, ?_, hd⟩
    simp only [FordLuca.PP, mem_filter, mem_range]
    exact ⟨by omega, hYs, s, _, Nat.prime_of_mem_primeFactors hs, hv, rfl⟩
  choose! root hrootPP hrootdvd using hroot
  have hroots : ∑ r ∈ R, weight r ≤ 2 * ∑ s ∈ FordLuca.PP Y T, weight s := by
    rw [← sum_fiberwise_of_maps_to hrootPP, mul_sum]
    apply sum_le_sum
    intro s hs
    have hYs := (mem_filter.mp hs).2.1
    have hs₀ : 0 < s := by omega
    let G := R.filter (fun r => root r = s)
    have hcoef : ∀ r ∈ G, 0 < (r - 2) / s ∧ r = (r - 2) / s * s + 2 := by
      intro r hr
      obtain ⟨hrR, he⟩ := mem_filter.mp hr
      have hd := hrootdvd r hrR
      rw [he] at hd
      have hrF : Y ≤ F r := (mem_filter.mp (mem_filter.mp hrR).1).2.2
      have hr₃ := large_prime hY hrF
      have hdiv := Nat.div_mul_cancel hd
      exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hd) hs₀, by omega⟩
    apply fiber_weight hs₀ hcoef
    apply FordLuca.sum_pos_inv_sq_le
    intro j hj
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hj
    exact (hcoef r hr).1
  have hpp : ∑ s ∈ FordLuca.PP Y T, weight s ≤ (1 / (Y : ℝ)) * ∑ s ∈ FordLuca.PP Y T, 1 / (s : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro s hs
    have hYs : (Y : ℝ) ≤ s := by exact_mod_cast (mem_filter.mp hs).2.1
    have hY₀ : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
    rw [weight, one_div_mul_one_div, pow_two]
    exact one_div_le_one_div_of_le (mul_pos hY₀ (hY₀.trans_le hYs))
      (mul_le_mul_of_nonneg_right hYs (hY₀.trans_le hYs).le)
  have hE := FordLuca.PP_sum_inv_le Y T (by omega)
  have hscaled := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ 1 / (Y : ℝ))
  have hc := chain_bound Y T hY
  dsimp only at hc
  change ∑ r ∈ badSet Y T, weight r ≤ _
  calc
    _ ≤ (9 / 2) * ∑ r ∈ R, weight r := hc
    _ ≤ (9 / 2) * (2 * ((1 / (Y : ℝ)) * (4 / Real.sqrt Y + 4 / (Nat.sqrt Y : ℝ)))) := by linarith
    _ = _ := by ring

end Schemmel
