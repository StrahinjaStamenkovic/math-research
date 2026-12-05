import FordLuca.Schemmel6.Tree
import FordLuca.PPSums

/-! # Sparsity of large prime powers in shift-6 prime chains

A reverse edge `r = c·s + 6` has `c` odd and prime to 3, so `c = 1` or `c ≥ 5`. Runs of unit
edges `s, s+6, s+12, …` contain at most four primes above 5 (one of five is divisible by 5).
This gives `Σ_bad r⁻² ≤ (100/11) Σ_roots r⁻²` (blueprint: ASTRA_SCHEMMEL_K.md, Lemma 8, t = 5). -/

open Finset

namespace Schemmel6

private noncomputable def weight (n : ℕ) : ℝ := 1 / (n : ℝ) ^ 2

private lemma weight_nonneg (n : ℕ) : 0 ≤ weight n := by unfold weight; positivity

private lemma weight_antitone {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) : weight n ≤ weight m := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hmR.le hmnR 2)

private lemma fiber_weight {G : Finset ℕ} {s : ℕ} {k : ℕ → ℕ} {C : ℝ} (hs : 0 < s)
    (hk : ∀ r ∈ G, 0 < k r ∧ r = k r * s + 6)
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
    ∑ j ∈ range J, weight (2 * j + 7) ≤ 1 / 10 - 1 / (2 * (2 * (J : ℝ) + 5)) := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [sum_range_succ]
    have hd : (1 : ℝ) / (2 * (J : ℝ) + 7) ^ 2 ≤
        1 / (2 * (2 * (J : ℝ) + 5)) - 1 / (2 * (2 * (J : ℝ) + 7)) := by
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    unfold weight at ih ⊢
    push_cast at ih ⊢
    rw [show 2 * ((J : ℝ) + 1) + 5 = 2 * (J : ℝ) + 7 by ring]
    linarith

/-- Odd multipliers at least 5 have inverse-square mass at most `1/25 + 1/10 = 7/50`. -/
private lemma sum_odd_weight (K : Finset ℕ) (hK : ∀ k ∈ K, Odd k ∧ 5 ≤ k) :
    ∑ k ∈ K, weight k ≤ 7 / 50 := by
  let J := K.sup id + 1
  have hsub : K \ {5} ⊆ (range J).image (fun j => 2 * j + 7) := by
    intro k hk
    obtain ⟨hmem, hne⟩ := mem_sdiff.mp hk
    obtain ⟨⟨j, hj⟩, hge⟩ := hK k hmem
    have hle : k ≤ K.sup id := Finset.le_sup (f := id) hmem
    simp only [mem_singleton] at hne
    exact mem_image.mpr ⟨j - 3, mem_range.mpr (by dsimp [J]; omega), by omega⟩
  have htail : ∑ k ∈ K \ {5}, weight k ≤ 1 / 10 := by
    calc
      _ ≤ ∑ k ∈ (range J).image (fun j => 2 * j + 7), weight k :=
        sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => weight_nonneg k)
      _ ≤ _ := by
        rw [sum_image (by intro a _ b _ h; dsimp at h; omega)]
        have := sum_odd_tail J
        linarith [show (0 : ℝ) ≤ 1 / (2 * (2 * (J : ℝ) + 5)) by positivity]
  have hhead : ∑ k ∈ K ∩ {5}, weight k ≤ 1 / 25 := by
    have h := sum_le_sum_of_subset_of_nonneg (s := K ∩ {5}) (t := {5})
      inter_subset_right (f := weight) (fun k _ _ => weight_nonneg k)
    norm_num [weight] at h ⊢
    exact h
  have hsub' : K ∩ {5} ⊆ K := inter_subset_left
  have hsplit := sum_sdiff (f := weight) hsub'
  have he : K \ (K ∩ {5}) = K \ {5} := by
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

private lemma not_five_linked_primes {s : ℕ} (hs : 5 < s) (h₀ : s.Prime)
    (h₁ : (s + 6).Prime) (h₂ : (s + 12).Prime) (h₃ : (s + 18).Prime) (h₄ : (s + 24).Prime) :
    False := by
  have hnot : ∀ n : ℕ, 5 < n → n.Prime → n % 5 ≠ 0 := by
    intro n hlt hprime hd
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hprime).mp (Nat.dvd_of_mod_eq_zero hd)
    omega
  have := hnot s hs h₀
  have := hnot (s + 6) (by omega) h₁
  have := hnot (s + 12) (by omega) h₂
  have := hnot (s + 18) (by omega) h₃
  have := hnot (s + 24) (by omega) h₄
  omega

private lemma odd_sub_six {r : ℕ} (hr : r.Prime) (h7 : 7 ≤ r) : Odd (r - 6) := by
  obtain ⟨j, hj⟩ := hr.odd_of_ne_two (by omega)
  exact ⟨j - 3, by omega⟩

private lemma three_not_dvd_sub_six {r : ℕ} (hr : r.Prime) (h7 : 7 ≤ r) : ¬ 3 ∣ r - 6 := by
  intro h
  have h3 : 3 ∣ r := by
    have := Nat.dvd_add h (by norm_num : (3 : ℕ) ∣ 6)
    rwa [show r - 6 + 6 = r by omega] at this
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hr).mp h3
  omega

private theorem chain_bound (Y T : ℕ) (hY : 7 ≤ Y) :
    let B := badSet Y T
    let R := roots Y T
    ∑ r ∈ B, weight r ≤ (100 / 11) * ∑ r ∈ R, weight r := by
  classical
  dsimp only
  set B := badSet Y T
  set R := roots Y T
  have hR : R ⊆ B := filter_subset _ _
  have hB : ∀ r ∈ B, r ≤ T ∧ r.Prime ∧ Y ≤ F r := by
    intro r hr
    simpa [B, badSet, Nat.lt_succ_iff] using hr
  have hBbig : ∀ r ∈ B, 13 ≤ r := fun r hr => (large_prime hY (hB r hr).2.2).trans' (by omega)
  have hpar : ∀ r ∈ B \ R, ∃ s ∈ B, ∃ k, Odd k ∧ 0 < k ∧ (k = 1 ∨ 5 ≤ k) ∧ r = k * s + 6 := by
    intro r hr
    obtain ⟨hrB, hnr⟩ := mem_sdiff.mp hr
    obtain ⟨hrT, hrp, hrF⟩ := hB r hrB
    have hr₁₃ := hBbig r hrB
    rcases descent (by omega) (by omega) hrF with hroot | ⟨s, hs, _, hsF⟩
    · exact (hnr (mem_filter.mpr ⟨hrB, hroot⟩)).elim
    · have hsp := Nat.prime_of_mem_primeFactors hs
      have hsle := Nat.le_of_mem_primeFactors hs
      obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors hs
      have hro := odd_sub_six hrp (by omega)
      have hko : Odd k := hro.of_dvd_nat ⟨s, by rw [hk, mul_comm]⟩
      have hk₀ : 0 < k := by
        rcases k with _ | k
        · simp at hk; omega
        · omega
      have hk3 : k ≠ 3 := by
        rintro rfl
        exact three_not_dvd_sub_six hrp (by omega) ⟨s, by rw [hk, mul_comm]⟩
      have hk15 : k = 1 ∨ 5 ≤ k := by
        obtain ⟨j, hj⟩ := hko
        omega
      refine ⟨s, ?_, k, hko, hk₀, hk15, by rw [mul_comm, ← hk]; omega⟩
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), hsp, hsF⟩
  choose! par hparB k hko hk₀ hk15 hkeq using hpar
  let N := (B \ R).filter (fun r => k r ≠ 1)
  let U := (B \ R).filter (fun r => k r = 1)
  have hNsub : N ⊆ B \ R := filter_subset _ _
  have hUsub : U ⊆ B := (filter_subset _ _).trans sdiff_subset
  have hN : ∑ r ∈ N, weight r ≤ (7 / 50) * ∑ r ∈ B, weight r := by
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
      have hne := (mem_filter.mp hrN).2
      exact ⟨hko r (hNsub hrN), (hk15 r (hNsub hrN)).resolve_left hne⟩
  have hunit : ∀ r ∈ U, r = par r + 6 := by
    intro r hr
    obtain ⟨hrBR, hk⟩ := mem_filter.mp hr
    simpa [hk] using hkeq r hrBR
  have hunitB : ∀ r ∈ U, par r ∈ B := fun r hr => hparB r (mem_filter.mp hr).1
  -- split the unit vertices by the depth of their unit run
  let U₁ := U.filter (fun r => par r ∉ U)
  let U₂ := U.filter (fun r => par r ∈ U ∧ par (par r) ∉ U)
  let U₃ := U.filter (fun r => par r ∈ U ∧ par (par r) ∈ U)
  have hU₁ : ∑ r ∈ U₁, weight r ≤ ∑ r ∈ B \ U, weight r := by
    calc
      _ ≤ ∑ r ∈ U₁, weight (par r) := by
        apply sum_le_sum
        intro r hr
        have hrU := (mem_filter.mp hr).1
        exact weight_antitone (hB _ (hunitB r hrU)).2.1.pos (by have := hunit r hrU; omega)
      _ = ∑ s ∈ U₁.image par, weight s := by
        rw [sum_image]
        intro u hu v hv he
        have := hunit u (mem_filter.mp hu).1
        have := hunit v (mem_filter.mp hv).1
        omega
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => weight_nonneg r)
        intro s hs
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hs
        obtain ⟨hrU, hnot⟩ := mem_filter.mp hr
        exact mem_sdiff.mpr ⟨hunitB r hrU, hnot⟩
  have hU₂ : ∑ r ∈ U₂, weight r ≤ ∑ r ∈ B \ U, weight r := by
    calc
      _ ≤ ∑ r ∈ U₂, weight (par (par r)) := by
        apply sum_le_sum
        intro r hr
        obtain ⟨hrU, h₁, _⟩ := mem_filter.mp hr
        exact weight_antitone (hB _ (hunitB _ h₁)).2.1.pos
          (by have := hunit r hrU; have := hunit _ h₁; omega)
      _ = ∑ s ∈ U₂.image (fun r => par (par r)), weight s := by
        rw [sum_image]
        intro u hu v hv he
        obtain ⟨huU, hu₁, _⟩ := mem_filter.mp hu
        obtain ⟨hvU, hv₁, _⟩ := mem_filter.mp hv
        have := hunit u huU; have := hunit _ hu₁
        have := hunit v hvU; have := hunit _ hv₁
        dsimp only at he
        omega
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => weight_nonneg r)
        intro s hs
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hs
        obtain ⟨_, h₁, h₂⟩ := mem_filter.mp hr
        exact mem_sdiff.mpr ⟨hunitB _ h₁, h₂⟩
  have hU₃ : ∑ r ∈ U₃, weight r ≤ ∑ r ∈ B \ U, weight r := by
    calc
      _ ≤ ∑ r ∈ U₃, weight (par (par (par r))) := by
        apply sum_le_sum
        intro r hr
        obtain ⟨hrU, h₁, h₂⟩ := mem_filter.mp hr
        exact weight_antitone (hB _ (hunitB _ h₂)).2.1.pos
          (by have := hunit r hrU; have := hunit _ h₁; have := hunit _ h₂; omega)
      _ = ∑ s ∈ U₃.image (fun r => par (par (par r))), weight s := by
        rw [sum_image]
        intro u hu v hv he
        obtain ⟨huU, hu₁, hu₂⟩ := mem_filter.mp hu
        obtain ⟨hvU, hv₁, hv₂⟩ := mem_filter.mp hv
        have := hunit u huU; have := hunit _ hu₁; have := hunit _ hu₂
        have := hunit v hvU; have := hunit _ hv₁; have := hunit _ hv₂
        dsimp only at he
        omega
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun r _ _ => weight_nonneg r)
        intro s hs
        obtain ⟨r, hr, rfl⟩ := mem_image.mp hs
        obtain ⟨hrU, h₁, h₂⟩ := mem_filter.mp hr
        refine mem_sdiff.mpr ⟨hunitB _ h₂, fun h₃ => ?_⟩
        have e₀ := hunit r hrU
        have e₁ := hunit _ h₁
        have e₂ := hunit _ h₂
        have e₃ := hunit _ h₃
        have hb₄ := hB _ (hunitB _ h₃)
        apply not_five_linked_primes (s := par (par (par (par r))))
          (by have := hBbig _ (hunitB _ h₃); omega) hb₄.2.1
        · rw [← e₃]; exact (hB _ (hunitB _ h₂)).2.1
        · rw [show par (par (par (par r))) + 12 = par (par r) by omega]
          exact (hB _ (hunitB _ h₁)).2.1
        · rw [show par (par (par (par r))) + 18 = par r by omega]
          exact (hB _ (hunitB _ hrU)).2.1
        · rw [show par (par (par (par r))) + 24 = r by omega]
          exact (hB _ (hUsub hrU)).2.1
  have hUsplit : ∑ r ∈ U, weight r ≤
      ∑ r ∈ U₁, weight r + ∑ r ∈ U₂, weight r + ∑ r ∈ U₃, weight r := by
    have e₀ := sum_filter_add_sum_filter_not (s := U) (p := fun r => par r ∉ U) weight
    have e₁ := sum_filter_add_sum_filter_not (s := U.filter fun r => ¬ par r ∉ U)
      (p := fun r => par (par r) ∉ U) weight
    have s₂ : (U.filter fun r => ¬ par r ∉ U).filter (fun r => par (par r) ∉ U) ⊆ U₂ := by
      intro r hr
      obtain ⟨h₁, hq⟩ := mem_filter.mp hr
      obtain ⟨hU, hp⟩ := mem_filter.mp h₁
      exact mem_filter.mpr ⟨hU, not_not.mp hp, hq⟩
    have s₃ : (U.filter fun r => ¬ par r ∉ U).filter (fun r => ¬ par (par r) ∉ U) ⊆ U₃ := by
      intro r hr
      obtain ⟨h₁, hq⟩ := mem_filter.mp hr
      obtain ⟨hU, hp⟩ := mem_filter.mp h₁
      exact mem_filter.mpr ⟨hU, not_not.mp hp, not_not.mp hq⟩
    have i₂ := sum_le_sum_of_subset_of_nonneg s₂ (fun r _ _ => weight_nonneg r)
    have i₃ := sum_le_sum_of_subset_of_nonneg s₃ (fun r _ _ => weight_nonneg r)
    have e₂ : ∑ r ∈ U.filter (fun r => par r ∉ U), weight r = ∑ r ∈ U₁, weight r := rfl
    linarith
  have hsplit₁ := sum_sdiff (f := weight) hUsub
  have hsplit₂ := sum_sdiff (f := weight) hR
  have hsplit₃ : ∑ r ∈ B \ R, weight r = ∑ r ∈ U, weight r + ∑ r ∈ N, weight r :=
    (sum_filter_add_sum_filter_not (s := B \ R) (p := fun r => k r = 1) _).symm
  have hBnn : 0 ≤ ∑ r ∈ B, weight r := sum_nonneg fun r _ => weight_nonneg r
  linarith

open scoped Classical in
theorem sum_bad_inv_sq_le (Y T : ℕ) (hY : 7 ≤ Y) :
    ∑ r ∈ badSet Y T, (1 : ℝ) / (r : ℝ) ^ 2 ≤
      (200 / 11) / Y * (4 / Real.sqrt Y + 4 / (Nat.sqrt Y : ℝ)) := by
  classical
  let R := roots Y T
  have hroot : ∀ r ∈ R, ∃ s ∈ FordLuca.PP Y T, s ∣ r - 6 := by
    intro r hr
    simp only [R, roots, badSet, mem_filter, mem_range] at hr
    obtain ⟨⟨hrT, _, hrF⟩, s, hs, hv, hYs⟩ := hr
    have hr₁ := large_prime hY hrF
    have hd := Nat.ordProj_dvd (r - 6) s
    have hle := Nat.le_of_dvd (by omega) hd
    refine ⟨s ^ (r - 6).factorization s, ?_, hd⟩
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
    have hcoef : ∀ r ∈ G, 0 < (r - 6) / s ∧ r = (r - 6) / s * s + 6 := by
      intro r hr
      obtain ⟨hrR, he⟩ := mem_filter.mp hr
      have hd := hrootdvd r hrR
      rw [he] at hd
      have hrF : Y ≤ F r := (mem_filter.mp (mem_filter.mp hrR).1).2.2
      have hr₁ := large_prime hY hrF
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
    _ ≤ (100 / 11) * ∑ r ∈ R, weight r := hc
    _ ≤ (100 / 11) * (2 * ((1 / (Y : ℝ)) * (4 / Real.sqrt Y + 4 / (Nat.sqrt Y : ℝ)))) := by linarith
    _ = _ := by ring

end Schemmel6
