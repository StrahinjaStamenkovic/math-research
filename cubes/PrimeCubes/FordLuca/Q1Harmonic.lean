import FordLuca.Assembly

/-! # Bounded harmonic sums over Pratt-tree chains -/

open Finset
open scoped Classical

namespace FordLuca

private noncomputable def badChildren (Y T : ℕ) : Finset ℕ :=
  (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r)

private noncomputable def badRoots (Y T : ℕ) : Finset ℕ :=
  (badChildren Y T).filter (IsRoot Y)

private noncomputable def evenMultipliers (H : ℕ) : Finset ℕ :=
  (Icc 2 H).filter Even

private lemma exists_even_parent {Y r : ℕ} (hY : 2 ≤ Y) (hp : r.Prime) (hF : Y ≤ F r)
    (hr : ¬ IsRoot Y r) :
    ∃ s, s.Prime ∧ Y ≤ F s ∧ s ∣ r - 1 ∧ Even ((r - 1) / s) ∧ 2 ≤ (r - 1) / s := by
  rcases descent hY hp.two_le hF with h | ⟨s, hs, _, hFs⟩
  · exact (hr h).elim
  have hsp := Nat.prime_of_mem_primeFactors hs
  have hr2 := hp.two_le
  have hrd : r ≠ 2 := by intro he; rw [he, F_two] at hF; omega
  have hsd : s ≠ 2 := by intro he; rw [he, F_two] at hFs; omega
  obtain ⟨j, hj⟩ := hp.odd_of_ne_two hrd
  have hre : Even (r - 1) := ⟨j, by omega⟩
  have hdiv := Nat.dvd_of_mem_primeFactors hs
  have hmul := Nat.div_mul_cancel hdiv
  have hj' : Even ((r - 1) / s) := by
    rw [← hmul] at hre
    exact (Nat.even_mul.mp hre).resolve_right (Nat.not_even_iff_odd.mpr (hsp.odd_of_ne_two hsd))
  have hpos := Nat.div_pos (Nat.le_of_mem_primeFactors hs) hsp.pos
  obtain ⟨k, hk⟩ := hj'
  exact ⟨s, hsp, hFs, hdiv, ⟨k, hk⟩, by omega⟩

private lemma sum_inv_mul_add_one_le (G S : Finset ℕ) {m : ℕ} (hm : 0 < m)
    (hS : ∀ n ∈ S, 0 < n) (hsub : G ⊆ S.image (fun n => m * n + 1)) :
    ∑ r ∈ G, (1 : ℝ) / r ≤ (1 / (m : ℝ)) * ∑ n ∈ S, (1 : ℝ) / n := by
  calc
    ∑ r ∈ G, (1 : ℝ) / r ≤ ∑ r ∈ S.image (fun n => m * n + 1), (1 : ℝ) / r :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm (by omega)), mul_sum]
      refine sum_le_sum fun n hn => ?_
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      have hn' : (0 : ℝ) < n := by exact_mod_cast hS n hn
      rw [one_div_mul_one_div, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
      exact one_div_le_one_div_of_le (mul_pos hm' hn') (by linarith)

private lemma root_inv_sum_le (Y t T : ℕ) (hY : 2 ≤ Y) (ht : t ≤ T) :
    ∑ r ∈ badRoots Y t, (1 : ℝ) / r ≤
      (∑ n ∈ PP Y T, (1 : ℝ) / n) * ∑ j ∈ Icc 1 (t / Y), (1 : ℝ) / j := by
  have hroot : ∀ r ∈ badRoots Y t, ∃ n ∈ PP Y T, n ∣ r - 1 := by
    intro r hr
    simp only [badRoots, badChildren, mem_filter, mem_range] at hr
    obtain ⟨⟨hrt, hp, _⟩, s, hs, hv, hYn⟩ := hr
    have hd := Nat.ordProj_dvd (r - 1) s
    have hle := Nat.le_of_dvd (by have := hp.two_le; omega) hd
    refine ⟨s ^ (r - 1).factorization s, ?_, hd⟩
    simp only [PP, mem_filter, mem_range]
    exact ⟨by omega, hYn, s, _, Nat.prime_of_mem_primeFactors hs, hv, rfl⟩
  choose! n hn hndvd using hroot
  rw [← sum_fiberwise_of_maps_to hn, sum_mul]
  refine sum_le_sum fun m hm => ?_
  have hYm := (mem_filter.mp hm).2.1
  apply sum_inv_mul_add_one_le _ _ (by omega) (fun j hj => (mem_Icc.mp hj).1)
  intro r hr
  obtain ⟨hr, he⟩ := mem_filter.mp hr
  have hd := hndvd r hr
  rw [he] at hd
  have hmul := Nat.div_mul_cancel hd
  have hr' := (mem_filter.mp (mem_filter.mp hr).1)
  have hrp := hr'.2.1
  have hrt := mem_range.mp hr'.1
  have hj : 0 < (r - 1) / m := Nat.div_pos (Nat.le_of_dvd (by have := hrp.two_le; omega) hd) (by omega)
  have hjle : (r - 1) / m ≤ t / Y := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < Y)).2
    exact (Nat.mul_le_mul_left _ hYm).trans (by omega)
  exact mem_image.mpr ⟨(r - 1) / m, mem_Icc.mpr ⟨hj, hjle⟩, by
    have := hrp.two_le
    rw [mul_comm, hmul]
    omega⟩

private lemma nonroot_inv_sum_le (Y t : ℕ) (hY : 2 ≤ Y) :
    ∑ r ∈ badChildren Y t \ badRoots Y t, (1 : ℝ) / r ≤
      ∑ e ∈ evenMultipliers (t / Y), (1 / (e : ℝ)) *
        ∑ s ∈ badChildren Y (t / e), (1 : ℝ) / s := by
  have hparent : ∀ r ∈ badChildren Y t \ badRoots Y t, ∃ s, s.Prime ∧ Y ≤ F s ∧
      s ∣ r - 1 ∧ Even ((r - 1) / s) ∧ 2 ≤ (r - 1) / s := by
    intro r hr
    obtain ⟨hbin, hrout⟩ := mem_sdiff.mp hr
    exact exists_even_parent hY (mem_filter.mp hbin).2.1 (mem_filter.mp hbin).2.2
      (fun h => hrout (mem_filter.mpr ⟨hbin, h⟩))
  choose! s hsp hFs hsd hEven htwo using hparent
  let multiplier := fun r => (r - 1) / s r
  have hbudget : ∀ r ∈ badChildren Y t \ badRoots Y t, multiplier r ∈ evenMultipliers (t / Y) := by
    intro r hr
    have hmul := Nat.div_mul_cancel (hsd r hr)
    change multiplier r * s r = r - 1 at hmul
    have hYs : Y ≤ s r := (hFs r hr).trans (by have := F_le (s r) (hsp r hr).two_le; omega)
    have hrt := mem_range.mp (mem_filter.mp (mem_sdiff.mp hr).1).1
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨htwo r hr, ?_⟩, hEven r hr⟩
    apply (Nat.le_div_iff_mul_le (by omega : 0 < Y)).2
    exact (Nat.mul_le_mul_left _ hYs).trans (by omega)
  rw [← sum_fiberwise_of_maps_to hbudget]
  refine sum_le_sum fun e he => ?_
  have he0 : 0 < e := by have := (mem_Icc.mp (mem_filter.mp he).1).1; omega
  apply sum_inv_mul_add_one_le _ _ he0 (fun n hn => (mem_filter.mp hn).2.1.pos)
  intro r hr
  obtain ⟨hr, heq⟩ := mem_filter.mp hr
  have hmul : e * s r = r - 1 := by rw [← heq]; exact Nat.div_mul_cancel (hsd r hr)
  have hrt := mem_range.mp (mem_filter.mp (mem_sdiff.mp hr).1).1
  have hrs := (mem_filter.mp (mem_sdiff.mp hr).1).2.1.two_le
  have hst : s r ≤ t / e := by
    rw [Nat.le_div_iff_mul_le he0, mul_comm, hmul]
    omega
  exact mem_image.mpr ⟨s r, mem_filter.mpr ⟨mem_range.mpr (by omega), hsp r hr, hFs r hr⟩,
    by rw [hmul]; omega⟩

private lemma range_succ_image (b : ℕ) : (range b).image (· + 1) = Icc 1 b := by
  ext n
  simp only [mem_image, mem_range, mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨n - 1, by omega, by omega⟩

private lemma range_even_image (b : ℕ) : (range (b / 2)).image (fun i => 2 * (i + 1)) = evenMultipliers b := by
  ext n
  simp only [evenMultipliers, mem_image, mem_range, mem_filter, mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨by omega, by omega⟩, ⟨i + 1, by omega⟩⟩
  · rintro ⟨hb, k, hk⟩
    exact ⟨k - 1, by omega, by omega⟩

/-- Integer upper recurrence for the root harmonic sum and all even-multiplier descendants. -/
def chainNumerator (K : ℕ) (bound : ℕ → ℕ) (b : ℕ) : ℕ :=
  (∑ i ∈ range b, (K / (i + 1) + 1)) +
    ∑ i ∈ range (b / 2), (bound (b / (2 * (i + 1))) / (2 * (i + 1)) + 1)

private lemma div_cast_le_round (n d : ℕ) (hd : 0 < d) :
    (n : ℝ) / d ≤ ((n / d : ℕ) : ℝ) + 1 := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have hnat : n ≤ (n / d + 1) * d := by
    have hmod := Nat.mod_lt n hd
    have hsum := Nat.mod_add_div n d
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / d)]
    omega
  exact_mod_cast hnat

private lemma chainNumerator_spec (K : ℕ) (bound : ℕ → ℕ) (b : ℕ) (hK : 0 < K) :
    (∑ j ∈ Icc 1 b, (1 : ℝ) / j) +
      (∑ e ∈ evenMultipliers b, (1 / (e : ℝ)) * ((bound (b / e) : ℝ) / K)) ≤
      (chainNumerator K bound b : ℝ) / K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  rw [le_div_iff₀ hKr, add_mul, sum_mul, sum_mul, ← range_succ_image, ← range_even_image]
  rw [sum_image (fun a _ b _ h => by omega), sum_image (fun a _ b _ h => by omega)]
  unfold chainNumerator
  push_cast
  apply add_le_add
  · apply sum_le_sum
    intro i _
    rw [div_mul_eq_mul_div, one_mul, ← Nat.cast_succ]
    exact div_cast_le_round K (i + 1) (by omega)
  · apply sum_le_sum
    intro i _
    rw [mul_assoc, div_mul_cancel₀ _ hKr.ne', mul_comm, mul_one_div]
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
      div_cast_le_round (bound (b / (2 * (i + 1)))) (2 * (i + 1)) (by omega)

/-- If the integer recurrence is bounded on the quotients of `H`, then it bounds the harmonic
sum of bad children whenever the available multiplier budget is `H`. -/
theorem bad_inv_sum_le_of_certificate {Y T H K : ℕ} (hY : 2 ≤ Y) (hH : T / Y ≤ H) (hK : 0 < K)
    {bound : ℕ → ℕ} (hcert : ∀ j : ℕ, 0 < j → chainNumerator K bound (H / j) ≤ bound (H / j)) :
    ∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r), (1 : ℝ) / r ≤
      ((bound H : ℝ) / K) * ∑ n ∈ PP Y T, (1 : ℝ) / n := by
  let P := ∑ n ∈ PP Y T, (1 : ℝ) / n
  have hP : 0 ≤ P := sum_nonneg (fun _ _ => by positivity)
  have hmain : ∀ t : ℕ, t ≤ T → ∀ j : ℕ, 0 < j → t / Y ≤ H / j →
      ∑ r ∈ badChildren Y t, (1 : ℝ) / r ≤ ((bound (H / j) : ℝ) / K) * P := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht j hj htj
      have hR := root_inv_sum_le Y t T hY ht
      have hN := nonroot_inv_sum_le Y t hY
      have hRoots : badRoots Y t ⊆ badChildren Y t := filter_subset _ _
      have hroot : ∑ r ∈ badRoots Y t, (1 : ℝ) / r ≤
          (∑ k ∈ Icc 1 (H / j), (1 : ℝ) / k) * P := by
        rw [mul_comm]
        exact hR.trans (mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right htj) (fun _ _ _ => by positivity)) hP)
      have hnonroot : ∑ r ∈ badChildren Y t \ badRoots Y t, (1 : ℝ) / r ≤
          (∑ e ∈ evenMultipliers (H / j), (1 / (e : ℝ)) * ((bound ((H / j) / e) : ℝ) / K)) * P := by
        refine hN.trans ?_
        rw [sum_mul]
        calc
          _ ≤ ∑ e ∈ evenMultipliers (t / Y), (1 / (e : ℝ)) * ((bound ((H / j) / e) : ℝ) / K) * P := by
            refine sum_le_sum fun e he => ?_
            obtain ⟨⟨he2, heY⟩, _⟩ := (mem_filter.mp he).imp_left mem_Icc.mp
            have het : e ≤ t := heY.trans (Nat.div_le_self _ _)
            have htpos : 0 < t := by omega
            have htej : (t / e) / Y ≤ (H / j) / e := by
              rw [Nat.div_div_eq_div_mul, mul_comm e Y, ← Nat.div_div_eq_div_mul]
              exact Nat.div_le_div_right htj
            have hbound := ih (t / e) (Nat.div_lt_self htpos (by omega))
              ((Nat.div_le_self _ _).trans ht) (j * e) (by positivity)
              (by rw [← Nat.div_div_eq_div_mul]; exact htej)
            rw [← Nat.div_div_eq_div_mul] at hbound
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_left hbound (by positivity)
          _ ≤ _ := by
            refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
            intro e he
            exact mem_filter.mpr ⟨Icc_subset_Icc_right htj (mem_filter.mp he).1, (mem_filter.mp he).2⟩
      rw [← sum_sdiff hRoots]
      apply (add_le_add hnonroot hroot).trans
      rw [← add_mul, add_comm]
      exact mul_le_mul_of_nonneg_right
        ((chainNumerator_spec K bound (H / j) hK).trans
          (div_le_div_of_nonneg_right (by exact_mod_cast hcert j hj) (by positivity))) hP
  simpa only [Nat.div_one, badChildren, P] using hmain T le_rfl 1 Nat.one_pos (by simpa using hH)

end FordLuca
