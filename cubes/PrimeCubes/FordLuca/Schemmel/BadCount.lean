import FordLuca.Schemmel.Chain
import FordLuca.ProgressionCount

/-! # Counting shifted witnesses with a large prime power in their trees -/

open Finset
open FordLuca (PP EY PP_sum_inv_le exactProgression)

namespace Schemmel

noncomputable def badPrimes (p a x Y : ℕ) : Finset ℕ :=
  (exactProgression (p ^ a) (p ^ (a + 1)) x 2).filter fun q => Y ≤ F q

/-- Excluding `q = 2` lets the progression count use positive multipliers only. -/
private lemma card_pos_dvd_sub_two_le (x d : ℕ) (hd : 0 < d) :
    (((range x).filter (fun q => 3 ≤ q ∧ d ∣ q - 2)).card : ℝ) ≤ (x : ℝ) / d := by
  have hsub : (range x).filter (fun q => 3 ≤ q ∧ d ∣ q - 2) ⊆
      (range (x / d)).image (fun j => d * (j + 1) + 2) := by
    intro q hq
    simp only [mem_filter, mem_range] at hq
    obtain ⟨hqx, hq2, j, hj⟩ := hq
    have hjpos : 0 < j := by
      by_contra! h
      interval_cases j
      simp only [mul_zero] at hj
      omega
    have hjdiv : j ≤ x / d := by
      rw [Nat.le_div_iff_mul_le hd, mul_comm, ← hj]
      omega
    exact mem_image.mpr ⟨j - 1, mem_range.mpr (by omega), by
      rw [show j - 1 + 1 = j by omega, ← hj]
      omega⟩
  have hcard := (card_le_card hsub).trans card_image_le
  rw [card_range] at hcard
  have hcast : (((x / d : ℕ) : ℝ)) ≤ (x : ℝ) / d := by
    rw [le_div_iff₀ (by exact_mod_cast hd)]
    exact_mod_cast Nat.div_mul_le_self x d
  exact (by exact_mod_cast hcard : (_ : ℝ) ≤ _).trans hcast

/-- Upper bound from direct large powers and bad prime factors of the predecessor. -/
theorem bad_card_le_sums {p a x Y : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hmY : p ^ a < Y) :
    ((badPrimes p a x Y).card : ℝ) ≤ (x : ℝ) / (p ^ a : ℕ) *
      ((∑ n ∈ PP Y (x / p ^ a), (1 : ℝ) / n) +
        ∑ r ∈ (range (x / p ^ a + 1)).filter (fun r => r.Prime ∧ Y ≤ F r), (1 : ℝ) / r) := by
  classical
  set m1 := p ^ a with hm1
  set m2 := p ^ (a + 1) with hm2
  set Bad := badPrimes p a x Y with hBad
  have hm1pos : 0 < m1 := pow_pos hp.pos _
  have hY2 : 2 ≤ Y := by omega
  have hq₃ : ∀ q, q.Prime → ¬ m2 ∣ q - 2 → 3 ≤ q := by
    intro q hqp hnot
    have := hqp.two_le
    by_contra! h
    exact hnot (show m2 ∣ q - 2 by rw [show q = 2 by omega]; simp)
  -- counting the bad primes
  set T := x / m1 with hT
  set Tr := (x : ℝ) / (m1 : ℕ) with hTr
  -- (A) roots
  set A := Bad.filter (fun q => IsRoot Y q) with hA
  set B := Bad.filter (fun q => ¬ IsRoot Y q) with hB
  have hcardAB : Bad.card = A.card + B.card := (card_filter_add_card_filter_not _).symm
  have hdiv_le : ∀ d q, 0 < d → q ∈ range x → 3 ≤ q → d * m1 ∣ q - 2 → d ≤ T := by
    intro d q hd hq hq1 hdq
    rw [mem_range] at hq
    have := Nat.le_of_dvd (by omega) hdq
    rw [hT, Nat.le_div_iff_mul_le hm1pos]
    omega
  have hAsub : A ⊆ (PP Y T).biUnion (fun n => (range x).filter (fun q => 3 ≤ q ∧ n * m1 ∣ q - 2)) := by
    intro q hq
    simp only [hA, hBad, badPrimes, exactProgression, mem_filter] at hq
    obtain ⟨⟨⟨hqx, hqp, hd1, hd2⟩, _⟩, s, hs, hv, hY⟩ := hq
    have hsp := Nat.prime_of_mem_primeFactors hs
    set v := (q - 2).factorization s
    have hsv : s ^ v ∣ q - 2 := Nat.ordProj_dvd _ _
    have hsne : s ≠ p := by
      intro hsp'
      rw [hsp'] at hsv hY
      apply hd2
      have hlt : p ^ a < p ^ v := hmY.trans_le hY
      have hav : a + 1 ≤ v := Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt)
      exact (pow_dvd_pow p hav).trans hsv
    have hcop : Nat.Coprime (s ^ v) m1 :=
      Nat.Coprime.pow v a ((Nat.coprime_primes hsp hp).mpr hsne)
    have hprod : s ^ v * m1 ∣ q - 2 := hcop.mul_dvd_of_dvd_of_dvd hsv hd1
    rw [mem_biUnion]
    refine ⟨s ^ v, ?_, ?_⟩
    · simp only [PP, mem_filter, mem_range]
      have := hdiv_le (s ^ v) q (pow_pos hsp.pos _) hqx (hq₃ q hqp hd2) hprod
      exact ⟨by omega, hY, s, v, hsp, hv, rfl⟩
    · simp only [mem_filter]; exact ⟨hqx, (hq₃ q hqp hd2), hprod⟩
  have hBsub : B ⊆ ((range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r)).biUnion
      (fun r => (range x).filter (fun q => 3 ≤ q ∧ r * m1 ∣ q - 2)) := by
    intro q hq
    simp only [hB, hBad, badPrimes, exactProgression, mem_filter] at hq
    obtain ⟨⟨⟨hqx, hqp, hd1, hd2⟩, hFq⟩, hnr⟩ := hq
    rcases descent hY2 (hq₃ q hqp hd2) hFq with hr | ⟨r, hr, _, hFr⟩
    · exact absurd hr hnr
    · have hrp := Nat.prime_of_mem_primeFactors hr
      have hrdvd := Nat.dvd_of_mem_primeFactors hr
      have hrne : r ≠ p := by
        rintro rfl
        have := F_le r
        have : r ≤ r ^ a := Nat.le_self_pow (by omega) r
        rcases le_max_iff.mp (hFr.trans (F_le r)) with h | h <;> omega
      have hcop : Nat.Coprime r m1 := Nat.Coprime.pow_right a ((Nat.coprime_primes hrp hp).mpr hrne)
      have hprod : r * m1 ∣ q - 2 := hcop.mul_dvd_of_dvd_of_dvd hrdvd hd1
      rw [mem_biUnion]
      refine ⟨r, ?_, ?_⟩
      · simp only [mem_filter, mem_range]
        have := hdiv_le r q hrp.pos hqx (hq₃ q hqp hd2) hprod
        exact ⟨by omega, hrp, hFr⟩
      · simp only [mem_filter]; exact ⟨hqx, (hq₃ q hqp hd2), hprod⟩
  have hAcard : (A.card : ℝ) ≤ Tr * ∑ n ∈ PP Y T, (1 : ℝ) / n := by
    have h1 := (card_le_card hAsub).trans card_biUnion_le
    calc (A.card : ℝ) ≤ ∑ n ∈ PP Y T,
          (((range x).filter (fun q => 3 ≤ q ∧ n * m1 ∣ q - 2)).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ n ∈ PP Y T, Tr * (1 / (n : ℝ)) := by
          refine sum_le_sum fun n hn => ?_
          have hnpos : 0 < n := by
            simp only [PP, mem_filter] at hn
            obtain ⟨_, _, s, b, hs, _, rfl⟩ := hn
            exact pow_pos hs.pos _
          convert card_pos_dvd_sub_two_le x (n * m1) (Nat.mul_pos hnpos hm1pos) using 1
          simp only [hTr, Nat.cast_mul, div_eq_mul_inv, one_mul, mul_inv_rev, mul_assoc]
      _ = _ := (mul_sum ..).symm
  have hBcard : (B.card : ℝ) ≤ Tr *
      ∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r), (1 : ℝ) / r := by
    have h1 := (card_le_card hBsub).trans card_biUnion_le
    calc (B.card : ℝ) ≤ ∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r),
          (((range x).filter (fun q => 3 ≤ q ∧ r * m1 ∣ q - 2)).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r), Tr * (1 / (r : ℝ)) := by
          refine sum_le_sum fun r hr => ?_
          have hrpos := (mem_filter.mp hr).2.1.pos
          convert card_pos_dvd_sub_two_le x (r * m1) (Nat.mul_pos hrpos hm1pos) using 1
          simp only [hTr, Nat.cast_mul, div_eq_mul_inv, one_mul, mul_inv_rev, mul_assoc]
      _ = _ := (mul_sum ..).symm
  rw [hcardAB, Nat.cast_add, mul_add]
  exact add_le_add hAcard hBcard

theorem bad_card_le_inverse_square {p a x Y : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hmY : p ^ a < Y) :
    ((badPrimes p a x Y).card : ℝ) ≤ ((x : ℝ) / (p ^ a : ℕ)) *
      (EY Y + ((x : ℝ) / (p ^ a : ℕ)) * (9 / (Y : ℝ) * EY Y)) := by
  refine (bad_card_le_sums hp ha hmY).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hY : 2 ≤ Y := by have := pow_pos hp.pos a; omega
  refine add_le_add (PP_sum_inv_le _ _ (by omega)) ?_
  calc
    (∑ r ∈ (range (x / p ^ a + 1)).filter (fun r => r.Prime ∧ Y ≤ F r), (1 : ℝ) / r) ≤
        ∑ r ∈ (range (x / p ^ a + 1)).filter (fun r => r.Prime ∧ Y ≤ F r),
          ((x : ℝ) / (p ^ a : ℕ)) * (1 / (r : ℝ) ^ 2) := by
      refine sum_le_sum fun r hr => ?_
      have hrpos : (0 : ℝ) < r := by exact_mod_cast (mem_filter.mp hr).2.1.pos
      have hrT : r ≤ x / p ^ a := by have := mem_range.mp (mem_filter.mp hr).1; omega
      have hrx : (r : ℝ) ≤ (x : ℝ) / (p ^ a : ℕ) := by
        rw [le_div_iff₀ (by exact_mod_cast pow_pos hp.pos a)]
        exact_mod_cast (Nat.le_div_iff_mul_le (pow_pos hp.pos a)).mp hrT
      rw [mul_one_div, div_le_div_iff₀ hrpos (by positivity)]
      nlinarith
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by simpa only [badSet, EY] using sum_bad_inv_sq_le Y (x / p ^ a) hY) (by positivity)

end Schemmel
