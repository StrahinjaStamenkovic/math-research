import FordLuca.Count
import FordLuca.ClassSum
import BachSorenson.PrimePowers

/-!
# Ford–Luca, Conjecture 2 for one prime power, from an explicit inequality (under GRH)

`conj2_of_ineq`: if `ppSum x + log x · (2 T E + 8 T² E / Y) < LB(p, a, x)`, where `T = x / pᵃ`, `Y = p^(a+1)`,
`E = 4/√Y + 4/⌊√Y⌋` and `LB` is the GRH lower bound for the weighted prime count in `1 + pᵃℤ` minus the GRH upper
bound for `1 + p^(a+1)ℤ`, then some prime `q` has `pᵃ ∣ q − 1` and `F q < p^(a+1)`.

The bad primes (with `F q ≥ Y`) are bounded by the root count (a proper prime power `≥ Y` divides `q − 1`) and the
chain count (`Σ_{F r ≥ Y} 1/r² ≤ 4E/Y`, `FordLuca.sum_bad_inv_sq_le`).
-/

open Finset ArithmeticFunction Real
open scoped Classical

namespace FordLuca

/-- The error factor `E(Y) = 4/√Y + 4/⌊√Y⌋`. -/
noncomputable def EY (Y : ℕ) : ℝ := 4 / √(Y : ℝ) + 4 / (Nat.sqrt Y : ℝ)

lemma cast_eq_one_iff {m n : ℕ} (hn : 1 ≤ n) : ((n : ZMod m) = 1) ↔ m ∣ n - 1 := by
  rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm (n := m)]
  exact Nat.modEq_iff_dvd' hn

/-- Primes in the exact progression whose Pratt-tree maximum is at least the cutoff. -/
noncomputable def badPrimes (p a x Y : ℕ) : Finset ℕ :=
  (range x).filter (fun q => q.Prime ∧ p ^ a ∣ q - 1 ∧ ¬ p ^ (a + 1) ∣ q - 1 ∧ Y ≤ F q)

theorem exact_witness_of_count (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    {p a x Y : ℕ} {C : ℝ} (hp : p.Prime) (ha : 1 ≤ a) (hx : 144 ≤ x)
    (hbound : ((badPrimes p a x Y).card : ℝ) ≤ C)
    (hineq : BachSorenson.ppSum x + Real.log x * C <
      ((x : ℝ) / 2 - √(x : ℝ) / 20 - 3 - (p ^ a).primeFactors.card * Real.log x
          - (((p ^ a).totient : ℝ) - 1) * BachSorenson.charBound (p ^ a) x) / (p ^ a).totient
        - ((x : ℝ) / 2 + √(x : ℝ) / 20 + 3
          + (((p ^ (a + 1)).totient : ℝ) - 1) * BachSorenson.charBound (p ^ (a + 1)) x) / (p ^ (a + 1)).totient) :
    ∃ q, q < x ∧ q.Prime ∧ p ^ a ∣ q - 1 ∧ ¬ p ^ (a + 1) ∣ q - 1 ∧ F q < Y := by
  by_contra hno
  push Not at hno
  set m1 := p ^ a with hm1
  set m2 := p ^ (a + 1) with hm2
  have hp2 := hp.two_le
  have hm1pos : 0 < m1 := pow_pos hp.pos _
  have hm2pos : 0 < m2 := pow_pos hp.pos _
  have hm12 : m1 ∣ m2 := pow_dvd_pow p (by omega)
  have hY2 : 2 ≤ m2 := le_trans hp2 (Nat.le_self_pow (by omega) p)
  haveI : NeZero m1 := ⟨hm1pos.ne'⟩
  haveI : NeZero m2 := ⟨hm2pos.ne'⟩
  have hx0 : (0 : ℝ) < x := by exact_mod_cast (by omega : 0 < x)
  have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  -- GRH bounds
  have hφ1 : (0 : ℝ) < m1.totient := by exact_mod_cast Nat.totient_pos.2 hm1pos
  have hφ2 : (0 : ℝ) < m2.totient := by exact_mod_cast Nat.totient_pos.2 hm2pos
  have hlow := BachSorenson.totient_mul_classSum_ge hGRH (q := m1) (a := 1) isUnit_one x hx
  have hup := totient_mul_classSum_le hGRH (q := m2) (a := 1) isUnit_one x hx
  set LB1 := ((x : ℝ) / 2 - √(x : ℝ) / 20 - 3 - m1.primeFactors.card * Real.log x
      - ((m1.totient : ℝ) - 1) * BachSorenson.charBound m1 x) with hLB1
  set UB2 := ((x : ℝ) / 2 + √(x : ℝ) / 20 + 3 + ((m2.totient : ℝ) - 1) * BachSorenson.charBound m2 x) with hUB2
  have hc1 : LB1 / m1.totient ≤ BachSorenson.classSum m1 1 x := by
    rw [div_le_iff₀ hφ1, mul_comm]; exact hlow
  have hc2 : BachSorenson.classSum m2 1 x ≤ UB2 / m2.totient := by
    rw [le_div_iff₀ hφ2, mul_comm]; exact hup
  -- the class difference
  set w : ℕ → ℝ := fun n => (Λ n : ℝ) * (1 - (n : ℝ) / x) with hw
  set F1 := (range x).filter (fun n : ℕ => (n : ZMod m1) = 1) with hF1
  set F2 := (range x).filter (fun n : ℕ => (n : ZMod m2) = 1) with hF2
  have hF21 : F2 ⊆ F1 := by
    intro n hn
    simp only [hF1, hF2, mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · exfalso
      haveI : Fact (1 < m2) := ⟨by omega⟩
      have h := hn.2
      rw [h0, Nat.cast_zero] at h
      exact zero_ne_one h
    · exact (cast_eq_one_iff h0).mpr ((dvd_trans hm12) ((cast_eq_one_iff h0).mp hn.2))
  have hW : BachSorenson.classSum m1 1 x - BachSorenson.classSum m2 1 x = ∑ n ∈ F1 \ F2, w n := by
    rw [BachSorenson.classSum, BachSorenson.classSum, ← sum_sdiff hF21]; ring
  -- bad primes
  set Bad := badPrimes p a x Y with hBad
  have hBC : (Bad.card : ℝ) ≤ C := hbound
  have hwle : ∀ n ∈ F1 \ F2, w n ≤ (if ¬ n.Prime then (Λ n : ℝ) else 0) + (if n ∈ Bad then Real.log x else 0) := by
    intro n hn
    rw [mem_sdiff, hF1, hF2, mem_filter, mem_filter] at hn
    obtain ⟨⟨hnx, hn1⟩, hn2⟩ := hn
    have hnx' := mem_range.mp hnx
    obtain ⟨hw0, hw1⟩ := Ankeny.weight_mem hnx'
    have hΛ : (0 : ℝ) ≤ Λ n := vonMangoldt_nonneg
    have hwΛ : w n ≤ Λ n := by simp only [hw]; nlinarith
    have hbad0 : (0 : ℝ) ≤ if n ∈ Bad then Real.log x else 0 := by split_ifs <;> linarith
    by_cases hnp : n.Prime
    · rw [if_neg (not_not_intro hnp)]
      have hn1' : 1 ≤ n := hnp.one_lt.le
      have hd1 : m1 ∣ n - 1 := (cast_eq_one_iff hn1').mp hn1
      have hd2 : ¬ m2 ∣ n - 1 := fun h => hn2 ⟨hnx, (cast_eq_one_iff hn1').mpr h⟩
      have hF : Y ≤ F n := hno n hnx' hnp hd1 hd2
      have hmem : n ∈ Bad := by
        simp only [hBad, badPrimes, mem_filter]; exact ⟨hnx, hnp, hd1, hd2, hF⟩
      rw [if_pos hmem]
      have : (Λ n : ℝ) ≤ Real.log x := by
        rw [vonMangoldt_apply_prime hnp]
        exact Real.log_le_log (by exact_mod_cast hnp.pos) (by exact_mod_cast hnx'.le)
      linarith
    · rw [if_pos hnp]; linarith
  have hWup : ∑ n ∈ F1 \ F2, w n ≤ BachSorenson.ppSum x + Bad.card * Real.log x := by
    calc ∑ n ∈ F1 \ F2, w n
        ≤ ∑ n ∈ F1 \ F2, ((if ¬ n.Prime then (Λ n : ℝ) else 0) + (if n ∈ Bad then Real.log x else 0)) :=
          sum_le_sum hwle
      _ ≤ ∑ n ∈ range x, ((if ¬ n.Prime then (Λ n : ℝ) else 0) + (if n ∈ Bad then Real.log x else 0)) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn; exact (mem_filter.mp (mem_sdiff.mp hn).1).1
          · intro n _ _
            have h1 : (0 : ℝ) ≤ if ¬ n.Prime then (Λ n : ℝ) else 0 := by
              split_ifs <;> first | exact vonMangoldt_nonneg | exact le_refl _
            have h2 : (0 : ℝ) ≤ if n ∈ Bad then Real.log x else 0 := by split_ifs <;> linarith
            linarith
      _ = BachSorenson.ppSum x + Bad.card * Real.log x := by
          rw [sum_add_distrib, BachSorenson.ppSum, sum_filter, sum_ite_mem, sum_const, nsmul_eq_mul,
            inter_eq_right.mpr (show Bad ⊆ range x from filter_subset _ _)]
  have hfinal : BachSorenson.classSum m1 1 x - BachSorenson.classSum m2 1 x ≤
      BachSorenson.ppSum x + Real.log x * C := by
    rw [hW]
    exact hWup.trans (by
      have := mul_le_mul_of_nonneg_right hBC hlogx
      linarith)
  have hLB : LB1 / m1.totient - UB2 / m2.totient ≤
      BachSorenson.classSum m1 1 x - BachSorenson.classSum m2 1 x := by linarith
  linarith

/-- Excluding `q = 1` lets the progression count use positive multipliers only. -/
private lemma card_pos_dvd_sub_one_le (x d : ℕ) (hd : 0 < d) :
    (((range x).filter (fun q => 2 ≤ q ∧ d ∣ q - 1)).card : ℝ) ≤ (x : ℝ) / d := by
  have hsub : (range x).filter (fun q => 2 ≤ q ∧ d ∣ q - 1) ⊆
      (range (x / d)).image (fun j => d * (j + 1) + 1) := by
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
  set m1 := p ^ a with hm1
  set m2 := p ^ (a + 1) with hm2
  set Bad := badPrimes p a x Y with hBad
  have hm1pos : 0 < m1 := pow_pos hp.pos _
  have hY2 : 2 ≤ Y := by omega
  -- counting the bad primes
  set T := x / m1 with hT
  set Tr := (x : ℝ) / (m1 : ℕ) with hTr
  -- (A) roots
  set A := Bad.filter (fun q => IsRoot Y q) with hA
  set B := Bad.filter (fun q => ¬ IsRoot Y q) with hB
  have hcardAB : Bad.card = A.card + B.card := (card_filter_add_card_filter_not _).symm
  have hdiv_le : ∀ d q, 0 < d → q ∈ range x → 2 ≤ q → d * m1 ∣ q - 1 → d ≤ T := by
    intro d q hd hq hq1 hdq
    rw [mem_range] at hq
    have := Nat.le_of_dvd (by omega) hdq
    rw [hT, Nat.le_div_iff_mul_le hm1pos]
    omega
  have hAsub : A ⊆ (PP Y T).biUnion (fun n => (range x).filter (fun q => 2 ≤ q ∧ n * m1 ∣ q - 1)) := by
    intro q hq
    simp only [hA, hBad, badPrimes, mem_filter] at hq
    obtain ⟨⟨hqx, hqp, hd1, hd2, _⟩, s, hs, hv, hY⟩ := hq
    have hsp := Nat.prime_of_mem_primeFactors hs
    set v := (q - 1).factorization s
    have hsv : s ^ v ∣ q - 1 := Nat.ordProj_dvd _ _
    have hsne : s ≠ p := by
      intro hsp'
      rw [hsp'] at hsv hY
      apply hd2
      have hlt : p ^ a < p ^ v := hmY.trans_le hY
      have hav : a + 1 ≤ v := Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt)
      exact (pow_dvd_pow p hav).trans hsv
    have hcop : Nat.Coprime (s ^ v) m1 :=
      Nat.Coprime.pow v a ((Nat.coprime_primes hsp hp).mpr hsne)
    have hprod : s ^ v * m1 ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd hsv hd1
    rw [mem_biUnion]
    refine ⟨s ^ v, ?_, ?_⟩
    · simp only [PP, mem_filter, mem_range]
      have := hdiv_le (s ^ v) q (pow_pos hsp.pos _) hqx hqp.two_le hprod
      exact ⟨by omega, hY, s, v, hsp, hv, rfl⟩
    · simp only [mem_filter]; exact ⟨hqx, hqp.two_le, hprod⟩
  have hBsub : B ⊆ ((range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r)).biUnion
      (fun r => (range x).filter (fun q => 2 ≤ q ∧ r * m1 ∣ q - 1)) := by
    intro q hq
    simp only [hB, hBad, badPrimes, mem_filter] at hq
    obtain ⟨⟨hqx, hqp, hd1, hd2, hFq⟩, hnr⟩ := hq
    rcases descent hY2 hqp.two_le hFq with hr | ⟨r, hr, _, hFr⟩
    · exact absurd hr hnr
    · have hrp := Nat.prime_of_mem_primeFactors hr
      have hrdvd := Nat.dvd_of_mem_primeFactors hr
      have hrne : r ≠ p := by
        rintro rfl
        have := F_le r hrp.two_le
        have : r ≤ r ^ a := Nat.le_self_pow (by omega) r
        omega
      have hcop : Nat.Coprime r m1 := Nat.Coprime.pow_right a ((Nat.coprime_primes hrp hp).mpr hrne)
      have hprod : r * m1 ∣ q - 1 := hcop.mul_dvd_of_dvd_of_dvd hrdvd hd1
      rw [mem_biUnion]
      refine ⟨r, ?_, ?_⟩
      · simp only [mem_filter, mem_range]
        have := hdiv_le r q hrp.pos hqx hqp.two_le hprod
        exact ⟨by omega, hrp, hFr⟩
      · simp only [mem_filter]; exact ⟨hqx, hqp.two_le, hprod⟩
  have hAcard : (A.card : ℝ) ≤ Tr * ∑ n ∈ PP Y T, (1 : ℝ) / n := by
    have h1 := (card_le_card hAsub).trans card_biUnion_le
    calc (A.card : ℝ) ≤ ∑ n ∈ PP Y T,
          (((range x).filter (fun q => 2 ≤ q ∧ n * m1 ∣ q - 1)).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ n ∈ PP Y T, Tr * (1 / (n : ℝ)) := by
          refine sum_le_sum fun n hn => ?_
          have hnpos : 0 < n := by
            simp only [PP, mem_filter] at hn
            obtain ⟨_, _, s, b, hs, _, rfl⟩ := hn
            exact pow_pos hs.pos _
          convert card_pos_dvd_sub_one_le x (n * m1) (Nat.mul_pos hnpos hm1pos) using 1
          simp only [hTr, Nat.cast_mul, div_eq_mul_inv, one_mul, mul_inv_rev, mul_assoc]
      _ = _ := (mul_sum ..).symm
  have hBcard : (B.card : ℝ) ≤ Tr *
      ∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r), (1 : ℝ) / r := by
    have h1 := (card_le_card hBsub).trans card_biUnion_le
    calc (B.card : ℝ) ≤ ∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r),
          (((range x).filter (fun q => 2 ≤ q ∧ r * m1 ∣ q - 1)).card : ℝ) := by exact_mod_cast h1
      _ ≤ ∑ r ∈ (range (T + 1)).filter (fun r => r.Prime ∧ Y ≤ F r), Tr * (1 / (r : ℝ)) := by
          refine sum_le_sum fun r hr => ?_
          have hrpos := (mem_filter.mp hr).2.1.pos
          convert card_pos_dvd_sub_one_le x (r * m1) (Nat.mul_pos hrpos hm1pos) using 1
          simp only [hTr, Nat.cast_mul, div_eq_mul_inv, one_mul, mul_inv_rev, mul_assoc]
      _ = _ := (mul_sum ..).symm
  rw [hcardAB, Nat.cast_add, mul_add]
  exact add_le_add hAcard hBcard

theorem bad_card_le_inverse_square {p a x Y : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hmY : p ^ a < Y) :
    ((badPrimes p a x Y).card : ℝ) ≤ ((x : ℝ) / (p ^ a : ℕ)) *
      (EY Y + ((x : ℝ) / (p ^ a : ℕ)) * (4 / (Y : ℝ) * EY Y)) := by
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
      exact mul_le_mul_of_nonneg_left (sum_bad_inv_sq_le _ _ hY) (by positivity)

theorem conj2_of_ineq (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) {p a x : ℕ} (hp : p.Prime)
    (ha : 1 ≤ a) (hx : 144 ≤ x)
    (hineq : BachSorenson.ppSum x + Real.log x * (2 * ((x : ℝ) / (p ^ a : ℕ)) * EY (p ^ (a + 1)) +
        8 * ((x : ℝ) / (p ^ a : ℕ)) ^ 2 * EY (p ^ (a + 1)) / (p ^ (a + 1) : ℕ)) <
      ((x : ℝ) / 2 - √(x : ℝ) / 20 - 3 - (p ^ a).primeFactors.card * Real.log x
          - (((p ^ a).totient : ℝ) - 1) * BachSorenson.charBound (p ^ a) x) / (p ^ a).totient
        - ((x : ℝ) / 2 + √(x : ℝ) / 20 + 3
          + (((p ^ (a + 1)).totient : ℝ) - 1) * BachSorenson.charBound (p ^ (a + 1)) x) / (p ^ (a + 1)).totient) :
    ∃ q, q.Prime ∧ p ^ a ∣ q - 1 ∧ F q < p ^ (a + 1) := by
  have hmY : p ^ a < p ^ (a + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self _)
  set T := (x : ℝ) / (p ^ a : ℕ)
  set Y := p ^ (a + 1)
  have hEY : 0 ≤ EY Y := by unfold EY; positivity
  have hbound := bad_card_le_inverse_square (x := x) hp ha hmY
  have hbound' : ((badPrimes p a x Y).card : ℝ) ≤ 2 * T * EY Y + 8 * T ^ 2 * EY Y / (Y : ℕ) := by
    refine hbound.trans ?_
    have hT0 : 0 ≤ T := by positivity
    have hy : (0 : ℝ) < Y := by exact_mod_cast pow_pos hp.pos (a + 1)
    have e : T * (EY Y + T * (4 / (Y : ℝ) * EY Y)) = T * EY Y + 4 * T ^ 2 * EY Y / (Y : ℕ) := by ring
    rw [e]
    calc
      _ ≤ 2 * (T * EY Y) + 2 * (4 * T ^ 2 * EY Y / (Y : ℕ)) := by
        linarith only [mul_nonneg hT0 hEY,
          div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg T)) hEY) hy.le]
      _ = _ := by ring
  obtain ⟨q, _, hpq, hd, _, hFq⟩ := exact_witness_of_count hGRH hp ha hx hbound' hineq
  exact ⟨q, hpq, hd, hFq⟩

end FordLuca
