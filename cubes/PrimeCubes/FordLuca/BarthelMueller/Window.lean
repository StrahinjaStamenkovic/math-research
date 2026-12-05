import FordLuca.Reduce
import FordLuca.ClassSum

/-!
# Barthel–Müller for exponents `t ≥ 2`: the explicit window estimate

`window q n a` is the set of primes `n < p < q n` with `p ≡ a (mod q)`. Comparing the weighted
class sums at `Y = q n` and `Z = 2 n` (weights `1 - m/Y` and `c (1 - m/Z)`, `c = 2 (1 - 1/q)`)
isolates the open window (`classSum_diff_le`). With the GRH bounds `totient_mul_classSum_ge`,
`totient_mul_classSum_le` and `ppSum_le_sqrt` this gives, for `q ≥ 3`, `n ≥ 32768`,

`φ(q) |window| log Y ≥ (q-2)²/(2q) n - U √Y - 2 V √Z`,

`U = (3/4 log q + 7) φ(q) + q/8`, `V = (3/4 log q + 3/2) φ(q)` (blueprint: ASTRA_BARTHEL_MUELLER.md,
Lemmas 3–4).
-/

open Finset ArithmeticFunction BachSorenson

namespace BarthelMueller

/-- Primes `n < p < q n` with `p ≡ a (mod q)`. -/
def window (q n : ℕ) (a : ZMod q) : Finset ℕ :=
  (range (q * n)).filter (fun m => n < m ∧ m.Prime ∧ (m : ZMod q) = a)

lemma mem_window {q n m : ℕ} {a : ZMod q} :
    m ∈ window q n a ↔ n < m ∧ m < q * n ∧ m.Prime ∧ (m : ZMod q) = a := by
  simp only [window, mem_filter, mem_range]; tauto

/-- **Lemma 3.** The two weighted sums isolate the window. -/
lemma classSum_diff_le {q n : ℕ} (hq : 2 ≤ q) (hn : 0 < n) (a : ZMod q) :
    classSum q a (q * n) - 2 * (1 - 1 / (q : ℝ)) * classSum q a (2 * n)
      ≤ ppSum (q * n) + (window q n a).card * Real.log ((q * n : ℕ) : ℝ) := by
  have hZY : 2 * n ≤ q * n := Nat.mul_le_mul_right n hq
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hYpos : (0 : ℝ) < ((q * n : ℕ) : ℝ) := by push_cast; positivity
  have hlogY : 0 ≤ Real.log ((q * n : ℕ) : ℝ) := Real.log_nonneg (by
    have : 1 ≤ q * n := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this)
  set c : ℝ := 2 * (1 - 1 / (q : ℝ)) with hc
  have hc0 : 0 ≤ c := by
    rw [hc]; have : 1 / (q : ℝ) ≤ 1 / 2 := by gcongr
    linarith
  -- everything as a sum over `range (q n)`
  have hT1 : classSum q a (q * n) = ∑ m ∈ range (q * n),
      if (m : ZMod q) = a then (Λ m : ℝ) * (1 - (m : ℝ) / ((q * n : ℕ) : ℝ)) else 0 := by
    unfold classSum; rw [sum_filter]
  have hT2 : classSum q a (2 * n) = ∑ m ∈ range (q * n),
      if m < 2 * n ∧ (m : ZMod q) = a then (Λ m : ℝ) * (1 - (m : ℝ) / ((2 * n : ℕ) : ℝ)) else 0 := by
    unfold classSum
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext m; simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h1, h2⟩
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  have hpp : ppSum (q * n) = ∑ m ∈ range (q * n), if ¬ m.Prime then (Λ m : ℝ) else 0 := by
    unfold ppSum; rw [sum_filter]
  have hcard : ((window q n a).card : ℝ) * Real.log ((q * n : ℕ) : ℝ) = ∑ m ∈ range (q * n),
      if n < m ∧ m.Prime ∧ (m : ZMod q) = a then Real.log ((q * n : ℕ) : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  rw [hT1, hT2, hpp, hcard, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun m hm => ?_
  have hmY : m < q * n := mem_range.1 hm
  have hΛ : (0 : ℝ) ≤ Λ m := vonMangoldt_nonneg
  have hmR : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hR1 : (0 : ℝ) ≤ if ¬ m.Prime then (Λ m : ℝ) else 0 := by split_ifs <;> simp [hΛ]
  have hR2 : (0 : ℝ) ≤ if n < m ∧ m.Prime ∧ (m : ZMod q) = a then Real.log ((q * n : ℕ) : ℝ) else 0 := by
    split_ifs
    · exact hlogY
    · exact le_rfl
  by_cases hP : (m : ZMod q) = a
  · by_cases hmn : m ≤ n
    · have hm2 : m < 2 * n := by omega
      rw [if_pos hP, if_pos ⟨hm2, hP⟩]
      have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have hd : (1 - (m : ℝ) / ((q * n : ℕ) : ℝ)) - c * (1 - (m : ℝ) / ((2 * n : ℕ) : ℝ))
          = (1 - 2 / (q : ℝ)) * ((m : ℝ) / n - 1) := by
        rw [hc]; push_cast; field_simp; ring
      have h1 : 0 ≤ 1 - 2 / (q : ℝ) := by
        rw [sub_nonneg, div_le_one (by linarith)]; exact hqR
      have h2 : (m : ℝ) / n - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hnR]; exact hmnR
      have hneg : (Λ m : ℝ) * ((1 - 2 / (q : ℝ)) * ((m : ℝ) / n - 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hΛ (mul_nonpos_of_nonneg_of_nonpos h1 h2)
      have : (Λ m : ℝ) * (1 - (m : ℝ) / ((q * n : ℕ) : ℝ)) - c * ((Λ m : ℝ) * (1 - (m : ℝ) / ((2 * n : ℕ) : ℝ)))
          = (Λ m : ℝ) * ((1 - 2 / (q : ℝ)) * ((m : ℝ) / n - 1)) := by rw [← hd]; ring
      rw [this]; linarith
    · push_neg at hmn
      rw [if_pos hP]
      have hF2 : 0 ≤ c * (if m < 2 * n ∧ (m : ZMod q) = a then
          (Λ m : ℝ) * (1 - (m : ℝ) / ((2 * n : ℕ) : ℝ)) else 0) := by
        refine mul_nonneg hc0 ?_
        split_ifs with h
        · refine mul_nonneg hΛ ?_
          rw [sub_nonneg, div_le_one (by push_cast; positivity)]
          exact_mod_cast h.1.le
        · exact le_rfl
      have hF1 : (Λ m : ℝ) * (1 - (m : ℝ) / ((q * n : ℕ) : ℝ)) ≤ Λ m := by
        have : 0 ≤ (m : ℝ) / ((q * n : ℕ) : ℝ) := div_nonneg hmR hYpos.le
        nlinarith
      by_cases hpr : m.Prime
      · rw [if_pos (show n < m ∧ m.Prime ∧ (m : ZMod q) = a from ⟨hmn, hpr, hP⟩),
          if_neg (not_not.mpr hpr)]
        have hΛp : (Λ m : ℝ) = Real.log m := vonMangoldt_apply_prime hpr
        have hlog : Real.log m ≤ Real.log ((q * n : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hmY.le)
        linarith
      · rw [if_pos hpr]; linarith
  · rw [if_neg hP, if_neg (fun h => hP h.2)]
    linarith

/-- `log u ≤ √u / 16` for `u ≥ 65536`. -/
lemma log_le_sqrt_div {u : ℝ} (hu : 65536 ≤ u) : Real.log u ≤ √u / 16 := by
  have hs : (256 : ℝ) ≤ √u := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hu' : u = √u ^ 2 := (Real.sq_sqrt (by linarith)).symm
  have hl : Real.log u = 2 * Real.log √u := by
    conv_lhs => rw [hu']
    rw [Real.log_pow]; norm_num
  have h1 : Real.log (√u / 256) ≤ √u / 256 - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h2 : Real.log (√u / 256) = Real.log √u - Real.log 256 :=
    Real.log_div (by positivity) (by norm_num)
  have h3 : Real.log 256 = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
  have := Real.log_two_lt_d9
  linarith

lemma sqrt_ge_256 {x : ℕ} (hx : 65536 ≤ x) : (256 : ℝ) ≤ √(x : ℝ) := by
  have : (65536 : ℝ) ≤ x := by exact_mod_cast hx
  rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith

lemma charBound_le_sqrt {q x : ℕ} (hq : 1 ≤ q) (hx : 65536 ≤ x) :
    charBound q x ≤ √(x : ℝ) * (3 / 4 * Real.log q + 5 / 4) := by
  have hcb := FordLuca.charBound_le (q := q) (x := x) (B := Real.log q) hq (by omega) le_rfl
  have hs := sqrt_ge_256 hx
  have hl := log_le_sqrt_div (u := (x : ℝ)) (by exact_mod_cast hx)
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  linarith [mul_le_mul_of_nonneg_right hs hL]

/-- The constants of Lemma 4. -/
noncomputable def U (q : ℕ) : ℝ := (3 / 4 * Real.log q + 7) * q.totient + q / 8
noncomputable def V (q : ℕ) : ℝ := (3 / 4 * Real.log q + 3 / 2) * q.totient

lemma card_primeFactors_le (q : ℕ) : (q.primeFactors.card : ℝ) ≤ q + 1 := by
  have : q.primeFactors ⊆ range (q + 1) := fun p hp =>
    mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_mem_primeFactors hp))
  have h := card_le_card this
  rw [card_range] at h
  exact_mod_cast h

/-- **Lemma 4.** The explicit GRH lower bound for the window count. -/
theorem window_bound (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) {q n : ℕ} (hq : 3 ≤ q)
    (hn : 32768 ≤ n) {a : ZMod q} (ha : IsUnit a) :
    ((q : ℝ) - 2) ^ 2 / (2 * q) * n - U q * √((q * n : ℕ) : ℝ) - 2 * V q * √((2 * n : ℕ) : ℝ)
      ≤ q.totient * (window q n a).card * Real.log ((q * n : ℕ) : ℝ) := by
  haveI : NeZero q := ⟨by omega⟩
  have hY : 65536 ≤ q * n := by nlinarith
  have hZ : 65536 ≤ 2 * n := by omega
  have hlow := totient_mul_classSum_ge hGRH ha (q * n) (by omega)
  have hup := FordLuca.totient_mul_classSum_le hGRH ha (2 * n) (by omega)
  have hA := classSum_diff_le (q := q) (n := n) (by omega) (by omega) a
  have hpp := FordLuca.ppSum_le_sqrt hY
  have hcbY := charBound_le_sqrt (q := q) (by omega) hY
  have hcbZ := charBound_le_sqrt (q := q) (by omega) hZ
  have hsY := sqrt_ge_256 hY
  have hsZ := sqrt_ge_256 hZ
  have hlY := log_le_sqrt_div (u := ((q * n : ℕ) : ℝ)) (by exact_mod_cast hY)
  have hω := card_primeFactors_le q
  have hqR : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hf1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by linarith)
  have hlogY0 : 0 ≤ Real.log ((q * n : ℕ) : ℝ) := Real.log_nonneg (by
    have : (65536 : ℝ) ≤ ((q * n : ℕ) : ℝ) := by exact_mod_cast hY
    linarith)
  have hUdef : U q = (3 / 4 * Real.log q + 7) * q.totient + q / 8 := rfl
  have hVdef : V q = (3 / 4 * Real.log q + 3 / 2) * q.totient := rfl
  set f : ℝ := (q.totient : ℝ)
  set L := Real.log q
  set sY := √((q * n : ℕ) : ℝ)
  set sZ := √((2 * n : ℕ) : ℝ)
  set lY := Real.log ((q * n : ℕ) : ℝ)
  set ω : ℝ := (q.primeFactors.card : ℝ)
  set TY := classSum q a (q * n)
  set TZ := classSum q a (2 * n)
  set c : ℝ := 2 * (1 - 1 / (q : ℝ)) with hc
  have hc0 : 0 ≤ c := by
    rw [hc]; have : 1 / (q : ℝ) ≤ 1 / 2 := by gcongr; linarith
    linarith
  have hc2 : c ≤ 2 := by rw [hc]; have : 0 ≤ 1 / (q : ℝ) := by positivity
                         linarith
  -- error at `Y`
  have hEY : sY / 20 + 3 + ω * lY + (f - 1) * charBound q (q * n) + f * (5.73 * sY) ≤ U q * sY := by
    have h2 : ω * lY ≤ ((q : ℝ) + 1) * (sY / 16) :=
      mul_le_mul hω hlY hlogY0 (by positivity)
    have h4 : (f - 1) * charBound q (q * n) ≤ (f - 1) * (sY * (3 / 4 * L + 5 / 4)) :=
      mul_le_mul_of_nonneg_left hcbY (by linarith)
    rw [hUdef]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ f) (by linarith : (0 : ℝ) ≤ sY),
      mul_nonneg (by linarith : (0 : ℝ) ≤ (q : ℝ) - 2) (by linarith : (0 : ℝ) ≤ sY),
      mul_nonneg hL (by linarith : (0 : ℝ) ≤ sY)]
  -- error at `Z`
  have hEZ : sZ / 20 + 3 + (f - 1) * charBound q (2 * n) ≤ V q * sZ := by
    have h4 : (f - 1) * charBound q (2 * n) ≤ (f - 1) * (sZ * (3 / 4 * L + 5 / 4)) :=
      mul_le_mul_of_nonneg_left hcbZ (by linarith)
    rw [hVdef]
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ f) (by linarith : (0 : ℝ) ≤ sZ),
      mul_nonneg hL (by linarith : (0 : ℝ) ≤ sZ)]
  have hV0 : 0 ≤ V q * sZ := by rw [hVdef]; positivity
  have hcT : c * (f * TZ) ≤ c * (((2 * n : ℕ) : ℝ) / 2) + 2 * (V q * sZ) := by
    have h1 : f * TZ ≤ ((2 * n : ℕ) : ℝ) / 2 + V q * sZ := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hc0
    have h3 := mul_le_mul_of_nonneg_right hc2 hV0
    linarith
  have hfA := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ f)
  have hfpp := mul_le_mul_of_nonneg_left hpp (by linarith : (0 : ℝ) ≤ f)
  have hmain : ((q * n : ℕ) : ℝ) / 2 - c * (((2 * n : ℕ) : ℝ) / 2) = ((q : ℝ) - 2) ^ 2 / (2 * q) * n := by
    rw [hc]; push_cast; field_simp; ring
  linarith

end BarthelMueller
