import FordLuca.BarthelMueller.Tail

/-!
# Barthel–Müller: Koch's prime count for `q ≥ 45000`

For `q ≥ 45000` and `n ≥ q²` the window `(n, qn)` holds more than `2√(qn)` primes of each reduced
class (`two_sqrt_lt_card_window`). Hence `(X, qX)` holds more than `√(qX)` of them for real
`X ≥ q²`, and `(q^t, q^(t+1)]` more than `q^((t+1)/2)` for real `t ≥ 2` (Koch, Theorem 1;
blueprint ASTRA_BARTHEL_MUELLER.md, Lemma 10).
-/

open Finset

namespace BarthelMueller

/-- The scalar inequality behind the count, with `s = √q`, `y = √n`. -/
lemma count_core {s y : ℝ} (hs : 212 ≤ s) (hy : s ^ 2 ≤ y) :
    (3 / 2 * Real.log s + 57 / 8) * s + 3 * (3 / 2 * Real.log s + 3 / 2)
      + 4 * s * (Real.log s + Real.log y) < (1 - 2 / s ^ 2) ^ 2 * y / 2 := by
  have hs0 : 0 < s := by linarith
  have hy0 : 0 < y := by nlinarith
  -- `log s ≤ 4.5452 + s/256`
  have hl2 := Real.log_two_lt_d9
  have hlogs : Real.log s ≤ 4.5452 + s / 256 := by
    have h1 : Real.log (s / 256) ≤ s / 256 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (s / 256) = Real.log s - Real.log 256 := Real.log_div (by positivity) (by norm_num)
    have h3 : Real.log 256 = 8 * Real.log 2 := by
      rw [show (256 : ℝ) = 2 ^ 8 by norm_num, Real.log_pow]; norm_num
    linarith
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  -- `log y ≤ 2 log s + y/s² - 1`
  have hs2 : 0 < s ^ 2 := by positivity
  have hlogy : Real.log y ≤ 2 * Real.log s + y / s ^ 2 - 1 := by
    have h1 : Real.log (y / s ^ 2) ≤ y / s ^ 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log (y / s ^ 2) = Real.log y - Real.log (s ^ 2) := Real.log_div hy0.ne' hs2.ne'
    have h3 : Real.log (s ^ 2) = 2 * Real.log s := by rw [Real.log_pow]; norm_num
    linarith
  -- `4 s · (y/s²) = 4y/s ≤ y/53`
  have hys : 4 * s * (y / s ^ 2) ≤ y / 53 := by
    rw [show 4 * s * (y / s ^ 2) = 4 * y / s by field_simp, div_le_div_iff₀ hs0 (by norm_num)]
    nlinarith
  -- `(1 - 2/s²)² ≥ 1 - 4/s² ≥ 0.9999`
  have hsq : (1 - 2 / s ^ 2) ^ 2 ≥ 0.9999 := by
    have h1 : 2 / s ^ 2 ≤ 0.00005 := by
      rw [div_le_iff₀ hs2]; nlinarith
    have h2 : 0 ≤ 2 / s ^ 2 := by positivity
    nlinarith
  have hmain : (1 - 2 / s ^ 2) ^ 2 * y / 2 ≥ 0.49995 * y := by nlinarith
  have hlog_y := mul_le_mul_of_nonneg_left hlogy (by positivity : (0 : ℝ) ≤ 4 * s)
  have h1 := mul_le_mul_of_nonneg_left hlogs (by positivity : (0 : ℝ) ≤ s)
  have h2 : s * s ≤ y := by nlinarith
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **Koch's count.** For `q ≥ 45000` and `n ≥ q²`, more than `2√(qn)` primes in the window. -/
theorem two_sqrt_lt_card_window (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) {q n : ℕ}
    (hq : 45000 ≤ q) (hn : q ^ 2 ≤ n) {a : ZMod q} (ha : IsUnit a) :
    2 * √((q * n : ℕ) : ℝ) < (window q n a).card := by
  have hq3 : 3 ≤ q := by omega
  have hn32 : 32768 ≤ n := by nlinarith
  have hb := window_bound hGRH hq3 hn32 ha
  have hqR : (45000 : ℝ) ≤ q := by exact_mod_cast hq
  set s := √(q : ℝ) with hs_def
  set y := √(n : ℝ) with hy_def
  have hqs : (q : ℝ) = s ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hny : (n : ℝ) = y ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hs : 212 ≤ s := by
    rw [hs_def, Real.le_sqrt (by norm_num) (by positivity)]; linarith
  have hy : s ^ 2 ≤ y := by
    rw [← hqs, hy_def, Real.le_sqrt (by positivity) (by positivity)]; exact_mod_cast hn
  have hs0 : 0 < s := by linarith
  have hy0 : 0 < y := by nlinarith
  have hY : √((q * n : ℕ) : ℝ) = s * y := by push_cast; exact Real.sqrt_mul (by positivity) _
  have hZ : √((2 * n : ℕ) : ℝ) = √2 * y := by push_cast; exact Real.sqrt_mul (by norm_num) _
  have hlogY : Real.log ((q * n : ℕ) : ℝ) = 2 * Real.log s + 2 * Real.log y := by
    push_cast
    rw [hqs, hny, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
  have hL : Real.log q = 2 * Real.log s := by rw [hqs, Real.log_pow]; norm_num
  have hlogs0 : 0 ≤ Real.log s := Real.log_nonneg (by linarith)
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by nlinarith)
  set f : ℝ := (q.totient : ℝ) with hf_def
  have hf1 : 1 ≤ f := by rw [hf_def]; exact_mod_cast Nat.totient_pos.2 (by omega)
  have hfq : f ≤ s ^ 2 := by rw [hf_def, ← hqs]; exact_mod_cast Nat.totient_le q
  set ℓ := 3 / 2 * Real.log s with hℓ
  have hU : U q ≤ (ℓ + 57 / 8) * s ^ 2 := by
    unfold U; rw [hL, ← hf_def, ← hqs]
    have := mul_le_mul_of_nonneg_left hfq (by positivity : (0 : ℝ) ≤ 3 / 4 * (2 * Real.log s) + 7)
    rw [hℓ]; nlinarith
  have hV : V q ≤ (ℓ + 3 / 2) * s ^ 2 := by
    unfold V; rw [hL, ← hf_def]
    have := mul_le_mul_of_nonneg_left hfq (by positivity : (0 : ℝ) ≤ 3 / 4 * (2 * Real.log s) + 3 / 2)
    rw [hℓ]; nlinarith
  have hs2 : √(2 : ℝ) < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hcore := count_core hs hy
  rw [← hℓ] at hcore
  -- the error terms, scaled by `s² y`
  have hV0 : 0 ≤ V q := V_nonneg q (by omega)
  have eU := mul_le_mul_of_nonneg_right hU (by positivity : (0 : ℝ) ≤ s * y)
  have eV : 2 * V q * (√2 * y) ≤ 3 * ((ℓ + 3 / 2) * s ^ 2) * y := by
    have h1 := mul_le_mul_of_nonneg_left hs2.le (mul_nonneg hV0 hy0.le)
    have h2 := mul_le_mul_of_nonneg_right hV (by positivity : (0 : ℝ) ≤ 3 * y)
    nlinarith
  have eL : 2 * f * (s * y) * (2 * Real.log s + 2 * Real.log y)
      ≤ 2 * s ^ 2 * (s * y) * (2 * Real.log s + 2 * Real.log y) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (by positivity)
  have hmain : ((q : ℝ) - 2) ^ 2 / (2 * q) * n = s ^ 2 * y * ((1 - 2 / s ^ 2) ^ 2 * y / 2) := by
    rw [hqs, hny]; field_simp
  have hsc := mul_lt_mul_of_pos_left hcore (by positivity : (0 : ℝ) < s ^ 2 * y)
  -- `f |P| log Y > 2 f √Y log Y`
  have hkey : 2 * f * (s * y) * (2 * Real.log s + 2 * Real.log y)
      < f * (window q n a).card * (2 * Real.log s + 2 * Real.log y) := by
    rw [hY, hZ, hlogY, hmain] at hb
    linarith [eU, eV, eL, hsc, hb]
  have hpos : 0 < f * (2 * Real.log s + 2 * Real.log y) := by
    have : 0 < Real.log y := Real.log_pos (by nlinarith)
    positivity
  rw [hY]
  have h' : (f * (2 * Real.log s + 2 * Real.log y)) * (2 * (s * y))
      < (f * (2 * Real.log s + 2 * Real.log y)) * (window q n a).card := by linarith [hkey]
  exact lt_of_mul_lt_mul_left h' hpos.le

/-- **Koch's count, real windows.** For `q ≥ 45000`, real `X ≥ q²` and a unit `a`, more than
`√(qX)` primes `X < p < qX` with `p ≡ a (mod q)`. -/
theorem sqrt_lt_card_real (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) {q : ℕ} (a : ZMod q)
    (X : ℝ) (hq : 45000 ≤ q) (hX : (q : ℝ) ^ 2 ≤ X) (ha : IsUnit a) :
    √(q * X) < ((Finset.range (⌈q * X⌉₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ X < p ∧ (p : ℝ) < q * X ∧ (p : ZMod q) = a)).card := by
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  set n := ⌊X⌋₊ with hn_def
  have hn : q ^ 2 ≤ n := Nat.le_floor (by exact_mod_cast hX)
  have hcard := two_sqrt_lt_card_window hGRH hq hn ha
  have hsub : window q n a ⊆ (Finset.range (⌈q * X⌉₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ X < p ∧ (p : ℝ) < q * X ∧ (p : ZMod q) = a) := by
    intro p hp
    rw [mem_window] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    have hX1 : X < p := by
      have := Nat.lt_floor_add_one X
      have : ((n : ℕ) : ℝ) + 1 ≤ p := by exact_mod_cast h1
      linarith
    have hX2 : (p : ℝ) < q * X := by
      have h2' : (p : ℝ) < q * (n : ℕ) := by exact_mod_cast h2
      have := Nat.floor_le hX0
      have hq0 : (0 : ℝ) ≤ q := by positivity
      nlinarith
    rw [mem_filter, mem_range]
    refine ⟨?_, h3, hX1, hX2, h4⟩
    have := Nat.le_ceil ((q : ℝ) * X)
    have : (p : ℝ) < ⌈(q : ℝ) * X⌉₊ := by linarith
    exact Nat.lt_succ_of_lt (by exact_mod_cast this)
  have hle := card_le_card hsub
  -- `2 √(q n) ≥ √(q X)`, as `n ≥ X/2`
  have hnX : X / 2 ≤ (n : ℝ) := by
    have := Nat.lt_floor_add_one X
    have hq2 : (4 : ℝ) ≤ X := le_trans (by
      have : (45000 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith) hX
    linarith
  have hsq : √(q * X) ≤ 2 * √((q * n : ℕ) : ℝ) := by
    have h1 : √(q * X) ≤ √(2 * ((q * n : ℕ) : ℝ)) := by
      apply Real.sqrt_le_sqrt; push_cast
      have hq0 : (0 : ℝ) ≤ q := by positivity
      nlinarith
    have h2 : √(2 * ((q * n : ℕ) : ℝ)) ≤ 2 * √((q * n : ℕ) : ℝ) := by
      rw [Real.sqrt_mul (by norm_num)]
      have : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    linarith
  have : (2 * √((q * n : ℕ) : ℝ)) < (((Finset.range (⌈q * X⌉₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ X < p ∧ (p : ℝ) < q * X ∧ (p : ZMod q) = a)).card : ℝ) :=
    lt_of_lt_of_le hcard (by exact_mod_cast hle)
  linarith

/-- **Koch, Theorem 1 (count).** For `q ≥ 45000` and real `t ≥ 2`, every reduced class mod `q` has
more than `q^((t+1)/2)` primes in `(q^t, q^(t+1))`. -/
theorem koch_count (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) {q a : ℕ} {t : ℝ}
    (hq : 45000 ≤ q) (ht : 2 ≤ t) (ha : a.Coprime q) :
    (q : ℝ) ^ ((t + 1) / 2) < ((Finset.range (⌈(q : ℝ) ^ (t + 1)⌉₊ + 1)).filter
      (fun p : ℕ => p.Prime ∧ (q : ℝ) ^ t < p ∧ (p : ℝ) < (q : ℝ) ^ (t + 1) ∧ p ≡ a [MOD q])).card := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hX : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ t := by
    have := Real.rpow_le_rpow_of_exponent_le hq1 ht
    rwa [Real.rpow_two] at this
  have hqt : (q : ℝ) * (q : ℝ) ^ t = (q : ℝ) ^ (t + 1) := by
    rw [Real.rpow_add_one hq0.ne', mul_comm]
  have h := sqrt_lt_card_real hGRH (a : ZMod q) _ hq hX ((ZMod.isUnit_iff_coprime a q).2 ha)
  rw [hqt] at h
  have hroot : √((q : ℝ) ^ (t + 1)) = (q : ℝ) ^ ((t + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hq0.le]; ring_nf
  rw [hroot] at h
  convert h using 3
  ext p
  simp only [mem_filter, mem_range]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h0, h1, h2, h3, (ZMod.natCast_eq_natCast_iff p a q).2 h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h0, h1, h2, h3, (ZMod.natCast_eq_natCast_iff p a q).1 h4⟩

end BarthelMueller
