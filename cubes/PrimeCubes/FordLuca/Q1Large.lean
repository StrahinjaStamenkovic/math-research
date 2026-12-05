import FordLuca.Q1Analytic

/-! # Ford–Luca Question 1 for prime powers at least `2^78` -/

open Real

namespace FordLuca

private lemma large_chain_loss (k : ℕ) (hk : 39 ≤ k) :
    12800 * (2 * (k : ℝ) + 1) ^ 3 < (2 : ℝ) ^ k / 50 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkr : (39 : ℝ) ≤ k := by exact_mod_cast hk
    have hratio : 2 * ((k : ℝ) + 1) + 1 ≤ (21 / 20) * (2 * (k : ℝ) + 1) := by linarith
    have hratio3 := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ((k : ℝ) + 1) + 1) hratio 3
    have hc : (0 : ℝ) ≤ (2 * (k : ℝ) + 1) ^ 3 := by positivity
    rw [Nat.cast_succ, pow_succ (2 : ℝ) k]
    rw [mul_pow] at hratio3
    norm_num at hratio3
    linarith

set_option maxHeartbeats 1000000 in
private theorem q1_large_bounds {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hlarge : 2 ^ 78 ≤ p ^ a) :
    let M := p ^ a
    let b := Nat.log 2 M
    let h := 8 * b
    let x := (M * h) ^ 2
    0 < h ∧ 65536 ≤ x ∧ Real.log x ≤ 2 * (b : ℝ) ∧
      ∃ D : ℝ, ((badPrimes p a x (M + 1)).card : ℝ) ≤ (M : ℝ) * (h : ℝ) ^ 2 * D ∧
        q1Loss M h + Real.log x * D < 1 / 4 := by
  let M := p ^ a
  let b := Nat.log 2 M
  let h := 8 * b
  let x := (M * h) ^ 2
  let Y := M + 1
  let k := b / 2
  let L := Real.log x
  let u := Real.log M
  let D := 100 * (h : ℝ) ^ 2 / √(M : ℝ)
  have hM : 0 < M := pow_pos hp.pos a
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hML : 2 ^ 78 ≤ M := hlarge
  have hMLr : (2 : ℝ) ^ 78 ≤ M := by exact_mod_cast hML
  have hb : 78 ≤ b := Nat.le_log_of_pow_le Nat.one_lt_two hML
  have hk : 39 ≤ k := by dsimp [k]; omega
  have hh : 0 < h := by dsimp [h]; omega
  have hbr : (78 : ℝ) ≤ b := by exact_mod_cast hb
  have hhr : (h : ℝ) = 8 * (b : ℝ) := by dsimp [h]; push_cast; ring
  have hxr : 65536 ≤ x := by
    have hxM : M ≤ M * h := by nlinarith
    have hx2 : M * h ≤ x := Nat.le_self_pow (by decide : 2 ≠ 0) (M * h)
    exact (by norm_num : 65536 ≤ 2 ^ 78).trans (hML.trans (hxM.trans hx2))
  have hTwo := Real.log_two_lt_d9
  have hu : u ≤ 0.71 * (b : ℝ) := by
    have hpow : (M : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self Nat.one_lt_two M).le
    have hlu := Real.log_le_log hMr hpow
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlu
    have hp : ((b : ℝ) + 1) * Real.log 2 ≤ ((b : ℝ) + 1) * 0.694 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    linarith [show u = Real.log M by rfl]
  have hlh : Real.log h ≤ 0.2 * (b : ℝ) := by
    have hlog := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (b : ℝ) / 78 by positivity)
    have he : (h : ℝ) = 624 * ((b : ℝ) / 78) := by rw [hhr]; ring
    have hlog624 : Real.log 624 ≤ (7 : ℝ) := by
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 624)
        (by norm_num : (624 : ℝ) ≤ 2 ^ (10 : ℕ))
      rw [Real.log_pow] at hlog
      norm_num at hlog
      linarith
    rw [he, Real.log_mul (by norm_num) (by positivity)]
    linarith
  have hL : L ≤ 2 * (b : ℝ) := by
    change Real.log ((x : ℕ) : ℝ) ≤ _
    dsimp [x]
    push_cast
    rw [Real.log_pow, Real.log_mul hMr.ne' (by positivity)]
    norm_num
    linarith [show u = Real.log M by rfl]
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have hsqrt : (2 : ℝ) ^ k ≤ √(M : ℝ) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity)]
    apply Real.sqrt_le_sqrt
    rw [← pow_mul]
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by dsimp [k]; omega : k * 2 ≤ b)).trans
      (Nat.pow_log_le_self 2 hM.ne')
  have hqcount : ((badPrimes p a x Y).card : ℝ) ≤ (M : ℝ) * (h : ℝ) ^ 2 * D := by
    have hC := bad_card_le_inverse_square (p := p) (a := a) (x := x) (Y := Y) hp (by omega)
      (by change M < M + 1; omega)
    have hxy : (x : ℝ) / (M : ℝ) = (M : ℝ) * (h : ℝ) ^ 2 := by
      dsimp [x]
      push_cast
      field_simp
    change _ ≤ (x : ℝ) / (M : ℝ) * (EY Y + (x : ℝ) / (M : ℝ) * (4 / (Y : ℝ) * EY Y)) at hC
    rw [hxy] at hC
    refine hC.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hY : 4 ≤ Y := by dsimp [Y]; omega
    have hMY : (M : ℝ) ≤ Y := by dsimp [Y]; push_cast; linarith
    have hYr : (0 : ℝ) < Y := lt_of_lt_of_le hMr hMY
    have hE := (EY_le hY).trans
      (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 hMr) (Real.sqrt_le_sqrt hMY))
    have hE0 : 0 ≤ EY Y := by unfold EY; positivity
    have hrat : (M : ℝ) / Y ≤ 1 := (div_le_one hYr).2 hMY
    have hfactor : (M : ℝ) * (h : ℝ) ^ 2 * (4 / (Y : ℝ) * EY Y) ≤ 4 * (h : ℝ) ^ 2 * EY Y := by
      calc
        _ = (M : ℝ) / Y * (4 * (h : ℝ) ^ 2 * EY Y) := by ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) hrat
    refine (add_le_add le_rfl hfactor).trans ?_
    rw [← one_add_mul]
    refine (mul_le_mul_of_nonneg_left hE (by positivity)).trans ?_
    dsimp [D]
    have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (Real.sqrt_pos.2 hMr)]
    nlinarith
  have hfirst : (8.06 + 2 * u) / h ≤ 0.2 := by
    rw [div_le_iff₀ (by positivity), hhr]
    linarith
  have hsecond : (15.87 + 3 * L + 6 * u) / ((M : ℝ) * (h : ℝ) ^ 2) ≤ 0.01 := by
    have hbase : (1 : ℝ) ≤ M := by linarith
    have hden : (64 : ℝ) * (b : ℝ) ^ 2 ≤ (M : ℝ) * (h : ℝ) ^ 2 := by
      rw [hhr, mul_pow]
      norm_num
      nlinarith [mul_nonneg (sub_nonneg.mpr hbase) (sq_nonneg (b : ℝ))]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hbr) (show (0 : ℝ) ≤ b by positivity)]
  have hchain : L * D < 0.02 := by
    have hbk : (b : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast (by dsimp [k]; omega : b ≤ 2 * k + 1)
    have hbc := pow_le_pow_left₀ (show (0 : ℝ) ≤ b by positivity) hbk 3
    dsimp [D]
    rw [hhr, ← mul_div_assoc, div_lt_iff₀ (Real.sqrt_pos.2 hMr)]
    have hmul := mul_le_mul_of_nonneg_right hL (show 0 ≤ 100 * (8 * (b : ℝ)) ^ 2 by positivity)
    nlinarith [large_chain_loss k hk]
  have hgood : q1Loss M h + L * D < 1 / 4 := by unfold q1Loss; linarith
  exact ⟨hh, hxr, hL, D, hqcount, hgood⟩

theorem q1_of_large (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hlarge : 2 ^ 78 ≤ p ^ a) :
    ∃ q, q.Prime ∧ p ^ a ∣ q - 1 ∧ ¬ p ^ (a + 1) ∣ q - 1 ∧ F q = p ^ a := by
  obtain ⟨hh, hx, _, D, hbad, hgood⟩ := q1_large_bounds hp ha hlarge
  exact q1_of_count hGRH hp ha hh hx (by simpa only [Nat.cast_pow] using hbad) (hgood.trans (by norm_num))

/-- For `M = p^a ≥ 2^78` and `b = ⌊log₂ M⌋`, more than `8 M b` primes below
`M² (8b)²` are exact witnesses to Ford–Luca Question 1. -/
theorem q1_many_of_GRH (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf)
    {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (hlarge : 2 ^ 78 ≤ p ^ a) :
    let M := p ^ a
    let b := Nat.log 2 M
    8 * M * b < (q1Witnesses p a ((M * (8 * b)) ^ 2)).card := by
  dsimp only
  let M := p ^ a
  let b := Nat.log 2 M
  let h := 8 * b
  let x := (M * h) ^ 2
  let T := (M : ℝ) * (h : ℝ) ^ 2
  let W := q1Witnesses p a x
  obtain ⟨hh, hx, hL, D, hbad, hgood⟩ := q1_large_bounds hp ha hlarge
  have hT : 0 < T := by
    have hM : (0 : ℝ) < M := by exact_mod_cast pow_pos hp.pos a
    have hh' : 0 < h := hh
    dsimp [T]
    positivity
  have hc := q1_witness_card_ge (h := h) hGRH hp ha hh hx (by simpa only [Nat.cast_pow] using hbad)
  change T / 2 - T * (q1Loss M h + Real.log x * D) ≤ (W.card : ℝ) * Real.log x at hc
  have hstrict : T * (q1Loss M h + Real.log x * D) < T * (1 / 4) :=
    mul_lt_mul_of_pos_left hgood hT
  have hmass : T / 4 < (W.card : ℝ) * Real.log x := by linarith only [hc, hstrict]
  have hcap : (W.card : ℝ) * Real.log x ≤ (W.card : ℝ) * (2 * (b : ℝ)) :=
    mul_le_mul_of_nonneg_left hL (by positivity)
  have hTb : T / 4 = (8 * (M : ℝ) * (b : ℝ)) * (2 * (b : ℝ)) := by
    dsimp [T, h]
    push_cast
    ring
  rw [hTb] at hmass
  have hb : 0 < b := by change 0 < 8 * b at hh; omega
  have hmore := (mul_lt_mul_iff_left₀ (show (0 : ℝ) < 2 * (b : ℝ) by positivity)).1
    (hmass.trans_le hcap)
  change 8 * M * b < W.card
  exact_mod_cast hmore

end FordLuca
