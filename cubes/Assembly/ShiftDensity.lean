import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Ordered shifted-product divisibility holds for almost all primes, for every shift

Fix `k ≥ 1`. For a prime `r > k` put `P_k(r) = ∏ p (p - k)` over primes `k < p < r`.
The ordered conjecture with shift `k` asks for `r - k ∣ P_k(r)`:
* `k = 1` is Pomerance's 1974 conjecture `p_n - 1 ∣ ∏_{i<n} p_i (p_i - 1)`;
* `k = 2` is Subbarao–Yip's Conjecture 5.9;
* general `k` is the generalization in Subbarao–Yip's Remark 5.11, which is false for `k = 3, 4`.

We prove, with no analytic input, that at most `⌊√X⌋ + k ⌊log₂ X⌋` primes `r ≤ X` fail it,
so the failures have relative density zero among the primes. For `k = 1` the bound is `⌊√X⌋`.
-/

namespace ShiftedProduct

open Finset

/-- Primes `p` with `k < p < r`. -/
def earlier (k r : ℕ) := (range r).filter fun p => Nat.Prime p ∧ k < p

/-- `∏ p (p - k)` over the primes `k < p < r`. -/
def priorProduct (k r : ℕ) := ∏ p ∈ earlier k r, p * (p - k)

/-- Primes `k < r ≤ X` with `r - k ∤ priorProduct k r`. -/
def exceptions (k X : ℕ) := (earlier k (X+1)).filter fun r => ¬ r - k ∣ priorProduct k r

private structure Missing (k r : ℕ) where
  p : ℕ
  e : ℕ
  prime : p.Prime
  pos : 1 ≤ e
  large : k < p → 2 ≤ e
  divides : p ^ e ∣ r - k
  missing : ¬ p ^ e ∣ priorProduct k r

private lemma hasMissing {k r : ℕ} (hk : 1 ≤ k) (hr : k < r)
    (hf : ¬ r - k ∣ priorProduct k r) : Nonempty (Missing k r) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hf
  push Not at hf
  obtain ⟨p,e,hp,hd,hm⟩ := hf
  have he : e ≠ 0 := by rintro rfl; simp at hm
  refine ⟨⟨p,e,hp,by omega,fun hkp => ?_,hd,hm⟩⟩
  have hpd : p ∣ r-k := (dvd_pow_self p he).trans hd
  have hple := Nat.le_of_dvd (by omega : 0 < r-k) hpd
  have hmem : p ∈ earlier k r := mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hkp⟩
  have hbase : p ∣ priorProduct k r :=
    (dvd_mul_right p (p-k)).trans (dvd_prod_of_mem (fun s : ℕ => s*(s-k)) hmem)
  by_contra! hn
  obtain rfl : e = 1 := by omega
  exact hm (by simpa using hbase)

/-- A later failure with the same base needs a strictly larger exponent, and two more
when the base itself occurs in the product. -/
private lemma increases {k r s : ℕ} (u : Missing k r) (v : Missing k s)
    (hrs : r < s) (hr : r.Prime) (hkr : k < r) (hb : u.p = v.p) :
    u.e + 1 ≤ v.e ∧ (k < u.p → u.e + 2 ≤ v.e) := by
  have hrmem : r ∈ earlier k s := mem_filter.mpr ⟨mem_range.mpr hrs,hr,hkr⟩
  have h2 := dvd_prod_of_mem (fun t : ℕ => t-k) hrmem
  have hd : v.p ^ u.e ∣ ∏ t ∈ earlier k s, (t-k) := by
    rw [← hb]; exact u.divides.trans h2
  have hsplit : priorProduct k s = (∏ t ∈ earlier k s, t) * ∏ t ∈ earlier k s, (t-k) := by
    unfold priorProduct; rw [prod_mul_distrib]
  refine ⟨?_,fun hkp => ?_⟩
  · by_contra! hn
    apply v.missing
    rw [hsplit]
    exact (pow_dvd_pow v.p (by omega : v.e ≤ u.e)).trans (hd.trans (dvd_mul_left _ _))
  · by_contra! hn
    apply v.missing
    have hpr : v.p ≤ r - k := by
      have := Nat.le_of_dvd (by omega) ((dvd_pow_self u.p (by have := u.pos; omega)).trans u.divides)
      rw [hb] at this; exact this
    have hpmem : v.p ∈ earlier k s :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),v.prime,by rw [← hb]; exact hkp⟩
    have h1 := dvd_prod_of_mem (fun t : ℕ => t) hpmem
    rw [hsplit]
    exact (pow_dvd_pow v.p (by omega : v.e ≤ u.e + 1)).trans
      (by rw [pow_succ, Nat.mul_comm (v.p ^ u.e) v.p]; exact Nat.mul_dvd_mul h1 hd)

/-- For every cutoff, at most `⌊√X⌋ + k ⌊log₂ X⌋` primes `r ≤ X` fail the shifted
ordered divisibility. -/
theorem exceptions_card_le {k : ℕ} (hk : 1 ≤ k) (X : ℕ) :
    (exceptions k X).card ≤ X.sqrt + k * Nat.log 2 X := by
  classical
  let S := exceptions k X
  have spec (r : S) : r.val ≤ X ∧ r.val.Prime ∧ k < r.val ∧ ¬ r.val-k ∣ priorProduct k r := by
    have h := mem_filter.mp r.property
    obtain ⟨hlt, hp, hkr⟩ := mem_filter.mp h.1
    exact ⟨by simpa using mem_range.mp hlt,hp,hkr,h.2⟩
  let w (r : S) := Classical.choice (hasMissing hk (spec r).2.2.1 (spec r).2.2.2)
  let code (r : S) : ℕ × ℕ :=
    if k < (w r).p then (0, (w r).p ^ ((w r).e / 2)) else ((w r).p, (w r).e)
  let T : Finset (ℕ × ℕ) := ({0} ×ˢ Icc 1 X.sqrt) ∪ (Icc 1 k ×ˢ Icc 1 (Nat.log 2 X))
  have hle (r : S) : (w r).p ^ (w r).e ≤ X :=
    (Nat.le_of_dvd (by have := (spec r).2.2.1; omega) (w r).divides).trans
      ((Nat.sub_le _ _).trans (spec r).1)
  have within (r : S) : code r ∈ T := by
    simp only [code, T, mem_union, mem_product, mem_singleton, mem_Icc]
    split_ifs with hbig
    · left
      refine ⟨rfl, Nat.one_le_pow _ _ (w r).prime.pos, Nat.le_sqrt.mpr ?_⟩
      have he := (w r).large hbig
      rw [← pow_add]
      exact (Nat.pow_le_pow_right (w r).prime.pos (by omega)).trans (hle r)
    · right
      have h2 := (w r).prime.two_le
      refine ⟨⟨by omega, by omega⟩, (w r).pos, ?_⟩
      exact Nat.le_log_of_pow_le (by norm_num)
        ((Nat.pow_le_pow_left h2 _).trans (hle r))
  have strict {r s : S} (hrs : r.val < s.val) (hc : code r = code s) : False := by
    have hi := increases (w r) (w s) hrs (spec r).2.1 (spec r).2.2.1
    simp only [code] at hc
    split_ifs at hc with h1 h2 h2
    · obtain ⟨-, hc⟩ := Prod.mk.inj hc
      have he := (w r).large h1
      have hd := dvd_pow_self (w r).p (by omega : (w r).e / 2 ≠ 0)
      rw [hc] at hd
      have hb := Nat.prime_eq_prime_of_dvd_pow (w r).prime (w s).prime hd
      rw [hb] at hc
      have heq := Nat.pow_right_injective (w s).prime.two_le hc
      have := (hi hb).2 h1
      omega
    · obtain ⟨h0, -⟩ := Prod.mk.inj hc
      have := (w s).prime.two_le; omega
    · obtain ⟨h0, -⟩ := Prod.mk.inj hc
      have := (w r).prime.two_le; omega
    · obtain ⟨hb, he⟩ := Prod.mk.inj hc
      have := (hi hb).1
      omega
  have hcard := card_le_card_of_injOn (s := S.attach) (t := T) code
    (fun r _ => within r) (by
      intro r _ s _ hc
      rcases lt_trichotomy r.val s.val with hrs | hrs | hrs
      · exact (strict hrs hc).elim
      · exact Subtype.ext hrs
      · exact (strict hrs hc.symm).elim)
  have hT : T.card ≤ X.sqrt + k * Nat.log 2 X := by
    refine (card_union_le _ _).trans ?_
    simp
  simpa [S] using hcard.trans hT

open Filter Real
open scoped Topology

private lemma natLog_le_two_log (n : ℕ) (hn : 1 ≤ n) : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
  have hpow : ((2 : ℝ) ^ Nat.log 2 n) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  have := Real.log_two_gt_d9
  nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n)]

/-- For every shift `k ≥ 1` the failures have relative density zero among all primes. -/
theorem exceptions_relative_density_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun n : ℕ => ((exceptions k n).card : ℝ) / n.primeCounting) atTop (𝓝 0) := by
  have hlim1 : Tendsto (fun n : ℕ => Real.log n / √(n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_eq_rpow] using
      ((isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop)
  have hlim2 : Tendsto (fun n : ℕ => Real.log n ^ 2 / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun (n : ℕ) => by positivity)
    (g := fun n : ℕ => 4 * (Real.log n / √(n : ℝ)) + 8 * k * (Real.log n ^ 2 / (n : ℝ))) ?_
    (by simpa using (hlim1.const_mul 4).add (hlim2.const_mul (8 * (k : ℝ))))
  filter_upwards [eventually_ge_atTop 20] with n hn
  have hnR : (20 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog : 0 < Real.log n := Real.log_pos (by linarith)
  have hroot : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsmall : Real.log ((n : ℝ)+1) ≤ (n : ℝ)/4 + 1 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < ((n : ℝ)+1)/4 by positivity)
    rw [Real.log_div (by positivity) (by norm_num), show (4 : ℝ) = 2^2 by norm_num,
      Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_lt_d9]
  have hpi := Chebyshev.pi_ge n
  rw [div_le_iff₀ hlog] at hpi
  have hlow : (n : ℝ) ≤ 4 * ((n.primeCounting : ℝ) * Real.log n) := by
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (show (0:ℝ) ≤ n by positivity)]
  have hpos : (0 : ℝ) < n.primeCounting := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hlog.le]
  have hcount : ((exceptions k n).card : ℝ) ≤ n.sqrt + k * Nat.log 2 n := by
    exact_mod_cast exceptions_card_le hk n
  have hs : (n.sqrt : ℝ) ≤ √(n : ℝ) := Real.nat_sqrt_le_real_sqrt
  have hL := natLog_le_two_log n (by omega)
  have hkR : (0 : ℝ) ≤ k := by positivity
  have hcount' : ((exceptions k n).card : ℝ) ≤ √(n : ℝ) + 2 * k * Real.log n := by
    nlinarith [mul_le_mul_of_nonneg_left hL hkR]
  have hnpos : (0 : ℝ) < n := by linarith
  have hπ : (n : ℝ) / (4 * Real.log n) ≤ n.primeCounting := by
    rw [div_le_iff₀ (by positivity)]; linarith
  calc ((exceptions k n).card : ℝ) / n.primeCounting
      ≤ (√(n : ℝ) + 2 * k * Real.log n) / n.primeCounting := by gcongr
    _ ≤ (√(n : ℝ) + 2 * k * Real.log n) / ((n : ℝ) / (4 * Real.log n)) := by
        gcongr
    _ = 4 * (Real.log n / √(n : ℝ)) + 8 * k * (Real.log n ^ 2 / (n : ℝ)) := by
        have hsq := Real.mul_self_sqrt hnpos.le
        field_simp
        linear_combination 4 * hsq

end ShiftedProduct
