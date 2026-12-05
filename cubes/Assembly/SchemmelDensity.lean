import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! An elementary bound on the exceptions to Subbarao–Yip Conjecture 5.9. -/
namespace SubbaraoYip

open Finset

def earlier (r : ℕ) := (range r).filter fun p => Nat.Prime p ∧ 3 ≤ p

def priorProduct (r : ℕ) := ∏ p ∈ earlier r, p * (p - 2)

def exceptions (X : ℕ) := (earlier (X+1)).filter fun r => ¬ r - 2 ∣ priorProduct r

private structure Missing (r : ℕ) where
  p : ℕ
  e : ℕ
  prime : p.Prime
  earlierBase : p ∈ earlier r
  exponent : 2 ≤ e
  divides : p ^ e ∣ r - 2
  missing : ¬ p ^ e ∣ priorProduct r

private lemma hasMissing {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r)
    (hf : ¬ r - 2 ∣ priorProduct r) : Nonempty (Missing r) := by
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at hf
  push Not at hf
  obtain ⟨p,e,hp,hd,hm⟩ := hf
  have he : e ≠ 0 := by rintro rfl; simp at hm
  have hpd : p ∣ r-2 := (dvd_pow_self p he).trans hd
  have hple := Nat.le_of_dvd (by omega : 0 < r-2) hpd
  have hodd := hr.odd_of_ne_two (by omega)
  have hp3 : 3 ≤ p := by
    have := hp.two_le
    by_contra! hn
    obtain rfl : p = 2 := by omega
    obtain ⟨k,hk⟩ := hpd
    obtain ⟨j,hj⟩ := hodd
    omega
  have hmem : p ∈ earlier r := mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hp3⟩
  have hbase : p ∣ priorProduct r :=
    (dvd_mul_right p (p-2)).trans (dvd_prod_of_mem (fun s : ℕ => s*(s-2)) hmem)
  refine ⟨⟨p,e,hp,hmem,?_,hd,hm⟩⟩
  by_contra! hn
  obtain rfl : e = 1 := by omega
  exact hm (by simpa using hbase)

private lemma increases {r s : ℕ} (u : Missing r) (v : Missing s)
    (hrs : r < s) (hr : r.Prime) (hr3 : 3 ≤ r) (hb : u.p = v.p) : u.e + 2 ≤ v.e := by
  by_contra! hn
  apply v.missing
  have h1 := dvd_prod_of_mem (fun t : ℕ => t) v.earlierBase
  have h2 := dvd_prod_of_mem (fun t : ℕ => t-2)
    (mem_filter.mpr ⟨mem_range.mpr hrs,hr,hr3⟩ : r ∈ earlier s)
  have hd := u.divides.trans h2
  rw [hb] at hd
  unfold priorProduct
  rw [prod_mul_distrib]
  exact (pow_dvd_pow v.p (by omega : v.e ≤ u.e + 1)).trans
    (by rw [pow_succ, Nat.mul_comm (v.p ^ u.e) v.p]; exact Nat.mul_dvd_mul h1 hd)

/-- For every finite cutoff, at most its integer square root many primes fail 5.9. -/
theorem exceptions_card_le_sqrt (X : ℕ) : (exceptions X).card ≤ X.sqrt := by
  classical
  let S := exceptions X
  have spec (r : S) : r.val ≤ X ∧ r.val.Prime ∧ 3 ≤ r.val ∧ ¬ r.val-2 ∣ priorProduct r := by
    have h := mem_filter.mp r.property
    obtain ⟨hlt, hp, h3⟩ := mem_filter.mp h.1
    exact ⟨by simpa using mem_range.mp hlt,hp,h3,h.2⟩
  let w (r : S) := Classical.choice (hasMissing (spec r).2.1 (spec r).2.2.1 (spec r).2.2.2)
  let code (r : S) := (w r).p ^ ((w r).e / 2)
  have within (r : S) : code r ∈ Icc 1 X.sqrt := by
    apply mem_Icc.mpr
    refine ⟨Nat.one_le_pow _ _ (w r).prime.pos, Nat.le_sqrt.mpr ?_⟩
    change (w r).p ^ _ * (w r).p ^ _ ≤ X
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (w r).prime.pos (by omega : (w r).e / 2 + (w r).e / 2 ≤ (w r).e)).trans
      ((Nat.le_of_dvd (by have := (spec r).2.2.1; omega) (w r).divides).trans
        ((Nat.sub_le _ _).trans (spec r).1))
  have strict {r s : S} (hrs : r.val < s.val) (hc : code r = code s) : False := by
    have he := (w r).exponent
    have hd := dvd_pow_self (w r).p (by omega : (w r).e / 2 ≠ 0)
    change (w r).p ∣ code r at hd
    rw [hc] at hd
    have hb := Nat.prime_eq_prime_of_dvd_pow (w r).prime (w s).prime hd
    change (w r).p ^ _ = (w s).p ^ _ at hc
    rw [hb] at hc
    have heq := Nat.pow_right_injective (w s).prime.two_le hc
    have hi := increases (w r) (w s) hrs (spec r).2.1 (spec r).2.2.1 hb
    omega
  have hcard := card_le_card_of_injOn (s := S.attach) (t := Icc 1 X.sqrt) code
    (fun r _ => within r) (by
      intro r _ s _ hc
      rcases lt_trichotomy r.val s.val with hrs | hrs | hrs
      · exact (strict hrs hc).elim
      · exact Subtype.ext hrs
      · exact (strict hrs hc.symm).elim)
  simpa [S] using hcard

open Filter Real
open scoped Topology

/-- The exceptional primes have relative density zero among all primes. -/
theorem exceptions_relative_density_zero :
    Tendsto (fun n : ℕ => ((exceptions n).card : ℝ) / n.primeCounting) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n : ℕ => Real.log n / √(n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_eq_rpow] using
      ((isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop)
  refine squeeze_zero' (Eventually.of_forall fun (n : ℕ) => by positivity)
    (g := fun n : ℕ => 4 * (Real.log n / √(n : ℝ))) ?_ (by simpa using hlim.const_mul 4)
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
  have hcount := (show ((exceptions n).card : ℝ) ≤ n.sqrt by exact_mod_cast exceptions_card_le_sqrt n)
  have hs := hcount.trans Real.nat_sqrt_le_real_sqrt
  rw [div_le_iff₀ hpos]
  field_simp [hroot.ne']
  nlinarith [mul_le_mul_of_nonneg_right hs hroot.le, Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)]

end SubbaraoYip
