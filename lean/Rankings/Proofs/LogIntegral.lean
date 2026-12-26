import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrability.LogMeromorphic
import Shared.Space.Functions

/-!
# The integral of the logarithm of a rational function

For a rational function `r ≠ 0` with real coefficients let `∫₀¹ log|r(t)| dt` be the integral of the logarithm
of its absolute value.  It turns products into sums, and it is monotone for functions that are nonnegative at
all points.  `Rankings.needed_R6_without_gaps` ranks sequences by it.
-/

set_option autoImplicit false

noncomputable section

open Polynomial MeasureTheory intervalIntegral Set

namespace ChainLaw

namespace Rt

/-! ### Polynomials -/

theorem log_int (f : ℝ[X]) (a b : ℝ) : IntervalIntegrable (fun t => Real.log (f.eval t)) volume a b := by
  have h : AnalyticOnNhd ℝ (fun t : ℝ => f.eval t) univ := AnalyticOnNhd.eval_polynomial f
  have m : MeromorphicOn (fun t : ℝ => f.eval t) (uIcc a b) := fun t _ => (h t trivial).meromorphicAt
  exact m.intervalIntegrable_log

/-- outside of a finite set a polynomial does not vanish -/
theorem ae_ne {f : ℝ[X]} (h : f ≠ 0) : ∀ᵐ t : ℝ, f.eval t ≠ 0 := by
  have : {t : ℝ | f.eval t = 0}.Finite := by
    refine (f.rootSet_finite ℝ).subset fun t ht => ?_
    rw [mem_rootSet]; exact ⟨h, by simpa using ht⟩
  have := (this.countable).ae_notMem volume
  filter_upwards [this] with t ht using ht

/-- the integral for polynomials -/
def lp (f : ℝ[X]) (a b : ℝ) : ℝ := ∫ t in a..b, Real.log (f.eval t)

theorem lp_mul {f g : ℝ[X]} (hf : f ≠ 0) (hg : g ≠ 0) (a b : ℝ) : lp (f * g) a b = lp f a b + lp g a b := by
  unfold lp
  rw [← integral_add (log_int f a b) (log_int g a b)]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne hf, ae_ne hg] with t h1 h2 _
  rw [eval_mul, Real.log_mul h1 h2]

theorem lp_C (c a b : ℝ) : lp (C c) a b = (b - a) * Real.log c := by
  unfold lp
  simp only [eval_C, intervalIntegral.integral_const, smul_eq_mul]

theorem lp_mono {f g : ℝ[X]} (hf : f ≠ 0) (h0 : ∀ t : ℝ, 0 ≤ f.eval t) (h : ∀ t : ℝ, f.eval t ≤ g.eval t) {a b : ℝ} (ab : a ≤ b) : lp f a b ≤ lp g a b := by
  refine integral_mono_ae ab (log_int f a b) (log_int g a b) ?_
  filter_upwards [ae_ne hf] with t h1
  exact Real.log_le_log (lt_of_le_of_ne (h0 t) (Ne.symm h1)) (h t)

theorem lp_split (f : ℝ[X]) (a b c : ℝ) : lp f a b + lp f b c = lp f a c :=
  integral_add_adjacent_intervals (log_int f a b) (log_int f b c)

theorem lp_lt {f g : ℝ[X]} (hf : f ≠ 0) (h0 : ∀ t : ℝ, 0 ≤ f.eval t) (h : ∀ t : ℝ, f.eval t ≤ g.eval t) (ne : f ≠ g) : lp f 0 1 < lp g 0 1 := by
  have key : ∀ᵐ t : ℝ, Real.log (f.eval t) < Real.log (g.eval t) := by
    filter_upwards [ae_ne hf, ae_ne (sub_ne_zero.2 ne.symm)] with t h1 h2
    refine Real.log_lt_log (lt_of_le_of_ne (h0 t) (Ne.symm h1)) (lt_of_le_of_ne (h t) fun k => h2 ?_)
    rw [eval_sub, k, sub_self]
  refine integral_lt_integral_of_ae_le_of_measure_setOfPred_lt_ne_zero zero_le_one (log_int f 0 1) (log_int g 0 1) ?_ ?_
  · exact ae_restrict_of_ae (key.mono fun t ht => ht.le)
  · have : (volume.restrict (Ioc (0 : ℝ) 1)) {t | Real.log (f.eval t) < Real.log (g.eval t)} = 1 := by
      have e : {t | Real.log (f.eval t) < Real.log (g.eval t)} =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] univ := by
        have := ae_restrict_of_ae (s := Ioc (0 : ℝ) 1) key
        filter_upwards [this] with t ht
        exact propext ⟨fun _ => trivial, fun _ => ht⟩
      rw [measure_congr e, Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num
    rw [this]; exact one_ne_zero

/-! ### Rational functions -/

/-- **`∫₀¹ log|r(t)| dt`** -/
def logInt (r : Rt) : ℝ := ∫ t in (0 : ℝ)..1, Real.log (RatFunc.eval (RingHom.id ℝ) t r)

/-- a polynomial as a rational function -/
def po : ℝ[X] →+* Rt := algebraMap ℝ[X] (RatFunc ℝ)

theorem po_inj : Function.Injective po := RatFunc.algebraMap_injective ℝ

theorem po_ne {f : ℝ[X]} (h : f ≠ 0) : po f ≠ 0 := (map_ne_zero_iff po po_inj).2 h

theorem logInt_eq (r : Rt) (h : r ≠ 0) : logInt r = lp (RatFunc.num r) 0 1 - lp (RatFunc.denom r) 0 1 := by
  have hn : RatFunc.num r ≠ 0 := RatFunc.num_ne_zero h
  have hd := RatFunc.denom_ne_zero r
  unfold logInt lp
  rw [← integral_sub (log_int _ 0 1) (log_int _ 0 1)]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne hn, ae_ne hd] with t h1 h2 _
  have e : RatFunc.eval (RingHom.id ℝ) t r = (RatFunc.num r).eval t / (RatFunc.denom r).eval t := by
    show (RatFunc.num r).eval₂ (RingHom.id ℝ) t / (RatFunc.denom r).eval₂ (RingHom.id ℝ) t = _
    rw [eval₂_id, eval₂_id]
  rw [e, Real.log_div h1 h2]

theorem exists_frac (r : Rt) : ∃ f g : ℝ[X], g ≠ 0 ∧ r = po f / po g :=
  ⟨RatFunc.num r, RatFunc.denom r, RatFunc.denom_ne_zero r, (RatFunc.num_div_denom r).symm⟩

theorem logInt_div {f g : ℝ[X]} (hf : f ≠ 0) (hg : g ≠ 0) : logInt (po f / po g) = lp f 0 1 - lp g 0 1 := by
  set r : Rt := po f / po g with hr
  have r0 : r ≠ 0 := div_ne_zero (po_ne hf) (po_ne hg)
  have hn : RatFunc.num r ≠ 0 := RatFunc.num_ne_zero r0
  have hd := RatFunc.denom_ne_zero r
  have e : RatFunc.num r * g = f * RatFunc.denom r := by
    refine po_inj ?_
    have h1 : r = po (RatFunc.num r) / po (RatFunc.denom r) := (RatFunc.num_div_denom r).symm
    have h2 : po (RatFunc.num r) / po (RatFunc.denom r) = po f / po g := by rw [← h1, hr]
    rw [div_eq_div_iff (po_ne hd) (po_ne hg)] at h2
    rw [map_mul, map_mul]; exact h2
  have h1 := lp_mul hn hg 0 1
  have h2 := lp_mul hf hd 0 1
  rw [e] at h1
  rw [logInt_eq r r0]; linarith

theorem logInt_mul {r s : Rt} (hr : r ≠ 0) (hs : s ≠ 0) : logInt (r * s) = logInt r + logInt s := by
  obtain ⟨f, g, hg, rfl⟩ := exists_frac r
  obtain ⟨f', g', hg', rfl⟩ := exists_frac s
  have hf : f ≠ 0 := fun k => hr (by rw [k, map_zero, zero_div])
  have hf' : f' ≠ 0 := fun k => hs (by rw [k, map_zero, zero_div])
  rw [div_mul_div_comm, ← map_mul, ← map_mul, logInt_div (mul_ne_zero hf hf') (mul_ne_zero hg hg'), logInt_div hf hg, logInt_div hf' hg', lp_mul hf hf', lp_mul hg hg']
  ring

theorem logInt_one : logInt 1 = 0 := by
  have := logInt_mul (one_ne_zero (α := Rt)) one_ne_zero
  rw [mul_one] at this; linarith

/-- **the geometric mean on `[0, 1]`**, a homomorphism to the real numbers -/
def gm : Rt →*₀ ℝ where
  toFun r := if r = 0 then 0 else Real.exp (logInt r)
  map_zero' := if_pos rfl
  map_one' := by rw [if_neg one_ne_zero, logInt_one, Real.exp_zero]
  map_mul' r s := by
    by_cases hr : r = 0
    · rw [if_pos hr, hr, zero_mul, if_pos rfl, zero_mul]
    by_cases hs : s = 0
    · rw [if_pos hs, hs, mul_zero, if_pos rfl, mul_zero]
    rw [if_neg hr, if_neg hs, if_neg (mul_ne_zero hr hs), logInt_mul hr hs, Real.exp_add]

theorem gm_ne {r : Rt} (h : r ≠ 0) : gm r = Real.exp (logInt r) := if_neg h

theorem gm_pos {r : Rt} (h : r ≠ 0) : 0 < gm r := by rw [gm_ne h]; exact Real.exp_pos _

theorem gm_div {f g : ℝ[X]} (hf : f ≠ 0) (hg : g ≠ 0) : gm (po f / po g) = Real.exp (lp f 0 1 - lp g 0 1) := by
  rw [gm_ne (div_ne_zero (po_ne hf) (po_ne hg)), logInt_div hf hg]

end Rt

end ChainLaw
