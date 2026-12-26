import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Positivity
import Shared.Table.OctonionSymmetries

/-!
# The translations of the octonion plane

Points off the line `d₀ = 0` have two octonionic coordinates, and the other lines are the sets
`C = -(K + A M)` and `A = -K`.  So the maps `(A, C) ↦ (A + u, C + v)` permute the lines.  With the
symmetries of the plane this gives the elations for every axis and every centre.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.Pt

local notation "N" => Oct.num

theorem nsm (r : ℝ) (v : Oct) : ‖r • v‖ ^ 2 = r ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem nmul (x y : Oct) : ‖(N).mul x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by rw [(N).norm_mul, mul_pow]

/-- the point with the coordinates `A`, `C` -/
def aff (A C : Oct) : Pt :=
  have s0 : 0 < 1 + ‖A‖ ^ 2 + ‖C‖ ^ 2 := by positivity
  have e : (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ * (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2) = 1 := inv_mul_cancel₀ s0.ne'
  { d0 := (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹
    d1 := (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ * ‖A‖ ^ 2
    d2 := (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ * ‖C‖ ^ 2
    a := (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ • A
    b := (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ • (N).mul ((N).conj A) C
    c := (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ • C
    h0 := by
      rw [nsm, nsm]
      linear_combination (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ * e
    h1 := by
      rw [nsm, nsm, nmul, (N).conj_norm]
      linear_combination (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ * ‖A‖ ^ 2 * e
    h2 := by
      rw [nsm, nsm, nmul, (N).conj_norm]
      linear_combination (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ * ‖C‖ ^ 2 * e
    ha := by
      rw [(N).conj_smul, (N).conj_mul, (N).conj_conj, map_smul, map_smul, LinearMap.smul_apply,
        (N).cancel_left']
      module
    hb := by
      rw [(N).conj_smul, map_smul, map_smul, LinearMap.smul_apply]
    hc := by
      rw [map_smul, map_smul, LinearMap.smul_apply, (N).cancel_left']
      module
    tr := by linear_combination e }

/-- the line `C = -(K + A M)`, by its pole -/
def gr (M K : Oct) : Pt :=
  have s0 : 0 < 1 + ‖M‖ ^ 2 + ‖K‖ ^ 2 := by positivity
  have e : (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ * (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2) = 1 := inv_mul_cancel₀ s0.ne'
  { d0 := (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ * ‖K‖ ^ 2
    d1 := (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ * ‖M‖ ^ 2
    d2 := (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹
    a := (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ • (N).mul K ((N).conj M)
    b := (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ • M
    c := (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ • K
    h0 := by
      rw [nsm, nsm, nmul, (N).conj_norm]
      linear_combination (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ * ‖K‖ ^ 2 * e
    h1 := by
      rw [nsm, nsm, nmul, (N).conj_norm]
      linear_combination (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ * ‖M‖ ^ 2 * e
    h2 := by
      rw [nsm, nsm]
      linear_combination (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ * e
    ha := by
      rw [(N).conj_smul, map_smul, map_smul, LinearMap.smul_apply]
    hb := by
      rw [(N).conj_smul, (N).conj_mul, (N).conj_conj, map_smul, map_smul, LinearMap.smul_apply,
        (N).cancel_right']
      module
    hc := by
      rw [map_smul, map_smul, LinearMap.smul_apply, (N).cancel_right']
      module
    tr := by linear_combination e }

/-- the line `A = -K`, by its pole -/
def ve (K : Oct) : Pt :=
  have s0 : 0 < 1 + ‖K‖ ^ 2 := by positivity
  have e : (1 + ‖K‖ ^ 2)⁻¹ * (1 + ‖K‖ ^ 2) = 1 := inv_mul_cancel₀ s0.ne'
  { d0 := (1 + ‖K‖ ^ 2)⁻¹ * ‖K‖ ^ 2
    d1 := (1 + ‖K‖ ^ 2)⁻¹
    d2 := 0
    a := (1 + ‖K‖ ^ 2)⁻¹ • K
    b := 0
    c := 0
    h0 := by
      rw [nsm, norm_zero]
      linear_combination (1 + ‖K‖ ^ 2)⁻¹ * ‖K‖ ^ 2 * e
    h1 := by
      rw [nsm, norm_zero]
      linear_combination (1 + ‖K‖ ^ 2)⁻¹ * e
    h2 := by rw [norm_zero]; ring
    ha := by simp
    hb := by simp
    hc := by simp
    tr := by linear_combination e }

/-- the points off the line `d₀ = 0` -/
theorem eq_aff {x : Pt} (h : x.d0 ≠ 0) : x = aff (x.d0⁻¹ • x.a) (x.d0⁻¹ • x.c) := by
  obtain ⟨s1, s2, s3⟩ := x.sq
  have t := x.tr
  have e1 : ‖x.d0⁻¹ • x.a‖ ^ 2 = x.d1 / x.d0 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, s1]; field_simp
  have e2 : ‖x.d0⁻¹ • x.c‖ ^ 2 = x.d2 / x.d0 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, s3]; field_simp
  have e3 : (1 + ‖x.d0⁻¹ • x.a‖ ^ 2 + ‖x.d0⁻¹ • x.c‖ ^ 2)⁻¹ = x.d0 := by
    rw [e1, e2, inv_eq_one_div, div_eq_iff (by
      intro k; field_simp at k; linarith)]
    field_simp; linarith
  refine ext' e3.symm ?_ ?_ ?_ ?_ ?_
  · show x.d1 = _ * _; rw [e3, e1]; field_simp
  · show x.d2 = _ * _; rw [e3, e2]; field_simp
  · show x.a = _ • _; rw [e3, smul_smul, mul_inv_cancel₀ h, one_smul]
  · show x.b = _ • _
    rw [e3, (N).conj_smul, map_smul, map_smul, LinearMap.smul_apply, x.hb, smul_smul, smul_smul,
      smul_smul]
    have : x.d0 * x.d0⁻¹ * x.d0⁻¹ * x.d0 = 1 := by field_simp
    rw [this, one_smul]
  · show x.c = _ • _; rw [e3, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- the lines other than `d₀ = 0` that are not parallel to the second axis -/
theorem eq_gr {x : Pt} (h : x.d2 ≠ 0) : x = gr (x.d2⁻¹ • x.b) (x.d2⁻¹ • x.c) := by
  obtain ⟨s1, s2, s3⟩ := x.sq
  have t := x.tr
  have e1 : ‖x.d2⁻¹ • x.b‖ ^ 2 = x.d1 / x.d2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, s2]; field_simp
  have e2 : ‖x.d2⁻¹ • x.c‖ ^ 2 = x.d0 / x.d2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, s3]; field_simp
  have e3 : (1 + ‖x.d2⁻¹ • x.b‖ ^ 2 + ‖x.d2⁻¹ • x.c‖ ^ 2)⁻¹ = x.d2 := by
    rw [e1, e2, inv_eq_one_div, div_eq_iff (by
      intro k; field_simp at k; linarith)]
    field_simp; linarith
  refine ext' ?_ ?_ e3.symm ?_ ?_ ?_
  · show x.d0 = _ * _; rw [e3, e2]; field_simp
  · show x.d1 = _ * _; rw [e3, e1]; field_simp
  · show x.a = _ • _
    rw [e3, (N).conj_smul, map_smul, map_smul, LinearMap.smul_apply, x.ha, smul_smul, smul_smul,
      smul_smul]
    have : x.d2 * x.d2⁻¹ * x.d2⁻¹ * x.d2 = 1 := by field_simp
    rw [this, one_smul]
  · show x.b = _ • _; rw [e3, smul_smul, mul_inv_cancel₀ h, one_smul]
  · show x.c = _ • _; rw [e3, smul_smul, mul_inv_cancel₀ h, one_smul]

theorem eq_ve {x : Pt} (h : x.d2 = 0) (h' : x.d1 ≠ 0) : x = ve (x.d1⁻¹ • x.a) := by
  obtain ⟨s1, s2, s3⟩ := x.sq
  have t := x.tr
  have z : ∀ {v : Oct}, ‖v‖ ^ 2 = 0 → v = 0 := fun k => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 k)
  have e1 : ‖x.d1⁻¹ • x.a‖ ^ 2 = x.d0 / x.d1 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, s1]; field_simp
  have e3 : (1 + ‖x.d1⁻¹ • x.a‖ ^ 2)⁻¹ = x.d1 := by
    rw [e1, inv_eq_one_div, div_eq_iff (by
      intro k; field_simp at k; linarith)]
    field_simp; linarith
  refine ext' ?_ e3.symm h ?_ ?_ ?_
  · show x.d0 = _ * _; rw [e3, e1]; field_simp
  · show x.a = _ • _; rw [e3, smul_smul, mul_inv_cancel₀ h', one_smul]
  · show x.b = 0; exact z (by rw [s2, h, mul_zero])
  · show x.c = 0; exact z (by rw [s3, h, mul_zero])

theorem eq_o {x : Pt} (h : x.d2 = 0) (h' : x.d1 = 0) : x = o := by
  refine eq_of_one ?_
  rw [p_o]; have := x.tr; linarith

/-- **incidence** -/
theorem aff_gr (A C M K : Oct) : (aff A C).p (gr M K) = 0 ↔ C = -(K + (N).mul A M) := by
  have s0 : 0 < 1 + ‖A‖ ^ 2 + ‖C‖ ^ 2 := by positivity
  have s0' : 0 < 1 + ‖M‖ ^ 2 + ‖K‖ ^ 2 := by positivity
  have e : (aff A C).p (gr M K) = (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ * (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ *
      ‖C + (K + (N).mul A M)‖ ^ 2 := by
    show (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ * ((1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ * ‖K‖ ^ 2) +
      (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ * ‖A‖ ^ 2 * ((1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ * ‖M‖ ^ 2) +
      (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ * ‖C‖ ^ 2 * (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ +
      2 * (⟪(1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ • A, (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ • (N).mul K ((N).conj M)⟫_ℝ +
        ⟪(1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ • (N).mul ((N).conj A) C, (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ • M⟫_ℝ +
        ⟪(1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ • C, (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ • K⟫_ℝ) = _
    have i1 : ⟪A, (N).mul K ((N).conj M)⟫_ℝ = ⟪(N).mul A M, K⟫_ℝ := by rw [(N).adj_right]
    have i2 : ⟪(N).mul ((N).conj A) C, M⟫_ℝ = ⟪C, (N).mul A M⟫_ℝ := by
      rw [(N).adj_left, (N).conj_conj]
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, i1, i2, norm_add_sq_real, norm_add_sq_real,
      inner_add_right, (N).norm_mul, real_inner_comm K ((N).mul A M)]
    ring
  rw [e, mul_eq_zero, or_iff_right (by positivity), pow_eq_zero_iff two_ne_zero, norm_eq_zero,
    add_eq_zero_iff_eq_neg]

theorem aff_ve (A C K : Oct) : (aff A C).p (ve K) = 0 ↔ A = -K := by
  have s0 : 0 < 1 + ‖A‖ ^ 2 + ‖C‖ ^ 2 := by positivity
  have s0' : 0 < 1 + ‖K‖ ^ 2 := by positivity
  have e : (aff A C).p (ve K) = (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ * (1 + ‖K‖ ^ 2)⁻¹ * ‖A + K‖ ^ 2 := by
    show (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ * ((1 + ‖K‖ ^ 2)⁻¹ * ‖K‖ ^ 2) +
      (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ * ‖A‖ ^ 2 * (1 + ‖K‖ ^ 2)⁻¹ +
      (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ * ‖C‖ ^ 2 * 0 +
      2 * (⟪(1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ • A, (1 + ‖K‖ ^ 2)⁻¹ • K⟫_ℝ +
        ⟪(1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ • (N).mul ((N).conj A) C, 0⟫_ℝ +
        ⟪(1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ • C, 0⟫_ℝ) = _
    rw [real_inner_smul_left, real_inner_smul_right, inner_zero_right, inner_zero_right, norm_add_sq_real]
    ring
  rw [e, mul_eq_zero, or_iff_right (by positivity), pow_eq_zero_iff two_ne_zero, norm_eq_zero,
    add_eq_zero_iff_eq_neg]

theorem aff_d0 (A C : Oct) : (aff A C).d0 ≠ 0 := by
  have s0 : 0 < 1 + ‖A‖ ^ 2 + ‖C‖ ^ 2 := by positivity
  exact (inv_pos.2 s0).ne'

/-- a point of the line `d₀ = 0` -/
theorem zero_ac {x : Pt} (h : x.d0 = 0) : x.a = 0 ∧ x.c = 0 := by
  obtain ⟨s1, s2, s3⟩ := x.sq
  have z : ∀ {v : Oct}, ‖v‖ ^ 2 = 0 → v = 0 := fun k => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 k)
  exact ⟨z (by rw [s1, h, zero_mul]), z (by rw [s3, h, zero_mul])⟩

theorem inf_gr {x : Pt} (h : x.d0 = 0) (M K : Oct) :
    x.p (gr M K) = 0 ↔ x.d1 * ‖M‖ ^ 2 + x.d2 + 2 * ⟪x.b, M⟫_ℝ = 0 := by
  have s0' : 0 < 1 + ‖M‖ ^ 2 + ‖K‖ ^ 2 := by positivity
  obtain ⟨ha, hc⟩ := zero_ac h
  have e : x.p (gr M K) = (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ * (x.d1 * ‖M‖ ^ 2 + x.d2 + 2 * ⟪x.b, M⟫_ℝ) := by
    show x.d0 * ((1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ * ‖K‖ ^ 2) + x.d1 * ((1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ * ‖M‖ ^ 2) +
      x.d2 * (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ + 2 * (⟪x.a, _⟫_ℝ + ⟪x.b, (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ • M⟫_ℝ +
        ⟪x.c, _⟫_ℝ) = _
    rw [ha, hc, h, inner_zero_left, inner_zero_left, real_inner_smul_right]; ring
  rw [e, mul_eq_zero, or_iff_right (inv_pos.2 s0').ne']

theorem inf_ve {x : Pt} (h : x.d0 = 0) (K : Oct) : x.p (ve K) = 0 ↔ x.d1 = 0 := by
  have s0' : 0 < 1 + ‖K‖ ^ 2 := by positivity
  obtain ⟨ha, hc⟩ := zero_ac h
  have e : x.p (ve K) = (1 + ‖K‖ ^ 2)⁻¹ * x.d1 := by
    show x.d0 * ((1 + ‖K‖ ^ 2)⁻¹ * ‖K‖ ^ 2) + x.d1 * (1 + ‖K‖ ^ 2)⁻¹ + x.d2 * 0 +
      2 * (⟪x.a, _⟫_ℝ + ⟪x.b, 0⟫_ℝ + ⟪x.c, 0⟫_ℝ) = _
    rw [ha, hc, h, inner_zero_left, inner_zero_left, inner_zero_right]; ring
  rw [e, mul_eq_zero, or_iff_right (inv_pos.2 s0').ne']

open Classical in
/-- the translation of the points -/
def sh (u v : Oct) (x : Pt) : Pt :=
  if x.d0 = 0 then x else aff (x.d0⁻¹ • x.a + u) (x.d0⁻¹ • x.c + v)

open Classical in
/-- the translation of the lines -/
def sl (u v : Oct) (y : Pt) : Pt :=
  if y.d2 = 0 then if y.d1 = 0 then y else ve (y.d1⁻¹ • y.a - u)
  else gr (y.d2⁻¹ • y.b) (y.d2⁻¹ • y.c - v - (N).mul u (y.d2⁻¹ • y.b))

theorem sh_inf {u v : Oct} {x : Pt} (h : x.d0 = 0) : sh u v x = x := if_pos h

theorem coord (A C : Oct) : (aff A C).d0⁻¹ • (aff A C).a = A ∧ (aff A C).d0⁻¹ • (aff A C).c = C := by
  have s0 : 0 < 1 + ‖A‖ ^ 2 + ‖C‖ ^ 2 := by positivity
  constructor
  · show (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹⁻¹ • (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ • A = A
    rw [smul_smul, inv_inv, mul_inv_cancel₀ s0.ne', one_smul]
  · show (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹⁻¹ • (1 + ‖A‖ ^ 2 + ‖C‖ ^ 2)⁻¹ • C = C
    rw [smul_smul, inv_inv, mul_inv_cancel₀ s0.ne', one_smul]

theorem sh_aff (u v A C : Oct) : sh u v (aff A C) = aff (A + u) (C + v) := by
  unfold sh
  rw [if_neg (aff_d0 A C), (coord A C).1, (coord A C).2]

theorem gr_coord (M K : Oct) : (gr M K).d2 ≠ 0 ∧ (gr M K).d2⁻¹ • (gr M K).b = M ∧
    (gr M K).d2⁻¹ • (gr M K).c = K := by
  have s0 : 0 < 1 + ‖M‖ ^ 2 + ‖K‖ ^ 2 := by positivity
  refine ⟨(inv_pos.2 s0).ne', ?_, ?_⟩
  · show (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹⁻¹ • (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ • M = M
    rw [smul_smul, inv_inv, mul_inv_cancel₀ s0.ne', one_smul]
  · show (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹⁻¹ • (1 + ‖M‖ ^ 2 + ‖K‖ ^ 2)⁻¹ • K = K
    rw [smul_smul, inv_inv, mul_inv_cancel₀ s0.ne', one_smul]

theorem sl_gr (u v M K : Oct) : sl u v (gr M K) = gr M (K - v - (N).mul u M) := by
  obtain ⟨h1, h2, h3⟩ := gr_coord M K
  unfold sl; rw [if_neg h1, h2, h3]

theorem ve_coord (K : Oct) : (ve K).d2 = 0 ∧ (ve K).d1 ≠ 0 ∧ (ve K).d1⁻¹ • (ve K).a = K := by
  have s0 : 0 < 1 + ‖K‖ ^ 2 := by positivity
  refine ⟨rfl, (inv_pos.2 s0).ne', ?_⟩
  show (1 + ‖K‖ ^ 2)⁻¹⁻¹ • (1 + ‖K‖ ^ 2)⁻¹ • K = K
  rw [smul_smul, inv_inv, mul_inv_cancel₀ s0.ne', one_smul]

theorem sl_ve (u v K : Oct) : sl u v (ve K) = ve (K - u) := by
  obtain ⟨h1, h2, h3⟩ := ve_coord K
  unfold sl; rw [if_pos h1, if_neg h2, h3]

theorem sl_o (u v : Oct) : sl u v o = o := by
  unfold sl; rw [if_pos (show o.d2 = 0 from rfl), if_pos (show o.d1 = 0 from rfl)]

/-- the kinds of lines -/
theorem line_cases (y : Pt) : (∃ M K, y = gr M K) ∨ (∃ K, y = ve K) ∨ y = o := by
  by_cases h : y.d2 = 0
  · by_cases h' : y.d1 = 0
    · exact Or.inr (Or.inr (eq_o h h'))
    · exact Or.inr (Or.inl ⟨_, eq_ve h h'⟩)
  · exact Or.inl ⟨_, _, eq_gr h⟩

/-- **a translation respects incidence** -/
theorem sh_sl (u v : Oct) (x y : Pt) : (sh u v x).p (sl u v y) = 0 ↔ x.p y = 0 := by
  by_cases h : x.d0 = 0
  · rw [sh_inf h]
    rcases line_cases y with ⟨M, K, rfl⟩ | ⟨K, rfl⟩ | rfl
    · rw [sl_gr, inf_gr h, inf_gr h]
    · rw [sl_ve, inf_ve h, inf_ve h]
    · rw [sl_o]
  · obtain ⟨A, C, rfl⟩ : ∃ A C, x = aff A C := ⟨_, _, eq_aff h⟩
    rw [sh_aff]
    rcases line_cases y with ⟨M, K, rfl⟩ | ⟨K, rfl⟩ | rfl
    · rw [sl_gr, aff_gr, aff_gr, map_add, LinearMap.add_apply]
      constructor <;> intro k
      · have : C = C + v - v := by abel
        rw [this, k]; abel
      · rw [k]; abel
    · rw [sl_ve, aff_ve, aff_ve]
      constructor <;> intro k
      · have : A = A + u - u := by abel
        rw [this, k]; abel
      · rw [k]; abel
    · rw [sl_o, p_o, p_o]
      exact iff_of_false (aff_d0 _ _) (aff_d0 _ _)

theorem sh_sh (u v : Oct) (x : Pt) : sh (-u) (-v) (sh u v x) = x := by
  by_cases h : x.d0 = 0
  · rw [sh_inf h, sh_inf h]
  · obtain ⟨A, C, rfl⟩ : ∃ A C, x = aff A C := ⟨_, _, eq_aff h⟩
    rw [sh_aff, sh_aff, add_neg_cancel_right, add_neg_cancel_right]

theorem sl_sl (u v : Oct) (y : Pt) : sl (-u) (-v) (sl u v y) = y := by
  rcases line_cases y with ⟨M, K, rfl⟩ | ⟨K, rfl⟩ | rfl
  · rw [sl_gr, sl_gr, map_neg, LinearMap.neg_apply]; congr 1; abel
  · rw [sl_ve, sl_ve]; congr 1; abel
  · rw [sl_o, sl_o]

/-- A pair of bijections of the points and of the lines that respects incidence -/
structure Coll where
  f : Pt ≃ Pt
  l : Pt ≃ Pt
  inc : ∀ x y, (f x).p (l y) = 0 ↔ x.p y = 0

/-- the translation as a collineation -/
def shift (u v : Oct) : Coll where
  f := ⟨sh u v, sh (-u) (-v), sh_sh u v, fun x => by have := sh_sh (-u) (-v) x; rwa [neg_neg, neg_neg] at this⟩
  l := ⟨sl u v, sl (-u) (-v), sl_sl u v, fun x => by have := sl_sl (-u) (-v) x; rwa [neg_neg, neg_neg] at this⟩
  inc := sh_sl u v

/-- the slope of the lines through a point of the axis -/
theorem slope_eq {c : Pt} (hc : c.d0 = 0) {M K M' K' : Oct} (h : c.p (gr M K) = 0)
    (h' : c.p (gr M' K') = 0) : c.d1 ≠ 0 ∧ M = M' := by
  rw [inf_gr hc] at h h'
  obtain ⟨-, s2, -⟩ := c.sq
  have t := c.tr
  have d1 : c.d1 ≠ 0 := fun k => by
    have : c.b = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by rw [s2, k, zero_mul]))
    rw [k, this, inner_zero_left] at h
    linarith
  have key : ∀ M : Oct, c.d1 * ‖M‖ ^ 2 + c.d2 + 2 * ⟪c.b, M⟫_ℝ = 0 → c.d1 • M = -c.b := by
    intro M h
    have : ‖c.d1 • M + c.b‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_smul_left, s2,
        real_inner_comm c.b M]
      linear_combination c.d1 * h
    exact eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))
  refine ⟨d1, ?_⟩
  have := (key M h).trans (key M' h').symm
  exact smul_right_injective Oct d1 this

/-- **The elations with the axis `d₀ = 0`** -/
theorem elation_o {a b c y₀ : Pt} (hc : c.d0 = 0) (ha : a.d0 ≠ 0) (hb : b.d0 ≠ 0) (ay : a.p y₀ = 0)
    (bY : b.p y₀ = 0) (cy : c.p y₀ = 0) : ∃ T : Coll, (∀ x : Pt, x.d0 = 0 → T.f x = x) ∧
      (∀ y, c.p y = 0 → T.l y = y) ∧ T.f a = b := by
  obtain ⟨A, C, rfl⟩ : ∃ A C, a = aff A C := ⟨_, _, eq_aff ha⟩
  obtain ⟨A', C', rfl⟩ : ∃ A C, b = aff A C := ⟨_, _, eq_aff hb⟩
  refine ⟨shift (A' - A) (C' - C), fun x hx => sh_inf hx, fun y hy => ?_, ?_⟩
  · show sl _ _ y = y
    rcases line_cases y₀ with ⟨M, K, rfl⟩ | ⟨K, rfl⟩ | rfl
    · rw [aff_gr] at ay bY
      rcases line_cases y with ⟨M', K', rfl⟩ | ⟨K', rfl⟩ | rfl
      · obtain ⟨-, rfl⟩ := slope_eq hc cy hy
        rw [sl_gr, ay, bY, map_sub, LinearMap.sub_apply]
        congr 1; abel
      · exact absurd ((inf_ve hc K').1 hy) (slope_eq hc cy cy).1
      · exact sl_o _ _
    · rw [aff_ve] at ay bY
      have d1 := (inf_ve hc K).1 cy
      rcases line_cases y with ⟨M', K', rfl⟩ | ⟨K', rfl⟩ | rfl
      · exact absurd d1 (slope_eq hc hy hy).1
      · rw [sl_ve, ay, bY, sub_self, sub_zero]
      · exact sl_o _ _
    · rw [p_o] at ay; exact absurd ay ha
  · show sh _ _ (aff A C) = aff A' C'
    rw [sh_aff, add_sub_cancel, add_sub_cancel]

/-- **The elations of the octonion plane**, for every axis `k^⊥` and every centre `c` on it -/
theorem elation {k a b c y₀ : Pt} (hc : c.p k = 0) (ha : a.p k ≠ 0) (hb : b.p k ≠ 0) (ay : a.p y₀ = 0)
    (bY : b.p y₀ = 0) (cy : c.p y₀ = 0) : ∃ T : Coll, (∀ x : Pt, x.p k = 0 → T.f x = x) ∧
      (∀ y, c.p y = 0 → T.l y = y) ∧ T.f a = b := by
  obtain ⟨φ, ψ, ⟨s1, s2, s3⟩, hk⟩ := homogeneous k
  have s4 : ∀ x, ψ (φ x) = x := fun x => eq_of_one (by rw [← s1, s3, p_self])
  have d0 : ∀ x : Pt, (φ x).d0 = x.p k := fun x => by rw [← p_o, ← hk, s1]
  obtain ⟨T, t1, t2, t3⟩ := elation_o (a := φ a) (b := φ b) (c := φ c) (y₀ := φ y₀) (by rw [d0, hc])
    (by rw [d0]; exact ha) (by rw [d0]; exact hb) (by rw [s1, ay]) (by rw [s1, bY]) (by rw [s1, cy])
  let e : Pt ≃ Pt := ⟨φ, ψ, s4, s3⟩
  refine ⟨⟨(e.trans T.f).trans e.symm, (e.trans T.l).trans e.symm, fun x y => ?_⟩, fun x hx => ?_,
    fun y hy => ?_, ?_⟩
  · show (ψ (T.f (φ x))).p (ψ (T.l (φ y))) = 0 ↔ _
    rw [s2, T.inc, s1]
  · show ψ (T.f (φ x)) = x
    rw [t1 _ (by rw [d0, hx]), s4]
  · show ψ (T.l (φ y)) = y
    rw [t2 _ (by rw [s1, hy]), s4]
  · show ψ (T.f (φ a)) = b
    rw [t3, s4]

end ChainLaw.Pt
