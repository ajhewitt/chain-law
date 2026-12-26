import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Extend
import Shared.Words.RightMul

/-!
# Spaces over a division ring: what the proof of `Answers.from_premise1` needs

Restriction, sum and completion of a space with a multiplication from the right, and the component
of a vector along a ray.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.RightMul

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : RightMul K E)

theorem inner_rt (q : K) (u v : E) : ⟪R.rt q u, R.rt q v⟫_ℝ = ‖q‖ ^ 2 * ⟪u, v⟫_ℝ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
    R.norm, R.norm, R.norm,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  ring

theorem real (r : ℝ) (v : E) : R.rt (algebraMap ℝ K r) v = r • v := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, R.one]

theorem rt_ne {q : K} {v : E} (hq : q ≠ 0) (hv : v ≠ 0) : R.rt q v ≠ 0 := by
  rw [← norm_ne_zero_iff, R.norm]
  exact mul_ne_zero (norm_ne_zero_iff.2 hv) (norm_ne_zero_iff.2 hq)

theorem inv_rt {q : K} (hq : q ≠ 0) (v : E) : R.rt q⁻¹ (R.rt q v) = v := by
  rw [← R.mul, mul_inv_cancel₀ hq, R.one]

theorem rt_inv {q : K} (hq : q ≠ 0) (v : E) : R.rt q (R.rt q⁻¹ v) = v := by
  rw [← R.mul, inv_mul_cancel₀ hq, R.one]

/-- The inner product of the numbers, as it is in every space. -/
def dot (p q : K) : ℝ := (‖p + q‖ ^ 2 - ‖p‖ ^ 2 - ‖q‖ ^ 2) / 2

theorem inner_dot (p q : K) (v : E) : ⟪R.rt p v, R.rt q v⟫_ℝ = ‖v‖ ^ 2 * dot p q := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← LinearMap.add_apply, ← map_add, R.norm, R.norm, R.norm]
  unfold dot; ring

/-- The rays of `u` and `v` are orthogonal. -/
def Perp (u v : E) : Prop := ∀ k, ⟪R.rt k u, v⟫_ℝ = 0

variable {R}

theorem Perp.rt {u v : E} (h : R.Perp u v) (k l : K) : ⟪R.rt k u, R.rt l v⟫_ℝ = 0 := by
  by_cases hl : l = 0
  · rw [hl, map_zero, LinearMap.zero_apply, inner_zero_right]
  · have : R.rt k u = R.rt l (R.rt (k * l⁻¹) u) := by
      rw [← R.mul, inv_mul_cancel_right₀ hl]
    rw [this, R.inner_rt, h, mul_zero]

theorem Perp.symm {u v : E} (h : R.Perp u v) : R.Perp v u := fun k => by
  have := h.rt 1 k
  rw [R.one] at this
  rw [real_inner_comm]; exact this

theorem Perp.inner {u v : E} (h : R.Perp u v) : ⟪u, v⟫_ℝ = 0 := by
  have := h 1; rwa [R.one] at this

variable (R)

/-- `v` is `u m` and something orthogonal to the ray of `u`. -/
def Part (u v : E) (m : K) : Prop := R.Perp u (v - R.rt m u)

theorem dot_mul_right (p q r : K) : dot (p * r) (q * r) = ‖r‖ ^ 2 * dot p q := by
  unfold dot
  rw [← add_mul, norm_mul, norm_mul, norm_mul]; ring

theorem dot_mul_left (p q r : K) : dot (r * p) (r * q) = ‖r‖ ^ 2 * dot p q := by
  unfold dot
  rw [← mul_add, norm_mul, norm_mul, norm_mul]; ring

theorem dot_comm (p q : K) : dot p q = dot q p := by
  unfold dot; rw [add_comm]; ring

/-- The component of `v` along the ray of a unit vector `u`, by its inner products. -/
theorem part_iff {u v : E} (hu : ‖u‖ = 1) {m : K} :
    R.Part u v m ↔ ∀ k, ⟪R.rt k u, v⟫_ℝ = dot k m := by
  unfold Part Perp
  refine forall_congr' fun k => ?_
  rw [inner_sub_right, R.inner_dot, hu, one_pow, one_mul, sub_eq_zero]

/-- The component of `u` along `v` has the length of that of `v` along `u`. -/
theorem Part.symm {u v : E} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {m : K} (h : R.Part u v m) :
    ∃ n, R.Part v u n ∧ ‖n‖ = ‖m‖ := by
  rw [R.part_iff hu] at h
  by_cases hm : m = 0
  · refine ⟨0, (R.part_iff hv).2 fun k => ?_, by rw [hm]⟩
    have : R.Perp u v := fun k => by
      rw [h, hm]; unfold dot; rw [add_zero, norm_zero]; ring
    rw [this.symm k]
    unfold dot; rw [add_zero, norm_zero]; ring
  refine ⟨‖m‖ ^ 2 • m⁻¹, (R.part_iff hv).2 fun k => ?_, ?_⟩
  · have nm : ‖m‖ ≠ 0 := norm_ne_zero_iff.2 hm
    have e1 : ⟪R.rt k v, u⟫_ℝ = dot 1 (m * k) := by
      by_cases hk : k = 0
      · rw [hk, map_zero, LinearMap.zero_apply, inner_zero_left, mul_zero]
        unfold dot; rw [add_zero, norm_zero]; ring
      · have e : u = R.rt k (R.rt k⁻¹ u) := (R.rt_inv hk u).symm
        conv_lhs => rw [e]
        rw [R.inner_rt, real_inner_comm, h, ← dot_mul_right, inv_mul_cancel₀ hk]
    have e2 : dot (m * k) (m * (‖m‖ ^ 2 • m⁻¹)) = ‖m‖ ^ 2 * dot (m * k) 1 := by
      rw [mul_smul_comm, mul_inv_cancel₀ hm]
      have : ∀ (r : ℝ) (p : K), dot p (r • (1 : K)) = r * dot p 1 := by
        intro r p
        have k1 := R.inner_dot p (r • 1) v
        have k2 := R.inner_dot p 1 v
        rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, k2, hv] at k1
        linarith
      exact this _ _
    rw [dot_mul_left] at e2
    have e3 := mul_left_cancel₀ (pow_ne_zero 2 nm) e2
    rw [e1, e3, dot_comm]
  · rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_nonneg (by positivity), pow_two, mul_assoc,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hm), mul_one]

/-- A unit vector with all its length along two orthogonal rays. -/
theorem two_parts {x u w : E} {m n : K} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (o : R.Perp u w) (h1 : R.Part u x m) (h2 : R.Part w x n) (h : ‖m‖ ^ 2 + ‖n‖ ^ 2 = 1) :
    x = R.rt m u + R.rt n w := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  have a1 : ⟪R.rt m u, x⟫_ℝ = ‖m‖ ^ 2 := by
    have := h1 m
    rw [inner_sub_right, real_inner_self_eq_norm_sq, R.norm, hu, one_mul] at this
    linarith
  have a2 : ⟪R.rt n w, x⟫_ℝ = ‖n‖ ^ 2 := by
    have := h2 n
    rw [inner_sub_right, real_inner_self_eq_norm_sq, R.norm, hw, one_mul] at this
    linarith
  have a3 : ⟪R.rt m u, R.rt n w⟫_ℝ = 0 := o.rt m n
  have a4 : ⟪R.rt m u, R.rt m u⟫_ℝ = ‖m‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, R.norm, hu, one_mul]
  have a5 : ⟪R.rt n w, R.rt n w⟫_ℝ = ‖n‖ ^ 2 := by
    rw [real_inner_self_eq_norm_sq, R.norm, hw, one_mul]
  have a6 : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right]
  rw [real_inner_comm (R.rt m u) x, real_inner_comm (R.rt n w) x,
    real_inner_comm (R.rt m u) (R.rt n w), a1, a2, a3, a4, a5, a6]
  linarith

/-! ### Constructions -/

/-- The multiplication on a subspace that is closed under it. -/
def restrict (M : Submodule ℝ E) (h : ∀ q, ∀ v ∈ M, R.rt q v ∈ M) : RightMul K M where
  rt :=
    { toFun := fun q => (R.rt q).restrict (h q)
      map_add' := fun p q => LinearMap.ext fun v => Subtype.ext (by
        show R.rt (p + q) v = R.rt p v + R.rt q v
        rw [map_add]; rfl)
      map_smul' := fun r q => LinearMap.ext fun v => Subtype.ext (by
        show R.rt (r • q) v = r • R.rt q v
        rw [map_smul]; rfl) }
  one v := Subtype.ext (R.one v)
  mul p q v := Subtype.ext (R.mul p q v)
  norm q v := R.norm q v

theorem pair_ext {F : Type*} {u v : WithLp 2 (E × F)} (h1 : u.fst = v.fst) (h2 : u.snd = v.snd) :
    u = v := WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- The sum of two spaces. -/
def prod {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (R' : RightMul K F) :
    RightMul K (WithLp 2 (E × F)) where
  rt :=
    { toFun := fun q => (WithLp.linearEquiv 2 ℝ (E × F)).symm.toLinearMap ∘ₗ
        (LinearMap.prodMap (R.rt q) (R'.rt q)) ∘ₗ (WithLp.linearEquiv 2 ℝ (E × F)).toLinearMap
      map_add' := fun p q => LinearMap.ext fun v => pair_ext
        (show R.rt (p + q) v.fst = R.rt p v.fst + R.rt q v.fst by rw [map_add]; rfl)
        (show R'.rt (p + q) v.snd = R'.rt p v.snd + R'.rt q v.snd by rw [map_add]; rfl)
      map_smul' := fun r q => LinearMap.ext fun v => pair_ext
        (show R.rt (r • q) v.fst = r • R.rt q v.fst by rw [map_smul]; rfl)
        (show R'.rt (r • q) v.snd = r • R'.rt q v.snd by rw [map_smul]; rfl) }
  one v := pair_ext (R.one _) (R'.one _)
  mul p q v := pair_ext (R.mul _ _ _) (R'.mul _ _ _)
  norm q v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2 v]
    show ‖R.rt q v.fst‖ ^ 2 + ‖R'.rt q v.snd‖ ^ 2 = _
    rw [R.norm, R'.norm]; ring

theorem prod_rt {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (R' : RightMul K F)
    (q : K) (x : E) (y : F) :
    (R.prod R').rt q (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (R.rt q x, R'.rt q y) := rfl

open UniformSpace

/-- One multiplication on the completion. -/
def hat (q : K) : Completion E →L[ℝ] Completion E :=
  ((Completion.toComplL (𝕜 := ℝ) (E := E)).comp ((R.rt q).mkContinuous ‖q‖ fun v => by
    rw [R.norm, mul_comm])).extend (Completion.toComplL (𝕜 := ℝ) (E := E))

theorem hat_coe (q : K) (v : E) : R.hat q (v : Completion E) = (R.rt q v : E) :=
  ContinuousLinearMap.extend_eq _ Completion.denseRange_coe
    (Completion.isUniformInducing_coe E) v

omit [InnerProductSpace ℝ E] in
theorem hat_ext {Z : Type*} [TopologicalSpace Z] [T2Space Z] {f g : Completion E → Z}
    (hf : Continuous f) (hg : Continuous g) (h : ∀ v : E, f v = g v) (x : Completion E) :
    f x = g x :=
  congrFun (Completion.denseRange_coe.equalizer hf hg (funext h)) x

/-- The multiplication on the completion. -/
def complete : RightMul K (Completion E) where
  rt :=
    { toFun := fun q => (R.hat q).toLinearMap
      map_add' := fun p q => LinearMap.ext fun v => by
        refine hat_ext (f := fun v => R.hat (p + q) v) (g := fun v => R.hat p v + R.hat q v)
          (R.hat _).continuous ((R.hat _).continuous.add (R.hat _).continuous) (fun v => ?_) v
        simp only [R.hat_coe, map_add, LinearMap.add_apply, Completion.coe_add]
      map_smul' := fun r q => LinearMap.ext fun v => by
        refine hat_ext (f := fun v => R.hat (r • q) v) (g := fun v => r • R.hat q v)
          (R.hat _).continuous ((R.hat _).continuous.const_smul r) (fun v => ?_) v
        simp only [R.hat_coe, map_smul, LinearMap.smul_apply, Completion.coe_smul] }
  one v := by
    refine hat_ext (f := fun v => R.hat 1 v) (g := fun v => v) (R.hat _).continuous
      continuous_id (fun v => ?_) v
    simp only [R.hat_coe, R.one]
  mul p q v := by
    refine hat_ext (f := fun v => R.hat (p * q) v) (g := fun v => R.hat q (R.hat p v))
      (R.hat _).continuous ((R.hat _).continuous.comp (R.hat _).continuous) (fun v => ?_) v
    simp only [R.hat_coe, R.mul]
  norm q v := by
    refine hat_ext (f := fun v => ‖R.hat q v‖) (g := fun v => ‖v‖ * ‖q‖)
      (R.hat _).continuous.norm (continuous_norm.mul continuous_const) (fun v => ?_) v
    show ‖R.hat q (v : Completion E)‖ = ‖(v : Completion E)‖ * ‖q‖
    rw [R.hat_coe, Completion.norm_coe, Completion.norm_coe, R.norm]

theorem complete_coe (q : K) (v : E) : R.complete.rt q (v : Completion E) = (R.rt q v : E) :=
  R.hat_coe q v

end ChainLaw.RightMul
