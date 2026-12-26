import Shared.Plane.Kinds
import Shared.Space.Real

/-!
# The Hermitian form of a space over `ℝ`, `ℂ` or `ℍ`

In `Shared/Words/RightMul.lean` a Hilbert space over `K` is a real Hilbert
space with a multiplication by the numbers of `K` from the right.  Here is its `K`-valued inner product.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace RightActions

universe u

namespace ChainLaw

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]

namespace RightMul

theorem dot_add (k p q : K) : dot k (p + q) = dot k p + dot k q := by
  have h : algebraMap ℝ K (2 * dot k (p + q)) = algebraMap ℝ K (2 * dot k p + 2 * dot k q) := by
    rw [map_add, two_dot, two_dot, two_dot, star_add]; noncomm_ring
  have := (algebraMap ℝ K).injective h
  linarith

theorem dot_ext {p q : K} (h : ∀ k, dot k p = dot k q) : p = q := by
  have e : ∀ k, dot k (p - q) = 0 := fun k => by
    have := dot_add k (p - q) q
    rw [sub_add_cancel] at this; have := h k; linarith
  have := e (p - q)
  unfold dot at this
  have n : ‖(p - q) + (p - q)‖ = 2 * ‖p - q‖ := by
    rw [← two_mul, norm_mul, show (2 : K) = algebraMap ℝ K 2 by rw [map_ofNat], norm_algebraMap',
      Real.norm_eq_abs, abs_two]
  rw [n] at this
  have : ‖p - q‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))

theorem dot_real (k p : K) (r : ℝ) : dot k (algebraMap ℝ K r * p) = r * dot k p := by
  have h : algebraMap ℝ K (2 * dot k (algebraMap ℝ K r * p)) = algebraMap ℝ K (r * (2 * dot k p)) := by
    have e : algebraMap ℝ K (r * (2 * dot k p)) = algebraMap ℝ K r * algebraMap ℝ K (2 * dot k p) := map_mul _ _ _
    rw [e, two_dot, two_dot, star_mul]
    have s : star (algebraMap ℝ K r) = algebraMap ℝ K r := Herm.star_rk r
    rw [s, mul_add, ← mul_assoc, ← Algebra.commutes r (star k), mul_assoc, mul_assoc,
      ← mul_assoc (star p), ← Algebra.commutes r (star p), mul_assoc]
  have := (algebraMap ℝ K).injective h
  linarith

/-- the real part of a product does not depend on the order -/
theorem dot_star (k p : K) : dot k (star p) = dot 1 (k * p) := by
  by_cases h0 : k = 0
  · subst h0
    unfold dot; rw [zero_mul, zero_add, add_zero, norm_zero]; ring
  have h1 : algebraMap ℝ K (2 * dot k (star p)) = star (p * k) + p * k := by
    rw [two_dot, star_star, star_mul]
  have h2 : algebraMap ℝ K (2 * dot 1 (k * p)) = k * p + star (k * p) := by
    rw [two_dot, star_one, one_mul, mul_one]
  -- conjugate by `k`
  have h3 : k * algebraMap ℝ K (2 * dot k (star p)) = algebraMap ℝ K (2 * dot 1 (k * p)) * k := by
    rw [h1, h2, add_mul, mul_add, star_mul, star_mul]
    have e1 : k * (star k * star p) = star p * star k * k := by
      rw [← mul_assoc, Herm.mul_star_self, mul_assoc, Herm.star_mul_self, Herm.rk_comm]
    rw [e1, add_comm]; simp only [mul_assoc]
  rw [Algebra.commutes] at h3
  have := (algebraMap ℝ K).injective (mul_left_cancel₀ h0 h3)
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (R : RightMul K H)

omit [StarRing K] [Scalars K] in
/-- the multiplication from the right as a module over the opposite ring -/
@[instance_reducible]
def module : Module Kᵐᵒᵖ H where
  smul q v := R.rt q.unop v
  one_smul v := R.one v
  mul_smul p q v := R.mul q.unop p.unop v
  smul_zero q := map_zero _
  smul_add q u v := map_add _ u v
  add_smul p q v := by show R.rt (p.unop + q.unop) v = _; rw [map_add]; rfl
  zero_smul v := by show R.rt 0 v = 0; rw [map_zero]; rfl

variable [FiniteDimensional ℝ K]

omit [StarRing K] [Scalars K] in
/-- every vector has a component along every ray -/
theorem exists_part {u : H} (hu : u ≠ 0) (v : H) : ∃ m, R.Part u v m := by
  let f : K →ₗ[ℝ] H := (LinearMap.applyₗ u).comp R.rt
  let M := LinearMap.range f
  have p := M.starProjection_apply_mem v
  obtain ⟨m, hm⟩ := p
  refine ⟨m, fun k => ?_⟩
  have o := M.sub_starProjection_mem_orthogonal v
  have := (Submodule.mem_orthogonal M _).1 o (f k) ⟨k, rfl⟩
  rw [← hm] at this
  exact this

open Classical in
/-- **the inner product with values in `K`** -/
def inn (u v : H) : K := if h : u = 0 then 0 else algebraMap ℝ K (‖u‖ ^ 2) * (R.exists_part h v).choose

theorem inn_spec (u v : H) (k : K) : ⟪R.rt k u, v⟫_ℝ = dot k (R.inn u v) := by
  by_cases h : u = 0
  · unfold inn; rw [dif_pos h, h, map_zero, inner_zero_left]
    unfold dot; rw [add_zero, norm_zero]; ring
  · unfold inn; rw [dif_neg h, dot_real]
    have := (R.exists_part h v).choose_spec k
    rw [inner_sub_right, R.inner_dot, sub_eq_zero] at this
    exact this

theorem inn_of {u v : H} {m : K} (h : ∀ k, ⟪R.rt k u, v⟫_ℝ = dot k m) : R.inn u v = m :=
  dot_ext fun k => by rw [← R.inn_spec, h]

/-- **the Hermitian form** -/
def herm : letI := R.module; Herm K H :=
  letI := R.module
  { form := R.inn
    add_right := fun u v w => R.inn_of fun k => by
      rw [inner_add_right, R.inn_spec, R.inn_spec, dot_add]
    smul_right := fun u v a => R.inn_of fun k => by
      show ⟪R.rt k u, R.rt a v⟫_ℝ = _
      by_cases ha : a = 0
      · rw [ha, map_zero, LinearMap.zero_apply, inner_zero_right, mul_zero]
        unfold dot; rw [add_zero, norm_zero]; ring
      · have : R.rt k u = R.rt a (R.rt (k * a⁻¹) u) := by rw [← R.mul, inv_mul_cancel_right₀ ha]
        rw [this, R.inner_rt, R.inn_spec, ← dot_mul_right, inv_mul_cancel_right₀ ha]
    symm := fun u v => R.inn_of fun k => by
      rw [dot_star]
      by_cases hk : k = 0
      · rw [hk, map_zero, LinearMap.zero_apply, inner_zero_left, zero_mul]
        unfold dot; rw [add_zero, norm_zero]; ring
      · have : u = R.rt k (R.rt k⁻¹ u) := (R.rt_inv hk u).symm
        conv_lhs => rw [this]
        rw [R.inner_rt, real_inner_comm, R.inn_spec, ← dot_mul_left, mul_inv_cancel₀ hk]
    aniso := fun v h => by
      have := R.inn_spec v v 1
      rw [h, R.one, real_inner_self_eq_norm_sq] at this
      unfold dot at this
      rw [add_zero, norm_zero] at this
      have : ‖v‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this) }

theorem inn_self (v : H) : R.inn v v = algebraMap ℝ K (‖v‖ ^ 2) := R.inn_of fun k => by
  have := R.inner_dot k 1 v
  rw [R.one] at this
  have h := dot_real k 1 (‖v‖ ^ 2)
  rw [mul_one] at h
  rw [this, h]

theorem herm_inner : letI := R.module; (R.herm).Inner := by
  let _ := R.module
  intro v hv
  exact ⟨‖v‖ ^ 2, by have := norm_pos_iff.2 hv; positivity, R.inn_self v⟩

theorem herm_len (v : H) : letI := R.module; (R.herm).len v = ‖v‖ := by
  let _ := R.module
  show √‖R.inn v v‖ = ‖v‖
  rw [R.inn_self, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- the component along a unit vector -/
theorem inn_part {u v : H} (hu : ‖u‖ = 1) {m : K} (h : R.Part u v m) : R.inn u v = m :=
  R.inn_of ((R.part_iff hu).1 h)

end RightMul

theorem RightMul.herm_complete [FiniteDimensional ℝ K] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (R : RightMul K H) : letI := R.module; (R.herm).Complete := by
  let _ := R.module
  intro s hs
  have : CauchySeq s := Metric.cauchySeq_iff.2 fun ε hε => by
    obtain ⟨N, hN⟩ := hs ε hε
    exact ⟨N, fun m hm n hn => by rw [dist_eq_norm]; have := hN m n hm hn; rwa [R.herm_len] at this⟩
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete this
  refine ⟨v, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hv ε hε
  exact ⟨N, fun n hn => by rw [R.herm_len]; have := hN n hn; rwa [dist_eq_norm] at this⟩

/-- **A table over `K` is a set of unit vectors** of a complete space with an inner product in `K`; the
    squares of the absolute values of the inner products are the numbers, and the rays are dense. -/
theorem Table.Rays.vectors {X : Type u} {T : Table X} {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K]
    [StarRing K] [Scalars K] [FiniteDimensional ℝ K] (h : T.Rays K) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Kᵐᵒᵖ V) (Φ : Herm K V) (ψ : X → V), Φ.Inner ∧
      Φ.Complete ∧ (∀ x, Φ.form (ψ x) (ψ x) = 1) ∧ (∀ x y, ‖Φ.form (ψ x) (ψ y)‖ ^ 2 = T.p x y) ∧
      ∀ v, ∀ ε > 0, ∃ x, ∃ q : K, Φ.len (v - ψ x <• q) < ε := by
  obtain ⟨H, i1, i2, i3, R, ψ, V⟩ := h
  let _ := R.module
  refine ⟨H, inferInstance, R.module, R.herm, ψ, R.herm_inner, R.herm_complete, fun x => ?_, fun x y => ?_,
    fun v ε hε => ?_⟩
  · have := R.inn_self (ψ x)
    rw [V.norm_one, one_pow, map_one] at this; exact this
  · obtain ⟨m, h1, h2⟩ := V.part x y
    rw [← h2]; congr 2; exact R.inn_part (V.norm_one x) h1
  · obtain ⟨_, h1, x, q, rfl⟩ := Metric.dense_iff.1 V.dense v ε hε
    refine ⟨x, q, ?_⟩
    rw [R.herm_len]
    have : dist (R.rt q (ψ x)) v < ε := h1
    rw [dist_comm, dist_eq_norm] at this
    exact this

end ChainLaw
