import Shared.Space.RealPart

/-!
# Orthogonal parts in a complete space

A complete space with an inner product in `K` is a real Hilbert space, and every vector is the sum of a
vector orthogonal to a given set and a vector orthogonal to all of these.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions InnerProductSpace

namespace ChainLaw.Herm

open RightMul

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} (I : H.Inner)

variable (K V) in
omit [StarRing K] [Scalars K] in
/-- the multiplication by real numbers -/
@[instance_reducible]
def rmod : Module ℝ V := Module.compHom V (algebraMap ℝ Kᵐᵒᵖ)

omit [StarRing K] [Scalars K] in
theorem rmod_smul (r : ℝ) (v : V) : letI := rmod K V; r • v = v <• (rk r : K) := rfl

theorem rip_smul_left (u v : V) (r : ℝ) : H.rip (u <• (rk r : K)) v = r * H.rip u v := by
  rw [H.form_dot]
  have h : dot (rk r : K) (H.form u v) = dot (1 : K) (rk r * H.form u v) := by
    rw [← dot_one_star, star_rk]
  rw [h, dot_real]; rfl

/-- the real inner product as in Mathlib -/
@[instance_reducible]
def rcore : @InnerProductSpace.Core ℝ V _ _ (rmod K V) :=
  letI := rmod K V
  { inner := H.rip
    conj_inner_symm := fun u v => H.rip_comm v u
    re_inner_nonneg := fun v => by
      show 0 ≤ H.rip v v
      rw [H.rip_self I]; positivity
    add_left := fun u v w => H.rip_add_left u v w
    smul_left := fun u v r => by
      show H.rip (u <• (rk r : K)) v = _
      rw [rip_smul_left]; rfl
    definite := fun v h => H.len_sq_zero I h }

/-- the norm -/
@[instance_reducible]
def rnorm : NormedAddCommGroup V :=
  letI := rmod K V
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ V _ _ _ (rcore I)

/-- the real inner product space -/
@[instance_reducible]
def rinner : letI := rnorm I; InnerProductSpace ℝ V :=
  letI := rmod K V
  @InnerProductSpace.ofCore ℝ V _ _ _ (rcore I).toCore

theorem rnorm_eq (v : V) : letI := rnorm I; ‖v‖ = H.len v := by
  let _ := rnorm I
  let _ := rinner I
  have h1 : ‖v‖ ^ 2 = H.len v ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]; exact H.rip_self I v
  exact (sq_eq_sq₀ (norm_nonneg _) (len_nonneg _)).1 h1

theorem rcomplete (com : H.Complete) : letI := rnorm I; CompleteSpace V := by
  let _ := rnorm I
  refine Metric.complete_of_cauchySeq_tendsto fun s hs => ?_
  obtain ⟨v, hv⟩ := com s fun ε hε => by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hs ε hε
    exact ⟨N, fun m n hm hn => by have := hN m hm n hn; rwa [dist_eq_norm, rnorm_eq I] at this⟩
  refine ⟨v, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hv ε hε
  exact ⟨N, fun n hn => by rw [dist_eq_norm, rnorm_eq I]; exact hN n hn⟩

include I in
/-- **Every vector is the sum of a part orthogonal to `A` and a part orthogonal to all of these.** -/
theorem split (com : H.Complete) (A : Set V) (v : V) : ∃ p q, v = p + q ∧ (∀ a ∈ A, H.form a p = 0) ∧
    ∀ x, (∀ a ∈ A, H.form a x = 0) → H.form x q = 0 := by
  let _ := rnorm I
  let _ := rinner I
  have := rcomplete I com
  have sm : ∀ (r : ℝ) (v : V), r • v = v <• (rk r : K) := fun _ _ => rfl
  have ip : ∀ u v : V, ⟪u, v⟫_ℝ = H.rip u v := fun _ _ => rfl
  -- the vectors orthogonal to `A`
  let N : Submodule ℝ V :=
    { carrier := {x | ∀ a ∈ A, H.form a x = 0}
      add_mem' := fun {x y} hx hy a ha => by rw [H.add_right, hx a ha, hy a ha, add_zero]
      zero_mem' := fun a _ => H.zero_right a
      smul_mem' := fun r x hx a ha => by
        rw [sm, H.smul_right, hx a ha, zero_mul] }
  have closed : IsClosed (N : Set V) := by
    have : (N : Set V) = ⋂ a ∈ A, ⋂ k : K, {x | ⟪a <• k, x⟫_ℝ = 0} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · intro h a ha k
        rw [ip, H.form_dot, h a ha]; unfold dot; rw [add_zero, norm_zero]; ring
      · intro h a ha
        refine dot_ext fun k => ?_
        have := h a ha k
        rw [ip, H.form_dot] at this
        rw [this]; unfold dot; rw [add_zero, norm_zero]; ring
    rw [this]
    refine isClosed_biInter fun a _ => isClosed_iInter fun k => ?_
    exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have : CompleteSpace N := closed.completeSpace_coe
  refine ⟨N.starProjection v, v - N.starProjection v, by abel, N.starProjection_apply_mem v, fun x hx => ?_⟩
  have o := N.sub_starProjection_mem_orthogonal v
  refine dot_ext fun k => ?_
  have hk : x <• k ∈ N := fun a ha => by rw [H.smul_right, hx a ha, zero_mul]
  have := (Submodule.mem_orthogonal N _).1 o (x <• k) hk
  rw [ip, H.form_dot] at this
  rw [this]; unfold dot; rw [add_zero, norm_zero]; ring

end ChainLaw.Herm
