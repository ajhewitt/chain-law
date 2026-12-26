import Answers.Proofs.Apply

/-!
# The world of all projections

Every Hilbert space with a unit vector gives a world whose answers are all its projections (*no
gaps*).  This file holds the definition, and what it needs.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

variable (𝕜 H) in
/-- The projections of `H`. -/
def Proj : Type _ := {P : H →L[𝕜] H // IsStarProjection P}

theorem proj_twice {P : H →L[𝕜] H} (hP : IsStarProjection P) (v : H) : P (P v) = P v :=
  congrArg (fun B : H →L[𝕜] H => B v) hP.isIdempotentElem.eq

theorem proj_symm {P : H →L[𝕜] H} (hP : IsStarProjection P) (u v : H) : ⟪P u, v⟫_𝕜 = ⟪u, P v⟫_𝕜 := by
  have h := hP.isSelfAdjoint
  rw [ContinuousLinearMap.isSelfAdjoint_iff'] at h
  conv_lhs => rw [← h]
  exact ContinuousLinearMap.adjoint_inner_left _ _ _

theorem proj_sq {P : H →L[𝕜] H} (hP : IsStarProjection P) (v : H) :
    ‖P v‖ ^ 2 + ‖(1 - P) v‖ ^ 2 = ‖v‖ ^ 2 := by
  have o : ⟪P v, (1 - P) v⟫_𝕜 = 0 := by
    show ⟪P v, v - P v⟫_𝕜 = 0
    rw [inner_sub_right, proj_symm hP v v, proj_symm hP v (P v), proj_twice hP, sub_self]
  have e : v = P v + (1 - P) v := by show v = P v + (v - P v); abel
  conv_rhs => rw [e, norm_add_sq (𝕜 := 𝕜), o]
  simp

theorem apply_le (Qh : Proj 𝕜 H → H →L[𝕜] H) (h : ∀ Q, IsStarProjection (Qh Q)) (w : List (Proj 𝕜 H))
    (v : H) : ‖World.apply Qh w v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  induction w generalizing v with
  | nil => exact le_rfl
  | cons Q w ih =>
    refine (ih _).trans ?_
    have := proj_sq (h Q) v
    have := sq_nonneg ‖(1 - Qh Q) v‖
    linarith

/-- **The world of all projections**, with `P(Q₁⋯Qₙ) = ‖Qₙ⋯Q₁ e‖²`. -/
noncomputable def allProj (e : H) (he : ‖e‖ = 1) : World (Proj 𝕜 H) where
  no Q := ⟨1 - Q.1, Q.2.one_sub⟩
  no_no Q := Subtype.ext (sub_sub_cancel _ _)
  no_ne Q h := by
    have h1 : (1 : H →L[𝕜] H) - Q.1 = Q.1 := congrArg Subtype.val h
    have h2 : ∀ v, v - Q.1 v = Q.1 v := fun v => congrArg (fun B : H →L[𝕜] H => B v) h1
    have h3 : Q.1 e = 0 := by
      have := h2 (Q.1 e)
      rw [proj_twice Q.2, sub_self] at this; exact this.symm
    have h4 := h2 e
    rw [h3, sub_zero] at h4
    rw [h4, norm_zero] at he; exact zero_ne_one he
  P w := ‖World.apply (fun Q : Proj 𝕜 H => Q.1) w e‖ ^ 2
  nonneg w := by positivity
  le_one w := by have := apply_le (fun Q : Proj 𝕜 H => Q.1) (fun Q => Q.2) w e; rwa [he, one_pow] at this
  nil := by show ‖e‖ ^ 2 = 1; rw [he, one_pow]
  split w Q := by
    rw [World.apply_append, World.apply_append]
    exact proj_sq Q.2 _
  again w Q := by
    rw [World.apply_append]
    show ‖(1 - Q.1) (Q.1 _)‖ ^ 2 = 0
    have : (1 - Q.1) (Q.1 (World.apply (fun Q : Proj 𝕜 H => Q.1) w e)) = 0 := by
      show Q.1 _ - Q.1 (Q.1 _) = 0
      rw [proj_twice Q.2, sub_self]
    rw [this]; simp

/-- The projection on a ray. -/
noncomputable def onRay (v : H) : Proj 𝕜 H :=
  ⟨(Submodule.span 𝕜 {v}).starProjection, isStarProjection_starProjection⟩

end ChainLaw
