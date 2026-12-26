import Mathlib.Analysis.Normed.Operator.Extend
import Answers.Proofs.Answers
import Answers.Proofs.Projections
import Answers.Words.Notions

/-!
# Order and commuting projections

In the space of `Answers.hilbert_space` two questions have no order if and only if their projections commute, and
an answer is trivial if and only if its projection is `0` or `1`.  Used for `Answers.two_systems`.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw

/-- Two dense families with the same inner products differ by a unitary map. -/
theorem gramC {G G₁ : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] [CompleteSpace G₁] {ι : Type*} (u : ι → G)
    (u₁ : ι → G₁) (h : ∀ i j, ⟪u i, u j⟫_ℂ = ⟪u₁ i, u₁ j⟫_ℂ)
    (d : DenseRange (Finsupp.linearCombination ℂ u))
    (d₁ : DenseRange (Finsupp.linearCombination ℂ u₁)) :
    ∃ U : G ≃ₗᵢ[ℂ] G₁, ∀ i, U (u i) = u₁ i := by
  have key : ∀ c c' : ι →₀ ℂ, ⟪Finsupp.linearCombination ℂ u c, Finsupp.linearCombination ℂ u c'⟫_ℂ =
      ⟪Finsupp.linearCombination ℂ u₁ c, Finsupp.linearCombination ℂ u₁ c'⟫_ℂ := by
    intro c c'
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, h]
  have n : ∀ c : ι →₀ ℂ, ‖Finsupp.linearCombination ℂ u₁ c‖ = ‖Finsupp.linearCombination ℂ u c‖ := by
    intro c
    have := key c c
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have h2 : ‖Finsupp.linearCombination ℂ u c‖ ^ 2 = ‖Finsupp.linearCombination ℂ u₁ c‖ ^ 2 := by
      exact_mod_cast this
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2).symm
  refine ⟨(LinearEquiv.refl ℂ (ι →₀ ℂ)).extendOfIsometry _ _ d d₁ n, fun i => ?_⟩
  have := (LinearEquiv.refl ℂ (ι →₀ ℂ)).extendOfIsometry_eq _ _ d d₁ n (Finsupp.single i 1)
  simpa using this

namespace World.Rep

variable {A : Type*} {W : World A}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : H} {Qh : A → H →L[ℂ] H} (R : Rep W e Qh)
include R

/-- Operators that agree on the vectors of the states are the same. -/
theorem ext_vec {B C : H →L[ℂ] H} (h : ∀ x : W.State, B (R.vec x) = C (R.vec x)) : B = C := by
  ext v
  refine R.dense_vec.induction (P := fun v => B v = C v) ?_
    (isClosed_eq B.continuous C.continuous) v
  rintro _ ⟨x, z, rfl⟩
  rw [map_smul, map_smul, h]

/-- **Two questions have no order if and only if their projections commute.** -/
theorem noOrder_iff (Q Q' : A) : W.NoOrder Q Q' ↔ Qh Q * Qh Q' = Qh Q' * Qh Q := by
  constructor
  · intro ho
    have h := (R.one.noOrder_iff_unspoilt Q Q').1 ho Q Q' (Or.inl rfl) (Or.inl rfl)
    -- `(1 - Q) Q' Q = 0`
    have z : Qh Q' * Qh Q = Qh Q * (Qh Q' * Qh Q) := by
      refine R.ext_vec fun x => ?_
      have h1 := (h x).1
      rw [R.prob_vec] at h1
      have h2 : Qh (W.no Q) (Qh Q' (Qh Q (R.vec x))) = 0 :=
        norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)
      rw [R.no] at h2
      have h3 : Qh Q' (Qh Q (R.vec x)) - Qh Q (Qh Q' (Qh Q (R.vec x))) = 0 := h2
      exact sub_eq_zero.1 h3
    have s := (R.proj Q).isSelfAdjoint.star_eq
    have s' := (R.proj Q').isSelfAdjoint.star_eq
    have z' := congrArg star z
    rw [star_mul, star_mul, star_mul, s, s'] at z'
    rw [z', z, mul_assoc]
  · intro hc
    have c1 : Commute (Qh Q) (Qh Q') := hc
    intro B₁ B₂ h1 h2 u v
    have c : Qh B₁ * Qh B₂ = Qh B₂ * Qh B₁ := by
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact hc
      · rw [R.no]; exact ((Commute.one_right _).sub_right c1).eq
      · rw [R.no]; exact ((Commute.one_left _).sub_left c1).eq
      · rw [R.no, R.no]
        exact ((Commute.one_left _).sub_left ((Commute.one_right _).sub_right c1)).eq
    rw [R.born, R.born, apply_append, apply_append]
    show ‖apply Qh v ((Qh B₂ * Qh B₁) _)‖ ^ 2 = ‖apply Qh v ((Qh B₁ * Qh B₂) _)‖ ^ 2
    rw [c]

theorem certain_iff (x : W.State) (Q : A) : x.prob [Q] = 1 ↔ Qh Q (R.vec x) = R.vec x := by
  have a := proj_sq (R.proj Q) (R.vec x)
  rw [R.norm_vec] at a
  rw [R.prob_vec]
  show ‖Qh Q (R.vec x)‖ ^ 2 = 1 ↔ _
  constructor
  · intro h
    have : ‖(1 - Qh Q) (R.vec x)‖ ^ 2 = 0 := by linarith
    have h0 : (1 - Qh Q) (R.vec x) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have : R.vec x - Qh Q (R.vec x) = 0 := h0
    exact (sub_eq_zero.1 this).symm
  · intro h; rw [h, R.norm_vec]; norm_num

/-- **An answer is trivial if and only if its projection is `0` or `1`.** -/
theorem trivial_iff (Q : A) : W.Trivial Q ↔ Qh Q = 0 ∨ Qh Q = 1 := by
  constructor
  · rintro (h | h)
    · right; exact R.ext_vec fun x => (R.certain_iff x Q).1 (h x)
    · left
      refine R.ext_vec fun x => ?_
      have := h x
      rw [R.prob_vec] at this
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · rintro (h | h)
    · right; intro x; rw [R.prob_vec]
      show ‖Qh Q (R.vec x)‖ ^ 2 = 0
      rw [h]; simp
    · left; intro x; rw [R.certain_iff, h]; rfl

/-- Without gaps every ray is that of a state. -/
theorem state_ray (g : Gapless Qh) {v : H} (hv : ‖v‖ = 1) :
    ∃ (x : W.State) (z : ℂ), ‖z‖ = 1 ∧ v = z • R.vec x := by
  -- some state is not orthogonal to `v`
  obtain ⟨y, hy⟩ : ∃ y : W.State, ⟪v, R.vec y⟫_ℂ ≠ 0 := by
    by_contra k; push Not at k
    have : (innerSL ℂ v : H →L[ℂ] ℂ) v = 0 := by
      refine R.dense_vec.induction (P := fun w => (innerSL ℂ v : H →L[ℂ] ℂ) w = 0) ?_
        (isClosed_eq (innerSL ℂ v).continuous continuous_const) v
      rintro _ ⟨x, z, rfl⟩
      show ⟪v, z • R.vec x⟫_ℂ = 0
      rw [inner_smul_right, k, mul_zero]
    have h1 : ⟪v, v⟫_ℂ = 0 := this
    rw [inner_self_eq_norm_sq_to_K, hv] at h1; simp at h1
  obtain ⟨Q, hQ⟩ := g _ (onRay (𝕜 := ℂ) v).2
  have h1 : apply Qh [Q] (R.vec y) = ⟪v, R.vec y⟫_ℂ • v := by
    show Qh Q (R.vec y) = _
    rw [hQ]; exact onRay_apply hv _
  have n : ⟪v, R.vec y⟫_ℂ • v ≠ 0 := smul_ne_zero hy (norm_ne_zero_iff.1 (by rw [hv]; exact one_ne_zero))
  obtain ⟨x, z, z0, hz⟩ := R.state_of h1 n
  have e1 : v = ((⟪v, R.vec y⟫_ℂ)⁻¹ * z) • R.vec x := by
    rw [mul_smul, ← hz, smul_smul, inv_mul_cancel₀ hy, one_smul]
  refine ⟨x, _, ?_, e1⟩
  have := congrArg norm e1
  rw [norm_smul, R.norm_vec, mul_one, hv] at this; exact this.symm

end World.Rep

end ChainLaw
