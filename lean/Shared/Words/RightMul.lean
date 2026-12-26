import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A multiplication from the right

Mathlib has no name for a Hilbert space over the quaternions.  Here it is a real Hilbert space whose vectors can be
multiplied by the numbers of `K` from the right, so that lengths multiply; `K` is any normed division algebra over
`ℝ`.  This file holds definitions only.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw

/-- A multiplication of the vectors of a real inner product space by the numbers of `K` from the
    right, in which lengths multiply. -/
structure RightMul (K : Type*) [NormedDivisionRing K] [NormedAlgebra ℝ K] (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  /-- `rt q v` is the vector `v q` -/
  rt : K →ₗ[ℝ] E →ₗ[ℝ] E
  one : ∀ v, rt 1 v = v
  mul : ∀ p q v, rt (p * q) v = rt q (rt p v)
  norm : ∀ q v, ‖rt q v‖ = ‖v‖ * ‖q‖

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Three vectors `≠ 0` whose rays are orthogonal: the dimension over `K` is at least three. -/
def RightMul.Three (R : RightMul K H) : Prop :=
  ∃ f₁ f₂ f₃ : H, f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ f₃ ≠ 0 ∧
    ∀ q, ⟪R.rt q f₁, f₂⟫_ℝ = 0 ∧ ⟪R.rt q f₁, f₃⟫_ℝ = 0 ∧ ⟪R.rt q f₂, f₃⟫_ℝ = 0

end ChainLaw
