import Mathlib.LinearAlgebra.Trace
import Answers.Results

/-!
# Density operators

What a density operator says of a sequence.
This file holds definitions only.
-/

set_option autoImplicit false

namespace ChainLaw.World

variable {A : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The product `Q̂ₙ ⋯ Q̂₁` of the projections of a sequence. -/
noncomputable def ops (Qh : A → H →L[ℂ] H) : List A → H →L[ℂ] H
  | [] => 1
  | Q :: w => ops Qh w * Qh Q

/-- The probability of a sequence for the density operator `ϱ`, `tr(V ϱ V*)` with the product `V` of its
    projections. -/
noncomputable def dens (Qh : A → H →L[ℂ] H) (ϱ : H →L[ℂ] H) (w : List A) : ℂ :=
  LinearMap.trace ℂ H (ops Qh w * ϱ * star (ops Qh w)).toLinearMap

end ChainLaw.World
