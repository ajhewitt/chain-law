import Answers.Words.Notions
import Canon.VonNeumann.SpatialTensor

/-!
# A Hilbert space that is a tensor product

Statement (i) of `Answers.two_systems`.  The Hilbert tensor product `HilbertTensor` and the operators
`leftAmp M = M ⊗ 1` and `rightAmp N = 1 ⊗ N` are those of the library *Quantum topology in Lean*.
This file holds a definition only.
-/

set_option autoImplicit false

universe u

open VonNeumannAlgebra

namespace ChainLaw.World

variable {A : Type*}

/-- (i) `H = H₁ ⊗ H₂`, and the answers here are the projections `M ⊗ 1`, those elsewhere the
    projections `1 ⊗ N`. -/
def IsTensor {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (Qh : A → H →L[ℂ] H) (here elsewhere : Set A) : Prop :=
  ∃ (H₁ H₂ : Type u) (_ : NormedAddCommGroup H₁) (_ : InnerProductSpace ℂ H₁) (_ : CompleteSpace H₁)
    (_ : NormedAddCommGroup H₂) (_ : InnerProductSpace ℂ H₂) (_ : CompleteSpace H₂)
    (U : HilbertTensor H₁ H₂ ≃ₗᵢ[ℂ] H),
    (∀ Q, Q ∈ here ↔ ∃ M : H₁ →L[ℂ] H₁, IsStarProjection M ∧ ∀ v, Qh Q (U v) = U (leftAmp M v)) ∧
    (∀ Q, Q ∈ elsewhere ↔
      ∃ N : H₂ →L[ℂ] H₂, IsStarProjection N ∧ ∀ v, Qh Q (U v) = U (rightAmp N v))

end ChainLaw.World
