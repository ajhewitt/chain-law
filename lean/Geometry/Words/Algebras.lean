import Geometry.Premises
import Geometry.Proofs.Planes.OctModel
import Geometry.Proofs.Spaces.HermMatrix

/-!
# The algebras of the list, complementary filters, and cones

The setting of `Geometry.postulate_from_tests`, `Geometry.algebras`, `Geometry.algebras_occur`, `Geometry.symmetric_or_pure`,
`Geometry.complementary_filters` and `Geometry.every_body`.  This file holds definitions only.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion RightActions

namespace ChainLaw

universe w

namespace StateSpace.Tests

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}

/-- **No part with two exclusive states only**: for two different pure states `x` and `y` that do not exclude each other there is
    a third one that excludes both, and that is not separate from them, since some pure state excludes neither it nor `x`. -/
def NoTwo (T : M.Tests) : Prop := ∀ x ∈ M.pure, ∀ y ∈ M.pure, x ≠ y → T.test x y ≠ 0 →
  ∃ z ∈ M.pure, T.test x z = 0 ∧ T.test y z = 0 ∧ ∃ w ∈ M.pure, T.test x w ≠ 0 ∧ T.test z w ≠ 0

/-- **The states are the density matrices** of size `n` over `K`.  The test for a pure state `x` is `ρ ↦ Re tr(ρ x)`, and what
    its no leaves of `ρ` is `(1 - x) ρ (1 - x)`. -/
structure IsMatrices (T : M.Tests) {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {n : ℕ}
    (Θ : W ≃ₗ[ℝ] HermMat K (Fin n)) : Prop where
  states : Θ '' M.states = {ρ | Psd ρ ∧ htr ρ = 1}
  test : ∀ x ∈ M.pure, ∀ w, T.test x w = inn (Θ w) (Θ x)
  no : ∀ x ∈ M.pure, ∀ w, (Θ (T.no x w)).1 = (1 - (Θ x).1) * (Θ w).1 * (1 - (Θ x).1)

/-- **The states are those of `H₃(𝕆)`**: the `ρ` of trace one with `tr(ρ ∘ x) ≥ 0` for every point `x` of the octonion plane.
    The test for a pure state `x` is `ρ ↦ tr(ρ ∘ x)`, and what its no leaves of `ρ` is `2 y ∘ (y ∘ ρ) - y ∘ ρ` with
    `y = 1 - x`. -/
structure IsOctonions (T : M.Tests) (Θ : W ≃ₗ[ℝ] HO) : Prop where
  states : ∀ w, w ∈ M.states ↔ (∀ x : OPt, 0 ≤ ⟪Θ w, EO x.1⟫_ℝ) ∧ ⟪Θ w, EO ⊤⟫_ℝ = 1
  test : ∀ x ∈ M.pure, ∀ w, T.test x w = ⟪Θ w, Θ x⟫_ℝ
  no : ∀ x ∈ M.pure, ∀ w, Θ (T.no x w) = (2 : ℝ) • jo (EO ⊤ - Θ x) (jo (EO ⊤ - Θ x) (Θ w)) - jo (EO ⊤ - Θ x) (Θ w)

end StateSpace.Tests

/-- **The tests of a model of the postulate**: the test for a pure state is the proposition of its atom, and what its no leaves is
    the filter of the complement. -/
def PostulateOn.Gives {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L]
    {O : Ortho L} (A : Postulate M O) (T : M.Tests) : Prop :=
  ∀ x ∈ M.pure, ∃ p : Point L, A.st p = x ∧ (∀ w, A.eff p.1 w = T.test x w) ∧ ∀ w, A.Φ (O.perp p.1) w = T.no x w

namespace StateSpace

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Complementary filters.**  `P` and `Q` are positive projections that do not raise the intensity, and one stops exactly what
    the other lets pass as it is: for the vectors of the cone, and for the forms `b` that are not negative on it. -/
structure IsComplementary (M : StateSpace W) (P Q : W →ₗ[ℝ] W) : Prop where
  left_twice : ∀ v, P (P v) = P v
  right_twice : ∀ v, Q (Q v) = Q v
  left : M.IsOperation P
  right : M.IsOperation Q
  vectors : ∀ v ∈ M.cone, (P v = 0 ↔ Q v = v) ∧ (Q v = 0 ↔ P v = v)
  forms : ∀ b : W →L[ℝ] ℝ, (∀ v ∈ M.cone, 0 ≤ b v) →
    ((∀ v, b (P v) = 0) ↔ ∀ v, b (Q v) = b v) ∧ ((∀ v, b (Q v) = 0) ↔ ∀ v, b (P v) = b v)

end StateSpace

/-- **A cone with a weight**: a closed convex cone that spans the space, and a linear form that is positive on it.  The points
    of weight one form a convex body, and every compact convex set of finite dimension is of this kind. -/
structure WeightedCone (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  cone : Set V
  closed : IsClosed cone
  zero_mem : (0 : V) ∈ cone
  add_mem : ∀ v ∈ cone, ∀ w ∈ cone, v + w ∈ cone
  smul_mem : ∀ r : ℝ, 0 ≤ r → ∀ v ∈ cone, r • v ∈ cone
  span : Submodule.span ℝ cone = ⊤
  u : V →ₗ[ℝ] ℝ
  pos : ∀ v ∈ cone, v ≠ 0 → 0 < u v

end ChainLaw
