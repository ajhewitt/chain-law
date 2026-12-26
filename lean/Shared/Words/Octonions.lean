import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Quaternion

/-!
# Products in which lengths multiply, the octonions and their plane

A real inner product space with a bilinear product that has a unit and multiplies lengths, the octonions as pairs
of quaternions, and the octonion plane as the idempotents of trace one among the Hermitian 3×3 matrices.  This file
holds definitions only.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion

namespace ChainLaw

/-- A product on a real inner product space, with a unit, in which lengths multiply.  It need be
    neither commutative nor associative, and the space may have any dimension. -/
structure LengthMul (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℝ K] where
  mul : K →ₗ[ℝ] K →ₗ[ℝ] K
  one : K
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  norm_one : ‖one‖ = 1
  norm_mul : ∀ x y, ‖mul x y‖ = ‖x‖ * ‖y‖

/-- The octonions: pairs of quaternions, with `|(a, b)|² = |a|² + |b|²`. -/
abbrev Oct : Type := WithLp 2 (ℍ × ℍ)

/-- The octonion `(a, b)`. -/
def Oct.mk (a b : ℍ) : Oct := WithLp.toLp 2 (a, b)

/-- The product of Cayley and Dickson, `(a, b)(c, d) = (ac - d̄b, da + bc̄)`. -/
def Oct.mul (x y : Oct) : Oct :=
  Oct.mk (x.fst * y.fst - star y.snd * x.snd) (y.snd * x.fst + x.snd * star y.fst)

/-- The conjugate `(ā, -b)`. -/
def Oct.conj (x : Oct) : Oct := Oct.mk (star x.fst) (-x.snd)

/-- **A point of the octonion plane `𝕆P²`**: a Hermitian 3×3 matrix `X` over the octonions with
    `X² = X` and trace one. -/
structure OP2 where
  x : Fin 3 → Fin 3 → Oct
  herm : ∀ i j, x j i = Oct.conj (x i j)
  idem : ∀ i j, ∑ k, Oct.mul (x i k) (x k j) = x i j
  trace : ∑ i, x i i = Oct.mk 1 0

/-- **The standard transition probability** `tr (X ∘ Y)`, the sum of the products of the entries. -/
def OP2.p (X Y : OP2) : ℝ := ∑ i, ∑ j, ⟪X.x i j, Y.x i j⟫_ℝ

/-- The topology of the octonion plane is that of the entries. -/
instance : TopologicalSpace OP2 := TopologicalSpace.induced OP2.x inferInstance

end ChainLaw
