import Shared.Words.Lattices
import Shared.Words.Octonions

/-!
# Orthocomplemented projective planes

A projective plane is
regarded as the lattice of its subspaces: `0`, the points, the lines and `1`.  This file holds
definitions only.
-/

set_option autoImplicit false

open scoped Quaternion InnerProductSpace

namespace ChainLaw

/-- **An orthocomplemented projective plane**: every element is `0`, a point (atom), a line (coatom) or
    `1`; the join of two different points is a line, two different lines meet in a point, and there are
    four points no three of which lie on a line. -/
structure Ortho.IsPlane {L : Type*} [Lattice L] [BoundedOrder L] (O : Ortho L) : Prop where
  rank : ∀ P : L, P = ⊥ ∨ IsAtom P ∨ IsCoatom P ∨ P = ⊤
  join : ∀ x y : L, IsAtom x → IsAtom y → x ≠ y → IsCoatom (x ⊔ y)
  meet : ∀ l m : L, IsCoatom l → IsCoatom m → l ≠ m → IsAtom (l ⊓ m)
  quad : ∃ a b c d : L, IsAtom a ∧ IsAtom b ∧ IsAtom c ∧ IsAtom d ∧ a ≠ b ∧
    ¬ c ≤ a ⊔ b ∧ ¬ d ≤ a ⊔ b ∧ ¬ d ≤ a ⊔ c ∧ ¬ d ≤ b ⊔ c

/-- The points of such a plane, with their orthogonality.  Two different points are orthogonal to
    exactly one point, the pole of the line through them, and there are four points no three of which
    lie on a line. -/
structure PointPlane (X : Type*) where
  orth : X → X → Prop
  symm : ∀ {x y}, orth x y → orth y x
  irrefl : ∀ x, ¬ orth x x
  /-- the pole of the line through `x` and `y`, for `x ≠ y` -/
  pole : X → X → X
  left : ∀ {x y}, x ≠ y → orth (pole x y) x
  right : ∀ {x y}, x ≠ y → orth (pole x y) y
  unique : ∀ {x y z}, x ≠ y → orth z x → orth z y → z = pole x y
  quad : ∃ a b c d, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    ¬ orth c (pole a b) ∧ ¬ orth d (pole a b) ∧ ¬ orth d (pole a c) ∧ ¬ orth d (pole b c)

/-- The elements of the plane with given points: `0`, the points, the lines, and `1`.  A line is given
    by its pole: `ln y` is the line `y^⊥`. -/
inductive PointPlane.Lat {X : Type*} (G : PointPlane X) : Type _
  | bot : G.Lat
  | pt (x : X) : G.Lat
  | ln (y : X) : G.Lat
  | top : G.Lat

/-- **A Hermitian 3×3 matrix over the octonions**, as an element of `H₃(𝕆)` -/
structure H3O where
  x : Fin 3 → Fin 3 → Oct
  herm : ∀ i j, x j i = Oct.conj (x i j)

/-- the Jordan product `X ∘ Y = (XY + YX)/2`, entry by entry -/
noncomputable def H3O.jordan (X Y : H3O) (i j : Fin 3) : Oct :=
  (1 / 2 : ℝ) • ((∑ k, Oct.mul (X.x i k) (Y.x k j)) + ∑ k, Oct.mul (Y.x i k) (X.x k j))

/-- the trace of `X ∘ Y`, which is the real number `∑ ⟨xᵢⱼ, yᵢⱼ⟩` -/
noncomputable def H3O.tr (X Y : H3O) : ℝ := ∑ i, ∑ j, ⟪X.x i j, Y.x i j⟫_ℝ

end ChainLaw
