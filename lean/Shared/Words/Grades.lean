import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Shared.Words.Lattices

/-!
# Grades: the numbers `h` and `m`, the three cases, and tables of grades

What is asked of a table of grades is `IsGTable`.  A grade is `Ortho.IsGrade` of `Shared/Words/Lattices.lean`.
This file holds definitions only.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- **A line** is the join of two different points. -/
def IsLine (l : L) : Prop := ∃ x y : Point L, x ≠ y ∧ l = x.1 ⊔ y.1

/-- **A projectivity** from the line `l` to the line `m`: a composition of perspectivities.  The perspectivity
    with centre `c`, a point on neither line, takes a point `x` of `l` to the point `(x ∨ c) ∧ m` of `m`. -/
inductive IsProjectivity : L → L → (L → L) → Prop
  | persp {l m : L} (c : Point L) : IsLine l → IsLine m → ¬ c.1 ≤ l → ¬ c.1 ≤ m → IsProjectivity l m fun x =>
    (x ⊔ c.1) ⊓ m
  | comp {l m n : L} {f f' : L → L} : IsProjectivity l m f → IsProjectivity m n f' → IsProjectivity l n fun x =>
    f' (f x)

namespace Ortho

variable (O : Ortho L) (g : Point L → L → ℝ)

/-- `h(a, l) = inf max{g(a, y), g(a, y')}` over the points `y` of `l`, with the partner
    `y' = l ∧ y^⊥` of `y` on `l`.  Only readings from `a` enter. -/
def hRow (a : Point L) (l : L) : ℝ :=
  ⨅ y : {y : Point L // y.1 ≤ l}, max (g a y.1.1) (g a (l ⊓ O.perp y.1.1))

/-- `m(a, b) = inf max{g(x, a), g(x, b)}` over the points `x` of the line `a ∨ b` -/
def mPair (_ : Ortho L) (g : Point L → L → ℝ) (a b : Point L) : ℝ :=
  ⨅ x : {x : Point L // x.1 ≤ a.1 ⊔ b.1}, max (g x.1 a.1) (g x.1 b.1)

/-- **The case of the maximum** -/
structure CaseM : Prop where
  h : ∀ a l, IsLine l → a.1 ≤ l → O.hRow g a l = 1
  m : ∀ a b : Point L, a.1 ≤ O.perp b.1 → O.mPair g a b = 1
  max : ∀ x P Q, P ≤ O.perp Q → g x (P ⊔ Q) = max (g x P) (g x Q)

/-- **The case of the sum**, with the exponent `α` -/
structure CaseA (α : ℝ) : Prop where
  pos : 0 < α
  h : ∀ a l, IsLine l → a.1 ≤ l → O.hRow g a l = 2 ^ (-1 / α)
  m : ∀ a b : Point L, a.1 ≤ O.perp b.1 → O.mPair g a b = 2 ^ (-1 / α)
  sum : ∀ x P Q, P ≤ O.perp Q → g x (P ⊔ Q) ^ α = g x P ^ α + g x Q ^ α
  strict : ∀ x P, g x P = 1 → x.1 ≤ P

/-- **The case in which readings vanish** -/
structure CaseV : Prop where
  h : ∀ a l, IsLine l → a.1 ≤ l → O.hRow g a l = 0
  m : ∀ a b : Point L, a.1 ≤ O.perp b.1 → O.mPair g a b = 0

end Ortho

end ChainLaw

/-! ### Tables of grades -/

section

namespace ChainLaw

/-- **A table of grades**: numbers in `[0, 1]` with `g(x, x) > 0`, zeros that are symmetric, a connected
    graph of the pairs that are not orthogonal, three mutually orthogonal elements, and the condition
    (R): for `x ≠ a` there is `z ⊥ a` with `g(x, z) > 0` and `g(x, y) = g(x, z) g(z, y)` for all
    `y ⊥ a`. -/
structure IsGTable {X : Type*} (g : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ g x y
  le_one : ∀ x y, g x y ≤ 1
  self_pos : ∀ x, 0 < g x x
  symm0 : ∀ x y, g x y = 0 → g y x = 0
  conn : ∀ x y, Relation.ReflTransGen (fun x y => g x y ≠ 0) x y
  three : ∃ a b c, g a b = 0 ∧ g a c = 0 ∧ g b c = 0
  single : ∀ x a, x ≠ a → ∃ z, g z a = 0 ∧ 0 < g x z ∧ ∀ y, g y a = 0 → g x y = g x z * g z y

end ChainLaw

end
