import Answers.Words.Notions
import Shared.Words.Octonions
import Shared.Words.RightMul

/-!
# The four cases that Premise (1) leaves

The worlds of the real, complex and quaternionic Hilbert spaces of dimension at least three, and of the octonion
plane.  This file holds definitions only.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The answers are projections `Qh Q` of the space `H` over `K` with `Q̂' = 1 - Q̂`, `e` is a unit
    vector, `P(Q₁⋯Qₙ) = ‖Q̂ₙ⋯Q̂₁ e‖²` for every sequence, the rays of the vectors `Q̂ₙ⋯Q̂₁ e ≠ 0`
    are dense, and for each of them the projection on it belongs to an answer. -/
structure World.RightRep [CompleteSpace H] {A : Type*} (W : World A) (R : RightMul K H) (e : H)
    (Qh : A → H →L[ℝ] H) : Prop where
  unit : ‖e‖ = 1
  proj : ∀ Q, IsStarProjection (Qh Q)
  lin : ∀ Q q v, Qh Q (R.rt q v) = R.rt q (Qh Q v)
  no : ∀ Q, Qh (W.no Q) = 1 - Qh Q
  born : ∀ w, W.P w = ‖World.apply Qh w e‖ ^ 2
  dense : Dense {v : H | ∃ (w : List A) (q : K), v = R.rt q (World.apply Qh w e)}
  ray : ∀ w, World.apply Qh w e ≠ 0 →
    ∃ Q, ∀ v, Qh Q v = v ↔ ∃ q, v = R.rt q (World.apply Qh w e)

/-- **The states are a dense subplane of the octonion plane.**  They are points of `𝕆P²` with the
    standard transition probabilities.  A line of the plane is the set of the points that exclude a
    given one, its polar.  So the subplane is closed under joins, meets and orthogonality if for any
    two states there is one that excludes both: its polar is the line through them, and it is the
    point where their polars meet.  Every answer is trivial, a point, or a line. -/
structure World.OctonionRep {A : Type*} (W : World A) (ans : W.State → A) (Φ : W.State → OP2) :
    Prop where
  born : ∀ x y, x.prob [ans y] = (Φ x).p (Φ y)
  dense : DenseRange Φ
  join : ∀ x y, x ≠ y → ∃ z, World.Excludes ans z x ∧ World.Excludes ans z y
  answers : ∀ Q, W.Trivial Q ∨ (∃ y, ∀ x : W.State, x.prob [Q] = x.prob [ans y]) ∨
    ∃ y, ∀ x : W.State, x.prob [Q] = x.prob [W.no (ans y)]

end ChainLaw

section

universe u

open scoped Quaternion

namespace ChainLaw.World

variable {A : Type u} (W : World A)

/-- The answers are projections of a real Hilbert space of dimension at least three. -/
def IsReal : Prop := ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
  (_ : CompleteSpace H) (e : H) (Qh : A → H →L[ℝ] H), Rep W e Qh ∧ 3 ≤ Module.rank ℝ H

/-- The answers are projections of a complex Hilbert space of dimension at least three. -/
def IsComplex : Prop := ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
  (_ : CompleteSpace H) (e : H) (Qh : A → H →L[ℂ] H), Rep W e Qh ∧ 3 ≤ Module.rank ℂ H

/-- The answers are projections of a Hilbert space over `ℍ` of dimension at least three. -/
def IsQuaternionic : Prop := ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H)
  (_ : CompleteSpace H) (R : RightMul ℍ H) (e : H) (Qh : A → H →L[ℝ] H),
    RightRep W R e Qh ∧ R.Three

/-- The states are the points of a dense subplane of the octonion plane. -/
def IsOctonionic (ans : W.State → A) : Prop := ∃ Φ, W.OctonionRep ans Φ

/-- The states come in pairs: every state `y` excludes exactly one state `z`, and
    `p(x, y) + p(x, z) = 1` for all `x`. -/
def InPairs (ans : W.State → A) : Prop := ∀ y : W.State, ∃ z : W.State,
  (∀ x, Excludes ans y x ↔ x = z) ∧ ∀ x : W.State, x.prob [ans y] + x.prob [ans z] = 1

end ChainLaw.World

end
