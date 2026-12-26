import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Answers.Premises

/-!
# The world of a table of pairs

For `Answers.pairs_are_arbitrary`: a table of pairs, and the world whose states are the answers.  This file holds
definitions, and what they need.
-/

set_option autoImplicit false

namespace ChainLaw

/-- A table of pairs: a map `y ↦ y*` without fixed points, and numbers `p(x, y) ≥ 0` that are
    arbitrary but for `p(x, y) + p(x, y*) = 1`, and `p(x, y) = 1` exactly for `x = y`. -/
structure Pairs (X : Type*) where
  star : X → X
  star_star : ∀ y, star (star y) = y
  star_ne : ∀ y, star y ≠ y
  p : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ p x y
  sum : ∀ x y, p x y + p x (star y) = 1
  one_iff : ∀ x y, p x y = 1 ↔ x = y

namespace Pairs

variable {X : Type*} (D : Pairs X)

/-- The product of the numbers along a sequence, `p(x, y₁) p(y₁, y₂) ⋯`. -/
def walk : X → List X → ℝ
  | _, [] => 1
  | x, y :: w => D.p x y * walk y w

/-- Where a sequence ends. -/
def stop : X → List X → X
  | x, [] => x
  | _, y :: w => stop y w

theorem le_one (x y : X) : D.p x y ≤ 1 := by
  have := D.sum x y; have := D.nonneg x (D.star y); linarith

theorem zero_iff (x y : X) : D.p x y = 0 ↔ y = D.star x := by
  have h := D.sum x y
  constructor
  · intro k
    have := (D.one_iff x (D.star y)).1 (by linarith)
    rw [this, D.star_star]
  · rintro rfl
    have := (D.one_iff x (D.star (D.star x))).2 (D.star_star x).symm
    linarith

theorem walk_nonneg (x : X) (w : List X) : 0 ≤ D.walk x w := by
  induction w generalizing x with
  | nil => exact zero_le_one
  | cons y w ih => exact mul_nonneg (D.nonneg x y) (ih y)

theorem walk_le_one (x : X) (w : List X) : D.walk x w ≤ 1 := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons y w ih => exact mul_le_one₀ (D.le_one x y) (D.walk_nonneg y w) (ih y)

theorem walk_append (x : X) (w v : List X) :
    D.walk x (w ++ v) = D.walk x w * D.walk (stop x w) v := by
  induction w generalizing x with
  | nil => exact (one_mul _).symm
  | cons y w ih =>
    show D.p x y * D.walk y (w ++ v) = D.p x y * D.walk y w * _
    rw [ih, mul_assoc]; rfl

/-- **The world of a table of pairs**: the states are the answers. -/
def world (e : X) : World X where
  no := D.star
  no_no := D.star_star
  no_ne := D.star_ne
  P := D.walk e
  nonneg := D.walk_nonneg e
  le_one := D.walk_le_one e
  nil := rfl
  split w Q := by
    rw [D.walk_append, D.walk_append]
    show _ * (D.p _ Q * 1) + _ * (D.p _ (D.star Q) * 1) = _
    rw [mul_one, mul_one, ← mul_add, D.sum, mul_one]
  again w Q := by
    rw [D.walk_append]
    show _ * (D.p _ Q * (D.p Q (D.star Q) * 1)) = _
    rw [(D.zero_iff Q (D.star Q)).2 rfl]; ring

end Pairs

end ChainLaw
