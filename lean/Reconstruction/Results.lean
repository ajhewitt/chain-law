import Mathlib.Analysis.InnerProductSpace.Adjoint
import Reconstruction.Premises

/-!
# The reconstruction: what comes out

* `space`: the premises hold **if and only if** the answers are projections of a complex Hilbert space of dimension at least three,
  and the more plausible sequence is the one with the greater Born probability (`Kinematics`).  So a further answer never makes a
  sequence more plausible: this need not be assumed.
* `born`: these probabilities are the only ones that a ranking has.
* `states`: the states are rays, and an answer changes the state as in the rule of Lüders.
* `unique`: there is only one such space, up to a unitary or antiunitary map.
* `occurs`: every complex Hilbert space of dimension at least three comes out in this way, with all its projections.

This file imports `Reconstruction/Premises.lean` and Mathlib, and nothing else.  So nothing else goes in.  It holds statements:
`Reconstruction/Proofs.lean` has a proof for each, and prints the axioms on which it rests.  That no clause of the premises can be left
out is in `Reconstruction/Limits.lean`.
-/

set_option autoImplicit false

universe u

namespace ChainLaw.Plausibility

variable {A : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- What the projections of a sequence leave of a vector: `Q̂ₙ ⋯ Q̂₁ v`. -/
def apply (Qh : A → H →L[ℂ] H) : List A → H → H
  | [], v => v
  | Q :: w, v => apply Qh w (Qh Q v)

/-- **Quantum kinematics.**  The answers are projections `Qh Q` of a complex Hilbert space of dimension at least three, with
    `Q̂' = 1 - Q̂`, and `e` is a unit vector.  Of two sequences the one with the greater `‖Q̂ₙ⋯Q̂₁ e‖²` is the more plausible
    (`born`).  The rays of the vectors `Q̂ₙ⋯Q̂₁ e ≠ 0` are dense, and for each of them the projection on it belongs to an answer. -/
structure Kinematics [CompleteSpace H] (R : Plausibility A) (e : H) (Qh : A → H →L[ℂ] H) : Prop where
  three : 3 ≤ Module.rank ℂ H
  unit : ‖e‖ = 1
  proj : ∀ Q, IsStarProjection (Qh Q)
  no : ∀ Q, Qh (R.no Q) = 1 - Qh Q
  born : ∀ w v, R.ge w v ↔ ‖apply Qh v e‖ ^ 2 ≤ ‖apply Qh w e‖ ^ 2
  dense : Dense {v : H | ∃ (w : List A) (z : ℂ), v = z • apply Qh w e}
  ray : ∀ w, apply Qh w e ≠ 0 → ∃ Q, Qh Q = (Submodule.span ℂ {apply Qh w e}).starProjection

/-- **Probabilities for a ranking**: the more plausible sequence has the greater number, the empty sequence has the number one, and
    the numbers of an answer and of its no add up. -/
structure Probabilities (R : Plausibility A) (P : List A → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ P w
  nil : P [] = 1
  split : ∀ w Q, P (w ++ [Q]) + P (w ++ [R.no Q]) = P w
  order : ∀ w v, R.ge w v ↔ P v ≤ P w

end ChainLaw.Plausibility

namespace Reconstruction

open ChainLaw ChainLaw.Plausibility

/-- **The premises are quantum kinematics.** -/
def space : Prop := ∀ (A : Type u) (R : Plausibility A), (R.Ranks ∧ R.AddsUp ∧ ∃ ans, Asks ans ∧ R.Premise1 ans ∧ R.Premise2 ans) ↔
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (e : H) (Qh : A → H →L[ℂ] H),
    R.Kinematics e Qh

/-- **The rule of Born.**  A ranking has one and only one assignment of probabilities, `P(Q₁⋯Qₙ) = ‖Q̂ₙ⋯Q̂₁ e‖²`. -/
def born : Prop := ∀ (A : Type u) (R : Plausibility A) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (e : H) (Qh : A → H →L[ℂ] H), R.Kinematics e Qh → ∀ P : List A → ℝ, R.Probabilities P ↔ ∀ w, P w = ‖apply Qh w e‖ ^ 2

/-- **States are rays, and answers change them as in the rule of Lüders.**  The states have unit vectors `ψ x`, on different rays
    for different states.  In the state `x` the sequences are ranked by `‖Q̂ₙ⋯Q̂₁ ψ x‖²`, and a sequence leads `x` to the state on
    whose ray `Q̂ₙ⋯Q̂₁ ψ x` is. -/
def states : Prop := ∀ (A : Type u) (R : Plausibility A) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (e : H) (Qh : A → H →L[ℂ] H), R.Kinematics e Qh → ∃ ψ : R.State → H, (∀ x, ‖ψ x‖ = 1) ∧ (∀ x y, (∃ z : ℂ, ψ y = z • ψ x) → y = x) ∧
    (∀ x v v', x.1 v v' ↔ ‖apply Qh v' (ψ x)‖ ^ 2 ≤ ‖apply Qh v (ψ x)‖ ^ 2) ∧
      ∀ x v y, Leads x v y ↔ ∃ z : ℂ, z ≠ 0 ∧ apply Qh v (ψ x) = z • ψ y

/-- **The space is unique**, up to a unitary or an antiunitary map. -/
def unique : Prop := ∀ (A : Type u) (R : Plausibility A)
  (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (H₁ : Type u) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  (e : H) (e₁ : H₁) (Qh : A → H →L[ℂ] H) (Qh₁ : A → H₁ →L[ℂ] H₁), R.Kinematics e Qh → R.Kinematics e₁ Qh₁ →
    (∃ U : H ≃ₗᵢ[ℂ] H₁, U e = e₁ ∧ ∀ Q v, Qh₁ Q (U v) = U (Qh Q v)) ∨
      (∃ U : H ≃ₗᵢ⋆[ℂ] H₁, U e = e₁ ∧ ∀ Q v, Qh₁ Q (U v) = U (Qh Q v))

/-- **Every space occurs**: for a unit vector `e` of a complex Hilbert space of dimension at least three there is a ranking with these
    kinematics, in which every projection belongs to an answer.  So the premises can hold. -/
def occurs : Prop := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (e : H), ‖e‖ = 1 →
  3 ≤ Module.rank ℂ H → ∃ (A : Type u) (R : Plausibility A) (Qh : A → H →L[ℂ] H), R.Kinematics e Qh ∧
    ∀ P : H →L[ℂ] H, IsStarProjection P → ∃ Q, Qh Q = P

end Reconstruction
