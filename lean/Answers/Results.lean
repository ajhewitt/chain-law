import Mathlib.Analysis.InnerProductSpace.Adjoint
import Answers.Premises

/-!
# Answers: the results

* `hilbert_space`: the two premises hold **if and only if** the answers are projections of a complex Hilbert space of
  dimension at least three, the probabilities are those of the Born rule, and the rays that sequences of answers reach
  are dense and have answers of their own (`Rep`).
* `unique`: there is only one such system, up to a unitary or antiunitary map.
* `born_luders`: the states are rays, with the probabilities of Born and the change of state of Lüders.

This file imports `Answers/Premises.lean` and Mathlib, and nothing else.  So nothing else goes in.  It holds
statements: `Answers/Proofs.lean` has a proof for each, and prints the axioms on which it rests.  More results are in
`Answers/Further.lean`, and `Answers/Limits.lean` shows why each premise is there.
-/

set_option autoImplicit false

namespace ChainLaw.World

variable {𝕜 : Type*} [RCLike 𝕜]
variable {A : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- What the projections of a sequence leave of a vector: `Q̂ₙ ⋯ Q̂₁ v`. -/
def apply (Qh : A → H →L[𝕜] H) : List A → H → H
  | [], v => v
  | Q :: w, v => apply Qh w (Qh Q v)

/-- The answers are orthogonal projections `Qh Q` of `H` with `Q̂' = 1 - Q̂`, `e` is a unit vector,
    and (i) `P(Q₁⋯Qₙ) = ‖Q̂ₙ⋯Q̂₁ e‖²` for every sequence; (ii) the rays of the vectors
    `Q̂ₙ⋯Q̂₁ e ≠ 0` are dense among the rays of `H`, and for each of them the projection on it
    belongs to an answer. -/
structure Rep [CompleteSpace H] (W : World A) (e : H) (Qh : A → H →L[𝕜] H) : Prop where
  unit : ‖e‖ = 1
  proj : ∀ Q, IsStarProjection (Qh Q)
  no : ∀ Q, Qh (W.no Q) = 1 - Qh Q
  born : ∀ w, W.P w = ‖apply Qh w e‖ ^ 2
  dense : Dense {v : H | ∃ (w : List A) (z : 𝕜), v = z • apply Qh w e}
  ray : ∀ w, apply Qh w e ≠ 0 →
    ∃ Q, Qh Q = (Submodule.span 𝕜 {apply Qh w e}).starProjection

end ChainLaw.World

universe u

namespace Answers

open ChainLaw ChainLaw.World

/-- **The two premises are quantum kinematics.**  The premises (1) and (2) hold if and only if there are a
    complex Hilbert space `H` of dimension at least three, a unit vector `e` and for every answer `Q` a
    projection `Q̂`, with `Q̂′ = 1 - Q̂`, such that (i) `P(Q₁⋯Qₙ) = ‖Q̂ₙ⋯Q̂₁ e‖²`, and (ii) the rays of the
    vectors `Q̂ₙ⋯Q̂₁ e ≠ 0` are dense, and for each of them the projection on it belongs to an answer.  (`Rep`
    holds all of this but the dimension.) -/
def hilbert_space : Prop := ∀ (A : Type u) (W : World A), (∃ ans, W.Premise1 ans ∧ W.Premise2 ans) ↔
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (e : H) (Qh : A → H →L[ℂ] H), Rep W e Qh ∧ 3 ≤ Module.rank ℂ H

/-- **The space is unique.**  Two such systems for the same probabilities differ by a unitary or an antiunitary
    map.  The dimension does not matter here. -/
def unique : Prop := ∀ (A : Type u) (W : World A)
  (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (H₁ : Type u) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  (e : H) (e₁ : H₁) (Qh : A → H →L[ℂ] H) (Qh₁ : A → H₁ →L[ℂ] H₁), Rep W e Qh → Rep W e₁ Qh₁ →
    (∃ U : H ≃ₗᵢ[ℂ] H₁, U e = e₁ ∧ ∀ Q v, Qh₁ Q (U v) = U (Qh Q v)) ∨
      (∃ U : H ≃ₗᵢ⋆[ℂ] H₁, U e = e₁ ∧ ∀ Q v, Qh₁ Q (U v) = U (Qh Q v))

/-- **The rules of Born and Lüders.**  The states are rays: they have unit vectors `ψ x`, on different rays for
    different states.  In the state `x` a sequence has the probability `‖Q̂ₙ⋯Q̂₁ ψ x‖²`, and it leads to the
    state on whose ray `Q̂ₙ⋯Q̂₁ ψ x` is. -/
def born_luders : Prop := ∀ (A : Type u) (W : World A) (H : Type u) [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (e : H) (Qh : A → H →L[ℂ] H), Rep W e Qh →
    ∃ ψ : W.State → H, (∀ x, ‖ψ x‖ = 1) ∧ (∀ x L, x.prob L = ‖apply Qh L (ψ x)‖ ^ 2) ∧
      (∀ x L s, Leads x L s ↔ ∃ z : ℂ, z ≠ 0 ∧ apply Qh L (ψ x) = z • ψ s) ∧
      ∀ x y, (∃ z : ℂ, ψ y = z • ψ x) → y = x

end Answers
