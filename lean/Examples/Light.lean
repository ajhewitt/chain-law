import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.NumberTheory.Real.Irrational
import Rankings.Results
import Shared.Space.Standard

/-!
# Examples: polarized light, and a particle in a box

Three polarizers, the question whether a particle is in a box, and a round trip of polarized light, on `ℂ²` and `ℂ³`
with the standard form.  These are the numbers in the examples on the page of the repository.  `Examples/Proofs.lean`
has the proofs.
-/

set_option autoImplicit false

open scoped RightActions

namespace Examples

open ChainLaw ChainLaw.Excl ChainLaw.Herm

/-- **The three filters.**  With `v = (1, 0)`, `h = (0, 1)` and `d = (1, 1)`: no photon that passed `v` passes
    `h`; with `d` in between, half of them say yes to `d`, half of these go on to say yes to `h`, and a quarter
    comes through. -/
def filters : Prop := ∃ (v0 : (![1, 0] : Fin 2 → ℂ) ≠ 0) (h0 : (![0, 1] : Fin 2 → ℂ) ≠ 0)
    (d0 : (![1, 1] : Fin 2 → ℂ) ≠ 0),
  (std ℂ (Fin 2)).pr (line ℂ _ v0) (line ℂ _ h0) = 0 ∧ (std ℂ (Fin 2)).pr (line ℂ _ v0) (line ℂ _ d0) = 1 / 2 ∧
    (std ℂ (Fin 2)).pr (line ℂ _ d0) (line ℂ _ h0) = 1 / 2 ∧
  (std ℂ (Fin 2)).pr (line ℂ _ v0) (line ℂ _ d0) * (std ℂ (Fin 2)).pr (line ℂ _ d0) (line ℂ _ h0) = 1 / 4

/-- **The box.**  Let `ψ = (1, 1, 1)`, the equal superposition of the left half of the box, the right half and
    outside.  After a yes to "in the box?", which has the probability `2/3`, the state is `b = (1, 1, 0)`, and
    after a no, with the probability `1/3`, it is `o = (0, 0, 1)`.  For the left half `l = (1, 0, 0)` it makes
    no difference to ask about the box beforehand: `2/3 · 1/2 = 1/3`, and `b` is implied between `ψ` and `l`.
    For `s = (1, 0, 1)` it does: at once the probability is `2/3`, and with the question about the box
    beforehand it is `2/3 · 1/4 + 1/3 · 1/2 = 1/3`; `b` is not implied between `ψ` and `s`. -/
def box : Prop := ∃ (p0 : (![1, 1, 1] : Fin 3 → ℂ) ≠ 0) (b0 : (![1, 1, 0] : Fin 3 → ℂ) ≠ 0)
    (o0 : (![0, 0, 1] : Fin 3 → ℂ) ≠ 0) (l0 : (![1, 0, 0] : Fin 3 → ℂ) ≠ 0) (s0 : (![1, 0, 1] : Fin 3 → ℂ) ≠ 0),
  let p := (std ℂ (Fin 3)).pr
  p (line ℂ _ p0) (line ℂ _ b0) = 2 / 3 ∧ p (line ℂ _ p0) (line ℂ _ o0) = 1 / 3 ∧
  p (line ℂ _ p0) (line ℂ _ l0) = 1 / 3 ∧ p (line ℂ _ b0) (line ℂ _ l0) = 1 / 2 ∧
    (std ℂ (Fin 3)).excl.Implied (line ℂ _ p0) (line ℂ _ b0) (line ℂ _ l0) ∧
  p (line ℂ _ p0) (line ℂ _ s0) = 2 / 3 ∧ p (line ℂ _ b0) (line ℂ _ s0) = 1 / 4 ∧ p (line ℂ _ o0)
    (line ℂ _ s0) = 1 / 2 ∧
  p (line ℂ _ p0) (line ℂ _ b0) * p (line ℂ _ b0) (line ℂ _ s0) + p (line ℂ _ p0) (line ℂ _ o0) * p (line ℂ _ o0)
    (line ℂ _ s0) = 1 / 3 ∧
  ¬ (std ℂ (Fin 3)).excl.Implied (line ℂ _ p0) (line ℂ _ b0) (line ℂ _ s0)

/-- **The round trip.**  Light that is polarized along `v = (1, 0)` passes a polarizer for diagonal light,
    `d = (1, 1)`, then one for circular light, `c = (1, i)`, and then one for `v`.  Its amplitude is
    `(1 - i)/4`: an eighth of it is left, and the phase has shifted by `-π/4`.  With the diagonal and the
    circular polarizer exchanged the amplitude is `(1 + i)/4`, with the phase `π/4`. -/
def round_trip : Prop := ∃ (v0 : (![1, 0] : Fin 2 → ℂ) ≠ 0) (d0 : (![1, 1] : Fin 2 → ℂ) ≠ 0)
    (c0 : (![1, Complex.I] : Fin 2 → ℂ) ≠ 0) (vd : ¬ (std ℂ (Fin 2)).excl.perp (line ℂ _ v0) (line ℂ _ d0))
    (dc : ¬ (std ℂ (Fin 2)).excl.perp (line ℂ _ d0) (line ℂ _ c0))
      (cv : ¬ (std ℂ (Fin 2)).excl.perp (line ℂ _ c0) (line ℂ _ v0)),
  let U := (Seq.step vd).app ((Seq.step dc).app (Seq.step cv))
  (∀ r, Reps r → r (line ℂ _ v0) = ![1, 0] → (std ℂ (Fin 2)).amp r U = (1 - Complex.I) / 4 ∧
    (std ℂ (Fin 2)).amp r U.rev = (1 + Complex.I) / 4) ∧
  Complex.arg ((1 - Complex.I) / 4) = -(Real.pi / 4) ∧ Complex.arg ((1 + Complex.I) / 4) = Real.pi / 4 ∧
    (std ℂ (Fin 2)).pi U = 1 / 8 ∧ (std ℂ (Fin 2)).pi U.rev = 1 / 8

end Examples
