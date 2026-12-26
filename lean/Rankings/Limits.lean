import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Rankings.Proofs.Removed
import Rankings.Proofs.RulesFourAndSix
import Rankings.Proofs.TwoCopies

/-!
# Rankings: the limits

Why each rule is there: for each of the six rules an example in which it alone fails, and so for the conditions (X1)
and (X2) on the states.  With gaps two observers can differ, and in dimension two the rules leave other rankings.
These are statements, and `Rankings/Proofs.lean` has their proofs.
-/

set_option autoImplicit false

universe u v w

open scoped RightActions Quaternion

namespace Rankings

open ChainLaw ChainLaw.Excl ChainLaw.Herm

/-! ### The rules -/

/-- **(R1) is needed.**  The ranking of `ℂ⁴` by products of `3p² - 2p³` satisfies all rules but (R1). -/
def needed_R1 : Prop :=
  let R : C4.excl.Ranking (e1 ℂ) := Ranking.byProd fun x y => 3 * C4.pr x y ^ 2 - 2 * C4.pr x y ^ 3
  R.Total ∧ ¬ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6

/-- **(R2) is needed.**  If all sequences tie, all rules but (R2) hold. -/
def needed_R2 : Prop := let R : C4.excl.Ranking (e1 ℂ) := Ranking.all _
  R.Total ∧ R.R1 ∧ ¬ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6

/-- **(R3) is needed.**  The ranking of `ℂ⁴` by `π(U)`, and then by the end of `U`, satisfies all rules but
    (R3).  The order of the states is given by a one-to-one map `o` to a linear order. -/
def needed_R3 : Prop := ∀ {L : Type u} [LinearOrder L] (o : Point (Submodule ℂᵐᵒᵖ (Fin 4 → ℂ)) → L),
    Function.Injective o →
  let R : C4.excl.Ranking (e1 ℂ) := Ranking.byVal fun U => toLex (C4.pi U.2, o U.1)
  R.Total ∧ R.R1 ∧ R.R2 ∧ ¬ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6

/-- **(R4) is needed.**  The ranking of `ℚ(√2)⁴` by `σ₁(π(U)) + σ₂(π(U))` satisfies all rules but (R4). -/
def needed_R4 : Prop :=
  let R : Q4.excl.Ranking (e1 Q2) := Ranking.byVal fun U => Q2.sp (Q4.piF U.2) + Q2.sm (Q4.piF U.2)
  R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ ¬ R.R4 ∧ R.R5 ∧ R.R6

/-- **(R5) is needed.**  The ranking of `ℝ(t)⁴` by `π(U)` in the ordered field `ℝ(t)` satisfies all rules but
    (R5). -/
def needed_R5 : Prop :=
  let R : (stdO Rt (Fin 4)).excl.Ranking (e1 Rt) := Ranking.byVal fun U => (stdO Rt (Fin 4)).piF U.2
  R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ ¬ R.R5 ∧ R.R6

/-- **(R6) is needed.**  The ranking of `ℚ(√2)⁴` by `σ₁(π(U)) σ₂(π(U))` satisfies all rules but (R6). -/
def needed_R6 : Prop :=
  let R : Q4.excl.Ranking (e1 Q2) := Ranking.byVal fun U => Q2.sp (Q4.piF U.2) * Q2.sm (Q4.piF U.2)
  R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ ¬ R.R6

/-- **(R6) is needed even if there are no gaps.**  The ranking of `ℝ(t)⁴` by the integral of `log π(U)` over
    `[0, 1]` satisfies (R1)–(R5) and has no gaps, but (R6) fails. -/
def needed_R6_without_gaps : Prop :=
  let R : (stdO Rt (Fin 4)).excl.Ranking (e1 Rt) := Ranking.byVal fun U => ∫ t in (0 : ℝ)..1,
      Real.log (RatFunc.eval (RingHom.id ℝ) t ((stdO Rt (Fin 4)).piF U.2))
  R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.NoGaps ∧ ¬ R.R6

/-! ### The states -/

/-- **(X1) is needed.**  For two copies of the rays of `ℂ⁴`, every state of the one excluding every state of the
    other, (X2) and (X3) hold, (X1) fails, and the ranking by the Born weight satisfies the six rules. -/
def needed_X1 : Prop := (¬ ∀ x y, Nonempty (C4.excl.twice.Seq x y)) ∧
    (∀ {x z}, x ≠ z → ∃ w, C4.excl.twice.Leaves x z w) ∧
  (∃ a b c d, C4.excl.twice.perp a b ∧ C4.excl.twice.perp a c ∧ C4.excl.twice.perp a d ∧ C4.excl.twice.perp b c ∧
    C4.excl.twice.perp b d ∧ C4.excl.twice.perp c d) ∧
  let R : C4.excl.twice.Ranking (.inl (e1 ℂ)) := Ranking.byProd (twiceVal C4.pr)
  R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6

/-- **(X2) is needed.**  Without one ray `r` of `ℝ⁴`, (X1) and (X3) hold, (X2) fails, and the Born ranking at
    every state satisfies the six rules. -/
def needed_X2 : Prop := ∀ r : Point (Submodule ℝᵐᵒᵖ (Fin 4 → ℝ)),
    (∀ x y, Nonempty ((R4.excl.without r).Seq x y)) ∧
    (¬ ∀ {x z : {x // x ≠ r}}, x ≠ z → ∃ w, (R4.excl.without r).Leaves x z w) ∧
  (∃ a b c d, (R4.excl.without r).perp a b ∧ (R4.excl.without r).perp a c ∧ (R4.excl.without r).perp a d ∧
    (R4.excl.without r).perp b c ∧ (R4.excl.without r).perp b d ∧ (R4.excl.without r).perp c d) ∧
  ∀ a, let R : (R4.excl.without r).Ranking a := Ranking.byProd fun x y => R4.pr x.1 y.1; R.Total ∧ R.R1 ∧ R.R2 ∧
    R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6

/-- **With gaps two observers can differ**: both embeddings of `ℚ(√2)` in `ℝ` make the rays of `ℚ(√2)⁴` a set of
    states as in `hilbert_space`, with the same relation of exclusion, and both Born rankings satisfy the six
    rules at every state; but for `a = ⟨e₁⟩` and two states `x`, `y` one of them has
    `p(a, x) = 1/(4 + 2√2) < 1/2 = p(a, y)`, and the other `p(a, x) = 1/(4 - 2√2) > 1/2 = p(a, y)`. -/
def observers_differ : Prop := ∃ φ ψ : Point (Submodule Q2ᵐᵒᵖ (Fin 4 → Q2)) → (Fin 4 → ℝ), ∃ C C' H₀ H₀',
  Q4.excl.IsSpace (std ℝ (Fin 4)) C H₀ φ ∧ Q4.excl.IsSpace (std ℝ (Fin 4)) C' H₀' ψ ∧
  (∀ b,
  let R : Q4.excl.Ranking b := Ranking.byProd (bw (std ℝ (Fin 4)) φ); R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧
      R.R6) ∧
  (∀ b,
  let R : Q4.excl.Ranking b := Ranking.byProd (bw (std ℝ (Fin 4)) ψ); R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧
      R.R6) ∧
  ∃ x y, bw (std ℝ (Fin 4)) φ (e1 Q2) x = 1 / (4 + 2 * √2) ∧ bw (std ℝ (Fin 4)) φ (e1 Q2) y = 1 / 2 ∧
    bw (std ℝ (Fin 4)) ψ (e1 Q2) x = 1 / (4 - 2 * √2) ∧ bw (std ℝ (Fin 4)) ψ (e1 Q2) y = 1 / 2 ∧
    1 / (4 + 2 * √2) < 1 / 2 ∧ 1 / 2 < 1 / (4 - 2 * √2)

/-! ### Dimension two -/

/-- **Dimension two.**  In the span of two orthogonal vectors only `x` and `y` themselves are implied between
    `x` and `y`.  On `ℝ²` the ranking by products of `3p² - 2p³` satisfies (R1)–(R3), any two sequences can be
    compared, and it is not the Born ranking. -/
def dimension_two : Prop :=
  (∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] (H : Herm D V)
    (p q : V), p ≠ 0 → q ≠ 0 → H.form p q = 0 → (∀ v, ∃ a b : D, v = p <• a + q <• b) →
    ∀ {x z y : Point (Submodule Dᵐᵒᵖ V)}, H.excl.Implied x z y → z = x ∨ z = y) ∧
  ∃ a : Point (Submodule ℝᵐᵒᵖ (Fin 2 → ℝ)),
    let R : (std ℝ (Fin 2)).excl.Ranking a := Ranking.byProd fun x y =>
        3 * (std ℝ (Fin 2)).pr x y ^ 2 - 2 * (std ℝ (Fin 2)).pr x y ^ 3
    R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ ¬ (std ℝ (Fin 2)).IsBorn R

end Rankings
