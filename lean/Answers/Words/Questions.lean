import Answers.Premises

/-!
# Questions, order and partners

The question of a state, open questions, answers and questions that are the same,
questions without an order, agreement, partners, and *nothing stands alone*.  This file holds definitions only.
-/

set_option autoImplicit false

namespace ChainLaw.World

variable {A : Type*} {W : World A}

/-- `a` is a question of the state `x`: its yes is certain in `x` and in no other state. -/
def IsOwn (a : A) (x : W.State) : Prop := ∀ y : W.State, y.prob [a] = 1 ↔ y = x

/-- The question `{Q, Q'}` is open in `x`: both answers are possible. -/
def OpenIn (x : W.State) (Q : A) : Prop := 0 < x.prob [Q] ∧ 0 < x.prob [W.no Q]

variable (W)

/-- Two answers are the same if one can be put for the other in every sequence. -/
def Same (Q R : A) : Prop := ∀ u v, W.P (u ++ Q :: v) = W.P (u ++ R :: v)

/-- Two questions are the same if their answers, suitably named, are. -/
def SameQuestion (Q R : A) : Prop :=
  (W.Same Q R ∧ W.Same (W.no Q) (W.no R)) ∨ (W.Same Q (W.no R) ∧ W.Same (W.no Q) R)

/-- Two questions have no order: `P(uABv) = P(uBAv)` for every answer `B₁` to the one and `B₂` to
    the other. -/
def NoOrder (Q R : A) : Prop :=
  ∀ B₁ B₂, (B₁ = Q ∨ B₁ = W.no Q) → (B₂ = R ∨ B₂ = W.no R) →
    ∀ u v, W.P (u ++ B₁ :: B₂ :: v) = W.P (u ++ B₂ :: B₁ :: v)

variable {W}

/-- Two questions agree in `x`: both are open, and with their answers suitably named `R` is certain
    in `xQ` and `R'` in `xQ'`. -/
def Agree (x : W.State) (Q R : A) : Prop :=
  OpenIn x Q ∧ OpenIn x R ∧
    ((x.prob [Q, W.no R] = 0 ∧ x.prob [W.no Q, R] = 0) ∨
      (x.prob [Q, R] = 0 ∧ x.prob [W.no Q, W.no R] = 0))

variable (W)

/-- A partner of a question: another question that has no order with it and agrees with it in some
    state. -/
def Partner (Q R : A) : Prop := ¬ W.SameQuestion Q R ∧ W.NoOrder Q R ∧ ∃ x : W.State, Agree x Q R

/-- **Nothing stands alone**: some question is open in some state, and every such question has a
    partner. -/
def NothingAlone : Prop :=
  (∃ (x : W.State) (Q : A), OpenIn x Q) ∧
    ∀ Q, (∃ x : W.State, OpenIn x Q) → ∃ R, W.Partner Q R

/-- **The chain law without a word about states** (`Answers.law_of_sequences`): if `Q'` is never followed by `R`, then
    asking for `Q` beforehand makes no difference to finding `R`. -/
def ChainLaw : Prop :=
  ∀ Q R, (∀ w, W.P (w ++ [W.no Q, R]) = 0) → ∀ w, W.P (w ++ [Q, R]) = W.P (w ++ [R])

end ChainLaw.World
