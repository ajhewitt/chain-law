import Reconstruction.Premises

/-!
# The limits of the reconstruction: every clause is needed

`Reconstruction/Premises.lean` has nine clauses.  None of them follows from the other eight, and without it the conclusion fails.

* `minimal`: for every clause there is a ranking in which the other eight hold, with three states that exclude one another, and which
  has no choice of answers for which all nine hold.  By `Reconstruction.space` it is not a ranking of quantum kinematics.

Each is the ranking by the Born probabilities of all projections of a complex space of three dimensions, with one thing changed.

| clause | what is changed |
| --- | --- |
| `sameEnd` | sequences tie only if they lead to the same state |
| `transitive` | possible sequences tie if their lengths differ by two or more |
| `start` | the empty sequence comes after all others |
| `again` | a coin can be tossed at any time |
| `reverse` | among ties, the sequences that lead to one chosen state come before the others |
| `addsUp` | the answers depend on a number `n`, and one sequence comes before another if it does so for almost all `n` |
| `asks` | the answer that asks for the state at the start is taken away |
| `premise1` | there is a question that is always answered yes and after which all starts anew |
| `premise2` | real instead of complex numbers |

* `other_numbers`: with real numbers a round trip cannot remember which way it went.  With quaternions the states disagree: the same way for
  one state is the opposite way for another.

This file holds the statements: `Reconstruction/Proofs.lean` has the proofs.
-/

set_option autoImplicit false

namespace Reconstruction

open ChainLaw ChainLaw.Plausibility

/-- The nine clauses of `Reconstruction/Premises.lean` -/
inductive Clause
  | sameEnd | transitive | start | again | reverse | addsUp | asks | premise1 | premise2

/-- The clause, said of a ranking `R` and of the answers `ans` that ask for its states -/
def Clause.Holds {A : Type*} (R : Plausibility A) (ans : R.State → A) : Clause → Prop
  | .sameEnd => R.SameEnd
  | .transitive => R.Transitive
  | .start => R.Start
  | .again => R.Again
  | .reverse => R.Reverse
  | .addsUp => R.AddsUp
  | .asks => Asks ans
  | .premise1 => R.Premise1 ans
  | .premise2 => R.Premise2 ans

/-- the premises are that all nine clauses hold -/
theorem all_iff {A : Type*} (R : Plausibility A) :
    (∃ ans : R.State → A, ∀ k : Clause, k.Holds R ans) ↔ R.Ranks ∧ R.AddsUp ∧ ∃ ans, Asks ans ∧ R.Premise1 ans ∧ R.Premise2 ans := by
  constructor
  · rintro ⟨ans, h⟩
    exact ⟨⟨h .sameEnd, h .transitive, h .start, h .again, h .reverse⟩, h .addsUp, ans, h .asks, h .premise1, h .premise2⟩
  · rintro ⟨K, ad, ans, H, H1, H2⟩
    refine ⟨ans, fun k => ?_⟩
    cases k with
    | sameEnd => exact K.same_end
    | transitive => exact K.transitive
    | start => exact K.start
    | again => exact K.again
    | reverse => exact K.reverse
    | addsUp => exact ad
    | asks => exact H
    | premise1 => exact H1
    | premise2 => exact H2

/-- The ranking `R` has three states that exclude one another and all clauses but `k`, and for no choice of answers does it have all. -/
def Clause.Alone (k : Clause) {A : Type*} (R : Plausibility A) : Prop :=
  (∃ ans : R.State → A, (∃ a b c, Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c) ∧ ∀ j : Clause, j ≠ k → j.Holds R ans) ∧
    ¬ ∃ ans : R.State → A, ∀ j : Clause, j.Holds R ans

/-- **No clause can be left out.** -/
def minimal : Prop := ∀ k : Clause, ∃ (A : Type) (R : Plausibility A), k.Alone R

/-- The state `x` favors `y` before `z`: finding `x` again is more plausible after `y' z' b' s' t'` than after `z' y' b' s' t'`. -/
def Favors {A : Type*} {R : Plausibility A} (ans : R.State → A) (y z b s t x : R.State) : Prop :=
  ¬ x.1 (row ans z y b s t x) (row ans y z b s t x)

/-- **Other numbers.**  There is a ranking, that of real numbers, in which no state favors one of the two orders.  And there is one, that of
    quaternions, in which some states do, but whenever one state favors the one order, another favors the other. -/
def other_numbers : Prop :=
  (∃ (A : Type) (R : Plausibility A) (ans : R.State → A), Clause.premise2.Alone R ∧ Asks ans ∧ R.Premise1 ans ∧
    ∀ a b c y z s t x, Seven ans a b c y z s t → Between ans a c x → ¬ Favors ans y z b s t x) ∧
  ∃ (A : Type) (R : Plausibility A) (ans : R.State → A), Clause.premise2.Alone R ∧ Asks ans ∧ R.Premise1 ans ∧
    (∃ a b c y z s t x, Seven ans a b c y z s t ∧ Between ans a c x ∧ Favors ans y z b s t x) ∧
    ∀ a b c y z s t x, Seven ans a b c y z s t → Between ans a c x → Favors ans y z b s t x → ∃ x', Between ans a c x' ∧ Favors ans z y b s t x'

end Reconstruction
