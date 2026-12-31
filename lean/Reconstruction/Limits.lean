import Reconstruction.Premises

/-!
# The limits of the reconstruction: every clause is needed

`Reconstruction/Premises.lean` has ten clauses.  None of them follows from the other nine, and without it the conclusion fails.

* `minimal`: for every clause there is a ranking in which the other nine hold, with three states that exclude one another, and which
  has no choice of answers and states for which all ten hold.  By `Reconstruction.space` it is not a ranking of quantum kinematics.

Each is the ranking by the Born probabilities of all projections of a complex space of three dimensions, with one thing changed.

| clause | what is changed |
| --- | --- |
| `total` | sequences tie only if they lead to the same state |
| `transitive` | possible sequences tie if their lengths differ by two or more |
| `start` | the empty sequence comes after all others |
| `again` | a coin can be tossed at any time |
| `reverse` | among ties, the sequences that lead to one chosen state come before the others |
| `addsUp` | the answers depend on a number `n`, and one sequence comes before another if it does so for almost all `n` |
| `asks` | the answer that asks for the state at the start is taken away |
| `chain` | there is a question that is always answered yes and after which all starts anew |
| `orderMatters` | real instead of complex numbers |
| `exchanges` | quaternions instead of complex numbers |

Premise (2) also says that `a` excludes `b`.

* `return_needed`: this has to be said, too.  Without it all ten clauses can hold, and something impossible becomes possible again.

This file holds the statements: `Reconstruction/Proofs.lean` has the proofs.
-/

set_option autoImplicit false

namespace Reconstruction

open ChainLaw ChainLaw.Plausibility

/-- The ten clauses of `Reconstruction/Premises.lean` -/
inductive Clause
  | total | transitive | start | again | reverse | addsUp | asks | chain | orderMatters | exchanges

/-- The clause, said of a ranking `R`, of the answers `ans` that ask for its states, and of the states in Premise (2) -/
def Clause.Holds {A : Type*} (R : Plausibility A) (ans : R.State → A) (a b x y z : R.State) : Clause → Prop
  | .total => R.Total
  | .transitive => R.Transitive
  | .start => R.Start
  | .again => R.Again
  | .reverse => R.Reverse
  | .addsUp => R.AddsUp
  | .asks => Asks ans
  | .chain => Chain ans
  | .orderMatters => OrderMatters ans a b x y z
  | .exchanges => Exchanges ans a b x y z

/-- the premises are that all ten clauses hold, and that `a` excludes `b` -/
theorem all_iff {A : Type*} (R : Plausibility A) :
    (∃ (ans : R.State → A) (a b x y z : R.State), Excludes ans a b ∧ ∀ k : Clause, k.Holds R ans a b x y z) ↔
    R.Ranks ∧ R.AddsUp ∧ ∃ ans, R.Premise1 ans ∧ R.Premise2 ans := by
  constructor
  · rintro ⟨ans, a, b, x, y, z, ab, h⟩
    exact ⟨⟨h .total, h .transitive, h .start, h .again, h .reverse⟩, h .addsUp, ans, ⟨h .asks, h .chain⟩, a, b, x, y, z,
      ab, h .orderMatters, h .exchanges⟩
  · rintro ⟨K, ad, ans, H1, a, b, x, y, z, ab, h1, h2⟩
    refine ⟨ans, a, b, x, y, z, ab, fun k => ?_⟩
    cases k with
    | total => exact K.total
    | transitive => exact K.transitive
    | start => exact K.start
    | again => exact K.again
    | reverse => exact K.reverse
    | addsUp => exact ad
    | asks => exact H1.certain
    | chain => exact H1.chain
    | orderMatters => exact h1
    | exchanges => exact h2

/-- **No clause can be left out.** -/
def minimal : Prop := ∀ k : Clause, ∃ (A : Type) (R : Plausibility A),
  (∃ (ans : R.State → A) (a b c x y z : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
    ∀ j : Clause, j ≠ k → j.Holds R ans a b x y z) ∧
  ¬ ∃ (ans : R.State → A) (a b x y z : R.State), ∀ j : Clause, j.Holds R ans a b x y z

/-- **It has to be said that `a` excludes `b`.**  There is a ranking, with answers and states, for which all ten clauses hold, and in which
    a further answer makes a sequence more plausible.  So it has not all the premises (`Reconstruction.further_answers`): in this ranking
    `a` does not exclude `b`, and the excursions are not round trips. -/
def return_needed : Prop := ∃ (A : Type) (R : Plausibility A),
  (∃ (ans : R.State → A) (a b x y z : R.State), ∀ j : Clause, j.Holds R ans a b x y z) ∧ ∃ w Q, ¬ R.ge w (w ++ [Q])

end Reconstruction
