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

The round trips of Premise (2) lead a state `a` back to `a`.

* `return_needed`: this has to be said.  If they only have to be possible in `a`, something impossible can become possible again.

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

/-- the premises are that all ten clauses hold -/
theorem all_iff {A : Type*} (R : Plausibility A) :
    (∃ (ans : R.State → A) (a b x y z : R.State), ∀ k : Clause, k.Holds R ans a b x y z) ↔
    R.Ranks ∧ R.AddsUp ∧ ∃ ans, R.Premise1 ans ∧ R.Premise2 ans := by
  constructor
  · rintro ⟨ans, a, b, x, y, z, h⟩
    exact ⟨⟨h .total, h .transitive, h .start, h .again, h .reverse⟩, h .addsUp, ans, ⟨h .asks, h .chain⟩, a, b, x, y, z,
      h .orderMatters, h .exchanges⟩
  · rintro ⟨K, ad, ans, H1, a, b, x, y, z, h1, h2⟩
    refine ⟨ans, a, b, x, y, z, fun k => ?_⟩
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

/-- **Premise (2) without the return.**  It says of noes `y' z' b'`, to two states between `a` and `b` and then to `b`, only that they are
    possible in `a`, and not that they lead back to `a`. -/
def OpenTrips {A : Type*} {R : Plausibility A} (ans : R.State → A) : Prop :=
  let Trip := fun a b y z : R.State => Between ans a b y ∧ Between ans a b z ∧ a.Possible (trip ans y z b)
  ∃ a b x y z : R.State, (Trip a b y z ∧ Trip a b z y ∧
      ∃ s t : R.State, Leads x (trip ans y z b) s ∧ Leads x (trip ans z y b) t ∧ s ≠ t) ∧
    ∀ u v, Trip a b u v →
      ∃ s : R.State, Leads x (trip ans y z b ++ trip ans u v b) s ∧ Leads x (trip ans u v b ++ trip ans y z b) s

/-- **The trips have to lead back.**  Without the return the premises can hold for a ranking in which a further answer makes a
    sequence more plausible.  So this is not a ranking of quantum kinematics (`Reconstruction.further_answers`). -/
def return_needed : Prop := ∃ (A : Type) (R : Plausibility A), R.Ranks ∧ R.AddsUp ∧ (∃ ans, R.Premise1 ans ∧ OpenTrips ans) ∧
  ∃ w Q, ¬ R.ge w (w ++ [Q])

end Reconstruction
