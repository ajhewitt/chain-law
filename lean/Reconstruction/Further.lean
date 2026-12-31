import Answers.Words.Notions
import Reconstruction.Limits

/-!
# The reconstruction: further results

What need not be said in the premises, because it follows from them.

* `further_answers`: a further answer makes no sequence more plausible.
* `exclusion_mutual`: if one state excludes another, then the other excludes the one.
* `round_trips`: if `a` excludes `b`, the trip `y' z' b'` leads back to `a` as soon as it is possible there.
* `what_follows`: if two sequences lead to the same state, then what follows makes no difference to the comparison.
* `three_states`: some three states exclude one another.
* `all_round_trips`: Premise (2) speaks of round trips of three noes, and of one that can be exchanged with every other in one state.  Then
  any two can be exchanged, of any length and in every state.
* `whatever_follows`: Premise (2) need not say that the trips lead back to `a`, if `Again` says "whatever follows".
* `one_round_trip_in_a_world`: Premise (2) as it is said here is enough for the one with probabilities, in `Answers/Premises.lean`, which
  begins with three states that exclude one another.

This file holds statements: `Reconstruction/Proofs.lean` has the proofs.
-/

set_option autoImplicit false

universe u

namespace Reconstruction

open ChainLaw ChainLaw.Plausibility

/-- **A further answer makes no sequence more plausible.** -/
def further_answers : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.Premise1 ans → R.Premise2 ans →
  ∀ w Q, R.ge w (w ++ [Q])

/-- **Exclusion is mutual.** -/
def exclusion_mutual : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.Premise1 ans → R.Premise2 ans →
  ∀ x y : R.State, Excludes ans x y → Excludes ans y x

/-- **If `a` excludes `b`, the trip leads back to `a`**, as soon as it is possible there: noes to two states between `a` and `b`, and then
    to `b`. -/
def round_trips : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.Premise1 ans → R.Premise2 ans →
  ∀ a b y z : R.State, Excludes ans a b → Between ans a b y → Between ans a b z → a.Possible (trip ans y z b) → RoundTrip ans a b y z

/-- **What follows makes no difference.**  If `u` and `v` lead `x` to the same state `y`, and `w` is possible in `y`, then `u` is at least
    as plausible as `v` exactly if `u w` is at least as plausible as `v w`. -/
def what_follows : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.AddsUp → R.Premise1 ans → R.Premise2 ans →
  ∀ (x y : R.State) (u v w : List A), Leads x u y → Leads x v y → y.Possible w → (x.1 u v ↔ x.1 (u ++ w) (v ++ w))

/-- **Three states exclude one another.** -/
def three_states : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.Premise1 ans → R.Premise2 ans →
  ∃ a b c : R.State, Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c

/-- a round trip of any length: noes to states between `a` and `b` that lead `a` back to `a` -/
def LongTrip {A : Type*} {R : Plausibility A} (ans : R.State → A) (a b : R.State) (L : List A) : Prop :=
  (∃ ys : List R.State, (∀ y ∈ ys, Between ans a b y) ∧ L = ys.map fun y => R.no (ans y)) ∧ Leads a L a

/-- **Any two round trips can be exchanged**, of any length and in every state between `a` and `c`, for all states `a`, `b`, `c` that
    exclude one another. -/
def all_round_trips : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.AddsUp → R.Premise1 ans → R.Premise2 ans →
  ∀ a b c : R.State, Excludes ans a b → Excludes ans a c → Excludes ans b c → ∀ L₁ L₂, LongTrip ans a b L₁ → LongTrip ans a b L₂ →
    ∀ x, Between ans a c x → ∃ s : R.State, Leads x (L₁ ++ L₂) s ∧ Leads x (L₂ ++ L₁) s

/-- **Instead of the return one can say: whatever follows.**  Premise (2) need not say that the trips lead back to `a`, if `Again` says
    that a sequence with a no right after its yes is the least plausible of all whatever follows.  One of the two has to be said:
    `Reconstruction.return_needed`. -/
def whatever_follows : Prop := ∀ (A : Type u) (R : Plausibility A),
  (R.Ranks ∧ (∀ v w Q u, R.ge v (w ++ [Q, R.no Q] ++ u)) ∧ R.AddsUp ∧ ∃ ans, R.Premise1 ans ∧ OpenTrips ans) ↔
  (R.Ranks ∧ R.AddsUp ∧ ∃ ans, R.Premise1 ans ∧ R.Premise2 ans)

/-- **Also with probabilities one round trip and one state are enough**, and it need not be said that three states exclude one
    another. -/
def one_round_trip_in_a_world : Prop := ∀ (A : Type u) (W : World A) (ans : W.State → A), W.Premise1 ans →
  (∃ a b x y z : W.State, World.OneRoundTrip ans a b x y z) → W.Premise2 ans

end Reconstruction
