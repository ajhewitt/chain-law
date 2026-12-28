import Answers.Premises
import Reconstruction.Premises

/-!
# The reconstruction: further results

What need not be said in the premises, because it follows from them.

* `further_answers`: a further answer makes no sequence more plausible.
* `exclusion_mutual`: if one state excludes another, then the other excludes the one.
* `what_follows`: if two sequences lead to the same state, then what follows makes no difference to the comparison.
* `three_states`: the three states of Premise (2) can be taken so that they exclude one another.
* `three_states_in_a_world`: the same for the premises with probabilities, in `Answers/Premises.lean`, which say that they do.

This file holds statements: `Reconstruction/Proofs.lean` has the proofs.
-/

set_option autoImplicit false

universe u

namespace Reconstruction

open ChainLaw ChainLaw.Plausibility

/-- **A further answer makes no sequence more plausible.** -/
def further_answers : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.Premise1 ans →
  ∀ w Q, R.ge w (w ++ [Q])

/-- **Exclusion is mutual.** -/
def exclusion_mutual : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.Premise1 ans →
  ∀ x y : R.State, Excludes ans x y → Excludes ans y x

/-- **What follows makes no difference.**  If `u` and `v` lead `x` to the same state `y`, and `w` is possible in `y`, then `u` is at least
    as plausible as `v` exactly if `u w` is at least as plausible as `v w`. -/
def what_follows : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.AddsUp → R.Premise1 ans → R.Premise2 ans →
  ∀ (x y : R.State) (u v w : List A), Leads x u y → Leads x v y → y.Possible w → (x.1 u v ↔ x.1 (u ++ w) (v ++ w))

/-- **The three states of (2) can be taken so that they exclude one another.** -/
def three_states : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.AddsUp → R.Premise1 ans → R.Premise2 ans →
  ∃ a b c : R.State, Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧ OrderMatters ans a b c ∧ RoundTripsExchange ans a b c

/-- **Also with probabilities the three states need not be said to exclude one another.** -/
def three_states_in_a_world : Prop := ∀ (A : Type u) (W : World A) (ans : W.State → A), W.Premise1 ans →
  (∃ a b c : W.State, World.OrderMatters ans a b c ∧ World.RoundTripsExchange ans a b c) → W.Premise2 ans

end Reconstruction
