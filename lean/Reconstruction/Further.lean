import Answers.Words.Notions
import Reconstruction.Premises

/-!
# The reconstruction: further results

What need not be said in the premises, because it follows from them.

* `further_answers`: a further answer makes no sequence more plausible.
* `exclusion_mutual`: if one state excludes another, then the other excludes the one.
* `round_trips`: if `a` excludes `b`, then every excursion leads back to `a`.
* `what_follows`: if two sequences lead to the same state, then what follows makes no difference to the comparison.
* `three_states`: some three states exclude one another.
* `all_round_trips`: Premise (2) says of one round trip that it can be exchanged with every other, in one state.  Then any two can be
  exchanged, in every state.
* `whatever_follows`: Premise (2) need not say that `a` excludes `b`, if `Again` says "whatever follows".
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

/-- **Excursions are round trips**, if `a` excludes `b`: they lead back to `a`. -/
def round_trips : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.Premise1 ans → R.Premise2 ans →
  ∀ a b : R.State, Excludes ans a b → ∀ L, Excursion ans a b L → Leads a L a

/-- **What follows makes no difference.**  If `u` and `v` lead `x` to the same state `y`, and `w` is possible in `y`, then `u` is at least
    as plausible as `v` exactly if `u w` is at least as plausible as `v w`. -/
def what_follows : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.AddsUp → R.Premise1 ans → R.Premise2 ans →
  ∀ (x y : R.State) (u v w : List A), Leads x u y → Leads x v y → y.Possible w → (x.1 u v ↔ x.1 (u ++ w) (v ++ w))

/-- **Three states exclude one another.** -/
def three_states : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.Premise1 ans → R.Premise2 ans →
  ∃ a b c : R.State, Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c

/-- **Any two round trips can be exchanged**, in every state between `a` and `c`, for all states `a`, `b`, `c` that exclude one
    another. -/
def all_round_trips : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.AddsUp → R.Premise1 ans → R.Premise2 ans →
  ∀ a b c : R.State, Excludes ans a b → Excludes ans a c → Excludes ans b c → ∀ L₁ L₂, Excursion ans a b L₁ → Excursion ans a b L₂ →
    ∀ x, Between ans a c x → ∃ s : R.State, Leads x (L₁ ++ L₂) s ∧ Leads x (L₂ ++ L₁) s

/-- **Instead of round trips one can say: whatever follows.**  Premise (2) need not say that `a` excludes `b`, if `Again` says that
    a sequence with a no right after its yes is the least plausible of all whatever follows.  One of the two has to be said:
    `Reconstruction.return_needed`. -/
def whatever_follows : Prop := ∀ (A : Type u) (R : Plausibility A),
  (R.Ranks ∧ (∀ v w Q u, R.ge v (w ++ [Q, R.no Q] ++ u)) ∧ R.AddsUp ∧ ∃ ans, R.Premise1 ans ∧
    ∃ a b x y z : R.State, OrderMatters ans a b x y z ∧ Exchanges ans a b x y z) ↔
  (R.Ranks ∧ R.AddsUp ∧ ∃ ans, R.Premise1 ans ∧ R.Premise2 ans)

/-- **Also with probabilities one round trip and one state are enough**, and it need not be said that three states exclude one
    another. -/
def one_round_trip_in_a_world : Prop := ∀ (A : Type u) (W : World A) (ans : W.State → A), W.Premise1 ans →
  (∃ a b x y z : W.State, World.OneRoundTrip ans a b x y z) → W.Premise2 ans

end Reconstruction
