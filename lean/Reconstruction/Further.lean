import Reconstruction.Limits

/-!
# The reconstruction: further results

What need not be said in the premises, because it follows from them.

* `all_compared`: any two sequences can be compared, whatever their ends.
* `further_answers`: a further answer makes no sequence more plausible.
* `exclusion_mutual`: if `x` excludes `y`, then `y` excludes `x`.
* `round_trips`: if `a` excludes `b`, then noes to two states between them, and then to `b`, are a round trip: they lead `a` back to `a`.
* `makes_up`: an advantage of one round trip over another, repeated often enough, makes up for anything that is possible.
* `what_follows`: what comes after two sequences that lead to the same state makes no difference to their comparison.
* `all_round_trips`: a round trip can remember which way it went, but not when.  Any two round trips from `a` can be exchanged, of any length
  and in every state between `a` and `c`.
* `none_disagrees`: Premise (2) says that all states between `a` and `c` favor the same order.  It is enough that some state favors it and that
  none disagrees.

This file holds statements: `Reconstruction/Proofs.lean` has the proofs.
-/

set_option autoImplicit false

universe u

namespace Reconstruction

open ChainLaw ChainLaw.Plausibility

/-- **Any two sequences can be compared**, whatever their ends. -/
def all_compared : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → Asks ans → R.Premise1 ans → R.Premise2 ans →
  ∀ w v, R.ge w v ∨ R.ge v w

/-- **A further answer makes no sequence more plausible.** -/
def further_answers : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → Asks ans → R.Premise1 ans → R.Premise2 ans →
  ∀ w Q, R.ge w (w ++ [Q])

/-- **Exclusion is mutual.** -/
def exclusion_mutual : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → Asks ans → R.Premise1 ans → R.Premise2 ans →
  ∀ x y : R.State, Excludes ans x y → Excludes ans y x

/-- **If `a` excludes `b`, then `y' z' b'` leads `a` back to `a`**, as soon as it is possible there, for two states `y` and `z` between `a` and
    `b`. -/
def round_trips : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → Asks ans → R.Premise1 ans → R.Premise2 ans →
  ∀ a b y z : R.State, Excludes ans a b → Between ans a b y → Between ans a b z →
    a.Possible [R.no (ans y), R.no (ans z), R.no (ans b)] → Leads a [R.no (ans y), R.no (ans z), R.no (ans b)] a

/-- **An advantage makes up for anything.**  Let `u` and `v` be round trips from `x`, with `u` the more plausible.  Then, repeated often enough,
    its advantage makes up for anything that is possible in `x`. -/
def makes_up : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.AddsUp → Asks ans → R.Premise1 ans → R.Premise2 ans →
  ∀ (x : R.State) (u v t : List A), Leads x u x → Leads x v x → ¬ x.1 v u → x.Possible t → ∃ n, x.1 (times n u ++ t) (times n v)

/-- **What follows makes no difference.**  If `u` and `v` lead `x` to the same state `y`, and `w` is possible in `y`, then `u` is at least
    as plausible as `v` exactly if `u w` is at least as plausible as `v w`. -/
def what_follows : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.AddsUp → Asks ans → R.Premise1 ans → R.Premise2 ans →
  ∀ (x y : R.State) (u v w : List A), Leads x u y → Leads x v y → y.Possible w → (x.1 u v ↔ x.1 (u ++ w) (v ++ w))

/-- a round trip of any length: noes to `a`, to `b` and to states between them that lead `a` back to `a` -/
def LongTrip {A : Type*} {R : Plausibility A} (ans : R.State → A) (a b : R.State) (L : List A) : Prop :=
  (∃ ys : List R.State, (∀ y ∈ ys, y = a ∨ y = b ∨ Between ans a b y) ∧ L = ys.map fun y => R.no (ans y)) ∧ Leads a L a

/-- **A round trip can remember which way it went, but not when.**  Any two round trips can be exchanged, of any length and in every state
    between `a` and `c`, for all states `a`, `b` and `c` that exclude one another. -/
def all_round_trips : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.AddsUp → Asks ans → R.Premise1 ans → R.Premise2 ans →
  ∀ a b c : R.State, Excludes ans a b → Excludes ans a c → Excludes ans b c → ∀ L₁ L₂, LongTrip ans a b L₁ → LongTrip ans a b L₂ →
    ∀ x, Between ans a c x → ∃ s : R.State, Leads x (L₁ ++ L₂) s ∧ Leads x (L₂ ++ L₁) s

/-- **For Premise (2) it is enough that no state disagrees.**  For some seven states, finding `x` again is more plausible after `y' z' b' s' t'`
    than after `z' y' b' s' t'` for some state `x` between `a` and `c`, and less plausible for none. -/
def none_disagrees : Prop := ∀ (A : Type u) (R : Plausibility A) (ans : R.State → A), R.Ranks → R.AddsUp → Asks ans → R.Premise1 ans →
  (R.Premise2 ans ↔ ∃ a b c y z s t : R.State, Seven ans a b c y z s t ∧
    (∃ x, Between ans a c x ∧ ¬ x.1 (row ans z y b s t x) (row ans y z b s t x)) ∧
    ∀ x, Between ans a c x → x.1 (row ans y z b s t x) (row ans z y b s t x))

end Reconstruction
