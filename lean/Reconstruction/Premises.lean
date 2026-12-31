import Mathlib.Data.List.Basic

/-!
# The reconstruction: what goes in

Questions are put one after the other, and of two sequences of answers one is the more plausible.  No number is given to anything.
There are no probabilities, no states and no space to begin with.

* **What is given**, `Plausibility`: answers, each with its no, and a relation between the finite sequences of answers.
* **It is a ranking**, `Ranks`: `Total`, `Transitive`, `Start`, `Again` and `Reverse`.
* **An advantage adds up**, `AddsUp`.
* **Premise (1)**, `Premise1`: a state cannot remember being asked what it knows.  It has two parts, `Asks` and `Chain`.
* **Premise (2)**, `Premise2`: a round trip can remember which way it went, but not when.  It has two parts, `OrderMatters` and
  `Exchanges`.

These are ten clauses, and none of them can be left out: `Reconstruction/Limits.lean` has a ranking for each in which all the others
hold and that one does not.
-/

set_option autoImplicit false

namespace ChainLaw

/-- **What is given**: answers, each with its no, so that the no of the no is the answer itself, and a relation between the finite
    sequences of answers.  `ge w v` reads "`w` is at least as plausible as `v`". -/
structure Plausibility (A : Type*) where
  no : A → A
  no_no : ∀ Q, no (no Q) = Q
  ge : List A → List A → Prop

namespace Plausibility

variable {A : Type*} (R : Plausibility A)

/-- A sequence is possible if it is more plausible than some other one. -/
def Possible (w : List A) : Prop := ∃ v, ¬ R.ge v w

/-! ### A ranking -/

/-- Any two sequences can be compared. -/
def Total : Prop := ∀ w v, R.ge w v ∨ R.ge v w

/-- What is at least as plausible as something at least as plausible as `u` is at least as plausible as `u`. -/
def Transitive : Prop := ∀ w v u, R.ge w v → R.ge v u → R.ge w u

/-- To have asked nothing is possible. -/
def Start : Prop := R.Possible []

/-- A question put again at once gets the same answer: a sequence that ends with a no right after its yes is the least plausible of
    all. -/
def Again : Prop := ∀ v w Q, R.ge v (w ++ [Q, R.no Q])

/-- If one answer is the more plausible, its no is the less plausible. -/
def Reverse : Prop := ∀ w Q S, R.ge (w ++ [Q]) (w ++ [S]) → R.ge (w ++ [R.no S]) (w ++ [R.no Q])

/-- **A ranking of the sequences of answers** -/
structure Ranks : Prop where
  total : R.Total
  transitive : R.Transitive
  start : R.Start
  again : R.Again
  reverse : R.Reverse

/-! ### States -/

/-- **A state** is what a possible sequence leaves: the ranking of all that may follow. -/
def State : Type _ := {s : List A → List A → Prop // ∃ w, R.Possible w ∧ ∀ v v', s v v' ↔ R.ge (w ++ v) (w ++ v')}

variable {R}

/-- The sequence `v` is possible in the state `x`. -/
def State.Possible (x : R.State) (v : List A) : Prop := ∃ u, ¬ x.1 u v

/-- The answer `Q` is certain in the state `x`: it costs nothing. -/
def State.Certain (x : R.State) (Q : A) : Prop := x.1 [Q] []

/-- The sequence `v` is possible in the state `x`, and it leads `x` to the state `y`. -/
def Leads (x : R.State) (v : List A) (y : R.State) : Prop := x.Possible v ∧ ∀ u u', y.1 u u' ↔ x.1 (v ++ u) (v ++ u')

/-- a sequence, `n` times -/
def times : ℕ → List A → List A
  | 0, _ => []
  | n + 1, l => l ++ times n l

variable (R)

/-! ### Advantages -/

/-- **An advantage adds up.**  Let `u` and `v` be round trips, that is, they lead a state `x` back to `x`, and let `u` be the more
    plausible.  Then, repeated often enough, its advantage makes up for anything that is possible. -/
def AddsUp : Prop := ∀ (x : R.State) u v t, Leads x u x → Leads x v x → ¬ x.1 v u → x.Possible t →
  ∃ n, x.1 (times n u ++ t) (times n v)

/-! ### Premise (1) -/

variable {R} (ans : R.State → A)

/-- Every state has a question of its own: the answer `ans x` is certain in the state `x` and in no other state. -/
def Asks : Prop := ∀ x y : R.State, y.Certain (ans x) ↔ y = x

/-- Asking beforehand what a state settles makes no difference to finding the state.  This is the chain law. -/
def Chain : Prop := ∀ (x : R.State) (Q : A), x.Certain Q →
  ∀ w, R.ge (w ++ [Q, ans x]) (w ++ [ans x]) ∧ R.ge (w ++ [ans x]) (w ++ [Q, ans x])

/-- **Premise (1): a state cannot remember being asked what it knows.**  Every state has a question of its own, and asking beforehand
    what a state settles makes no difference to finding it. -/
structure Premise1 : Prop where
  certain : Asks ans
  chain : Chain ans

/-! ### Premise (2) -/

/-- `x` excludes `y`: the answer that asks for `y` is not possible in `x`. -/
def Excludes (x y : R.State) : Prop := ¬ x.Possible [ans y]

/-- `y` is between `a` and `b`: it excludes every state that excludes `a` and `b`. -/
def Between (a b y : R.State) : Prop := ∀ z, Excludes ans z a → Excludes ans z b → Excludes ans y z

/-- The noes to `y`, to `z` and to `b`, one after the other -/
def trip (y z b : R.State) : List A := [R.no (ans y), R.no (ans z), R.no (ans b)]

/-- `y' z' b'` is a round trip from `a`: noes to two states between `a` and `b`, and then to `b`, that lead `a` back to `a`. -/
def RoundTrip (a b y z : R.State) : Prop := Between ans a b y ∧ Between ans a b z ∧ Leads a (trip ans y z b) a

/-- The order of two noes matters: `y' z' b'` and `z' y' b'` are round trips from `a`, but they lead `x` to two different states. -/
def OrderMatters (a b x y z : R.State) : Prop := RoundTrip ans a b y z ∧ RoundTrip ans a b z y ∧
  ∃ s t : R.State, Leads x (trip ans y z b) s ∧ Leads x (trip ans z y b) t ∧ s ≠ t

/-- The order of two round trips does not matter: if `u' v' b'` is a round trip from `a`, too, then `y' z' b' u' v' b'` and
    `u' v' b' y' z' b'` lead `x` to the same state. -/
def Exchanges (a b x y z : R.State) : Prop := ∀ u v, RoundTrip ans a b u v →
  ∃ s : R.State, Leads x (trip ans y z b ++ trip ans u v b) s ∧ Leads x (trip ans u v b ++ trip ans y z b) s

/-- **Premise (2): a round trip can remember which way it went, but not when.**  For some states `a`, `b`, `x`, `y` and `z` the order of
    two noes in a round trip from `a` matters in `x`, and the order of this round trip and any other does not. -/
def Premise2 : Prop := ∃ a b x y z : R.State, OrderMatters ans a b x y z ∧ Exchanges ans a b x y z

end Plausibility

end ChainLaw
