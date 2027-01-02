import Mathlib.Data.List.Basic

/-!
# The reconstruction: what goes in

Questions are put one after the other, and of two sequences of answers one is the more plausible.  No number is given to anything.
There are no probabilities, no states and no space to begin with.

* **What is given**, `Plausibility`: answers, each with its no, and a relation between the finite sequences of answers.
* **It is a ranking**, `Ranks`: `SameEnd`, `Transitive`, `Start`, `Again` and `Reverse`.
* **An advantage adds up**, `AddsUp`.
* **Every state has a question of its own**, `Asks`.
* **Premise (1)**, `Premise1`: a state cannot remember being asked what it now knows.  This is the chain law.
* **Premise (2)**, `Premise2`: a round trip can remember which way it went.

These are nine clauses, seven for the ranking and one for each premise.  None of them can be left out: `Reconstruction/Limits.lean` has a
ranking for each in which all the others hold and that one does not.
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

/-- A sequence is possible if it is not the least plausible of all. -/
def Possible (w : List A) : Prop := ∃ v, ¬ R.ge v w

/-! ### A ranking -/

/-- Two sequences that end with the same answer can be compared. -/
def SameEnd : Prop := ∀ w v Q, R.ge (w ++ [Q]) (v ++ [Q]) ∨ R.ge (v ++ [Q]) (w ++ [Q])

/-- What is at least as plausible as something at least as plausible as `u` is at least as plausible as `u`. -/
def Transitive : Prop := ∀ w v u, R.ge w v → R.ge v u → R.ge w u

/-- To have asked nothing is possible. -/
def Start : Prop := R.Possible []

/-- A question put again at once gets the same answer: a sequence that ends with a no right after its yes is the least plausible of
    all. -/
def Again : Prop := ∀ v w Q, R.ge v (w ++ [Q, R.no Q])

/-- Noes are ranked the other way round: if `Q` is at least as plausible as `S`, then the no to `S` is at least as plausible as the no to
    `Q`. -/
def Reverse : Prop := ∀ w Q S, R.ge (w ++ [Q]) (w ++ [S]) → R.ge (w ++ [R.no S]) (w ++ [R.no Q])

/-- **A ranking of the sequences of answers** -/
structure Ranks : Prop where
  same_end : R.SameEnd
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
    plausible.  Then, repeated often enough, its advantage pays for one more `u`. -/
def AddsUp : Prop := ∀ (x : R.State) u v, Leads x u x → Leads x v x → x.1 u v → ¬ x.1 v u → ∃ n, x.1 (times (n + 1) u) (times n v)

/-! ### Questions for states -/

variable {R} (ans : R.State → A)

/-- **Every state has a question of its own**: the answer `ans x` is certain in the state `x` and in no other state. -/
def Asks : Prop := ∀ x y : R.State, y.Certain (ans x) ↔ y = x

/-! ### Premise (1) -/

/-- **Premise (1): a state cannot remember being asked what it now knows.**  Asking beforehand what a state settles makes no difference to
    finding it.  This is the chain law. -/
def Premise1 : Prop := ∀ (x : R.State) (Q : A), x.Certain Q →
  ∀ w, R.ge (w ++ [Q, ans x]) (w ++ [ans x]) ∧ R.ge (w ++ [ans x]) (w ++ [Q, ans x])

/-! ### Premise (2) -/

/-- `x` excludes `y`: the answer that asks for `y` is not possible in `x`. -/
def Excludes (x y : R.State) : Prop := ¬ x.Possible [ans y]

/-- `y` is between `a` and `b`: it is neither of them, and it excludes every state that excludes both. -/
def Between (a b y : R.State) : Prop := y ≠ a ∧ y ≠ b ∧ ∀ z, Excludes ans z a → Excludes ans z b → Excludes ans y z

/-- **Seven states**: `a`, `b` and `c` exclude one another, `y` and `z` are between `a` and `b`, and `s` and `t` between `b` and `c`. -/
def Seven (a b c y z s t : R.State) : Prop := (Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c) ∧
  (Between ans a b y ∧ Between ans a b z) ∧ Between ans b c s ∧ Between ans b c t

/-- Noes to `y`, `z`, `b`, `s` and `t`, one after the other, and then the question whether it is `x` again.  A state `x` between `a` and `c` has
    two parts, and each makes a round trip: `y' z' b'` leads `a` back to `a`, and `s' t' b'` leads `c` back to `c`.  The no to `b` at the end is
    left out, because by Premise (1) it makes no difference. -/
def row (y z b s t x : R.State) : List A := [R.no (ans y), R.no (ans z), R.no (ans b), R.no (ans s), R.no (ans t), ans x]

/-- **Premise (2): a round trip can remember which way it went.**  For some seven states, finding `x` again is more plausible after
    `y' z' b' s' t'` than after `z' y' b' s' t'`, whatever the state `x` between `a` and `c`.  In the one order its two parts go round the same
    way, in the other they go opposite ways. -/
def Premise2 : Prop := ∃ a b c y z s t : R.State, Seven ans a b c y z s t ∧
  ∀ x, Between ans a c x → ¬ x.1 (row ans z y b s t x) (row ans y z b s t x)

end Plausibility

end ChainLaw
