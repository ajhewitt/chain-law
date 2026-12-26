import Mathlib.Data.List.Basic
import Mathlib.Data.Real.Basic

/-!
# Answers: the premises

Questions are put one after the other.  This file says what goes in, and nothing else goes in: it imports the real
numbers and lists from Mathlib, and it holds definitions only.

* **The setting**, `World`: answers, each with its no, and a probability for every finite sequence of answers.  A
  question gets one of its two answers, and put again at once it gets the same answer.
* **Premise (1)**, `Premise1`: what a state settles makes no difference to it.
* **Premise (2)**, `Premise2`: the order of two noes in a round trip can matter, that of two round trips cannot.

There is no space here, no vector, no complex number, and no rule for the probabilities.  What comes out is in
`Answers/Results.lean`.
-/

set_option autoImplicit false

namespace ChainLaw

/-- **The setting.**  Answers, each with its no, and the probability `P w` that the questions of the
    sequence `w`, put in this order, get these answers.  A question gets one of its two answers
    (`split`), and put again at once it gets the same answer (`again`). -/
structure World (A : Type*) where
  no : A → A
  no_no : ∀ Q, no (no Q) = Q
  no_ne : ∀ Q, no Q ≠ Q
  P : List A → ℝ
  nonneg : ∀ w, 0 ≤ P w
  le_one : ∀ w, P w ≤ 1
  nil : P [] = 1
  split : ∀ w Q, P (w ++ [Q]) + P (w ++ [no Q]) = P w
  again : ∀ w Q, P (w ++ [Q, no Q]) = 0

namespace World

variable {A : Type*} (W : World A)

/-- A state is what a possible sequence leaves: the probabilities of all that may follow.  Two
    sequences leave the same state if these are the same. -/
def State : Type _ := {s : List A → ℝ // ∃ w, 0 < W.P w ∧ ∀ v, s v = W.P (w ++ v) / W.P w}

variable {W}

/-- The probability of a sequence of answers in the state `x`.  For a single answer `Q` this is
    `p(x, Q)`.  A sequence is possible in `x` if it is positive; an answer is certain in `x` if
    it is one. -/
def State.prob (x : W.State) (v : List A) : ℝ := x.1 v

/-- The sequence `v` is possible in the state `x`, and it leads `x` to the state `y`. -/
def Leads (x : W.State) (v : List A) (y : W.State) : Prop :=
  0 < x.prob v ∧ ∀ u, y.prob u = x.prob (v ++ u) / x.prob v

/-- The own state: no question has been put. -/
noncomputable def own (W : World A) : W.State :=
  ⟨W.P, [], by rw [W.nil]; exact one_pos, fun v => by rw [W.nil, div_one]; rfl⟩

variable (W)

/-- **Premise (1): what a state settles makes no difference to it.**  `ans x` is the answer that asks
    for the state `x`: it is certain in `x` and in no other state (`certain`).  And asking beforehand
    what `x` settles makes no difference to finding `x` (`chain`).  This is the chain law. -/
structure Premise1 (ans : W.State → A) : Prop where
  certain : ∀ x y : W.State, y.prob [ans x] = 1 ↔ y = x
  chain : ∀ (x : W.State) (Q : A), x.prob [Q] = 1 →
    ∀ w, W.P (w ++ [Q, ans x]) = W.P (w ++ [ans x])

variable {W} (ans : W.State → A)

/-- `x` excludes `y`: the probability `p(x, y)` of a yes to `y` in the state `x` is zero. -/
def Excludes (x y : W.State) : Prop := x.prob [ans y] = 0

/-- `y` is between `a` and `b`: it excludes every state that excludes `a` and `b`. -/
def Between (a b y : W.State) : Prop :=
  ∀ z, Excludes ans z a → Excludes ans z b → Excludes ans y z

/-- The sequence of the noes to the states `ys`, one after the other, and then to `b`. -/
def noes (ys : List W.State) (b : W.State) : List A :=
  ys.map (fun y => W.no (ans y)) ++ [W.no (ans b)]

/-- An excursion, or round trip: noes to states between `a` and `b`, and at the end the no to
    `b`, that are possible in `a`. -/
def Excursion (a b : W.State) (L : List A) : Prop :=
  ∃ ys : List W.State, (∀ y ∈ ys, Between ans a b y) ∧ L = noes ans ys b ∧ 0 < a.prob L

/-- The order of two noes can matter: some excursions `y' z' b'` and `z' y' b'` lead a state between
    `a` and `c` to different states. -/
def OrderMatters (a b c : W.State) : Prop :=
  ∃ y z : W.State, Between ans a b y ∧ Between ans a b z ∧
    Excursion ans a b (noes ans [y, z] b) ∧ Excursion ans a b (noes ans [z, y] b) ∧
    ∃ x s t : W.State, Between ans a c x ∧
      Leads x (noes ans [y, z] b) s ∧ Leads x (noes ans [z, y] b) t ∧ s ≠ t

/-- Any two round trips can be exchanged: `L₁ L₂` and `L₂ L₁` lead every state between `a` and `c`
    to the same state. -/
def RoundTripsExchange (a b c : W.State) : Prop :=
  ∀ L₁ L₂, Excursion ans a b L₁ → Excursion ans a b L₂ →
    ∀ x, Between ans a c x → ∃ s, Leads x (L₁ ++ L₂) s ∧ Leads x (L₂ ++ L₁) s

/-- **Premise (2): the order of two noes in a round trip can matter, that of two round trips
    cannot**, for some states `a`, `b`, `c` that exclude one another. -/
def Premise2 : Prop :=
  ∃ a b c : W.State, Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
    OrderMatters ans a b c ∧ RoundTripsExchange ans a b c

end World

end ChainLaw
