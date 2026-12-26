import Shared.Words.Spaces

/-!
# Rankings: the premises

Which of two sequences of states is the more plausible?  This file says what goes in.  No number is given to anything.

* **States and sequences.**  A set `X` of states with a relation of exclusion (`Excl`).  A no to `z` *leaves* a state
  (`Excl.Leaves`), and a state is *implied* between two others (`Excl.Implied`).  A sequence of states stands for tests
  that all have the answer yes (`Excl.Seq`).
* **A ranking** of the sequences that begin in one state (`Excl.Ranking`), and six rules for it, `R1` to `R6`.
* **Conditions on the states**, (X1) to (X3): `Excl.Rich`.
* **The rays of a space** as states: `Herm.excl`.  The spaces are those of `Shared/Words/Spaces.lean`.

There are two ways to begin.  With a space, the states are its rays, and the rules (R1) to (R3) are enough.
Without a space, the states have (X1) to (X3) and the ranking has all six rules.  What comes out is in
`Rankings/Results.lean`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw

/-- **States with a relation of exclusion** -/
structure Excl (X : Type*) where
  perp : X → X → Prop
  symm : ∀ {x y}, perp x y → perp y x
  irrefl : ∀ x, ¬ perp x x

namespace Excl

variable {X : Type*} (E : Excl X)

/-- The exclusion of `z` leaves the state `w` of `x`: `w` excludes `z`, the step from `x` to `w` is
    possible, and every `y` that excludes `z` excludes `w` exactly when it excludes `x`. -/
def Leaves (x z w : X) : Prop := E.perp w z ∧ ¬ E.perp x w ∧ ∀ y, E.perp y z → (E.perp w y ↔ E.perp x y)

/-- **`z` is implied between `x` and `y`**, for possible steps from `x` to `y` and to `z`: `z = x`, or the
    exclusion of `z` leaves of `x` a state that excludes `y`. -/
def Implied (x z y : X) : Prop := z = x ∨ z ≠ x ∧ ∃ w, E.Leaves x z w ∧ E.perp y w

/-- **The sequences** from `x` to `y`: every step is possible and leads to another state. -/
inductive Seq : X → X → Type _
  | nil (x : X) : Seq x x
  | cons (x : X) {y z : X} (ne : x ≠ y) (h : ¬ E.perp x y) (S : Seq y z) : Seq x z

namespace Seq

variable {E}

/-- one sequence after the other -/
def app {x y z : X} : E.Seq x y → E.Seq y z → E.Seq x z
  | nil _, S => S
  | cons x ne h P, S => cons x ne h (P.app S)

open Classical in
/-- the step from `x` to `y`; it is no step if `x = y` -/
def step {x y : X} (h : ¬ E.perp x y) : E.Seq x y :=
  if e : x = y then e ▸ nil x else cons x e h (nil y)

/-- a sequence read backwards -/
def rev {x y : X} : E.Seq x y → E.Seq y x
  | nil x => nil x
  | cons x ne h P => P.rev.app (cons _ ne.symm (fun k => h (E.symm k)) (nil x))

/-- The product of the values of the steps, the later ones on the left -/
def val {M : Type*} [Monoid M] (c : X → X → M) {x y : X} : E.Seq x y → M
  | nil _ => 1
  | cons (y := y) x _ _ S => S.val c * c x y

/-- the number of steps -/
def length {x y : X} : E.Seq x y → ℕ
  | nil _ => 0
  | cons _ _ _ S => S.length + 1

/-- **`U ≈ V`**: `U` turns into `V` by inserting and deleting implied states. -/
inductive Eqv : {x y : X} → E.Seq x y → E.Seq x y → Prop
  | refl {x y : X} (U : E.Seq x y) : Eqv U U
  | symm {x y : X} {U V : E.Seq x y} : Eqv U V → Eqv V U
  | trans {x y : X} {U V W : E.Seq x y} : Eqv U V → Eqv V W → Eqv U W
  | ins {a b x y z : X} (P : E.Seq a x) (S : E.Seq y b) (xy : ¬ E.perp x y) (xz : ¬ E.perp x z)
      (zy : ¬ E.perp z y) (i : E.Implied x z y) :
      Eqv (P.app ((step xy).app S)) (P.app ((step xz).app ((step zy).app S)))

end Seq

/-! ### Rankings -/

/-- the sequences that begin in `a`, whatever their ends -/
abbrev From (a : X) : Type _ := Σ y, E.Seq a y

/-- a sequence that begins in `a` -/
abbrev Seq.fr {E : Excl X} {a y : X} (U : E.Seq a y) : E.From a := ⟨y, U⟩

/-- **A ranking at `a`**: a reflexive and transitive relation on the sequences that begin in `a`.
    `ge U V` reads "`U` is at least as plausible as `V`". -/
structure Ranking (a : X) where
  ge : E.From a → E.From a → Prop
  refl : ∀ U, ge U U
  trans : ∀ {U V W}, ge U V → ge V W → ge U W

namespace Ranking

variable {E} {a : X} (R : E.Ranking a)

/-- a tie -/
def tie (U V : E.From a) : Prop := R.ge U V ∧ R.ge V U
/-- more plausible -/
def gt (U V : E.From a) : Prop := R.ge U V ∧ ¬ R.ge V U
/-- any two sequences can be compared -/
def Total : Prop := ∀ U V, R.ge U V ∨ R.ge V U

/-- **(R1) Implied states** make no difference. -/
def R1 : Prop := ∀ {x y z b : X} (P : E.Seq a x) (S : E.Seq y b) (xy : ¬ E.perp x y) (xz : ¬ E.perp x z)
  (zy : ¬ E.perp z y), E.Implied x z y →
    R.tie (P.app ((Seq.step xy).app S)).fr (P.app ((Seq.step xz).app ((Seq.step zy).app S))).fr

/-- **(R2) Cost**: a further yes at the end costs. -/
def R2 : Prop := ∀ {x y : X} (P : E.Seq a x) (h : ¬ E.perp x y), x ≠ y → R.gt P.fr (P.app (Seq.step h)).fr

/-- **(R3) Advantage**: an advantage makes up for some detour. -/
def R3 : Prop := ∀ {x : X} (U : E.Seq a x) (V : E.From a), R.gt U.fr V →
  ∃ L : E.Seq x x, L.length ≠ 0 ∧ R.ge (U.app L).fr V

/-- **(R4) Continuation**: a comparison does not depend on what comes before or after. -/
def R4 : Prop :=
  (∀ {x y : X} (U V : E.Seq a x) (W : E.Seq x y), R.ge U.fr V.fr ↔ R.ge (U.app W).fr (V.app W).fr) ∧
    ∀ (W : E.Seq a a) (U V : E.From a), R.ge U V ↔ R.ge (W.app U.2).fr (W.app V.2).fr

end Ranking

/-- a sequence that returns, `n` times -/
def Seq.pow {E : Excl X} {a : X} (L : E.Seq a a) : ℕ → E.Seq a a
  | 0 => .nil a
  | n + 1 => L.app (Seq.pow L n)

/-- **(R5) Long run**: detours add up. -/
def Ranking.R5 {E : Excl X} {a : X} (R : E.Ranking a) : Prop :=
  ∀ (L : E.Seq a a), L.length ≠ 0 → ∀ V : E.From a, ∃ n, R.ge V (L.pow n).fr

/-- the line through two states, `{x, y}^⊥⊥` -/
def Line (x y : X) : Set X := {z | ∀ t, E.perp t x → E.perp t y → E.perp t z}

/-- the detour from `a` to `y` and back -/
def Seq.back {E : Excl X} {a y : X} (h : ¬ E.perp a y) : E.Seq a a :=
  (Seq.step h).app (Seq.step fun k => h (E.symm k))

/-- **(R6) Alternatives**: on one line through `a`, the two alternatives of a test are not both
    arbitrarily implausible. -/
def Ranking.R6 {E : Excl X} {a : X} (R : E.Ranking a) : Prop :=
  ∃ (b : X) (T : E.Seq a a), b ≠ a ∧ ∀ y y', y ∈ E.Line a b → y' ∈ E.Line a b → E.perp y y' → y ≠ a →
    ∀ (h : ¬ E.perp a y) (h' : ¬ E.perp a y'), R.ge (Seq.back h).fr T.fr ∨ R.ge (Seq.back h').fr T.fr

/-- **(X1)–(X3)**: any two states are joined by a sequence, the answer no always leaves a state, and
    there are four states that exclude one another. -/
structure Rich : Prop where
  conn : ∀ x y, Nonempty (E.Seq x y)
  leaves : ∀ {x z}, x ≠ z → ∃ w, E.Leaves x z w
  four : ∃ a b c d, E.perp a b ∧ E.perp a c ∧ E.perp a d ∧ E.perp b c ∧ E.perp b d ∧ E.perp c d

/-- **(X1), (X2) and three states that exclude one another**, as in `three_states` -/
structure Rich3 : Prop where
  conn : ∀ x y, Nonempty (E.Seq x y)
  leaves : ∀ {x z}, x ≠ z → ∃ w, E.Leaves x z w
  three : ∃ a b c, E.perp a b ∧ E.perp a c ∧ E.perp b c

variable {E} in
theorem Rich.toThree (h : E.Rich) : E.Rich3 :=
  ⟨h.conn, h.leaves, by obtain ⟨a, b, c, _, ab, ac, _, bc, _⟩ := h.four; exact ⟨a, b, c, ab, ac, bc⟩⟩

end Excl

/-! ### On a Hermitian space -/

namespace Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]

/-- **The states are the rays**, and two rays exclude each other if they are orthogonal. -/
def excl (H : Herm D V) : Excl (Point (Submodule Dᵐᵒᵖ V)) where
  perp x y := ∀ u ∈ x.1, ∀ v ∈ y.1, H.form u v = 0
  symm h u hu v hv := by rw [H.symm v u, h v hv u hu, star_zero]
  irrefl x h := by
    obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff x.1).1 x.2.1
    exact hw0 (H.aniso w (h w hw w hw))

end Herm

end ChainLaw
