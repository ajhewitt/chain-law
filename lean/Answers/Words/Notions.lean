import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Answers.Results
import Answers.Words.Questions

/-!
# The notions in the other results

Definitions for `Answers.nothing_alone` (its four statements), `Answers.qubit_law` (a qubit and its rule),
`Answers.two_systems` (here and elsewhere), for the order of two noes and of two round trips, and for the source of
the chain law, and a mixture of two worlds.
This file holds definitions only.
-/

set_option autoImplicit false

universe u

open scoped InnerProductSpace

namespace ChainLaw.World

/-! ### `Answers.nothing_alone` -/

section

variable {A : Type*} (W : World A)

/-- (i) Two different questions, each open in some state, have no order. -/
def TwoFree : Prop := ∃ Q R, ¬ W.SameQuestion Q R ∧ (∃ x : W.State, OpenIn x Q) ∧
  (∃ x : W.State, OpenIn x R) ∧ W.NoOrder Q R

/-- (iii) Some answer does not wipe out what came before: more than one state can be left by it, and
    the opposite answer is possible in some state. -/
def Spares : Prop := ∃ Q, (∃ x y s t : W.State, Leads x [Q] s ∧ Leads y [Q] t ∧ s ≠ t) ∧
  ∃ x : W.State, 0 < x.prob [W.no Q]

/-- (iv) Three states exclude one another. -/
def ThreeStates (ans : W.State → A) : Prop :=
  ∃ a b c : W.State, Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c

end

/-! ### `Answers.qubit_law` -/

section

variable {A : Type u}

/-- Some questions form a **qubit**: each is open in some state, at least two are different, and the
    probability of an answer `Z` to one of them in a state in which the answer `Y` to one of them is
    certain depends on `Y` and `Z` alone; it is `q Y Z`. -/
structure Qubit (W : World A) (S : Set A) (q : A → A → ℝ) : Prop where
  closed : ∀ Y ∈ S, W.no Y ∈ S
  openIn : ∀ Y ∈ S, ∃ x : W.State, OpenIn x Y
  two : ∃ Y ∈ S, ∃ Z ∈ S, ¬ W.SameQuestion Y Z
  prob : ∀ Y ∈ S, ∀ Z ∈ S, ∀ x : W.State, x.prob [Y] = 1 → x.prob [Z] = q Y Z

/-- **The rule** `q(Y, Z) = (1 + n_Y · n_Z)/2 = cos²(θ/2)` with unit vectors `n_Y` of a real Hilbert
    space, `n_{Y'} = -n_Y`. -/
def Rule (W : World A) (S : Set A) (q : A → A → ℝ) : Prop :=
  ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
    (n : A → E), (∀ Y ∈ S, ‖n Y‖ = 1 ∧ n (W.no Y) = -n Y) ∧
      ∀ Y ∈ S, ∀ Z ∈ S, q Y Z = (1 + ⟪n Y, n Z⟫_ℝ) / 2 ∧
        q Y Z = Real.cos (InnerProductGeometry.angle (n Y) (n Z) / 2) ^ 2

end

/-! ### `Answers.two_systems` -/

section

variable {A : Type*}

/-- **No gaps**: every projection belongs to an answer. -/
def Gapless {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Qh : A → H →L[ℂ] H) : Prop := ∀ P : H →L[ℂ] H, IsStarProjection P → ∃ Q, Qh Q = P

/-- An answer is trivial if it is certain in every state or in none. -/
def Trivial (W : World A) (Q : A) : Prop := (∀ x : W.State, x.prob [Q] = 1) ∨ ∀ x : W.State, x.prob [Q] = 0

/-- Two sets of questions, *here* and *elsewhere*: each consists of all questions that have no order
    with any question of the other, and only trivial questions are in both. -/
structure Split (W : World A) (here elsewhere : Set A) : Prop where
  here_iff : ∀ Q, Q ∈ here ↔ ∀ Q' ∈ elsewhere, W.NoOrder Q Q'
  elsewhere_iff : ∀ Q', Q' ∈ elsewhere ↔ ∀ Q ∈ here, W.NoOrder Q Q'
  trivial : ∀ Q, Q ∈ here → Q ∈ elsewhere → W.Trivial Q

/-- (ii) Some answer here, possible in some state, fixes all probabilities here: each answer here has
    the same probability in all states in which it is certain. -/
def FixesAll (W : World A) (here : Set A) : Prop :=
  ∃ Q ∈ here, (∃ x : W.State, 0 < x.prob [Q]) ∧
    ∀ Z ∈ here, ∀ x y : W.State, x.prob [Q] = 1 → y.prob [Q] = 1 → x.prob [Z] = y.prob [Z]

end

/-! ### The order of two noes, and of two round trips -/

section

variable {A : Type*} {W : World A} (ans : W.State → A)

/-- The order of two noes can matter, for the states `a`, `b`, `c`. -/
def OrderCanMatter (a b c : W.State) : Prop :=
  ∃ x y z : W.State, Between ans a c x ∧ Between ans a b y ∧ Between ans a b z ∧ OrderMatters ans b x y z

/-- An excursion, or round trip: noes to states between `a` and `b`, and at the end the no to
    `b`, that are possible in `a`. -/
def Excursion (a b : W.State) (L : List A) : Prop :=
  ∃ ys : List W.State, (∀ y ∈ ys, Between ans a b y) ∧ L = noes ans ys b ∧ 0 < a.prob L

/-- Any two round trips can be exchanged in every state between `a` and `c`. -/
def RoundTripsExchange (a b c : W.State) : Prop :=
  ∀ L₁ L₂, Excursion ans a b L₁ → Excursion ans a b L₂ → ∀ x, Between ans a c x → Exchange x L₁ L₂

/-- `y` is strictly between `a` and `b`: it is between them, and it is neither of them. -/
def StrictlyBetween (a b y : W.State) : Prop := Between ans a b y ∧ y ≠ a ∧ y ≠ b

/-- Seven states, as in the second premise of the reconstruction: `a`, `b` and `c` exclude one another, `y` and `z` are strictly between `a`
    and `b`, and `s` and `t` strictly between `b` and `c`. -/
structure Seven (a b c y z s t : W.State) : Prop where
  exclude : Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c
  way : StrictlyBetween ans a b y ∧ StrictlyBetween ans a b z
  after : StrictlyBetween ans b c s ∧ StrictlyBetween ans b c t

/-- The probability of noes to `y`, `z`, `b`, `s` and `t`, one after the other, and to find the state `x` again after them -/
def found (y z b s t x : W.State) : ℝ := x.prob (noes ans [y, z, b, s] t ++ [ans x])

end

/-! ### The source of the chain law -/

section

variable {A : Type*} (W : World A)

/-- A question makes no difference if its answer is settled by what came before. -/
def Settled : Prop := ∀ u Q, W.P (u ++ [W.no Q]) = 0 → ∀ v, W.P (u ++ Q :: v) = W.P (u ++ v)

/-- `R` agrees with `Q` in the own state: if the question of `Q` is put before that of `R`, then after `Q` the
    answer `R` is certain, and after the no to `Q` the no to `R` is certain. -/
def Twin (Q R : A) : Prop := W.P [Q, W.no R] = 0 ∧ W.P [W.no Q, R] = 0

/-- A set of questions by itself. -/
def restrict (here : Set A) (closed : ∀ Q ∈ here, W.no Q ∈ here) : World here where
  no Q := ⟨W.no Q, closed Q Q.2⟩
  no_no Q := Subtype.ext (W.no_no Q)
  no_ne Q h := W.no_ne Q (congrArg Subtype.val h)
  P w := W.P (w.map Subtype.val)
  nonneg w := W.nonneg _
  le_one w := W.le_one _
  nil := W.nil
  split w Q := by simp only [List.map_append, List.map_cons, List.map_nil]; exact W.split _ _
  again w Q := by simp only [List.map_append, List.map_cons, List.map_nil]; exact W.again _ _

/-! ### Mixtures -/

variable {W}

/-- A mixture of two worlds with the same answers. -/
noncomputable def mix (W₁ W₂ : World A) (h : W₁.no = W₂.no) : World A where
  no := W₁.no
  no_no := W₁.no_no
  no_ne := W₁.no_ne
  P w := (W₁.P w + W₂.P w) / 2
  nonneg w := by have := W₁.nonneg w; have := W₂.nonneg w; positivity
  le_one w := by have := W₁.le_one w; have := W₂.le_one w; linarith
  nil := by rw [W₁.nil, W₂.nil]; norm_num
  split w Q := by
    have a := W₁.split w Q; have b := W₂.split w Q
    rw [← h] at b; linarith
  again w Q := by
    have a := W₁.again w Q; have b := W₂.again w Q
    rw [← h] at b; rw [a, b]; norm_num

end

end ChainLaw.World
