import Mathlib.Analysis.Convex.Extreme
import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Shared.Words.Gauges
import Shared.Words.Grades
import Shared.Words.Planes

/-!
# Geometry: the premises

A geometry with right angles, and numbers on it that obey the chain law.  This file says what goes in.

* **The geometry** is a lattice of elements, each with its orthogonal element (`Ortho`).  It is a projective plane,
  without any coordinates (`Ortho.IsPlane`), or it consists of the subspaces of a space of dimension at least three over
  any division ring with an involution (`Herm`, `Herm.ortho`).  The two overlap: the subspaces of a space of dimension
  three form a plane.
* **The numbers** are a *grade* (`Ortho.IsGrade`): a number for every point and every element, zero exactly at right
  angles, with the chain law.  If they obey the rule for sums as well, they are a *transition probability*
  (`Ortho.IsTransition`).  Both are written out below, in `grade_written_out` and `transition_written_out`.

Parts of this can themselves be results, from other premises:

* **A test for every pure state.**  A state space of finite dimension, in which every pure state has a least test that it
  is sure to pass, with a no that leaves alone every state that is sure to give it (`StateSpace.Tests`).  If the
  probabilities are symmetric (`Tests.Symmetric`), what a no leaves of a pure state is pure, and the axioms of the next
  item come out, with their lattice.
* **States and tests.**  A state space, its effects and its filters, with the axioms of Cassinelli and Lahti
  (`StateSpace`, `Postulate`; the numbers of the axioms are theirs).  Axiom 7 is von Neumann's projection postulate.
  Here the chain law comes out.
* **Tests alone.**  A test space with a family of weights (`TestSpace`, `TestSpace.IsFamily`).  Here the geometry comes
  out.

The words for spaces, lattices, planes, gauges and grades are in `Shared/Words/`.  What comes out is in
`Geometry/Results.lean`.
-/

set_option autoImplicit false

universe u

namespace ChainLaw

/-! ### The numbers, written out -/

section

variable {L : Type*} [Lattice L] [BoundedOrder L] (O : Ortho L)

/-- **A transition probability**: a number `p(x, P)` for every point `x` and every element `P`, with (T1) `1` exactly
    for `x ≤ P` and `0` exactly for `x ⊥ P`; (T2) the numbers for `P` and `P^⊥` add to one; (T3) **the chain law**:
    `p(x, Q) = p(x, P) p(y, Q)` for `Q ≤ P`, where `y = (x ∨ P^⊥) ∧ P` is the projection of `x` on `P`. -/
theorem transition_written_out (p : Point L → L → ℝ) : O.IsTransition p ↔
    (∀ x P, 0 ≤ p x P ∧ p x P ≤ 1) ∧
    (∀ x P, (p x P = 1 ↔ x.1 ≤ P) ∧ (p x P = 0 ↔ x.1 ≤ O.perp P)) ∧
    (∀ x P, p x P + p x (O.perp P) = 1) ∧
    ∀ (x : Point L) (P Q : L), Q ≤ P → ¬ x.1 ≤ O.perp P →
      ∀ y : Point L, y.1 = (x.1 ⊔ O.perp P) ⊓ P → p x Q = p x P * p y Q :=
  ⟨fun h => ⟨fun x P => ⟨h.nonneg x P, h.le_one x P⟩, fun x P => ⟨h.one_iff x P, h.zero_iff x P⟩, h.add, h.chain⟩,
    fun ⟨a, b, c, d⟩ => ⟨fun x P => (a x P).1, fun x P => (a x P).2, fun x P => (b x P).1, fun x P => (b x P).2,
      c, d⟩⟩

/-- **A grade**: only the zeros of (T1), and the chain law. -/
theorem grade_written_out (g : Point L → L → ℝ) : O.IsGrade g ↔
    (∀ x P, 0 ≤ g x P ∧ g x P ≤ 1) ∧
    (∀ x P, g x P = 0 ↔ x.1 ≤ O.perp P) ∧
    ∀ (x : Point L) (P Q : L), Q ≤ P → ¬ x.1 ≤ O.perp P →
      ∀ y : Point L, y.1 = (x.1 ⊔ O.perp P) ⊓ P → g x Q = g x P * g y Q :=
  ⟨fun h => ⟨fun x P => ⟨h.nonneg x P, h.le_one x P⟩, h.zero_iff, h.chain⟩,
    fun ⟨a, b, c⟩ => ⟨fun x P => (a x P).1, fun x P => (a x P).2, b, c⟩⟩

end

end ChainLaw

/-! ### Lattices -/

namespace ChainLaw

namespace Ortho

variable {L : Type*} [Lattice L] [BoundedOrder L] (O : Ortho L)

/-- **irreducible**: only `0` and `1` are central, where `c` is central if `P = (P ∧ c) ∨ (P ∧ c^⊥)` for all `P` -/
def IsIrred : Prop := (⊥ : L) ≠ ⊤ ∧ ∀ c : L, (∀ P, (P ⊓ c) ⊔ (P ⊓ O.perp c) = P) → c = ⊥ ∨ c = ⊤

/-- **atomistic**: an element is determined by the points below it -/
def IsAtomistic (_ : Ortho L) : Prop := ∀ P Q : L, (∀ x : Point L, x.1 ≤ P → x.1 ≤ Q) → P ≤ Q

/-- **the covering property**: the join with a point that does not lie below covers -/
def IsCovering (_ : Ortho L) : Prop := ∀ (x : Point L) (P : L), ¬ x.1 ≤ P → P ⋖ P ⊔ x.1

end Ortho

end ChainLaw

/-! ### States, effects, propositions and filters: the axioms of Cassinelli and Lahti -/

namespace ChainLaw

/-- **Axiom 2**: a real normed space `W` with a closed generating cone `W⁺`, the intensity `e`, and the base
    norm, that is, `‖w‖` is the infimum of the numbers `e(a) + e(b)` over all `a, b` in the cone with
    `w = a - b`. -/
structure StateSpace (W : Type*) [NormedAddCommGroup W] [NormedSpace ℝ W] where
  cone : Set W
  e : W →L[ℝ] ℝ
  add_mem : ∀ {v w}, v ∈ cone → w ∈ cone → v + w ∈ cone
  smul_mem : ∀ {r : ℝ} {v}, 0 ≤ r → v ∈ cone → r • v ∈ cone
  closed : IsClosed cone
  norm_le : ∀ {a b}, a ∈ cone → b ∈ cone → ‖a - b‖ ≤ e a + e b
  norm_lt : ∀ {w : W} {r : ℝ}, ‖w‖ < r → ∃ a ∈ cone, ∃ b ∈ cone, w = a - b ∧ e a + e b < r

namespace StateSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (M : StateSpace W)

/-- **the states**: the elements of the cone with intensity one -/
def states : Set W := {α | α ∈ M.cone ∧ M.e α = 1}

/-- **the pure states**: the extreme points of the set of states -/
def pure : Set W := M.states.extremePoints ℝ

/-- **the effects** (Axiom 4): all continuous linear functionals `f` with `0 ≤ f ≤ e` on the cone -/
def effects : Set (W →L[ℝ] ℝ) := {f | ∀ w ∈ M.cone, 0 ≤ f w ∧ f w ≤ M.e w}

/-- **the propositions** that belong to a set `E` of effects: `0`, and the extreme points of `E` that are one at
    some pure state.  Axiom 4 takes all effects. -/
def propsOf (M : StateSpace W) (E : Set (W →L[ℝ] ℝ)) : Set (W →L[ℝ] ℝ) :=
    insert 0 {a | a ∈ E.extremePoints ℝ ∧ ∃ α ∈ M.pure, a α = 1}

/-- **the propositions**: `0`, and the extreme effects that are one at some pure state -/
abbrev props : Set (W →L[ℝ] ℝ) := M.propsOf M.effects

/-- **an operation**: a positive linear map that does not increase the intensity -/
structure IsOperation (φ : W →ₗ[ℝ] W) : Prop where
  pos : ∀ w ∈ M.cone, φ w ∈ M.cone
  le : ∀ w ∈ M.cone, M.e (φ w) ≤ M.e w

/-- **a filter**: an operation that is pure (P1), satisfies (F1) and (F2), and is ideal (I1).  Here `fil α`
    stands for the filter of the support of the pure state `α`, to which (I1) refers. -/
structure IsFilter (fil : W → (W →ₗ[ℝ] W)) (φ : W →ₗ[ℝ] W) : Prop extends M.IsOperation φ where
  P1 : ∀ α ∈ M.pure, ∃ r : ℝ, 0 ≤ r ∧ ∃ β ∈ M.pure, φ α = r • β
  F1 : ∀ α ∈ M.pure, M.e (φ α) = 1 → φ α = α
  F2 : ∀ α ∈ M.pure, M.e (φ (φ α)) = M.e (φ α)
  I1 : ∀ α ∈ M.pure, φ α ≠ 0 → M.e (φ α) = M.e (fil ((M.e (φ α))⁻¹ • φ α) α)

/-! #### A test for every pure state -/

/-- **A test for every pure state.**  For every pure state `x` there is a test `test x` that `x` is sure to pass, and it is
    the least of all these tests.  And there is what its no leaves: `no x` is a positive linear map, what it leaves of `w`
    has the intensity `e(w) - test x w`, and a state that is sure to give the no is left as it is. -/
structure Tests (M : StateSpace W) where
  test : W → (W →L[ℝ] ℝ)
  no : W → (W →ₗ[ℝ] W)
  effect : ∀ x ∈ M.pure, test x ∈ M.effects
  sure : ∀ x ∈ M.pure, test x x = 1
  least : ∀ x ∈ M.pure, ∀ f ∈ M.effects, f x = 1 → ∀ w ∈ M.cone, test x w ≤ f w
  maps : ∀ x ∈ M.pure, ∀ w ∈ M.cone, no x w ∈ M.cone
  weight : ∀ x ∈ M.pure, ∀ w ∈ M.cone, M.e (no x w) = M.e w - test x w
  alone : ∀ x ∈ M.pure, ∀ y ∈ M.states, test x y = 0 → no x y = y

namespace Tests

variable {M} (T : M.Tests)

/-- **The probabilities are symmetric**: `y` passes the test for `x` as often as `x` passes the test for `y`. -/
def Symmetric : Prop := ∀ x ∈ M.pure, ∀ y ∈ M.pure, T.test x y = T.test y x

/-- **Three pure states that exclude one another** -/
def Three : Prop := ∃ x ∈ M.pure, ∃ y ∈ M.pure, ∃ z ∈ M.pure, T.test x y = 0 ∧ T.test x z = 0 ∧ T.test y z = 0

/-- **No separate parts**: for any two pure states there is a pure state that excludes neither of them. -/
def Whole : Prop := ∀ x ∈ M.pure, ∀ y ∈ M.pure, ∃ z ∈ M.pure, T.test x z ≠ 0 ∧ T.test y z ≠ 0

end Tests

end StateSpace

/-- **a plane**: an element of height two, that is, one that covers an atom -/
def IsHeightTwo {L : Type*} [Lattice L] [BoundedOrder L] (T : L) : Prop := ∃ u, IsAtom u ∧ u ⋖ T

/-- **The model, with a set `E` of effects** in the place of all effects of Axiom 4: a weak* compact convex set.
    The propositions that belong to `E`, ordered as effects and with `a^⊥ = e - a`, form an atomistic
    orthomodular lattice `L`, and **Axiom 7**, the projection postulate, holds: the pure states are strongly
    ordering, the filters are sufficiently rich, (S1) and (S2), and there is a bijection `Φ` of `L` onto the
    filters with `a(α) = e(Φ(a) α)`. -/
structure PostulateBase {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (M : StateSpace W) {L : Type*}
    [Lattice L] [BoundedOrder L]
    (O : Ortho L) (E : Set (W →L[ℝ] ℝ)) where
  /-- the proposition `a` as an effect -/
  eff : L → (W →L[ℝ] ℝ)
  range : Set.range eff = M.propsOf E
  le_iff : ∀ a b, a ≤ b ↔ ∀ w ∈ M.cone, eff a w ≤ eff b w
  perp : ∀ a, eff (O.perp a) = M.e - eff a
  modular : O.Modular
  atomistic : ∀ a b : L, (∀ x : Point L, x.1 ≤ a → x.1 ≤ b) → a ≤ b
  strong : ∀ a b, (∃ α ∈ M.pure, eff a α = 1) → (∀ α ∈ M.pure, eff a α = 1 → eff b α = 1) → a ≤ b
  /-- the filter of the support of a pure state -/
  fil : W → (W →ₗ[ℝ] W)
  S1 : ∀ α ∈ M.pure, M.IsFilter fil (fil α) ∧ ∀ β ∈ M.pure, M.e (fil α β) = 1 ↔ β = α
  S2 : ∀ φ, M.IsFilter fil φ → ∃ φ', M.IsFilter fil φ' ∧ ∀ w, M.e (φ' w) = M.e w - M.e (φ w)
  Φ : L → (W →ₗ[ℝ] W)
  Φ_inj : Function.Injective Φ
  Φ_range : Set.range Φ = {φ | M.IsFilter fil φ}
  Φ_eff : ∀ a, ∀ α ∈ M.pure, eff a α = M.e (Φ a α)
  sub : E ⊆ M.effects
  weak_compact : IsCompact (WeakDual.toStrongDual ⁻¹' E : Set (WeakDual ℝ W))
  convex : Convex ℝ E

/-- **What is used of Axiom 4, part one**: `e - a - b` belongs to `E` for orthogonal propositions `a` and `b`,
    if it is an effect.  Not to pass either of two orthogonal tests is a test. -/
structure PostulateRest {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (M : StateSpace W) {L : Type*}
    [Lattice L] [BoundedOrder L]
    (O : Ortho L) (E : Set (W →L[ℝ] ℝ)) extends PostulateBase M O E where
  rest : ∀ a b, a ≤ O.perp b → M.e - eff a - eff b ∈ M.effects → M.e - eff a - eff b ∈ E

/-- **What is used of Axiom 4, part two**: the effects that see a state only through the filter of a plane
    belong to `E`.  To filter onto the face of a plane, and then to perform a test there, is a test. -/
structure PostulateOn {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (M : StateSpace W) {L : Type*}
    [Lattice L] [BoundedOrder L]
    (O : Ortho L) (E : Set (W →L[ℝ] ℝ)) extends PostulateRest M O E where
  plane : ∀ T, IsHeightTwo T → ∀ f ∈ M.effects, (∀ w, f (Φ T w) = f w) → f ∈ E

/-- **The model**: Axioms 2, 4 and 7.  By Axiom 4 all effects belong to it, so the propositions are `0` and the
    extreme effects that are one at some pure state. -/
abbrev Postulate {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (M : StateSpace W) {L : Type*} [Lattice L]
    [BoundedOrder L] (O : Ortho L) := PostulateOn M O M.effects

/-- for the set of all effects the two conditions `rest` and `plane` say nothing -/
def PostulateBase.all {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*}
    [Lattice L] [BoundedOrder L] {O : Ortho L}
    (B : PostulateBase M O M.effects) : Postulate M O :=
  { B with
    rest := fun _ _ _ h => h
    plane := fun _ _ _ h _ => h }

namespace PostulateOn

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L]
    [BoundedOrder L]
variable {O : Ortho L} {E : Set (W →L[ℝ] ℝ)} (A : PostulateOn M O E)

/-- the face `S_T` of the states that are one at `T` -/
def face (T : L) : Set W := {α | α ∈ M.states ∧ A.eff T α = 1}

/-- **(H)**: the pure states span a dense subspace, and the faces of the planes are weakly compact. -/
structure H : Prop where
  dense : Dense (Submodule.span ℝ M.pure : Set W)
  compact : ∀ T, IsHeightTwo T → IsCompact (toWeakSpace ℝ W '' A.face T)

end PostulateOn

end ChainLaw

/-! ### Test spaces -/

namespace ChainLaw

open Classical in
/-- **A test space with finite tests** on the set `X` of its outcomes: a set of nonempty finite subsets, the
    tests, that cover `X` -/
structure TestSpace (X : Type u) where
  tests : Set (Finset X)
  ne : ∀ E ∈ tests, E.Nonempty
  cover : ∀ x, ∃ E ∈ tests, x ∈ E

namespace TestSpace

attribute [local instance] Classical.propDecidable

variable {X : Type u} (S : TestSpace X)

/-- **an event** is a subset of a test -/
def IsEvent (A : Finset X) : Prop := ∃ E ∈ S.tests, A ⊆ E

/-- **complementary events**: they are disjoint and their union is a test -/
def Compl (A B : Finset X) : Prop := Disjoint A B ∧ A ∪ B ∈ S.tests

/-- **perspective events** have a common complement -/
def Persp (A B : Finset X) : Prop := ∃ C, S.Compl A C ∧ S.Compl B C

/-- **algebraic**: perspective events have the same complements -/
def Algebraic : Prop := ∀ A B, S.Persp A B → ∀ C, S.Compl A C → S.Compl B C

variable {S}

theorem Compl.symm {A B : Finset X} (h : S.Compl A B) : S.Compl B A :=
    ⟨h.1.symm, by rw [Finset.union_comm]; exact h.2⟩

theorem IsEvent.exists_compl {A : Finset X} (h : S.IsEvent A) : ∃ B, S.Compl A B := by
  obtain ⟨E, hE, sub⟩ := h
  exact ⟨E \ A, Finset.disjoint_sdiff, by rw [Finset.union_sdiff_of_subset sub]; exact hE⟩

theorem Compl.event {A B : Finset X} (h : S.Compl A B) : S.IsEvent A := ⟨_, h.2, Finset.subset_union_left⟩

theorem IsEvent.mono {A B : Finset X} (h : S.IsEvent B) (sub : A ⊆ B) : S.IsEvent A := by
  obtain ⟨E, hE, k⟩ := h; exact ⟨E, hE, sub.trans k⟩

theorem singleton_event (x : X) : S.IsEvent {x} := by
  obtain ⟨E, hE, hx⟩ := S.cover x
  exact ⟨E, hE, Finset.singleton_subset_iff.2 hx⟩

theorem Persp.symm {A B : Finset X} (h : S.Persp A B) : S.Persp B A := by obtain ⟨C, h1, h2⟩ := h; exact ⟨C, h2, h1⟩

variable (S)

/-- the events, as a type -/
def Event : Type u := {A : Finset X // S.IsEvent A}

/-- perspectivity is an equivalence relation, if the test space is algebraic -/
def setoid (h : S.Algebraic) : Setoid S.Event where
  r A B := S.Persp A.1 B.1
  iseqv :=
    { refl := fun A => by obtain ⟨C, hC⟩ := A.2.exists_compl; exact ⟨C, hC, hC⟩
      symm := Persp.symm
      trans := fun {A B D} h1 h2 => by
        obtain ⟨C, a, b⟩ := h1
        exact ⟨C, a, h _ _ h2 C b⟩ }

/-- **The logic**: the classes of perspective events -/
def Logic (h : S.Algebraic) : Type u := Quotient (S.setoid h)

variable {S} (h : S.Algebraic)

/-- the class of an event -/
def cls (A : Finset X) (hA : S.IsEvent A) : S.Logic h := Quotient.mk (S.setoid h) ⟨A, hA⟩

/-- the class of an outcome -/
def out (x : X) : S.Logic h := cls h {x} (singleton_event x)

/-- **the order**: `P ≤ Q` when `Q = P ⊕ R` for some `R`, that is, `P` and `Q` are the classes of `A` and
    `A ∪ C` for disjoint `A`, `C` with an event as union -/
instance : LE (S.Logic h) :=
  ⟨fun P Q => ∃ (A C : Finset X) (_ : Disjoint A C) (hE : S.IsEvent (A ∪ C)),
    P = cls h A (hE.mono Finset.subset_union_left) ∧ Q = cls h (A ∪ C) hE⟩

/-- **the complement** `P'`: the class of the complements of the events of `P` -/
noncomputable def compl (P : S.Logic h) : S.Logic h :=
  Quotient.lift (fun A : S.Event => cls h A.2.exists_compl.choose A.2.exists_compl.choose_spec.symm.event)
    (fun A B hAB => Quotient.sound (by
      -- a complement of `A` and a complement of `B` are both complements of `A`
      have h1 := A.2.exists_compl.choose_spec
      have h2 := B.2.exists_compl.choose_spec
      exact ⟨A.1, h1.symm, (h _ _ (Persp.symm hAB) _ h2).symm⟩)) P

/-! ### Weights -/

/-- the value of a family of weights at a set of outcomes -/
noncomputable def val (δ : X → X → ℝ) (x : X) (A : Finset X) : ℝ := ∑ y ∈ A, δ x y

/-- **A family of weights with (S) and (C)**.  Every `δ x` is a weight, that is, its values lie in `[0, 1]` and
    add up to one over every test.  (S): `δ x y = 1` exactly for `y = x`.  (C): if `δ x P > 0` for an event `A`
    of the class `P`, there is an outcome `z ≤ P` with `δ x y = δ x P · δ z y` for all outcomes `y ≤ P`. -/
structure IsFamily (δ : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ δ x y
  le_one : ∀ x y, δ x y ≤ 1
  sum : ∀ x, ∀ E ∈ S.tests, val δ x E = 1
  sharp : ∀ x y, δ x y = 1 ↔ y = x
  cond : ∀ (x : X) (A : Finset X) (hA : S.IsEvent A), 0 < val δ x A →
    ∃ z, out h z ≤ cls h A hA ∧ ∀ y, out h y ≤ cls h A hA → δ x y = val δ x A * δ z y

end TestSpace

/-! ### The factors -/

variable {F : Type u} [Lattice F] [BoundedOrder F]

/-- **the two-element lattice** -/
def Ortho.IsTwo (_ : Ortho F) : Prop := (⊥ : F) ≠ ⊤ ∧ ∀ P : F, P = ⊥ ∨ P = ⊤

/-- **a lattice `MO_κ` with `κ ≥ 2`**: every element is `0`, an atom or `1`, the join of two different atoms is
    `1`, and there are at least two pairs `{a, a^⊥}` of atoms -/
structure Ortho.IsMO (O : Ortho F) : Prop where
  rank : ∀ P : F, P = ⊥ ∨ IsAtom P ∨ P = ⊤
  join : ∀ x y : F, IsAtom x → IsAtom y → x ≠ y → x ⊔ y = ⊤
  pairs : ∃ x y : F, IsAtom x ∧ IsAtom y ∧ y ≠ x ∧ y ≠ O.perp x
  atom : ∀ x : F, IsAtom x → IsAtom (O.perp x)

end ChainLaw
