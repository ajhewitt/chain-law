# The boundary of the project

This folder says exactly what the project assumes and what it proves. It is written in [Lean](https://lean-lang.org), a language for mathematics in which a computer checks every step of every proof. It is a statement of its own. The [papers](../README.md#six-papers) explain the results in words; here you find what goes in, what comes out, and where it ends.

There are three systems. Each has its own premises and its own results, and none uses another.

| System | Premises: what goes in | Results: what comes out |
|---|---|---|
| **[Answers](Answers)** | Questions are put one after the other, and every sequence of answers has a probability. Two premises: what a state settles makes no difference to it; and the order of two noes in a round trip can matter, but that of two round trips cannot. | A complex Hilbert space of dimension at least three, the Born rule, and Lüders' change of state. |
| **[Rankings](Rankings)** | Some states exclude each other, and of two sequences of states one can be the more plausible. Six rules for this ranking and three conditions on the states, but no number. | The states are the rays of a space over the real numbers, the complex numbers or the quaternions, and the ranking is that of the Born rule. |
| **[Geometry](Geometry)** | A plane or a space with right angles, and numbers on it that obey the chain law. Or, in their place, states that can be mixed: every pure state has a test, and the probabilities are symmetric. | With a rule for sums, only the classical planes and spaces, with the Born weight. Without it, three cases. From the states the chain law itself comes out, and with three exclusive states and no separate parts only the density matrices over `ℝ`, `ℂ` and `ℍ` and the states of `H₃(𝕆)` are left. |

In each system the main result holds in both directions: what comes out also gives back what went in. And one idea goes into all three systems, the [**chain law**](../README.md#when-asking-makes-no-difference): if the end of a sequence settles the answer to a question, it makes no difference whether this question is put before. In Geometry it can also be a result, if one begins with states.

In every system the file `Premises.lean` holds what goes in, and `Results.lean` what comes out. Both can be read without reading a proof. `Limits.lean` shows why the premises are there and where the results end, `Further.lean` has more results, and `Proofs.lean` has a proof for each. The file [`Boundary.lean`](Boundary.lean) puts the main results together, as one theorem:

```lean
theorem boundary :
    (Answers.hilbert_space.{u} ∧ Answers.unique.{u}) ∧
    (Rankings.born_ranking.{v} ∧ Rankings.hilbert_space.{u}) ∧
    (Geometry.planes.{u} ∧ Geometry.spaces.{u, v} ∧ Geometry.three_cases.{u} ∧ Geometry.postulate.{u, w} ∧
      Geometry.postulate_from_tests.{w} ∧ Geometry.algebras.{w})
```

Every folder has a page like this one, with a line for each of its files. The pages of [Answers](Answers), [Rankings](Rankings) and [Geometry](Geometry) also list the results, and say for each of them in which file its proof comes together.

## Answers

### Premises

**The setting.** There are answers, each with its no, and a probability `P` for every finite sequence of answers. A question gets one of its two answers (`split`), and put again at once it gets the same answer (`again`).

```lean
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
```

A **state** is what a possible sequence leaves: the probabilities of all that may follow. A sequence `v` can lead one state to another. (`w ++ v` is the sequence `w` followed by `v`.)

```lean
def State : Type _ := {s : List A → ℝ // ∃ w, 0 < W.P w ∧ ∀ v, s v = W.P (w ++ v) / W.P w}

def State.prob (x : W.State) (v : List A) : ℝ := x.1 v

def Leads (x : W.State) (v : List A) (y : W.State) : Prop :=
  0 < x.prob v ∧ ∀ u, y.prob u = x.prob (v ++ u) / x.prob v
```

**Premise (1): what a state settles makes no difference to it.** Every state `x` has an answer `ans x` that asks for it: it is certain in `x` and in no other state. And if the answer `Q` is certain in `x`, then asking `Q` beforehand makes no difference to finding `x`. This is the chain law.

```lean
structure Premise1 (ans : W.State → A) : Prop where
  certain : ∀ x y : W.State, y.prob [ans x] = 1 ↔ y = x
  chain : ∀ (x : W.State) (Q : A), x.prob [Q] = 1 →
    ∀ w, W.P (w ++ [Q, ans x]) = W.P (w ++ [ans x])
```

**Premise (2): the order of two noes in a round trip can matter, that of two round trips cannot.** A *round trip* begins in a state `a`. It is a row of noes to states between `a` and `b`, with the no to `b` at its end, and it is possible in `a`. The premise is made for some three states `a`, `b`, `c` that exclude one another, and it speaks of the states between `a` and `c`: two noes in a round trip can lead one of them to different states in the two orders, but two round trips lead each of them to the same state in either order.

```lean
def Excludes (x y : W.State) : Prop := x.prob [ans y] = 0

def Between (a b y : W.State) : Prop :=
  ∀ z, Excludes ans z a → Excludes ans z b → Excludes ans y z

def noes (ys : List W.State) (b : W.State) : List A :=
  ys.map (fun y => W.no (ans y)) ++ [W.no (ans b)]

def Excursion (a b : W.State) (L : List A) : Prop :=
  ∃ ys : List W.State, (∀ y ∈ ys, Between ans a b y) ∧ L = noes ans ys b ∧ 0 < a.prob L

def OrderMatters (a b c : W.State) : Prop :=
  ∃ y z : W.State, Between ans a b y ∧ Between ans a b z ∧
    Excursion ans a b (noes ans [y, z] b) ∧ Excursion ans a b (noes ans [z, y] b) ∧
    ∃ x s t : W.State, Between ans a c x ∧
      Leads x (noes ans [y, z] b) s ∧ Leads x (noes ans [z, y] b) t ∧ s ≠ t

def RoundTripsExchange (a b c : W.State) : Prop :=
  ∀ L₁ L₂, Excursion ans a b L₁ → Excursion ans a b L₂ →
    ∀ x, Between ans a c x → ∃ s, Leads x (L₁ ++ L₂) s ∧ Leads x (L₂ ++ L₁) s

def Premise2 : Prop :=
  ∃ a b c : W.State, Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
    OrderMatters ans a b c ∧ RoundTripsExchange ans a b c
```

That is all. [`Premises.lean`](Answers/Premises.lean) imports the real numbers and lists, and nothing else. There is no vector in it, no complex number, and no formula for a probability.

### Results

**The two premises hold if and only if the answers are projections of a complex Hilbert space of dimension at least three, with the probabilities of the Born rule.**

```lean
def hilbert_space : Prop := ∀ (A : Type u) (W : World A), (∃ ans, W.Premise1 ans ∧ W.Premise2 ans) ↔
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (e : H) (Qh : A → H →L[ℂ] H), Rep W e Qh ∧ 3 ≤ Module.rank ℂ H
```

`Rep W e Qh` says what this means. Every answer `Q` is a projection `Qh Q`, and its no is `1 - Qh Q`. A sequence of answers has the probability `‖Q̂ₙ ⋯ Q̂₁ e‖²`, with one unit vector `e`: these are the rules of Born and Lüders. And the rays that such sequences reach are dense, and each of them has an answer of its own.

```lean
structure Rep [CompleteSpace H] (W : World A) (e : H) (Qh : A → H →L[𝕜] H) : Prop where
  unit : ‖e‖ = 1
  proj : ∀ Q, IsStarProjection (Qh Q)
  no : ∀ Q, Qh (W.no Q) = 1 - Qh Q
  born : ∀ w, W.P w = ‖apply Qh w e‖ ^ 2
  dense : Dense {v : H | ∃ (w : List A) (z : 𝕜), v = z • apply Qh w e}
  ray : ∀ w, apply Qh w e ≠ 0 →
    ∃ Q, Qh Q = (Submodule.span 𝕜 {apply Qh w e}).starProjection
```

There is only one such system, up to a unitary or antiunitary map (`unique`). [`Further.lean`](Answers/Further.lean) says what Premise (1) gives alone (`from_premise1`), and that two systems are a tensor product (`two_systems`).

### Limits

[`Limits.lean`](Answers/Limits.lean) has an example without each part of the premises: `needed_chain` and `needed_questions` for (1), `needed_order` and `needed_exchange` for (2), and `needed_again` for the setting. Two states that exclude each other, with no third, have no law at all: any numbers will do (`pairs_are_arbitrary`).

## Rankings

### Premises

**States and tests.** Some states exclude each other. If a test for the state `z` gets the answer no, a state `w` is left. A state `z` is *implied* between `x` and `y` if it is `x`, or if the answer no to `z` would lead from `x` to a state that excludes `y`. A sequence is a row of tests that all get the answer yes.

```lean
structure Excl (X : Type*) where
  perp : X → X → Prop
  symm : ∀ {x y}, perp x y → perp y x
  irrefl : ∀ x, ¬ perp x x

def Leaves (x z w : X) : Prop := E.perp w z ∧ ¬ E.perp x w ∧ ∀ y, E.perp y z → (E.perp w y ↔ E.perp x y)

def Implied (x z y : X) : Prop := z = x ∨ z ≠ x ∧ ∃ w, E.Leaves x z w ∧ E.perp y w

inductive Seq : X → X → Type _
  | nil (x : X) : Seq x x
  | cons (x : X) {y z : X} (ne : x ≠ y) (h : ¬ E.perp x y) (S : Seq y z) : Seq x z
```

**A ranking, and no numbers.** Of two sequences that begin in the state `a`, which one is the more plausible?

```lean
structure Ranking (a : X) where
  ge : E.From a → E.From a → Prop
  refl : ∀ U, ge U U
  trans : ∀ {U V W}, ge U V → ge V W → ge U W
```

**The rules.** An implied state makes no difference (R1). This is the chain law. A further yes costs (R2). An advantage makes up for some detour (R3). (`P.app S` is `P` followed by `S`, `Seq.step` is one test, `R.tie` says that two sequences tie, and `R.gt` that the one is more plausible than the other.)

```lean
def R1 : Prop := ∀ {x y z b : X} (P : E.Seq a x) (S : E.Seq y b) (xy : ¬ E.perp x y) (xz : ¬ E.perp x z)
  (zy : ¬ E.perp z y), E.Implied x z y →
    R.tie (P.app ((Seq.step xy).app S)).fr (P.app ((Seq.step xz).app ((Seq.step zy).app S))).fr

def R2 : Prop := ∀ {x y : X} (P : E.Seq a x) (h : ¬ E.perp x y), x ≠ y → R.gt P.fr (P.app (Seq.step h)).fr

def R3 : Prop := ∀ {x : X} (U : E.Seq a x) (V : E.From a), R.gt U.fr V →
  ∃ L : E.Seq x x, L.length ≠ 0 ∧ R.ge (U.app L).fr V
```

[`Premises.lean`](Rankings/Premises.lean) has three more rules, `R4` to `R6`, and three conditions on the states, `Rich`. They are needed only if there is no space to begin with.

### Results

**With a space, the rules leave only the Born rule.** On the rays of a real, complex or quaternionic inner-product space of dimension at least three, a ranking that compares any two sequences has the rules (R1) to (R3) if and only if it is the order by the products of the Born weights, `H.pi`.

```lean
def born_ranking : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {V : Type v} [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V), H.Inner → 3 ≤ Module.rank Kᵐᵒᵖ V →
    ∀ (a : Point (Submodule Kᵐᵒᵖ V)) (R : H.excl.Ranking a),
  R.Total → ((R.R1 ∧ R.R2 ∧ R.R3) ↔ ∀ U W : H.excl.From a, R.ge U W ↔ H.pi W.2 ≤ H.pi U.2)
```

From dimension four on, implied states know the amplitudes as well (`amplitudes`), and the sequences that return to their beginning tell the real numbers, the complex numbers and the quaternions apart (`returns`).

**Without a space, the space comes out.** Let the states have the three conditions, and let the ranking compare any two sequences. Then the six rules hold if and only if the states are the rays of a dense part of a Hilbert space over `ℝ`, `ℂ` or `ℍ`, two states exclude each other when their rays are orthogonal, and the ranking is the Born ranking. The space is unique (`unique`).

```lean
def hilbert_space : Prop := ∀ {X : Type u} (E : Excl X), E.Rich → ∀ (a : X) (R : E.Ranking a), R.Total →
  ((R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6) ↔ R.HasSpace ℝ ∨ R.HasSpace ℂ ∨ R.HasSpace ℍ)
```

### Limits

[`Limits.lean`](Rankings/Limits.lean) has an example for each of the six rules in which it alone fails (`needed_R1` to `needed_R6`), and examples for two of the conditions on the states. The third condition asks for four states that exclude one another; with only three the octonion plane is possible as well (`three_states`, in `Further.lean`). In dimension two the rules (R1) to (R3) leave other rankings (`dimension_two`).

## Geometry

### Premises

**A geometry.** Its elements form a lattice, and every element `P` has an orthogonal one, `P^⊥`. Two kinds are used. A *plane* is a projective plane without any coordinates. A *space* `V` has dimension at least three over any division ring with an involution, with a Hermitian form that vanishes at no vector but zero; its elements are the subspaces. The two overlap: in dimension three the subspaces of a space form a plane, and the results on both apply.

**Numbers.** There is a number for every point `x` and every element `P`. It is 0 exactly when `x` is orthogonal to `P`, and the numbers obey the chain law, at the end of this list; `y` is the projection of `x` on `P`. This is a *grade*.

```lean
theorem grade_written_out (g : Point L → L → ℝ) : O.IsGrade g ↔
    (∀ x P, 0 ≤ g x P ∧ g x P ≤ 1) ∧
    (∀ x P, g x P = 0 ↔ x.1 ≤ O.perp P) ∧
    ∀ (x : Point L) (P Q : L), Q ≤ P → ¬ x.1 ≤ O.perp P →
      ∀ y : Point L, y.1 = (x.1 ⊔ O.perp P) ⊓ P → g x Q = g x P * g y Q
```

With a rule for sums it is a *transition probability*: the number is also 1 exactly when `x` lies in `P`, and the numbers for `P` and `P^⊥` add to one.

```lean
theorem transition_written_out (p : Point L → L → ℝ) : O.IsTransition p ↔
    (∀ x P, 0 ≤ p x P ∧ p x P ≤ 1) ∧
    (∀ x P, (p x P = 1 ↔ x.1 ≤ P) ∧ (p x P = 0 ↔ x.1 ≤ O.perp P)) ∧
    (∀ x P, p x P + p x (O.perp P) = 1) ∧
    ∀ (x : Point L) (P Q : L), Q ≤ P → ¬ x.1 ≤ O.perp P →
      ∀ y : Point L, y.1 = (x.1 ⊔ O.perp P) ⊓ P → p x Q = p x P * p y Q
```

**Or states, in the place of a geometry.** The states can be mixed: they are the points of a compact convex set of finite dimension, which can be any such set (`every_body`), and the pure states are its extreme points. In Lean the states are the elements of a cone `M.cone` with the intensity `M.e` equal to one. Every pure state `x` has a test, the least of all tests that `x` is sure to pass. And the no of this test leaves alone every state that is sure to give it.

```lean
structure Tests (M : StateSpace W) where
  test : W → (W →L[ℝ] ℝ)
  no : W → (W →ₗ[ℝ] W)
  effect : ∀ x ∈ M.pure, test x ∈ M.effects
  sure : ∀ x ∈ M.pure, test x x = 1
  least : ∀ x ∈ M.pure, ∀ f ∈ M.effects, f x = 1 → ∀ w ∈ M.cone, test x w ≤ f w
  maps : ∀ x ∈ M.pure, ∀ w ∈ M.cone, no x w ∈ M.cone
  weight : ∀ x ∈ M.pure, ∀ w ∈ M.cone, M.e (no x w) = M.e w - test x w
  alone : ∀ x ∈ M.pure, ∀ y ∈ M.states, test x y = 0 → no x y = y
```

The probabilities are symmetric: `y` passes the test for `x` as often as `x` passes the test for `y`.

```lean
def Symmetric : Prop := ∀ x ∈ M.pure, ∀ y ∈ M.pure, T.test x y = T.test y x
```

Such tests are the same as complementary filters in the sense of Alfsen and Shultz for the pure states (`complementary_filters`). Nothing is said here of a geometry, of the chain law, or of what a no leaves of a pure state.

### Results

**A plane with a rule for sums is classical.** It carries a transition probability if and only if it is a part of the real, complex, quaternionic or octonion plane, and the numbers are the ones of that plane.

```lean
def planes : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}, O.IsPlane →
    ((∃ p, O.IsTransition p) ↔ O.Classical) ∧ ∀ p, O.IsTransition p → (∀ x y : Point L, p x y.1 = p y x.1) ∧
    O.IsStandard p
```

**A space with a rule for sums is real, complex or quaternionic.** Its scalars can be embedded densely in `ℝ`, `ℂ` or `ℍ`, and `p` is the Born weight.

```lean
def spaces : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)
  (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ), 3 ≤ Module.finrank Dᵐᵒᵖ V → H.ortho.IsTransition p →
    CharZero D ∧ ((∃ φ : D →+* ℝ, H.Fits p φ) ∨ (∃ φ : D →+* ℂ, H.Fits p φ) ∨ ∃ φ : D →+* ℍ, H.Fits p φ)
```

**Without a rule for sums there are three cases** (`three_cases`). The larger of two numbers takes the place of their sum. Or a power of the numbers is a transition probability. Or on every line through a point there are two orthogonal points that both get numbers as small as you like. In greater heights one of the three holds for all lines at once (`three_cases_high`).

**From the states the chain law comes out, and then a list.** What a no leaves of a pure state is pure (`purity`). The states are those of a Euclidean Jordan algebra (`jordan_algebra`). Von Neumann's projection postulate comes out, with a lattice of propositions (`postulate_from_tests`), and the chain law follows from the postulate (`postulate`). Now let three pure states exclude one another (`Three`), and let there be no separate parts (`Whole`), so that for any two pure states there is one that excludes neither of them. Then only these algebras are left:

```lean
def algebras : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {M : StateSpace W} (T : M.Tests), T.Symmetric → T.Whole → T.Three →
  ∃ n : ℕ, 3 ≤ n ∧ ((∃ Θ : W ≃ₗ[ℝ] HermMat ℝ (Fin n), T.IsMatrices Θ) ∨
    (∃ Θ : W ≃ₗ[ℝ] HermMat ℂ (Fin n), T.IsMatrices Θ) ∨ (∃ Θ : W ≃ₗ[ℝ] HermMat ℍ (Fin n), T.IsMatrices Θ) ∨
    n = 3 ∧ ∃ Θ : W ≃ₗ[ℝ] HO, T.IsOctonions Θ)
```

`T.IsMatrices Θ` says that the states are the density matrices, that the test for `x` is `ρ ↦ Re tr(ρ x)`, and that its no leaves `(1 - x) ρ (1 - x)`; `T.IsOctonions Θ` says the same in the words of `H₃(𝕆)`. All of them occur (`algebras_occur`). With only two exclusive states the states are the points of a ball (`two_states`). And if no part has only two exclusive states, the symmetry of the probabilities and the purity say the same (`symmetric_or_pure`).

**Two more ways in.** The projection postulate can be a premise itself: from the axioms of Cassinelli and Lahti for states and tests, in any dimension, the chain law comes out (`postulate`). And from tests alone, with a family of weights, the geometry comes out (`test_spaces`).

### Limits

[`Limits.lean`](Geometry/Limits.lean) says that in dimension two the chain law follows from the rest (`dimension_two`), that in dimension three neither the rule for sums nor the chain law follows from the other (`sums_and_chain_law`), and that some geometries carry no such numbers (`no_numbers`). Each of the three cases occurs, and in the third the plane need not be classical (`not_classical`). If every pure state has a test but the probabilities are not symmetric, a no can leave a mixture of a pure state (`symmetry_needed`).

## How to check it

Get a copy of this repository, [install Lean](https://lean-lang.org/install/), and in the folder `lean` run

```
lake exe cache get
lake build
```

The command `lake exe cache get` fetches [Mathlib](https://github.com/leanprover-community/mathlib4), the library of the mathematics that Lean knows already. Then `lake build` checks everything, in less than half an hour on a small machine with two processors. To check one system alone, name it: `lake build Answers` takes about five minutes.

Lean prints on what each result rests, and at the end on what the whole rests:

```
'boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three axioms of Lean's own logic, and all of Mathlib uses them. Nothing else may stand there: a gap in a proof would show as `sorryAx`, and an axiom of our own would show by its name. Whatever else a result needs stands in its statement, for you to read.

## What is outside

- **Time.** Nothing here says how a state changes while no question is put.
- **What the questions are about.** There is no position, energy or spin here, and no constant of nature.
- **Nature.** Lean checks that the results follow from the premises. Whether nature keeps to the premises is for experiments to say.

## Where to read more

The papers have the same mathematics in words, and say what it means. *Quantum kinematics from sequences of answers* is about **Answers**, and *The Born rule without probabilities* about **Rankings**. Four papers are about **Geometry**: *Filters leave pure states pure*, *Transition probabilities with the chain law fix the scalars of a Hermitian space*, *Transition probabilities on orthocomplemented projective planes* and *A trichotomy for the chain law on orthocomplemented projective planes*. They overlap, and here they are one system. What *Filters leave pure states pure* says on infinite dimension is not in this folder.

## The folders

- In the three systems, `Words` holds more definitions, and `Proofs` the work. Some statements also import files from `Proofs`, because an object such as the octonion plane has to be built before a statement can name it.
- [`Shared`](Shared) holds what more than one system uses. It has no premises. `Table` leads from numbers with the chain law to vectors over `ℝ`, `ℂ`, `ℍ` or to the octonion plane, and serves all three systems; `Space`, `Plane` and `Grade` serve Rankings and Geometry.
- [`Examples`](Examples): the numbers in the examples of the [page](../README.md).
- [`Canon`](Canon): 25 files of [*Quantum topology in Lean*](https://github.com/formal-math-library/quantum-topology), unchanged, under the licence in [`third_party`](third_party). Only the results on two systems of answers use them.

The files in this folder are licensed under the [Apache License 2.0](LICENSE), like Mathlib. All but those in `Canon` were written with Claude (Anthropic), like the pages of this repository; the author is responsible for the content.
