# The boundary of the project

This folder says exactly what the project assumes and what it proves. It is written in [Lean](https://lean-lang.org), a language for mathematics in which a computer checks every step of every proof. It is a statement of its own. The [papers](../README.md#six-papers) explain the results in words; here you find what goes in, what comes out, and where it ends.

The boundary is one theorem. Questions are put one after the other, and of two sequences of answers one is the more plausible.

| | | File |
|---|---|---|
| **What goes in** | Ten clauses on this ranking: six in general, and two premises of two parts each. No number is given to anything. | [`Premises`](Reconstruction/Premises.lean) |
| **What comes out** | A complex Hilbert space of dimension at least three, and only one. The states are rays in it, as close as you like to every ray. Answers change them by the rule of Lüders, and the probabilities of the Born rule are the only ones that fit the ranking. | [`Results`](Reconstruction/Results.lean) |
| **What can be left out** | Nothing. For each clause there is a ranking that has the other nine and does not come from a complex Hilbert space. | [`Limits`](Reconstruction/Limits.lean) |

The theorem holds in both directions: what comes out also gives back what went in. The file [`Boundary.lean`](Boundary.lean) puts it together:

```lean
theorem boundary :
    Reconstruction.space.{u} ∧ Reconstruction.born.{u} ∧ Reconstruction.states.{u} ∧ Reconstruction.unique.{u} ∧
      Reconstruction.occurs.{u} ∧ Reconstruction.minimal ∧ Reconstruction.return_needed
```

The page of the folder [`Reconstruction`](Reconstruction/README.md) says the same in words, and gives the proof in outline.

## What goes in

**Answers.** Every answer has its no, and there is a relation between the finite sequences of answers: `ge w v` says that `w` is at least as plausible as `v`.

```lean
structure Plausibility (A : Type*) where
  no : A → A
  no_no : ∀ Q, no (no Q) = Q
  ge : List A → List A → Prop
```

**A ranking.** A sequence is *possible* if it is more plausible than some other one. Any two sequences can be compared. To have asked nothing is possible. A question put again at once gets the same answer. And if one answer is the more plausible, its no is the less plausible. (`w ++ v` is the sequence `w` followed by `v`.)

```lean
def Possible (w : List A) : Prop := ∃ v, ¬ R.ge v w

def Total : Prop := ∀ w v, R.ge w v ∨ R.ge v w

def Transitive : Prop := ∀ w v u, R.ge w v → R.ge v u → R.ge w u

def Start : Prop := R.Possible []

def Again : Prop := ∀ v w Q, R.ge v (w ++ [Q, R.no Q])

def Reverse : Prop := ∀ w Q S, R.ge (w ++ [Q]) (w ++ [S]) → R.ge (w ++ [R.no S]) (w ++ [R.no Q])
```

A **state** is what a possible sequence leaves: the ranking of all that may follow. A sequence `v` can lead one state to another.

```lean
def State : Type _ := {s : List A → List A → Prop // ∃ w, R.Possible w ∧ ∀ v v', s v v' ↔ R.ge (w ++ v) (w ++ v')}

def State.Possible (x : R.State) (v : List A) : Prop := ∃ u, ¬ x.1 u v

def State.Certain (x : R.State) (Q : A) : Prop := x.1 [Q] []

def Leads (x : R.State) (v : List A) (y : R.State) : Prop := x.Possible v ∧ ∀ u u', y.1 u u' ↔ x.1 (v ++ u) (v ++ u')
```

**An advantage adds up.** Let two sequences lead a state back to itself, and let one be the more plausible. Repeated often enough, its advantage makes up for anything that is possible. (`times n u` is the sequence `u`, `n` times.)

```lean
def AddsUp : Prop := ∀ (x : R.State) u v t, Leads x u x → Leads x v x → ¬ x.1 v u → x.Possible t →
  ∃ n, x.1 (times n u ++ t) (times n v)
```

**Premise (1): a state cannot remember being asked what it knows.** Every state `x` has an answer `ans x` that asks for it: it is certain in `x` and in no other state. And if the answer `Q` is certain in `x`, then asking `Q` beforehand makes no difference to finding `x`. This is the [**chain law**](../README.md#when-asking-makes-no-difference).

```lean
def Asks : Prop := ∀ x y : R.State, y.Certain (ans x) ↔ y = x

def Chain : Prop := ∀ (x : R.State) (Q : A), x.Certain Q →
  ∀ w, R.ge (w ++ [Q, ans x]) (w ++ [ans x]) ∧ R.ge (w ++ [ans x]) (w ++ [Q, ans x])
```

**Premise (2): a round trip can remember which way it went, but not when.** The order of two noes in some round trip matters, the order of this round trip and any other does not. A round trip begins in a state `a`, which excludes a state `b`. It is a row of noes to states between `a` and `b`, with the no to `b` at its end, and it is possible in `a`. That it leads back to `a` is a result (`round_trips`). The premise is made for some two states `a` and `b`, for one round trip, `y`′ `z`′ `b`′, and for one state `x`. If the noes to `y` and `z` change places, the round trip leads `x` to a different state. But whether it is made before or after another round trip, `x` is led to the same state.

```lean
def Excludes (x y : R.State) : Prop := ¬ x.Possible [ans y]

def Between (a b y : R.State) : Prop := ∀ z, Excludes ans z a → Excludes ans z b → Excludes ans y z

def noes (ys : List R.State) (b : R.State) : List A := ys.map (fun y => R.no (ans y)) ++ [R.no (ans b)]

def Excursion (a b : R.State) (L : List A) : Prop :=
  ∃ ys : List R.State, (∀ y ∈ ys, Between ans a b y) ∧ L = noes ans ys b ∧ a.Possible L

def OrderMatters (a b x y z : R.State) : Prop :=
  Between ans a b y ∧ Between ans a b z ∧ Excursion ans a b (noes ans [y, z] b) ∧ Excursion ans a b (noes ans [z, y] b) ∧
    ∃ s t : R.State, Leads x (noes ans [y, z] b) s ∧ Leads x (noes ans [z, y] b) t ∧ s ≠ t

def Exchanges (a b x y z : R.State) : Prop :=
  ∀ L, Excursion ans a b L → ∃ s : R.State, Leads x (noes ans [y, z] b ++ L) s ∧ Leads x (L ++ noes ans [y, z] b) s

def Premise2 : Prop := ∃ a b x y z : R.State, Excludes ans a b ∧ OrderMatters ans a b x y z ∧ Exchanges ans a b x y z
```

That is all. [`Premises.lean`](Reconstruction/Premises.lean) imports lists, and nothing else. There is no real number in it, no vector, and no probability.

## What comes out

**The premises hold if and only if the answers are projections of a complex Hilbert space of dimension at least three, among them the projection on every state, the states are dense among the rays, and the more plausible sequence is the one with the greater Born probability.**

```lean
def space : Prop := ∀ (A : Type u) (R : Plausibility A), (R.Ranks ∧ R.AddsUp ∧ ∃ ans, R.Premise1 ans ∧ R.Premise2 ans) ↔
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (e : H) (Qh : A → H →L[ℂ] H),
    R.Kinematics e Qh
```

`R.Kinematics e Qh` says what this means. Every answer `Q` is a projection `Qh Q`, and its no is `1 - Qh Q`. The sequences are ranked by `‖Q̂ₙ ⋯ Q̂₁ e‖²`, with one unit vector `e`. The rays that sequences reach are dense, and each of them has an answer of its own.

```lean
structure Kinematics [CompleteSpace H] (R : Plausibility A) (e : H) (Qh : A → H →L[ℂ] H) : Prop where
  three : 3 ≤ Module.rank ℂ H
  unit : ‖e‖ = 1
  proj : ∀ Q, IsStarProjection (Qh Q)
  no : ∀ Q, Qh (R.no Q) = 1 - Qh Q
  born : ∀ w v, R.ge w v ↔ ‖apply Qh v e‖ ^ 2 ≤ ‖apply Qh w e‖ ^ 2
  dense : Dense {v : H | ∃ (w : List A) (z : ℂ), v = z • apply Qh w e}
  ray : ∀ w, apply Qh w e ≠ 0 → ∃ Q, Qh Q = (Submodule.span ℂ {apply Qh w e}).starProjection
```

**A ranking has one and only one assignment of probabilities, that of the Born rule.** Nothing is asked of the numbers but that they order the sequences in the same way, and that those of an answer and its no add up.

```lean
structure Probabilities (R : Plausibility A) (P : List A → ℝ) : Prop where
  nonneg : ∀ w, 0 ≤ P w
  nil : P [] = 1
  split : ∀ w Q, P (w ++ [Q]) + P (w ++ [R.no Q]) = P w
  order : ∀ w v, R.ge w v ↔ P v ≤ P w

def born : Prop := ∀ (A : Type u) (R : Plausibility A) (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (e : H) (Qh : A → H →L[ℂ] H), R.Kinematics e Qh → ∀ P : List A → ℝ, R.Probabilities P ↔ ∀ w, P w = ‖apply Qh w e‖ ^ 2
```

The states are rays, and answers change them by the rule of Lüders (`states`). There is only one such space, up to a unitary or antiunitary map (`unique`). And every complex Hilbert space of dimension at least three comes out in this way (`occurs`).

## Nothing can be left out

For every clause there is a ranking in which the other nine hold, with three states that exclude one another, and in which all ten cannot hold (`minimal`). Each is the Born ranking of all projections in three dimensions, with one thing changed:

| Clause | What is changed |
|---|---|
| Any two sequences can be compared | Sequences tie only if they lead to the same state |
| The comparison is transitive | Possible sequences tie if their lengths differ by two or more |
| To have asked nothing is possible | The empty sequence comes after all others |
| A question put again at once gets the same answer | A coin can be tossed at any time |
| The more plausible the yes, the less plausible the no | Among ties, the sequences that lead to one chosen state come before the others |
| An advantage adds up | The answers depend on a number *n*, and one sequence comes before another if it does so for almost all *n* |
| (1) Every state has a question of its own | The answer that asks for the state at the start is taken away |
| (1) The chain law | There is a question that is always answered yes and after which all starts anew |
| (2) The order of the two noes matters | Real instead of complex numbers |
| (2) The round trip can be exchanged with every other | Quaternions instead of complex numbers |

That `a` excludes `b` has to be said, too. There is a ranking in which all ten clauses hold for states of which `a` does not exclude `b`, and in which something impossible becomes possible again (`return_needed`).

Some things need not be said, because they follow. What is impossible stays impossible, and a further answer never makes a sequence more plausible. What follows two sequences that lead to the same state makes no difference to their comparison. Some three states exclude one another. And any two round trips can be exchanged, in every state, although Premise (2) asks this of one round trip and one state only. These results are in [`Further.lean`](Reconstruction/Further.lean).

## Three systems

The proof stands on the systems Answers and Rankings, and from Geometry it takes the three cases. Each system has premises and results of its own and can be read alone. Its page says in full what goes in and what comes out.

| System | What goes in | What comes out |
|---|---|---|
| **[Answers](Answers/README.md)** | Every sequence of answers has a probability. Two premises: a state cannot remember being asked what it knows; and a round trip can remember which way it went, but not when. | A complex Hilbert space of dimension at least three, the Born rule, and Lüders' change of state. |
| **[Rankings](Rankings/README.md)** | Some states exclude each other, and of two sequences of states one can be the more plausible. Six rules for this ranking and three conditions on the states. | The states are rays of a Hilbert space over the real numbers, the complex numbers or the quaternions, as close as you like to every ray, and the ranking is that of the Born rule. |
| **[Geometry](Geometry/README.md)** | A plane or a space with right angles, and numbers on it that obey the chain law. Or, in their place, states that can be mixed: every pure state has a test, and the probabilities are symmetric. | With a rule for sums, only the classical planes and spaces, with the Born weight. Without it, three cases. From the states the chain law itself comes out, and with three exclusive states and no separate parts only the density matrices over `ℝ`, `ℂ` and `ℍ` and the states of `H₃(𝕆)` are left. |

One idea goes into all of them, the chain law: if the end of a sequence settles the answer to a question, it makes no difference whether this question is put before. In Geometry it can also be a result, if one begins with states.

In every folder the file `Premises.lean` holds what goes in, and `Results.lean` what comes out. Both can be read without reading a proof. `Limits.lean` shows why the premises are there and where the results end, `Further.lean` has more results, and `Proofs.lean` has a proof for each.

## How to check it

You need not run anything to know that the library passes. A machine of GitHub has built it from scratch and checked it with two programs, one of which shares no code with Lean. The [certificate](certificate/certificate.txt) says what came out. It is signed, and the signature shows that it comes from this run and not from us. With the [command line program of GitHub](https://cli.github.com) you can confirm this in the folder [`certificate`](certificate):

```
gh attestation verify certificate.txt --repo ajhewitt/chain-law
```

Beside the [release](https://github.com/ajhewitt/chain-law/releases/latest) lies a file with the theorem and its whole proof.

To check the library yourself, get a copy of this repository, [install Lean](https://lean-lang.org/install/), and in the folder `lean` run

```
lake exe cache get
lake build
```

The command `lake exe cache get` fetches [Mathlib](https://github.com/leanprover-community/mathlib4), the library of the mathematics that Lean knows already. Then `lake build` checks everything, in about twenty minutes on a small machine with two processors. To check the theorem alone, name it: `lake build Boundary`.

Lean prints on what each result rests, and at the end on what the theorem rests:

```
'boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the three axioms of Lean's own logic, and all of Mathlib uses them. Nothing else may stand there: a gap in a proof would show as `sorryAx`, and an axiom of our own would show by its name. Whatever else a result needs stands in its statement, for you to read.

**How long is it?** The theorem with all its definitions takes about 95 lines of Lean, in the three files of the table at the top. These are for you to read, because Lean cannot know whether they say what you mean. The proof uses about 22,000 lines, and the whole folder has about 80,000. These Lean has checked. Comments, blank lines and Mathlib are not counted.

## What is outside

- **Time.** Nothing here says how a state changes while no question is put.
- **What the questions are about.** There is no position, energy or spin here, and no constant of nature.
- **Nature.** Lean checks that the results follow from the premises. Whether nature keeps to the premises is for experiments to say.

## Where to read more

The theorem ties the papers together and is in none of them; its page is that of the folder [`Reconstruction`](Reconstruction/README.md). The papers have the mathematics of the three systems in words, and say what it means. *Quantum kinematics from sequences of answers* is about **Answers**, and *The Born rule without probabilities* about **Rankings**. Four papers are about **Geometry**: *Filters leave pure states pure*, *Transition probabilities with the chain law fix the scalars of a Hermitian space*, *Transition probabilities on orthocomplemented projective planes* and *A trichotomy for the chain law on orthocomplemented projective planes*. They overlap, and here they are one system. What *Filters leave pure states pure* says on infinite dimension is not in this folder.

## The folders

- [`Reconstruction`](Reconstruction) holds the theorem.
- [`certificate`](certificate) holds the certificate with its signature, and the script that checks the library.
- `Words` holds more definitions, and `Proofs` the work. Some statements also import files from `Proofs`, because an object such as the octonion plane has to be built before a statement can name it.
- [`Shared`](Shared) holds what more than one system uses. It has no premises. `Table` leads from numbers with the chain law to vectors over `ℝ`, `ℂ`, `ℍ` or to the octonion plane, and serves all three systems; `Space`, `Plane` and `Grade` serve Rankings and Geometry.
- [`Examples`](Examples): the numbers in the examples of the [page](../README.md).
- [`Canon`](Canon): 25 files of [*Quantum topology in Lean*](https://github.com/formal-math-library/quantum-topology), unchanged, under the licence in [`third_party`](third_party). Only the results on two systems of answers use them.

The files in this folder are licensed under the [Apache License 2.0](LICENSE), like Mathlib. All but those in `Canon` were written with Claude (Anthropic), like the pages of this repository. A few ideas began with ChatGPT (OpenAI). The author is responsible for the content.
