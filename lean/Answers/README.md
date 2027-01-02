# Answers

Questions are put one after the other, and every sequence of answers has a probability. Two premises on this are the kinematics of quantum theory.

| File | What it holds |
|---|---|
| [`Premises`](Premises.lean) | **What goes in** |
| [`Results`](Results.lean) | **What comes out** |
| [`Limits`](Limits.lean) | Why each premise is there, and where the results end |
| [`Further`](Further.lean) | More results |
| [`Proofs`](Proofs.lean) | A proof for every result; `foo_proved` proves `foo` |

The folder [`Words`](Words) holds more definitions, and [`Proofs`](Proofs) the work. What more than one system uses is in [`Shared`](../Shared).

## Premises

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

**Premise (1): a state cannot remember being asked what it now knows.** Every state `x` has an answer `ans x` that asks for it: it is certain in `x` and in no other state. And if the answer `Q` is certain in `x`, then asking `Q` beforehand makes no difference to finding `x`. This is the chain law.

```lean
structure Premise1 (ans : W.State → A) : Prop where
  certain : ∀ x y : W.State, y.prob [ans x] = 1 ↔ y = x
  chain : ∀ (x : W.State) (Q : A), x.prob [Q] = 1 →
    ∀ w, W.P (w ++ [Q, ans x]) = W.P (w ++ [ans x])
```

**Premise (2): a round trip can remember which way it went, but not when.** The order of two noes in some round trip matters, the order of this round trip and any other does not. Take three states `a`, `b`, `c` that exclude one another, two states `y` and `z` between `a` and `b`, and a state `x` between `a` and `c`. The noes to `y`, to `z` and then to `b` are a *round trip*: they lead `a` back to `a`. If the noes to `y` and `z` change places, `x` is led to a different state. But in `x` this round trip can be exchanged with every other one that begins with the no to `y`.

```lean
def Excludes (x y : W.State) : Prop := x.prob [ans y] = 0

def Between (a b y : W.State) : Prop :=
  ∀ z, Excludes ans z a → Excludes ans z b → Excludes ans y z

def noes (ys : List W.State) (b : W.State) : List A :=
  ys.map (fun y => W.no (ans y)) ++ [W.no (ans b)]

def OrderMatters (b x y z : W.State) : Prop :=
  ∃ s t : W.State, Leads x (noes ans [y, z] b) s ∧ Leads x (noes ans [z, y] b) t ∧ s ≠ t

def Exchange (x : W.State) (K L : List A) : Prop :=
  ∃ s : W.State, Leads x (K ++ L) s ∧ Leads x (L ++ K) s

def Premise2 : Prop :=
  ∃ a b c x y z : W.State, (Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c) ∧
    Between ans a c x ∧ Between ans a b y ∧ Between ans a b z ∧ OrderMatters ans b x y z ∧
      ∀ r, Between ans a b r → Exchange x (noes ans [y, z] b) (noes ans [y, r] b)
```

That is all. [`Premises.lean`](Premises.lean) imports the real numbers and lists, and nothing else. There is no vector in it, no complex number, and no formula for a probability.

## Results

**The two premises hold if and only if the answers are projections of a complex Hilbert space of dimension at least three, among them the projection on every state, the states are dense among the rays, and the probabilities are those of the Born rule.**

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

There is only one such system, up to a unitary or antiunitary map (`unique`). [`Further.lean`](Further.lean) says what Premise (1) gives alone (`from_premise1`), and that two systems are a tensor product (`two_systems`). It also connects Premise (2) with the one of the [reconstruction](../README.md#what-goes-in), which says that all states agree which way a round trip went (`all_agree`).

## Limits

[`Limits.lean`](Limits.lean) has an example without each part of the premises: `needed_chain` and `needed_questions` for (1), `needed_order` and `needed_exchange` for (2), and `needed_again` for the setting. Two states that exclude each other, with no third, have no law at all: any numbers will do (`pairs_are_arbitrary`).

## The results, and where their proofs come together

### In [`Results.lean`](Results.lean)

- `hilbert_space`: The two premises are quantum kinematics. Proof: [`HilbertSpace`](Proofs/HilbertSpace.lean)
- `unique`: The space is unique. Proof: [`Unique`](Proofs/Unique.lean)
- `born_luders`: The rules of Born and Lüders. Proof: [`Consequences`](Proofs/Consequences.lean)

### In [`Limits.lean`](Limits.lean)

**Premise (1)**

- `needed_chain`: (1) without the chain law. Proof: [`SaysMore`](Proofs/SaysMore.lean)
- `needed_questions`: (1) without a question for every state. Proof: [`Mixture`](Proofs/Mixture.lean)
- `questions_taken_apart`: The half of (1) on questions, taken apart. Proof: [`Proofs.lean`](Proofs.lean)
- `needed_free`: Without (a): a world in which some certainty comes free. Proof: [`Register`](Proofs/Register.lean)
- `needed_together`: Without (b): a world in which not all that is certain together can be asked at once. Proof: [`SideBySide`](Proofs/SideBySide.lean)

**Premise (2)**

- `needed_order`: (2) without its former half is not enough. Proof: [`RealRow`](Proofs/RealRow.lean)
- `needed_exchange`: (2) without its latter half is not enough. Proof: [`Quat`](Proofs/Quat.lean)

**The setting**

- `needed_again`: Without the rule that a question put again at once gets the same answer. Proof: [`CoinAndSource`](Proofs/CoinAndSource.lean)

**Two states that exclude each other, and no third**

- `no_law_alone`: A qubit by itself has no law. Proof: [`RealRow`](Proofs/RealRow.lean)
- `pairs_are_arbitrary`: Pairs of states can have any numbers. Proof: [`Pairs`](Proofs/Pairs.lean)

### In [`Further.lean`](Further.lean)

**The premises together**

- `consistent`: The premises are consistent. Proof: [`Projections`](Proofs/Projections.lean)
- `rational_numbers`: Rational numbers are enough. Proof: [`RationalWorld`](Proofs/RationalWorld.lean)
- `all_round_trips`: What (2) says of one round trip holds for all. Proof: [`Equator`](Proofs/Equator.lean)
- `all_agree`: Two other forms of (2). Proof: [`WhichWay`](Proofs/WhichWay.lean), [`Shared/Table/Swap`](../Shared/Table/Swap.lean)

**Premise (1) without Premise (2)**

- `from_premise1`: What (1) gives. Proof: [`NumberSystems`](Proofs/NumberSystems.lean)
- `four_states`: Four states. Proof: [`NumberSystems`](Proofs/NumberSystems.lean)
- `what_order_tells`: What the order of the answers tells. Proof: [`Equator`](Proofs/Equator.lean)
- `quaternionic_spaces`: Two definitions of a Hilbert space over `ℍ` agree. Proof: [`QuatForm`](Proofs/QuatForm.lean)
- `quaternions_occur`: The case of `ℍ` occurs. Proof: [`QuatRep`](Proofs/QuatRep.lean)
- `octonions_occur`: The case of the octonions occurs. Proof: [`OctonionWorld`](Proofs/OctonionWorld.lean)
- `no_three_states`: Without three states that exclude one another. Proof: [`Pairs`](Proofs/Pairs.lean)

**A question among others**

- `nothing_alone`: Nothing stands alone. Proof: [`Partners`](Proofs/Partners.lean)
- `qubit_law`: A qubit among other questions. Proof: [`Qubit`](Proofs/Qubit.lean)
- `qubit_of_dimension_five`: A qubit with a sphere in dimension five. Proof: [`Ball`](Proofs/Ball.lean)
- `qubit_of_dimension_three`: A qubit that is a whole system. Proof: [`BallThree`](Proofs/BallThree.lean)
- `qubit_of_dimension_three_example`: An example of a qubit that is a whole system. Proof: [`QubitAlone`](Proofs/QubitAlone.lean)
- `one_way_closed`: One way is closed. Proof: [`HilbertSpace`](Proofs/HilbertSpace.lean), [`Interference`](Proofs/Interference.lean)

**States and their numbers**

- `table_of_states`: From sequences to a table. Proof: [`Answers`](Proofs/Answers.lean)
- `symmetric`: Transition probabilities are symmetric. Proof: [`Shared/Table/Symmetry`](../Shared/Table/Symmetry.lean)
- `three_ways`: Three ways interfere only in pairs. Proof: [`Consequences`](Proofs/Consequences.lean)
- `law_of_sequences`: The chain law without a word about states. Proof: [`Answers`](Proofs/Answers.lean)
- `no_order`: When two questions have no order. Proof: [`Answers`](Proofs/Answers.lean)
- `hurwitz`: The theorem of Hurwitz, in any dimension. Proof: [`Shared/Table/Hurwitz`](../Shared/Table/Hurwitz.lean)

**Asking makes a difference**

- `know_or_change`: To know or to change. Proof: [`Mixture`](Proofs/Mixture.lean)
- `cost`: Nothing is told for free. Proof: [`Consequences`](Proofs/Consequences.lean)
- `how_much_changes`: How much a question changes. Proof: [`Shared/Table/Symmetry`](../Shared/Table/Symmetry.lean), [`Answers`](Proofs/Answers.lean)
- `interference`: Interference. Proof: [`HilbertSpace`](Proofs/HilbertSpace.lean), [`Interference`](Proofs/Interference.lean)
- `mixtures`: Mixtures. Proof: [`Densities`](Proofs/Densities.lean)

**Two systems**

- `two_systems`: Two systems are a tensor product. Proof: [`Systems`](Proofs/Systems.lean)
- `two_systems_finite`: Two systems in finite dimension. Proof: [`SystemsMore`](Proofs/SystemsMore.lean)
- `tensor_products`: Every tensor product is two systems. Proof: [`TensorSplit`](Proofs/TensorSplit.lean)
- `two_systems_density`: One of two systems has a density operator. Proof: [`SystemsMore`](Proofs/SystemsMore.lean)
- `noisy_source`: A noisy source does no harm. Proof: [`CoinAndSource`](Proofs/CoinAndSource.lean)
- `noise`: Noise. Proof: [`Noise`](Proofs/Noise.lean)
- `source_of_the_chain_law`: A source of the chain law. Proof: [`Source`](Proofs/Source.lean)
- `source_in_a_state`: From the source to a state. Proof: [`Source`](Proofs/Source.lean)
- `entangled_pair`: A maximally entangled pair. Proof: [`Entangled`](Proofs/Entangled.lean)

**Symmetry**

- `symmetries`: Symmetries. Proof: [`Interference`](Proofs/Interference.lean)
- `one_kinematics`: Up to names there is exactly one `P` without gaps for every dimension. Proof: [`Densities`](Proofs/Densities.lean)
