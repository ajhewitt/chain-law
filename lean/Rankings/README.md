# Rankings

Of two sequences of states, which one is the more plausible? Three rules for a ranking leave only the Born rule on a space, and six rules give the space as well.

| File | What it holds |
|---|---|
| [`Premises`](Premises.lean) | **What goes in** |
| [`Results`](Results.lean) | **What comes out** |
| [`Limits`](Limits.lean) | Why each rule is there, and where the results end |
| [`Further`](Further.lean) | More results |
| [`Proofs`](Proofs.lean) | A proof for every result; `foo_proved` proves `foo` |

The folder [`Proofs`](Proofs) holds the work. What more than one system uses is in [`Shared`](../Shared).

## Premises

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

[`Premises.lean`](Premises.lean) has three more rules, `R4` to `R6`, and three conditions on the states, `Rich`. They are needed only if there is no space to begin with.

## Results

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

## Limits

[`Limits.lean`](Limits.lean) has an example for each of the six rules in which it alone fails (`needed_R1` to `needed_R6`), and examples for two of the conditions on the states. The third condition asks for four states that exclude one another; with only three the octonion plane is possible as well (`three_states`, in `Further.lean`). In dimension two the rules (R1) to (R3) leave other rankings (`dimension_two`).

## The results, and where their proofs come together

### In [`Results.lean`](Results.lean)

**With a space: the Born rule**

- `born_order`: Two rules give the order. Proof: [`Rule`](Proofs/Rule.lean)
- `born_ranking`: Three rules leave only the Born ranking. Proof: [`Rule`](Proofs/Rule.lean)
- `powers`: Numbers with the chain law are powers of the Born weight. Proof: [`Rule`](Proofs/Rule.lean)
- `one_sum`: One sum fixes the power. Proof: [`PowerOne`](Proofs/PowerOne.lean)

**With a space: amplitudes**

- `amplitudes`: Implied states know the amplitude. Proof: [`Amplitudes`](Proofs/Amplitudes.lean)
- `returns`: Returns tell `ℝ`, `ℂ` and `ℍ` apart. Proof: [`Examples`](Proofs/Examples.lean)

**Without a space: the space comes out**

- `hilbert_space`: The space comes out. Proof: [`FromRules`](Proofs/FromRules.lean), [`ToRules`](Proofs/ToRules.lean)
- `unique`: The space is unique. Proof: [`Unique`](Proofs/Unique.lean)
- `every_ray`: When every ray is a state. Proof: [`Gaps`](Proofs/Gaps.lean)
- `two_observers`: Two observers agree, if there are no gaps. Proof: [`Observers`](Proofs/Observers.lean)

### In [`Limits.lean`](Limits.lean)

**The rules**

- `needed_R1`: (R1) is needed. Proof: [`RulesOneToThree`](Proofs/RulesOneToThree.lean)
- `needed_R2`: (R2) is needed. Proof: [`RulesOneToThree`](Proofs/RulesOneToThree.lean)
- `needed_R3`: (R3) is needed. Proof: [`RulesOneToThree`](Proofs/RulesOneToThree.lean)
- `needed_R4`: (R4) is needed. Proof: [`RulesFourAndSix`](Proofs/RulesFourAndSix.lean)
- `needed_R5`: (R5) is needed. Proof: [`RuleFive`](Proofs/RuleFive.lean)
- `needed_R6`: (R6) is needed. Proof: [`RulesFourAndSix`](Proofs/RulesFourAndSix.lean)
- `needed_R6_without_gaps`: (R6) is needed even if there are no gaps. Proof: [`RuleSixWithoutGaps`](Proofs/RuleSixWithoutGaps.lean)

**The states**

- `needed_X1`: (X1) is needed. Proof: [`TwoCopies`](Proofs/TwoCopies.lean)
- `needed_X2`: (X2) is needed. Proof: [`Removed`](Proofs/Removed.lean)
- `observers_differ`: With gaps two observers can differ. Proof: [`Examples`](Proofs/Examples.lean)

**Dimension two**

- `dimension_two`: Dimension two. Proof: [`Examples`](Proofs/Examples.lean)

### In [`Further.lean`](Further.lean)

**Implied states**

- `left_state`: What a no leaves. Proof: [`ImpliedRays`](Proofs/ImpliedRays.lean)
- `implied_rays`: Implied states on a space. Proof: [`ImpliedRays`](Proofs/ImpliedRays.lean)
- `chain_law`: The chain law. Proof: [`Weight`](Proofs/Weight.lean)
- `picture`: A picture. Proof: [`PowerOne`](Proofs/PowerOne.lean)
- `three_boxes`: The three boxes. Proof: [`Examples`](Proofs/Examples.lean)

**Sequences on a space**

- `turning`: Turning a step. Proof: [`Weight`](Proofs/Weight.lean)
- `looking_back`: Looking back. Proof: [`Backward`](Proofs/Backward.lean)
- `second_system`: A second system. Proof: [`Examples`](Proofs/Examples.lean)
- `amplitude_rules`: Rules for amplitudes. Proof: [`Amplitudes`](Proofs/Amplitudes.lean)
- `common_continuation`: Common continuations. Proof: [`Ore`](Proofs/Ore.lean)
- `returns_as_numbers`: Returns become numbers. Proof: [`Amplitudes`](Proofs/Amplitudes.lean)
- `detours`: Detours. Proof: [`Sizes`](Proofs/Sizes.lean)
- `triangle`: A triangle and a detour. Proof: [`TriangleExact`](Proofs/TriangleExact.lean)
- `nothing_to_cancel`: Nothing has to be cancelled. Proof: [`Cancel`](Proofs/Cancel.lean)
- `dimension_three`: Dimension three. Proof: [`Amplitudes`](Proofs/Amplitudes.lean)
- `dense_states`: Dense states. Proof: [`DenseReturns`](Proofs/DenseReturns.lean)

**The rules without a space**

- `numbers_of_returns`: The returns have numbers. Proof: [`PowerOne`](Proofs/PowerOne.lean), [`Numbers`](Proofs/Numbers.lean)
- `three_states`: Three states in the place of four. Proof: [`ThreeStates`](Proofs/ThreeStates.lean)
- `octonion_plane`: The octonion plane satisfies the rules. Proof: [`OctonionRules`](Proofs/OctonionRules.lean)
