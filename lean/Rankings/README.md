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
