# Reconstruction

This folder holds the theorem that ties the [six papers](../../README.md#six-papers) together. [The reconstruction](../../reconstruction.md) states it in words and says how the proof goes. The [page of the library](../README.md) has what goes in and what comes out in Lean.

| File | What it holds |
|---|---|
| [`Premises`](Premises.lean) | **What goes in** |
| [`Results`](Results.lean) | **What comes out** |
| [`Limits`](Limits.lean) | Why nothing of what goes in can be left out |
| [`Further`](Further.lean) | What need not be said, because it follows |
| [`Proofs`](Proofs.lean) | A proof for every result; `foo_proved` proves `foo` |

The folder [`Proofs`](Proofs) holds the work. The proof also uses the systems [Answers](../Answers) and [Rankings](../Rankings), and what they [share](../Shared) with Geometry.

## The results, and where their proofs come together

### In [`Results.lean`](Results.lean)

- `space`: The premises are quantum kinematics. Proof: [`Forward`](Proofs/Forward.lean), [`Backward`](Proofs/Backward.lean)
- `born`: The rule of Born. Proof: [`Unique`](Proofs/Unique.lean)
- `states`: States are rays, and answers change them as in the rule of Lüders. Proof: [`SameStates`](Proofs/SameStates.lean)
- `unique`: The space is unique. Proof: [`Answers/Proofs/Unique`](../Answers/Proofs/Unique.lean), [`Unique`](Proofs/Unique.lean)
- `occurs`: Every space occurs. Proof: [`Answers/Proofs/Projections`](../Answers/Proofs/Projections.lean), [`Backward`](Proofs/Backward.lean)

### In [`Limits.lean`](Limits.lean)

- `minimal`: No clause can be left out. Proof: [`Limits/Orders`](Proofs/Limits/Orders.lean), [`Limits/Machines`](Proofs/Limits/Machines.lean), [`Limits/Almost`](Proofs/Limits/Almost.lean), [`Limits/Fields`](Proofs/Limits/Fields.lean)
- `return_needed`: The trips have to lead back. Proof: [`Limits/OneWay`](Proofs/Limits/OneWay.lean), [`Limits/Heights`](Proofs/Limits/Heights.lean)

### In [`Further.lean`](Further.lean)

- `further_answers`: A further answer makes no sequence more plausible. Proof: [`Cost`](Proofs/Cost.lean)
- `exclusion_mutual`: Exclusion is mutual. Proof: [`States`](Proofs/States.lean)
- `round_trips`: If `a` excludes `b`, the trip leads back to `a`. Proof: [`Exclusive`](Proofs/Exclusive.lean)
- `what_follows`: What follows makes no difference. Proof: [`RoundTrips`](Proofs/RoundTrips.lean)
- `three_states`: Three states exclude one another. Proof: [`Exclusive`](Proofs/Exclusive.lean)
- `all_round_trips`: Any two round trips can be exchanged. Proof: [`Forward`](Proofs/Forward.lean), [`Answers/Proofs/Equator`](../Answers/Proofs/Equator.lean)
- `whatever_follows`: Instead of the return one can say: whatever follows. Proof: [`Cost`](Proofs/Cost.lean)
- `one_round_trip_in_a_world`: Also with probabilities one round trip and one state are enough. Proof: [`Exclusive`](Proofs/Exclusive.lean), [`Limits/Three`](Proofs/Limits/Three.lean)
