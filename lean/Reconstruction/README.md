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
- `other_numbers`: With real numbers no state can tell which way a round trip went, and with quaternions the states disagree. Proof: [`Limits/Fields`](Proofs/Limits/Fields.lean)

### In [`Further.lean`](Further.lean)

- `all_compared`: Any two sequences can be compared, whatever their ends. Proof: [`Compare`](Proofs/Compare.lean)
- `further_answers`: A further answer makes no sequence more plausible. Proof: [`Cost`](Proofs/Cost.lean)
- `exclusion_mutual`: Exclusion is mutual. Proof: [`States`](Proofs/States.lean)
- `round_trips`: If `a` excludes `b`, the trip leads back to `a`. Proof: [`Returns`](Proofs/Returns.lean)
- `makes_up`: An advantage makes up for anything, if it is repeated often enough. Proof: [`OneMore`](Proofs/OneMore.lean), [`RoundTrips`](Proofs/RoundTrips.lean)
- `what_follows`: What follows makes no difference. Proof: [`RoundTrips`](Proofs/RoundTrips.lean)
- `all_round_trips`: A round trip can remember which way it went, but not when: any two can be exchanged. Proof: [`Forward`](Proofs/Forward.lean), [`Answers/Proofs/Equator`](../Answers/Proofs/Equator.lean)
- `none_disagrees`: For Premise (2) it is enough that some state can tell and that none disagrees. Proof: [`WhichWay`](Proofs/WhichWay.lean), [`Answers/Proofs/WhichWay`](../Answers/Proofs/WhichWay.lean)
