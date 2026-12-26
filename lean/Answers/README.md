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

- `needed_order`: (2) without `OrderMatters` is not enough. Proof: [`RealRow`](Proofs/RealRow.lean)
- `needed_exchange`: (2) without `RoundTripsExchange` is not enough. Proof: [`Quat`](Proofs/Quat.lean)

**The setting**

- `needed_again`: Without the rule that a question put again at once gets the same answer. Proof: [`CoinAndSource`](Proofs/CoinAndSource.lean)

**Two states that exclude each other, and no third**

- `no_law_alone`: A qubit by itself has no law. Proof: [`RealRow`](Proofs/RealRow.lean)
- `pairs_are_arbitrary`: Pairs of states can have any numbers. Proof: [`Pairs`](Proofs/Pairs.lean)

### In [`Further.lean`](Further.lean)

**The premises together**

- `consistent`: The premises are consistent. Proof: [`Projections`](Proofs/Projections.lean)
- `rational_numbers`: Rational numbers are enough. Proof: [`RationalWorld`](Proofs/RationalWorld.lean)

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
- `entangled_pair`: A maximally entangled pair. Proof: [`Entangled`](Proofs/Entangled.lean)

**Symmetry**

- `symmetries`: Symmetries. Proof: [`Interference`](Proofs/Interference.lean)
- `one_kinematics`: Up to names there is exactly one `P` without gaps for every dimension. Proof: [`Densities`](Proofs/Densities.lean)
