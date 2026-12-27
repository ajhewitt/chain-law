# Geometry

A plane or a space with right angles, and numbers on it that obey the chain law. With a rule for sums only the classical planes and spaces are left, and without it there are three cases. The chain law itself comes out if the states can be mixed, every pure state has a test, and the probabilities are symmetric.

| File | What it holds |
|---|---|
| [`Premises`](Premises.lean) | **What goes in** |
| [`Results`](Results.lean) | **What comes out** |
| [`Limits`](Limits.lean) | Where the results end |
| [`Further`](Further.lean) | More results |
| [`Proofs`](Proofs.lean) | A proof for every result; `foo_proved` proves `foo` |

The folder [`Words`](Words) holds more definitions, and [`Proofs`](Proofs) the work. What more than one system uses is in [`Shared`](../Shared).

## The results, and where their proofs come together

### In [`Results.lean`](Results.lean)

**With the rule for sums: planes**

- `planes`: The four classical planes. Proof: [`Shared/Plane/Main`](../Shared/Plane/Main.lean)
- `coordinates`: Coordinates. Proof: [`Planes/Coordinatize`](Proofs/Planes/Coordinatize.lean)
- `octonion_weight`: Octonion planes. Proof: [`Planes/JTransition`](Proofs/Planes/JTransition.lean)
- `octonion_weight_only`: Octonion planes have no other numbers. Proof: [`Planes/JUnique`](Proofs/Planes/JUnique.lean)

**With the rule for sums: spaces**

- `spaces`: Real, complex and quaternionic spaces. Proof: [`Spaces/Main`](Proofs/Spaces/Main.lean)
- `spaces_unique`: The scalars are unique. Proof: [`Shared/Space/Converse`](../Shared/Space/Converse.lean)
- `born_weight`: The Born weight. Proof: [`Shared/Space/Converse`](../Shared/Space/Converse.lean)
- `born_weight_conjugation`: The Born weight and the conjugation. Proof: [`Shared/Space/Converse`](../Shared/Space/Converse.lean)
- `born_weight_same`: When two Born weights agree. Proof: [`Shared/Space/Converse`](../Shared/Space/Converse.lean)
- `into_the_standard_space`: Into the standard space. Proof: [`Shared/Space/Embedding`](../Shared/Space/Embedding.lean)
- `symmetric`: Transition probabilities are symmetric. Proof: [`Shared/Space/Embedding`](../Shared/Space/Embedding.lean), [`Spaces/Main`](Proofs/Spaces/Main.lean)

**Without the rule for sums: three cases**

- `three_cases`: Three cases. Proof: [`Shared/Grade/PlaneCases`](../Shared/Grade/PlaneCases.lean)
- `one_line_decides`: One line decides. Proof: [`Shared/Grade/PlaneCases`](../Shared/Grade/PlaneCases.lean)
- `strict_grades`: Strict grades. Proof: [`Shared/Grade/PlaneCases`](../Shared/Grade/PlaneCases.lean)
- `one_half`: One half. Proof: [`Shared/Grade/PlaneCases`](../Shared/Grade/PlaneCases.lean)
- `order_decides`: The order of the numbers is enough. Proof: [`Shared/Grade/PlaneCases`](../Shared/Grade/PlaneCases.lean)
- `three_cases_high`: Three cases in every height. Proof: [`Grades/Lattices`](Proofs/Grades/Lattices.lean)
- `table_geometry`: A table is enough: the geometry. Proof: [`Grades/Orthogeometry`](Proofs/Grades/Orthogeometry.lean)
- `table_cases`: A table is enough: the three cases. Proof: [`Shared/Grade/Tables`](../Shared/Grade/Tables.lean)

**The maximum in the place of the sum, on spaces**

- `gauge_gives_possibility`: A gauge gives a transition possibility. Proof: [`Spaces/Possibilities`](Proofs/Spaces/Possibilities.lean)
- `possibility_has_gauge`: Every transition possibility comes from a gauge. Proof: [`Spaces/Possibilities`](Proofs/Spaces/Possibilities.lean)
- `scale_of_a_gauge`: The scale of a gauge. Proof: [`Spaces/Possibilities`](Proofs/Spaces/Possibilities.lean)
- `trivial_scale`: The trivial scale. Proof: [`Spaces/Possibilities`](Proofs/Spaces/Possibilities.lean)

**The chain law alone, on spaces**

- `size_gives_map`: A size gives a map with the chain law. Proof: [`Shared/Space/Weights`](../Shared/Space/Weights.lean)
- `map_has_size`: Every map with the chain law comes from a size. Proof: [`Shared/Space/Weights`](../Shared/Space/Weights.lean)
- `at_most_one`: Numbers up to one. Proof: [`Shared/Space/Weights`](../Shared/Space/Weights.lean)

**A test for every pure state: the purity comes out**

- `purity`: What a no leaves of a pure state is pure. Proof: [`States/Purity`](Proofs/States/Purity.lean), [`States/Algebra`](Proofs/States/Algebra.lean)
- `jordan_algebra`: The states are those of a Euclidean Jordan algebra. Proof: [`States/Jordan`](Proofs/States/Jordan.lean), [`States/Algebra`](Proofs/States/Algebra.lean)
- `postulate_from_tests`: The projection postulate comes out. Proof: [`States/ToPostulate`](Proofs/States/ToPostulate.lean)
- `algebras`: The list of the algebras. Proof: [`States/Algebras`](Proofs/States/Algebras.lean)
- `algebras_occur`: All of them occur. Proof: [`States/Occur`](Proofs/States/Occur.lean)
- `symmetric_or_pure`: The symmetry and the purity say the same, if no part has two exclusive states only. Proof: [`States/Parts`](Proofs/States/Parts.lean)

**States and tests: the chain law comes out**

- `postulate`: The postulate gives the chain law. Proof: [`Spaces/ModelFree`](Proofs/Spaces/ModelFree.lean)
- `states_add`: States are additive. Proof: [`Spaces/ModelLattice`](Proofs/Spaces/ModelLattice.lean)
- `filters_of_points`: What a filter does to a point. Proof: [`Spaces/ModelLattice`](Proofs/Spaces/ModelLattice.lean)
- `postulate_planes`: The postulate on a plane. Proof: [`Shared/Plane/Main`](../Shared/Plane/Main.lean), [`Spaces/ModelFree`](Proofs/Spaces/ModelFree.lean)
- `postulate_spaces`: The postulate on a space. Proof: [`Spaces/FiniteStates`](Proofs/Spaces/FiniteStates.lean)
- `postulate_height`: The postulate in finite height. Proof: [`Spaces/FiniteStates`](Proofs/Spaces/FiniteStates.lean)
- `postulate_infinite`: The postulate in infinite dimension. Proof: [`Spaces/InfiniteStates`](Proofs/Spaces/InfiniteStates.lean)
- `standard_models_only`: Finite dimension leaves only the standard models. Proof: [`Planes/ModelsOfFiniteHeight`](Proofs/Planes/ModelsOfFiniteHeight.lean)
- `standard_models`: The standard models have the postulate. Proof: [`Spaces/StandardModel`](Proofs/Spaces/StandardModel.lean)
- `octonion_model`: The model of `H₃(𝕆)` has the postulate, too. Proof: [`Planes/OctSpace`](Proofs/Planes/OctSpace.lean), [`Planes/Spectral`](Proofs/Planes/Spectral.lean)

**Tests alone: the geometry comes out**

- `test_spaces`: Test spaces. Proof: [`Planes/TestMain`](Proofs/Planes/TestMain.lean)
- `test_space_family`: The family of weights. Proof: [`Planes/TestMore`](Proofs/Planes/TestMore.lean)
- `test_space_converse`: From a product back to the tests. Proof: [`Planes/TestRep`](Proofs/Planes/TestRep.lean)
- `finite_test_spaces`: Finite test spaces. Proof: [`Planes/TestMore`](Proofs/Planes/TestMore.lean)

### In [`Limits.lean`](Limits.lean)

**Below dimension three**

- `dimension_two`: Dimension two. Proof: [`Spaces/Independent`](Proofs/Spaces/Independent.lean)
- `rank_two`: Lattices of rank two. Proof: [`Grades/Support`](Proofs/Grades/Support.lean)

**The sums and the chain law**

- `sums_and_chain_law`: The sums and the chain law are independent. Proof: [`Spaces/Independent`](Proofs/Spaces/Independent.lean)
- `average`: The average of two transition probabilities. Proof: [`Spaces/NoFilter`](Proofs/Spaces/NoFilter.lean)
- `average_states`: The states of the average. Proof: [`Spaces/Average`](Proofs/Spaces/Average.lean)
- `average_no_filter`: The average has no filters. Proof: [`Spaces/NoFilter`](Proofs/Spaces/NoFilter.lean)

**Geometries that carry no such numbers, or two**

- `no_numbers`: Scalars that carry none. Proof: [`Spaces/ScalarExamples`](Proofs/Spaces/ScalarExamples.lean)
- `no_rational_space`: No rational space. Proof: [`Spaces/InfiniteHilbert`](Proofs/Spaces/InfiniteHilbert.lean)
- `two_embeddings`: Scalars that carry two. Proof: [`Spaces/Several`](Proofs/Spaces/Several.lean)

**All three cases occur**

- `maximum_occurs`: Case (M). Proof: [`Grades/Support`](Proofs/Grades/Support.lean), [`Grades/Returns`](Proofs/Grades/Returns.lean), [`Grades/VanishingExample`](Proofs/Grades/VanishingExample.lean)
- `vanishing_occurs`: Case (V) on a classical plane. Proof: [`Grades/VanishingExample`](Proofs/Grades/VanishingExample.lean)
- `not_classical`: Case (V) on a plane that is not classical. Proof: [`Grades/SharpMain`](Proofs/Grades/SharpMain.lean)
- `products`: Products. Proof: [`Grades/Support`](Proofs/Grades/Support.lean)

**A test for every pure state**

- `symmetry_needed`: The symmetry is needed. Proof: [`States/Pillow`](Proofs/States/Pillow.lean)

**Conditions**

- `H_can_fail`: (H) can fail. Proof: [`Spaces/RenormC0`](Proofs/Spaces/RenormC0.lean)
- `condition_a_needed`: Condition (a) of `test_spaces` cannot be dropped. Proof: [`Planes/TestExample`](Proofs/Planes/TestExample.lean)

### In [`Further.lean`](Further.lean)

**Numbers on spaces**

- `sums`: Sums. Proof: [`Proofs.lean`](Proofs.lean)
- `standard_spaces`: The standard spaces carry only one. Proof: [`Spaces/Several`](Proofs/Spaces/Several.lean)
- `lattices`: Lattices. Proof: [`Planes/HighLattices`](Proofs/Planes/HighLattices.lean)
- `automorphisms`: Automorphisms. Proof: [`Planes/HighLattices`](Proofs/Planes/HighLattices.lean)
- `infinite_dimension`: Infinite dimension. Proof: [`Spaces/InfiniteMain`](Proofs/Spaces/InfiniteMain.lean)
- `orthomodular_spaces`: Orthomodular spaces are Hilbert spaces. Proof: [`Spaces/InfiniteHilbert`](Proofs/Spaces/InfiniteHilbert.lean)

**Numbers on planes**

- `plane_sums`: Sums. Proof: [`Planes/Factors`](Proofs/Planes/Factors.lean)
- `subplanes`: Subplanes. Proof: [`Shared/Plane/Main`](../Shared/Plane/Main.lean)
- `translation_lines`: Translation lines. Proof: [`Planes/Translations`](Proofs/Planes/Translations.lean)
- `positive_kernel`: A positive kernel. Proof: [`Planes/Consequences`](Proofs/Planes/Consequences.lean)
- `idempotent_planes`: Planes of idempotents. Proof: [`Planes/JEmbed`](Proofs/Planes/JEmbed.lean)
- `octonion_plane`: The octonion plane. Proof: [`Planes/JUnique`](Proofs/Planes/JUnique.lean), [`Planes/OctSpace`](Proofs/Planes/OctSpace.lean)
- `octonions_over_a_field`: Octonions over a field. Proof: [`Planes/RationalPlane`](Proofs/Planes/RationalPlane.lean)
- `octonions_apart`: The octonion planes are not spaces. Proof: [`Planes/NotHermitian`](Proofs/Planes/NotHermitian.lean)

**Lines and foot maps**

- `two_lines`: Two lines through a point. Proof: [`Planes/LineProps`](Proofs/Planes/LineProps.lean)
- `line_space`: The space `E_ℓ` of a line. Proof: [`Planes/LineProps`](Proofs/Planes/LineProps.lean)
- `foot_maps`: Foot maps. Proof: [`Planes/LineProps`](Proofs/Planes/LineProps.lean)
- `foot_chains`: Compositions of foot maps. Proof: [`Planes/LineProps`](Proofs/Planes/LineProps.lean)

**Grades**

- `grade_rules`: Rules for grades. Proof: [`Shared/Grade/Split`](../Shared/Grade/Split.lean)
- `powers_of_grades`: Powers. Proof: [`Proofs.lean`](Proofs.lean)
- `chain_constant`: The chain constant. Proof: [`Grades/ChartSpace`](Proofs/Grades/ChartSpace.lean)
- `ptolemy`: The inequality of Ptolemy and interpolation. Proof: [`Shared/Grade/Hilbert`](../Shared/Grade/Hilbert.lean)
- `line_as_space`: A line is a part of a Hilbert space. Proof: [`Grades/ChartSpace`](Proofs/Grades/ChartSpace.lean)
- `moufang`: One line makes the plane a Moufang plane. Proof: [`Grades/Returns`](Proofs/Grades/Returns.lean)
- `partner_as_origin`: The partner is the origin. Proof: [`Grades/ChartSpace`](Proofs/Grades/ChartSpace.lean)
- `larger_return`: The larger of two returns. Proof: [`Grades/Returns`](Proofs/Grades/Returns.lean)

**Gauges**

- `bohnenblust`: The lemma of Bohnenblust. Proof: [`Spaces/Bohnenblust`](Proofs/Spaces/Bohnenblust.lean)
- `law_of_the_whole`: Another law of the whole. Proof: [`Spaces/Bohnenblust`](Proofs/Spaces/Bohnenblust.lean)
- `spaces_with_a_law`: Spaces with another law of the whole. Proof: [`Spaces/Bohnenblust`](Proofs/Spaces/Bohnenblust.lean)
- `chain_law_gives`: What the chain law gives of the conditions in `bohnenblust`. Proof: [`Spaces/Bohnenblust`](Proofs/Spaces/Bohnenblust.lean)
- `scale_preserved`: The involution keeps the scale. Proof: [`Spaces/TypesMore`](Proofs/Spaces/TypesMore.lean)
- `rational_scales`: Scales over the rational numbers. Proof: [`Spaces/Rational`](Proofs/Spaces/Rational.lean)
- `two_types`: Two types. Proof: [`Spaces/TypesExample`](Proofs/Spaces/TypesExample.lean)
- `three_rational_forms`: Three rational forms. Proof: [`Spaces/Extras`](Proofs/Spaces/Extras.lean), [`Spaces/Independent`](Proofs/Spaces/Independent.lean), [`Spaces/ScalarExamples`](Proofs/Spaces/ScalarExamples.lean), [`Spaces/LawExample`](Proofs/Spaces/LawExample.lean)
- `dense_or_power`: The values of a scale. Proof: [`Spaces/Types`](Proofs/Spaces/Types.lean)
- `gauges_of_a_scale`: The gauges of a scale. Proof: [`Spaces/Symmetry`](Proofs/Spaces/Symmetry.lean)
- `types_differ`: When the types differ. Proof: [`Spaces/TypesMore`](Proofs/Spaces/TypesMore.lean)
- `rational_dimension_five`: Rational dimension five. Proof: [`Spaces/RationalTypes`](Proofs/Spaces/RationalTypes.lean)
- `rational_primes`: Odd primes. Proof: [`Spaces/RationalTypes`](Proofs/Spaces/RationalTypes.lean)
- `non_archimedean`: Non-archimedean scales. Proof: [`Spaces/Possibilities`](Proofs/Spaces/Possibilities.lean)
- `another_law`: Between sum and maximum. Proof: [`Spaces/LawExample`](Proofs/Spaces/LawExample.lean)
- `another_law_kinds`: That law is of neither kind. Proof: [`Spaces/LawExample`](Proofs/Spaces/LawExample.lean)
- `symmetric_part`: The symmetric part. Proof: [`Spaces/Symmetry`](Proofs/Spaces/Symmetry.lean)
- `symmetric_or_two_types`: Symmetric, or of two types. Proof: [`Spaces/TypesMore`](Proofs/Spaces/TypesMore.lean)
- `type_reversed`: The types are exchanged by reversal. Proof: [`Spaces/TypesMore`](Proofs/Spaces/TypesMore.lean)
- `symmetric_possibilities`: Symmetric possibilities. Proof: [`Spaces/Extras`](Proofs/Spaces/Extras.lean)
- `product_formula`: The product formula. Proof: [`Spaces/ProductFormula`](Proofs/Spaces/ProductFormula.lean)
- `orders_of_magnitude`: Orders of magnitude. Proof: [`Spaces/Limit`](Proofs/Spaces/Limit.lean)

**States, effects and filters**

- `chain_law_of_filters`: The chain law and the filters. Proof: [`Spaces/ModelLattice`](Proofs/Spaces/ModelLattice.lean)
- `standard_models_planes`: Planes in finite dimension. Proof: [`Planes/ModelPlanes`](Proofs/Planes/ModelPlanes.lean)
- `effects_are_determined`: Effects are determined. Proof: [`Spaces/ModelEffects`](Proofs/Spaces/ModelEffects.lean)
- `maximum_on_a_face`: A maximum on a face. Proof: [`Spaces/ModelEffects`](Proofs/Spaces/ModelEffects.lean)
- `functionals_on_a_face`: Functionals on a face, with (H). Proof: [`Spaces/ModelChain`](Proofs/Spaces/ModelChain.lean)
- `functionals_on_a_face_weaker`: Functionals on a face, with less than (H). Proof: [`Spaces/ModelChain`](Proofs/Spaces/ModelChain.lean), [`Spaces/ModelSmooth`](Proofs/Spaces/ModelSmooth.lean)
- `faces_of_pure_states`: Faces that are the closed convex hull of their pure states. Proof: [`Spaces/InfiniteStates`](Proofs/Spaces/InfiniteStates.lean)
- `postulate_infinite_H`: Infinite dimension with (H). Proof: [`Spaces/InfiniteStates`](Proofs/Spaces/InfiniteStates.lean)
- `fewer_effects`: Fewer effects. Proof: [`Spaces/ModelChain`](Proofs/Spaces/ModelChain.lean)
- `fewer_effects_free`: Fewer effects, without (H). Proof: [`Spaces/ModelFree`](Proofs/Spaces/ModelFree.lean)
- `filters_compose`: What a filter needs for the chain law. Proof: [`Spaces/Compose`](Proofs/Spaces/Compose.lean)
- `balls`: Balls. Proof: [`Spaces/Balls`](Proofs/Spaces/Balls.lean)
- `balls_as_models`: Balls as models. Proof: [`Spaces/BallModel`](Proofs/Spaces/BallModel.lean)
- `balls_of_lp`: The balls of `ℓᵖ`. Proof: [`Spaces/BallLp`](Proofs/Spaces/BallLp.lean)
- `smooth_norm`: A smooth norm on `c₀`. Proof: [`Spaces/RenormDual`](Proofs/Spaces/RenormDual.lean)

**A test for every pure state**

- `only_itself`: Only `x` itself is sure to pass the test for `x`. Proof: [`States/Exposed`](Proofs/States/Exposed.lean)
- `complementary_filters`: Tests are the same as complementary filters. Proof: [`States/Complementary`](Proofs/States/Complementary.lean)
- `postulate_has_tests`: The postulate gives such tests. Proof: [`States/Back`](Proofs/States/Back.lean)
- `every_body`: Every convex body is a state space. Proof: [`States/Bodies`](Proofs/States/Bodies.lean)
- `two_states`: Two exclusive states only: a ball. Proof: [`States/TwoStates`](Proofs/States/TwoStates.lean)
- `jordan_has_tests`: Every Euclidean Jordan algebra has such tests. Proof: [`States/Occur`](Proofs/States/Occur.lean)

**Jordan algebras**

- `jordan_filters`: Filters in a Euclidean Jordan algebra. Proof: [`Spaces/JordanModel`](Proofs/Spaces/JordanModel.lean)
- `jordan_lattice`: The lattice of the idempotents of a Jordan algebra. Proof: [`Spaces/JordanModel`](Proofs/Spaces/JordanModel.lean)
- `jordan_model`: The model is that of the algebra. Proof: [`Spaces/JordanModel`](Proofs/Spaces/JordanModel.lean)
- `cones`: Cones. Proof: [`States/Cones`](Proofs/States/Cones.lean)
- `matrices_jordan`: The Hermitian matrices. Proof: [`Spaces/JordanMatrix`](Proofs/Spaces/JordanMatrix.lean)
- `octonions_jordan`: `H₃(𝕆)` is a Euclidean Jordan algebra. Proof: [`Proofs.lean`](Proofs.lean)

**Test spaces**

- `tests_of_a_lattice`: The tests of a plane or a space. Proof: [`Planes/TestOfLattice`](Proofs/Planes/TestOfLattice.lean)
- `zero_and_one`: Zero and one. Proof: [`Planes/TestLogic`](Proofs/Planes/TestLogic.lean)
- `height_three`: Height three is a plane. Proof: [`Planes/Irreducible`](Proofs/Planes/Irreducible.lean)
- `infinite_tests`: Infinite tests occur. Proof: [`Planes/InfiniteTestSpace`](Proofs/Planes/InfiniteTestSpace.lean)
- `compact_outcomes`: Compact outcomes have finite tests. Proof: [`Planes/InfiniteTests`](Proofs/Planes/InfiniteTests.lean)
