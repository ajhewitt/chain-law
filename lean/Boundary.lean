import Answers.Proofs
import Geometry.Proofs
import Rankings.Proofs

/-!
# The boundary of the project

Three systems, each with premises of its own.  This file puts the main results next to one another, as one theorem.

* `Answers`: two premises on sequences of answers are the kinematics of quantum theory, and nothing else has them.
* `Rankings`: three rules for a ranking leave only the Born ranking on a space, and six rules give the space as well.
* `Geometry`: numbers that obey the chain law and the rule for sums leave only the classical planes and spaces, and
  without the rule for sums there are three cases.  The chain law itself comes out of the projection postulate.  And the
  postulate comes out if every pure state has a test and the probabilities are symmetric; with three exclusive states and
  no separate parts only the density matrices over `ℝ`, `ℂ` and `ℍ` and the states of `H₃(𝕆)` are left.

What goes in is in `Answers/Premises.lean`, `Rankings/Premises.lean` and `Geometry/Premises.lean`.  When this file is
built, Lean prints the axioms on which the whole rests.
-/

set_option autoImplicit false

universe u v w

theorem boundary :
    (Answers.hilbert_space.{u} ∧ Answers.unique.{u}) ∧
    (Rankings.born_ranking.{v} ∧ Rankings.hilbert_space.{u}) ∧
    (Geometry.planes.{u} ∧ Geometry.spaces.{u, v} ∧ Geometry.three_cases.{u} ∧ Geometry.postulate.{u, w} ∧
      Geometry.postulate_from_tests.{w} ∧ Geometry.algebras.{w}) :=
  ⟨⟨Answers.hilbert_space_proved, Answers.unique_proved⟩,
    ⟨Rankings.born_ranking_proved, Rankings.hilbert_space_proved⟩,
    ⟨Geometry.planes_proved, Geometry.spaces_proved, Geometry.three_cases_proved, Geometry.postulate_proved,
      Geometry.postulate_from_tests_proved, Geometry.algebras_proved⟩⟩

#print axioms boundary
