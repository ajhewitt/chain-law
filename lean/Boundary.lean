import Reconstruction.Proofs

/-!
# The boundary of the project

One theorem.

* **What goes in** is in `Reconstruction/Premises.lean`: questions are put one after the other, and of two sequences of answers one is
  the more plausible.  Ten clauses say how.  No number is given to anything.
* **What comes out** is in `Reconstruction/Results.lean`: a complex Hilbert space of dimension at least three, the only one, with the
  states as rays in it, the rule of Born and the rule of Lüders.  What comes out also gives back what went in.
* **Nothing of what goes in can be left out**: `Reconstruction/Limits.lean`.  For each of the ten clauses there is a ranking that shows it,
  and one more shows that Premise (2) has to be about round trips.

When this file is built, Lean prints the axioms on which the whole rests.
-/

set_option autoImplicit false

universe u

theorem boundary :
    Reconstruction.space.{u} ∧ Reconstruction.born.{u} ∧ Reconstruction.states.{u} ∧ Reconstruction.unique.{u} ∧
      Reconstruction.occurs.{u} ∧ Reconstruction.minimal ∧ Reconstruction.return_needed :=
  ⟨Reconstruction.space_proved, Reconstruction.born_proved, Reconstruction.states_proved, Reconstruction.unique_proved,
    Reconstruction.occurs_proved, Reconstruction.minimal_proved, Reconstruction.return_needed_proved⟩

#print axioms boundary
