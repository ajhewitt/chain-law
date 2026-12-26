import Mathlib.Data.Real.Basic
import Mathlib.Order.Atoms

/-!
# Orthocomplemented lattices, and numbers on them

The setting of the system on geometry: a lattice with an orthocomplementation, its
points (atoms), the Sasaki projection of a point on an element, and what is asked of numbers
`p x P` for a point `x` and an element `P`.  This file holds definitions only.
-/

set_option autoImplicit false

namespace ChainLaw

/-- An orthocomplementation `P ↦ P^⊥` of a lattice with `0` and `1`: it reverses the order,
    `P^⊥⊥ = P` and `P ∧ P^⊥ = 0`. -/
structure Ortho (L : Type*) [Lattice L] [BoundedOrder L] where
  perp : L → L
  anti : ∀ {P Q : L}, P ≤ Q → perp Q ≤ perp P
  invol : ∀ P, perp (perp P) = P
  disj : ∀ P, P ⊓ perp P = ⊥

/-- The points of a lattice are its atoms. -/
abbrev Point (L : Type*) [Lattice L] [BoundedOrder L] := {x : L // IsAtom x}

variable {L : Type*} [Lattice L] [BoundedOrder L] (O : Ortho L)

namespace Ortho

/-- The Sasaki projection `x_P = (x ∨ P^⊥) ∧ P` of `x` on `P`. -/
def foot (x P : L) : L := (x ⊔ O.perp P) ⊓ P

/-- **The chain law** (T3): `p(x, Q) = p(x, P) p(x_P, Q)` for `Q ≤ P` and `x` not orthogonal to `P`.
    The point `y` is the Sasaki projection `x_P`. -/
def Chain (p : Point L → L → ℝ) : Prop :=
  ∀ (x : Point L) (P Q : L), Q ≤ P → ¬ x.1 ≤ O.perp P → ∀ y : Point L, y.1 = O.foot x.1 P →
    p x Q = p x P * p y Q

/-- **A transition probability**: numbers in `[0, 1]` with (T1) `p(x, P) = 1` exactly for `x ≤ P`
    and `p(x, P) = 0` exactly for `x ⊥ P`, (T2) `p(x, P) + p(x, P^⊥) = 1`, and the chain law (T3). -/
structure IsTransition (p : Point L → L → ℝ) : Prop where
  nonneg : ∀ x P, 0 ≤ p x P
  le_one : ∀ x P, p x P ≤ 1
  one_iff : ∀ x P, p x P = 1 ↔ x.1 ≤ P
  zero_iff : ∀ x P, p x P = 0 ↔ x.1 ≤ O.perp P
  add : ∀ x P, p x P + p x (O.perp P) = 1
  chain : O.Chain p

/-- **A grade**: numbers in `[0, 1]` with (Z) `g(x, P) = 0` exactly for `x ⊥ P`, and the chain law.
    Nothing is said on sums, on symmetry, or on which values are one. -/
structure IsGrade (g : Point L → L → ℝ) : Prop where
  nonneg : ∀ x P, 0 ≤ g x P
  le_one : ∀ x P, g x P ≤ 1
  zero_iff : ∀ x P, g x P = 0 ↔ x.1 ≤ O.perp P
  chain : O.Chain g

/-- **An embedding of ortholattices**: an injective map that preserves `∨`, `∧` and `⊥`.  Its image
    is a part of the larger lattice that is closed under these. -/
structure Emb {L' : Type*} [Lattice L'] [BoundedOrder L'] (O : Ortho L) (O' : Ortho L')
    (f : L → L') : Prop where
  inj : Function.Injective f
  sup : ∀ P Q, f (P ⊔ Q) = f P ⊔ f Q
  inf : ∀ P Q, f (P ⊓ Q) = f P ⊓ f Q
  perp : ∀ P, f (O.perp P) = O'.perp (f P)

/-- Orthomodularity: `(P ∨ Q) ∧ P^⊥ = Q` for `Q ≤ P^⊥`. -/
def Modular : Prop := ∀ P Q : L, Q ≤ O.perp P → (P ⊔ Q) ⊓ O.perp P = Q

end Ortho

end ChainLaw
