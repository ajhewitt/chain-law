import Shared.Words.Lattices

/-!
# Elations and translation lines

The lattice of a projective plane is enough to say when a line is a translation line, and when the
plane is a Moufang plane.  This file holds definitions only.
-/

set_option autoImplicit false

namespace ChainLaw

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- **An elation** with the axis `l` and the centre `c`: an automorphism of the lattice that fixes every
    point of `l` and every line through `c`. -/
structure IsElation (l : L) (c : Point L) (σ : L ≃o L) : Prop where
  axis : ∀ x : Point L, x.1 ≤ l → σ x.1 = x.1
  centre : ∀ m, IsCoatom m → c.1 ≤ m → σ m = m

/-- **A translation line** `l`: for every centre `c` on `l`, the elations with the axis `l` are
    transitive on the points other than `c` of every other line through `c`. -/
def IsTranslationLine (l : L) : Prop :=
  ∀ c a b : Point L, c.1 ≤ l → ¬ a.1 ≤ l → ¬ b.1 ≤ l → b.1 ≤ a.1 ⊔ c.1 →
    ∃ σ : L ≃o L, IsElation l c σ ∧ σ a.1 = b.1

variable (L) in
/-- **A Moufang plane**: every line is a translation line. -/
def IsMoufang : Prop := ∀ l : L, IsCoatom l → IsTranslationLine l

end ChainLaw
