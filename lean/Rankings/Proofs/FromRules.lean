import Rankings.Proofs.Order
import Shared.Space.TableSpace

/-!
# From the rules to the space

`Rankings.hilbert_space`, from the rules to the space.
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped RightActions Quaternion

namespace ChainLaw

open Herm

namespace Excl

variable {X : Type u} {E : Excl X} {a : X} {R : E.Ranking a}

/-- the states of a table over `K` are the rays of a space -/
theorem space_of_table {T : Table X} (zero : ∀ x y, T.p x y = 0 ↔ E.perp x y) (sym : ∀ x y, T.p x y = T.p y x)
    (rich : E.Rich) (a : X) {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    [FiniteDimensional ℝ K] (h : T.Rays K) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Kᵐᵒᵖ V) (H : Herm K V) (C : Subfield K) (H₀ : AddSubgroup V)
      (φ : X → V), E.IsSpace H C H₀ φ ∧ ∀ x y, bw H φ x y = T.p x y :=
  T.exists_space zero sym rich.toThree.three a h

/-- **`Rankings.hilbert_space`, from the rules to the space** -/
theorem space_of_rules (rich : E.Rich) (t : R.Total) (h1 : R.R1) (h2 : R.R2) (h3 : R.R3) (h4 : R.R4) (h5 : R.R5)
    (h6 : R.R6) : R.HasSpace ℝ ∨ R.HasSpace ℂ ∨ R.HasSpace ℍ := by
  obtain ⟨T, zero, own, sym, ord⟩ := exists_table rich.toThree t h1 h2 h3 h4 h5 h6
  have fin : ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
      [FiniteDimensional ℝ K], T.Rays K → R.HasSpace K := by
    intro K _ _ _ _ _ h
    obtain ⟨V, i1, i2, H, C, H₀, φ, h7, h8⟩ := space_of_table zero sym rich a h
    refine ⟨V, i1, i2, H, C, H₀, φ, h7, fun U W => ?_⟩
    have : bw H φ = T.p := by funext x y; exact h8 x y
    rw [this]; exact ord U W
  obtain ⟨b, c, d, e, bc, bd, be, cd, ce, de⟩ := rich.four
  rw [← zero] at bc bd be cd ce de
  rcases T.kinds bc bd cd with k | k | k | ⟨-, k⟩
  · exact Or.inl (fin k)
  · exact Or.inr (Or.inl (fin k))
  · exact Or.inr (Or.inr (fin k))
  · exact absurd (T.symm0 de) (k e be ce)

end Excl

end ChainLaw
