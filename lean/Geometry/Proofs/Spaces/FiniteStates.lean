import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Geometry.Proofs.Planes.HighLattices
import Geometry.Proofs.Spaces.ModelComplete
import Geometry.Proofs.Spaces.ModelFinite

/-!
# The state space has finite dimension: `Geometry.postulate_spaces` and `Geometry.postulate_height`

A model whose propositions are the subspaces of a Hermitian space of finite dimension `n ≥ 3` has a state space
of finite dimension.  And (H) holds.  With
the coordinates of irreducible lattices it follows that (H) holds in every model whose lattice is irreducible of
finite height at least four.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions Quaternion

universe u v w

namespace ChainLaw

namespace Postulate

open StateSpace Herm Herm.Closed Scalars

variable {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Herm D V}
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}

variable (H) in
/-- in finite dimension all subspaces are orthoclosed -/
def closedIso [FiniteDimensional Dᵐᵒᵖ V] : Submodule Dᵐᵒᵖ V ≃o H.Closed where
  toFun P := ofFG P (Submodule.fg_iff_finiteDimensional P |>.2 inferInstance)
  invFun P := P.1
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := Iff.rfl

/-- **the state space has finite dimension** if the propositions are the subspaces of a space of finite
    dimension `n ≥ 3` -/
theorem finite_of_subspaces [CompleteSpace W] [FiniteDimensional Dᵐᵒᵖ V] {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O) (E : L ≃o Submodule Dᵐᵒᵖ V)
    (hE : ∀ P, E (O.perp P) = H.ortho.perp (E P)) (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) : FiniteDimensional ℝ W := by
  have rk : 3 ≤ Module.rank Dᵐᵒᵖ V := by rw [← Module.finrank_eq_rank]; exact_mod_cast dim
  have hE' : ∀ P, (E.trans (closedIso H)) (O.perp P) = (Closed.ortho H).perp ((E.trans (closedIso H)) P) := fun P => Subtype.ext (hE P)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := Dᵐᵒᵖ) (by omega)
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  obtain ⟨-, c⟩ := main_orthomodular rk (A.map _ hE').transition
  rcases c with ⟨φ, F⟩ | ⟨φ, F⟩ | ⟨φ, F⟩
  · exact finite_dim (⟨φ, ⟨φ.injective, surjective_of_model _ F rk⟩, F.pos, e, he⟩ : HilData H ℝ) (A.map _ hE') F rk
  · exact finite_dim (⟨φ, ⟨φ.injective, surjective_of_model _ F rk⟩, F.pos, e, he⟩ : HilData H ℂ) (A.map _ hE') F rk
  · exact finite_dim (⟨φ, ⟨φ.injective, surjective_of_model _ F rk⟩, F.pos, e, he⟩ : HilData H ℍ) (A.map _ hE') F rk

/-- **(H) holds in every model with an irreducible lattice of finite height at least four**, and the state space
    has finite dimension -/
theorem irreducible_finite [CompleteSpace W] {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O) (irr : O.IsIrred) {n : ℕ} (hn : 4 ≤ n)
    (ht : Order.height (⊤ : L) = n) : FiniteDimensional ℝ W ∧ A.H := by
  obtain ⟨D, V, _, _, _, _, _, H, E, p', d, hE, -, -⟩ := A.transition.exists_space A.modular A.atomistic (fun x a h => A.covering h) irr hn ht
  have : FiniteDimensional ℝ W := finite_of_subspaces (H := H) A E hE (by omega)
  exact ⟨this, A.H_of_finite⟩

end Postulate

end ChainLaw
