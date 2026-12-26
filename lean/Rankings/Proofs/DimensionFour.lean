import Rankings.Proofs.Moves
import Shared.Space.Dimension

/-!
# Dimension at least four

To any three vectors some nonzero vector is orthogonal; in this form the dimension is used.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] (H : Herm D V)

/-- **dimension at least four** -/
theorem big4_of_rank (h : 4 ≤ Module.rank Dᵐᵒᵖ V) : H.Big4 := by
  classical
  intro u v w
  obtain ⟨t, t0, k⟩ := H.exists_orth_of_rank (n := 3) {u, v, w} (Finset.card_le_three) (by exact_mod_cast h)
  exact ⟨t, t0, k u (by simp), k v (by simp), k w (by simp)⟩

end ChainLaw.Herm
