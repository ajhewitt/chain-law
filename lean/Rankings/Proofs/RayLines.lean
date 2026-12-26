import Rankings.Proofs.ImpliedRays
import Shared.Space.ClosedRays

/-!
# The line through two states is the plane of their rays

What (R6) calls a line is the set of the rays in the span of two vectors.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

/-! ### Two orthogonal vectors -/

section plane

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module Kᵐᵒᵖ V]

variable [StarRing K] {H : Herm K V}

/-- the rays of a line lie in the span of two orthogonal ones -/
theorem Sp.of_line {p q w : V} (p0 : p ≠ 0) (q0 : q ≠ 0) (w0 : w ≠ 0) (pq : H.form p q = 0)
    (h : line K w w0 ∈ H.excl.Line (line K p p0) (line K q q0)) : Sp (K := K) p q w := by
  set t := H.rest q (H.rest p w) with ht
  have e1 : w = p <• H.co p w + q <• H.co q (H.rest p w) + t := by rw [ht]; unfold Herm.rest; abel
  by_cases t0 : t = 0
  · exact ⟨_, _, by rw [t0, add_zero] at e1; exact e1⟩
  exfalso
  have qt : H.form q t = 0 := H.form_rest q0 _
  have pt : H.form p t = 0 := by
    rw [ht]; unfold Herm.rest
    rw [H.sub_right, H.smul_right, pq, zero_mul, sub_zero]
    exact H.form_rest p0 _
  have tw := (H.perp_line t0 w0).1 (h (line K t t0) ((H.perp_line _ _).2 (H.symm0 pt)) ((H.perp_line _ _).2 (H.symm0 qt)))
  apply t0; apply H.aniso
  rw [e1, H.add_right, H.add_right, H.smul_right, H.smul_right, H.symm0 pt, H.symm0 qt, zero_mul, zero_mul,
    add_zero, zero_add] at tw
  exact tw

/-- and conversely -/
theorem Sp.line {p q w : V} (p0 : p ≠ 0) (q0 : q ≠ 0) (w0 : w ≠ 0) (h : Sp (K := K) p q w) :
    line K w w0 ∈ H.excl.Line (line K p p0) (line K q q0) := by
  obtain ⟨a, b, e⟩ := h
  intro t tp tq
  obtain ⟨t, t0, rfl⟩ := exists_line t
  rw [H.perp_line] at tp tq ⊢
  rw [e, H.add_right, H.smul_right, H.smul_right, tp, tq, zero_mul, zero_mul, add_zero]

end plane

end ChainLaw.Herm
