import Shared.Space.Basic

/-!
# What the exclusion of a ray leaves of a vector
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] (H : Herm D V)

variable {H}

variable (H) in
/-- the vector that the exclusion of `z` leaves of `v` -/
def rest (z v : V) : V := v - z <• H.co z v

theorem form_rest {z : V} (hz : z ≠ 0) (v : V) : H.form z (H.rest z v) = 0 := H.form_co hz v

theorem form_rest_of {z v y : V} (hy : H.form y z = 0) : H.form y (H.rest z v) = H.form y v := by
  unfold rest; rw [H.sub_right, H.smul_right, hy, zero_mul, sub_zero]

theorem form_rest' (z v u : V) :
    H.form u (H.rest z v) = H.form u v - H.form u z * (H.q z)⁻¹ * H.form z v := by
  unfold rest co; rw [H.sub_right, H.smul_right, mul_assoc]

/-- a vector on the ray of another one leaves nothing -/
theorem rest_ne {z v : V} (hz : z ≠ 0) (hv : v ≠ 0) (ne : line D z hz ≠ line D v hv) : H.rest z v ≠ 0 := by
  intro k
  have e : v = z <• H.co z v := sub_eq_zero.1 k
  have a0 : H.co z v ≠ 0 := fun k' => hv (by rw [e, k', smul_zero'])
  apply ne
  have := line_smul (D := D) hz a0
  rw [← this]; congr 1; exact e.symm

end ChainLaw.Herm
