import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Subadditive
import Shared.Space.RightHerm

/-!
# The real part of an inner product
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped RightActions

namespace ChainLaw

open Herm RightMul

section real

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} (I : H.Inner)

variable (H) in
/-- the real part of the inner product -/
def Herm.rip (u v : V) : ℝ := dot (1 : K) (H.form u v)

theorem Herm.dot_one_star (k z : K) : dot (1 : K) (star k * z) = dot k z := by
  have h : algebraMap ℝ K (2 * dot (1 : K) (star k * z)) = algebraMap ℝ K (2 * dot k z) := by
    rw [two_dot, two_dot, star_one, one_mul, mul_one, star_mul, star_star]
  have := (algebraMap ℝ K).injective h; linarith

theorem Herm.rip_add_right (u v w : V) : H.rip u (v + w) = H.rip u v + H.rip u w := by
  unfold rip; rw [H.add_right, dot_add]

theorem Herm.rip_comm (u v : V) : H.rip u v = H.rip v u := by
  unfold rip; rw [H.symm u v, dot_star, one_mul]

theorem Herm.rip_add_left (u v w : V) : H.rip (u + v) w = H.rip u w + H.rip v w := by
  rw [H.rip_comm, H.rip_add_right, H.rip_comm, H.rip_comm w v]

theorem Herm.rip_neg_right (u v : V) : H.rip u (-v) = -H.rip u v := by
  have h := H.rip_add_right u v (-v)
  have h0 : H.rip u 0 = 0 := by unfold rip dot; rw [H.zero_right, add_zero, norm_zero]; ring
  rw [add_neg_cancel, h0] at h; linarith

theorem Herm.rip_sub_right (u v w : V) : H.rip u (v - w) = H.rip u v - H.rip u w := by
  rw [sub_eq_add_neg, H.rip_add_right, H.rip_neg_right]; ring

theorem Herm.rip_sub_left (u v w : V) : H.rip (u - v) w = H.rip u w - H.rip v w := by
  rw [H.rip_comm, H.rip_sub_right, H.rip_comm, H.rip_comm w v]

theorem dot_one_rk (r : ℝ) : dot (1 : K) (rk r) = r := by
  have h : algebraMap ℝ K (2 * dot (1 : K) (rk r)) = algebraMap ℝ K (2 * r) := by
    rw [two_dot, star_one, one_mul, mul_one, star_rk, two_mul]; exact (map_add (algebraMap ℝ K) _ _).symm
  have := (algebraMap ℝ K).injective h; linarith

include I in
theorem Herm.rip_self (v : V) : H.rip v v = H.len v ^ 2 := by
  unfold rip; rw [show H.form v v = rk (H.len v ^ 2) from q_eq I v, dot_one_rk]

include I in
theorem Herm.len_sub_sq (u v : V) : H.len (u - v) ^ 2 = H.len u ^ 2 + H.len v ^ 2 - 2 * H.rip u v := by
  rw [← H.rip_self I, H.rip_sub_left, H.rip_sub_right, H.rip_sub_right, H.rip_self I, H.rip_self I, H.rip_comm v u]; ring

include I in
theorem Herm.len_sq_zero {v : V} (h : H.rip v v = 0) : v = 0 := by
  rw [H.rip_self I] at h; exact (len_zero I).1 ((pow_eq_zero_iff two_ne_zero).1 h)

theorem Herm.form_dot (u v : V) (k : K) : H.rip (u <• k) v = dot k (H.form u v) := by
  unfold rip; rw [H.smul_left, dot_one_star]

end real

end ChainLaw
