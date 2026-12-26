import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Shared.Space.Real

/-!
# The Born weight of two vectors
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V}

omit [Scalars K] [NormedAlgebra ℝ K] in
theorem q_norm_pos {v : V} (h : v ≠ 0) : 0 < ‖H.q v‖ := norm_pos_iff.2 (H.q_ne h)

theorem wt_smul {u v : V} {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : H.wt (u <• a) (v <• b) = H.wt u v := by
  have na := norm_pos_iff.2 ha
  have nb := norm_pos_iff.2 hb
  unfold wt
  rw [H.smul_left, H.smul_right, H.q_smul, H.q_smul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
    norm_mul, norm_star, norm_star]
  by_cases h : ‖H.q u‖ * ‖H.q v‖ = 0
  · have : ‖a‖ * ‖H.q u‖ * ‖a‖ * (‖b‖ * ‖H.q v‖ * ‖b‖) = 0 := by
      have : ‖a‖ * ‖H.q u‖ * ‖a‖ * (‖b‖ * ‖H.q v‖ * ‖b‖) = ‖a‖ ^ 2 * ‖b‖ ^ 2 * (‖H.q u‖ * ‖H.q v‖) := by
        ring
      rw [this, h, mul_zero]
    rw [h, this, div_zero, div_zero]
  · have h1 : ‖H.q u‖ ≠ 0 := left_ne_zero_of_mul h
    have h2 : ‖H.q v‖ ≠ 0 := right_ne_zero_of_mul h
    field_simp

variable (I : H.Inner)

include I

omit [Scalars K] I in
theorem wt_unit {u v : V} (hu : H.form u u = 1) (hv : H.form v v = 1) : H.wt u v = ‖H.form u v‖ ^ 2 := by
  unfold wt q; rw [hu, hv, norm_one, mul_one, div_one]

/-- every state is the ray of a unit vector -/
theorem exists_uline (x : Point (Submodule Kᵐᵒᵖ V)) : ∃ (u : V) (hu : u ≠ 0), H.form u u = 1 ∧ x = line K u hu := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu, e⟩ := exists_unit I hv
  have n : (rk (H.len v) : K) ≠ 0 := fun k => (len_pos I hv).ne' (rk_zero.1 k)
  refine ⟨u, unit_ne hu, unit_form I hu, ?_⟩
  have := line_smul (D := K) (unit_ne hu) n
  rw [← this]; congr 1

omit I in
/-- the length of what is left of a unit vector -/
theorem rest_unit {u v : V} (hu : H.form u u = 1) (hv : H.form v v = 1) :
    H.form (v - u <• H.form u v) (v - u <• H.form u v) = rk (1 - ‖H.form u v‖ ^ 2) := by
  have h1 : H.form u (v - u <• H.form u v) = 0 := by rw [H.sub_right, H.smul_right, hu, one_mul, sub_self]
  rw [H.sub_left, H.smul_left, h1, mul_zero, sub_zero, H.sub_right, H.smul_right, hv, H.symm u v,
    star_mul_self]
  show 1 - algebraMap ℝ K _ = algebraMap ℝ K _
  rw [map_sub, map_one]

end ChainLaw.Herm
