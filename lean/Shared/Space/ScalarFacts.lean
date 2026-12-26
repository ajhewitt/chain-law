import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Shared.Words.Spaces

/-!
# Facts on the scalars `ℝ`, `ℂ` and `ℍ`

Real numbers commute with all scalars, and `z̄ z = |z|²`.
-/

set_option autoImplicit false

open scoped RightActions Quaternion

namespace ChainLaw

/-! ### The scalars -/

namespace Scalars

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]

theorem star_mul (z : K) : star z * z = algebraMap ℝ K (‖z‖ ^ 2) := Scalars.star_mul_self' z

theorem real_inj {r s : ℝ} (h : algebraMap ℝ K r = algebraMap ℝ K s) : r = s :=
  (algebraMap ℝ K).injective h

theorem star_real (r : ℝ) : star (algebraMap ℝ K r) = algebraMap ℝ K r := by
  by_cases hr : r = 0
  · rw [hr, map_zero, star_zero]
  have h := star_mul (algebraMap ℝ K r)
  rw [norm_algebraMap', Real.norm_eq_abs, sq_abs, pow_two, map_mul] at h
  exact mul_right_cancel₀ (by rwa [Ne, map_eq_zero]) h

theorem comm_real (r : ℝ) (z : K) : algebraMap ℝ K r * z = z * algebraMap ℝ K r :=
  Algebra.commutes r z

theorem mul_star (z : K) : z * star z = algebraMap ℝ K (‖z‖ ^ 2) := by
  by_cases hz : z = 0
  · rw [hz, zero_mul, norm_zero]; simp
  have h := star_mul z
  have : z * star z * z = algebraMap ℝ K (‖z‖ ^ 2) * z := by rw [mul_assoc, h, comm_real]
  exact mul_right_cancel₀ hz this

theorem norm_star (z : K) : ‖star z‖ = ‖z‖ := by
  by_cases hz : z = 0
  · rw [hz, star_zero]
  have h := congrArg norm (star_mul z)
  rw [norm_mul, norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two] at h
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 hz) h

theorem star_cont : Continuous (star : K → K) := by
  refine (AddMonoidHomClass.isometry_of_norm (starAddEquiv : K ≃+ K) fun z => ?_).continuous
  exact norm_star z

end Scalars

end ChainLaw
