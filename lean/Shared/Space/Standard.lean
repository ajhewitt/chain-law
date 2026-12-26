import Shared.Words.Spaces

/-!
# The standard Hermitian space `Kⁿ`

The space `Kⁿ` over `K = ℝ`, `ℂ` or `ℍ`, as a right vector space, with the form `∑ ūᵢ wᵢ`.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

variable (K : Type*) [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]

/-- A division ring is a line over itself, from the right. -/
instance opFinite (D : Type*) [DivisionRing D] : Module.Finite Dᵐᵒᵖ D :=
  ⟨⟨{1}, by
    rw [Finset.coe_singleton, eq_top_iff]
    intro x _
    exact Submodule.mem_span_singleton.2 ⟨MulOpposite.op x, one_mul x⟩⟩⟩

theorem Scalars.sum_eq {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
    [Scalars K] {ι : Type*} [Fintype ι] (u : ι → K) :
    ∑ i, star (u i) * u i = algebraMap ℝ K (∑ i, ‖u i‖ ^ 2) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => Scalars.star_mul_self' (u i)

/-- **The space `Kⁿ` with the form `⟨u, w⟩ = ∑ ūᵢ wᵢ`** -/
def std (ι : Type*) [Fintype ι] : Herm K (ι → K) where
  form u w := ∑ i, star (u i) * w i
  add_right u v w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
  smul_right u v a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  symm u v := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star]
  aniso v h := by
    have h := (Scalars.sum_eq v).symm.trans h
    rw [map_eq_zero] at h
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖v i‖).1 h i (Finset.mem_univ i)
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)

end ChainLaw
