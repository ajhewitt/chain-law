import Shared.Space.Embedding
import Shared.Space.Many

/-!
# Diagonal forms

The form `∑ dᵢ uᵢ wᵢ` on `Fⁿ` over a field with the identity as involution.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

namespace Herm

variable {F : Type*} [Field F] [StarRing F] [TrivialStar F] {ι : Type*} [Fintype ι]

/-- **the diagonal form** `∑ dᵢ uᵢ wᵢ`, if it is anisotropic -/
def diag (d : ι → F) (h : ∀ v : ι → F, ∑ i, d i * (v i * v i) = 0 → v = 0) : Herm F (ι → F) where
  form u w := ∑ i, d i * (u i * w i)
  add_right u v w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply]; ring
  smul_right u v a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      show d i * (u i * (v i * a)) = _; ring
  symm u v := by
    rw [star_trivial]
    exact Finset.sum_congr rfl fun i _ => by ring
  aniso v hv := h v hv

variable {d : ι → F} {h : ∀ v : ι → F, ∑ i, d i * (v i * v i) = 0 → v = 0}

theorem diag_form (u w : ι → F) : (diag d h).form u w = ∑ i, d i * (u i * w i) := rfl
theorem diag_q (v : ι → F) : (diag d h).q v = ∑ i, d i * (v i * v i) := rfl

section basis

variable [DecidableEq ι]

theorem diag_single (i : ι) (w : ι → F) : (diag d h).form (Pi.single i 1) w = d i * w i := by
  rw [diag_form, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_mul]
  · intro j _ ji; rw [Pi.single_eq_of_ne ji, zero_mul, mul_zero]
  · intro k; exact absurd (Finset.mem_univ i) k

theorem diag_q_single (i : ι) : (diag d h).q (Pi.single i 1) = d i := by
  show (diag d h).form _ _ = _
  rw [diag_single, Pi.single_eq_same, mul_one]

/-- the unit vectors are an orthogonal basis -/
theorem diag_basis : (diag d h).OrthoBasis fun i => (Pi.single i 1 : ι → F) where
  ne i k := by
    have := congrFun k i
    rw [Pi.single_eq_same] at this; exact one_ne_zero this
  perp i j ij := by rw [diag_single, Pi.single_eq_of_ne ij, mul_zero]
  sum v := by
    funext j
    rw [Finset.sum_apply]
    have ne : ∀ i, d i ≠ 0 := fun i k => by
      have q := (diag d h).q_ne (v := Pi.single i 1) fun k => by
        have := congrFun k i
        rw [Pi.single_eq_same] at this; exact one_ne_zero this
      rw [diag_q_single] at q; exact q k
    have co : ∀ i, (diag d h).co (Pi.single i 1) v = v i := fun i => by
      unfold co; rw [diag_single, diag_q_single, inv_mul_cancel_left₀ (ne i)]
    rw [Finset.sum_eq_single j]
    · rw [co]; show (Pi.single j 1 : ι → F) j * v j = v j; rw [Pi.single_eq_same, one_mul]
    · intro i _ ij; show (Pi.single i 1 : ι → F) j * _ = 0; rw [Pi.single_eq_of_ne ij.symm, zero_mul]
    · intro k; exact absurd (Finset.mem_univ j) k

end basis

/-- the dimension of `Fⁿ` -/
theorem diag_dim (n : ℕ) : Module.finrank Fᵐᵒᵖ (Fin n → F) = n := by rw [finrank_vecs, Fintype.card_fin]

instance fin_vecs (n : ℕ) : FiniteDimensional Fᵐᵒᵖ (Fin n → F) := finite_vecs _

end Herm

end ChainLaw
