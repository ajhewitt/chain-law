import Mathlib.Analysis.Quaternion
import Shared.Table.RightSpaces

/-!
# Two definitions of a Hilbert space over `ℍ` agree

In this library a Hilbert space over `ℍ` is a real one with a multiplication by quaternions from the
right in which lengths multiply (`RightMul`).  The usual definition asks for an inner product with
values in `ℍ`.  The two are the same: such an inner product, with the given one as its real part, is
there exactly if lengths multiply.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion

namespace ChainLaw

/-- The units `i`, `j`, `k`. -/
def qI : ℍ := ⟨0, 1, 0, 0⟩
@[inherit_doc qI] def qJ : ℍ := ⟨0, 0, 1, 0⟩
@[inherit_doc qI] def qK : ℍ := ⟨0, 0, 0, 1⟩

theorem qI_re : qI.re = 0 := rfl
theorem qI_imI : qI.imI = 1 := rfl
theorem qI_imJ : qI.imJ = 0 := rfl
theorem qI_imK : qI.imK = 0 := rfl
theorem qJ_re : qJ.re = 0 := rfl
theorem qJ_imI : qJ.imI = 0 := rfl
theorem qJ_imJ : qJ.imJ = 1 := rfl
theorem qJ_imK : qJ.imK = 0 := rfl
theorem qK_re : qK.re = 0 := rfl
theorem qK_imI : qK.imI = 0 := rfl
theorem qK_imJ : qK.imJ = 0 := rfl
theorem qK_imK : qK.imK = 1 := rfl

/-- The quaternion with these components. -/
def quat (a b c d : ℝ) : ℍ := ⟨a, b, c, d⟩
theorem quat_re (a b c d : ℝ) : (quat a b c d).re = a := rfl
theorem quat_imI (a b c d : ℝ) : (quat a b c d).imI = b := rfl
theorem quat_imJ (a b c d : ℝ) : (quat a b c d).imJ = c := rfl
theorem quat_imK (a b c d : ℝ) : (quat a b c d).imK = d := rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem quat_split (q : ℍ) : q = q.re • (1 : ℍ) + q.imI • qI + q.imJ • qJ + q.imK • qK := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one,
      qI_re, qI_imI, qI_imJ, qI_imK, qJ_re, qJ_imI, qJ_imJ, qJ_imK, qK_re, qK_imI, qK_imJ, qK_imK] <;>
    simp

/-- **The inner product with values in `ℍ`.** -/
theorem quat_form (rt : ℍ →ₗ[ℝ] H →ₗ[ℝ] H) (one : ∀ v, rt 1 v = v)
    (mul : ∀ p q v, rt (p * q) v = rt q (rt p v)) : (∀ q v, ‖rt q v‖ = ‖v‖ * ‖q‖) ↔
      ∃ f : H → H → ℍ, (∀ u v, (f u v).re = ⟪u, v⟫_ℝ) ∧ (∀ u v q, f u (rt q v) = f u v * q) ∧
        ∀ u v, star (f u v) = f v u := by
  constructor
  · intro norm
    let R : RightMul ℍ H := ⟨rt, one, mul, norm⟩
    -- the real part of what `u` sees of `v q`
    have L : ∀ (u v : H) (q : ℍ), ⟪u, rt q v⟫_ℝ = q.re * ⟪u, v⟫_ℝ + q.imI * ⟪u, rt qI v⟫_ℝ +
        q.imJ * ⟪u, rt qJ v⟫_ℝ + q.imK * ⟪u, rt qK v⟫_ℝ := by
      intro u v q
      conv_lhs => rw [quat_split q]
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
        real_inner_smul_right, one]
    -- a unit goes to the other side with a sign
    have adj : ∀ p : ℍ, p * p = -1 → ‖p‖ = 1 → ∀ u v, ⟪u, rt p v⟫_ℝ = -⟪rt p u, v⟫_ℝ := by
      intro p h1 h2 u v
      have := R.inner_rt p u (rt p v)
      rw [h2, one_pow, one_mul, show R.rt p (rt p v) = rt (p * p) v from (mul p p v).symm, h1, map_neg,
        LinearMap.neg_apply, one, inner_neg_right] at this
      exact this.symm
    have n1 : ∀ q : ℍ, q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 → ‖q‖ = 1 := by
      intro q h
      refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
      rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', h, one_pow]
    have hI : qI * qI = -1 ∧ ‖qI‖ = 1 := ⟨by apply Quaternion.ext <;>
      simp [qI_re, qI_imI, qI_imJ, qI_imK], n1 _ (by simp [qI_re, qI_imI, qI_imJ, qI_imK])⟩
    have hJ : qJ * qJ = -1 ∧ ‖qJ‖ = 1 := ⟨by apply Quaternion.ext <;>
      simp [qJ_re, qJ_imI, qJ_imJ, qJ_imK], n1 _ (by simp [qJ_re, qJ_imI, qJ_imJ, qJ_imK])⟩
    have hK : qK * qK = -1 ∧ ‖qK‖ = 1 := ⟨by apply Quaternion.ext <;>
      simp [qK_re, qK_imI, qK_imJ, qK_imK], n1 _ (by simp [qK_re, qK_imI, qK_imJ, qK_imK])⟩
    refine ⟨fun u v => quat ⟪u, v⟫_ℝ (-⟪u, rt qI v⟫_ℝ) (-⟪u, rt qJ v⟫_ℝ) (-⟪u, rt qK v⟫_ℝ), fun _ _ => rfl,
      fun u v q => ?_, fun u v => ?_⟩
    · apply Quaternion.ext
      · simp only [Quaternion.re_mul, quat_re, quat_imI, quat_imJ, quat_imK]
        rw [L u v q]; ring
      · simp only [Quaternion.imI_mul, quat_re, quat_imI, quat_imJ, quat_imK]
        rw [← mul, L u v (q * qI)]
        simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
          qI_re, qI_imI, qI_imJ, qI_imK]
        ring
      · simp only [Quaternion.imJ_mul, quat_re, quat_imI, quat_imJ, quat_imK]
        rw [← mul, L u v (q * qJ)]
        simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
          qJ_re, qJ_imI, qJ_imJ, qJ_imK]
        ring
      · simp only [Quaternion.imK_mul, quat_re, quat_imI, quat_imJ, quat_imK]
        rw [← mul, L u v (q * qK)]
        simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
          qK_re, qK_imI, qK_imJ, qK_imK]
        ring
    · apply Quaternion.ext
      · simp only [Quaternion.re_star, quat_re]; exact real_inner_comm _ _
      · simp only [Quaternion.imI_star, quat_imI]
        rw [neg_neg, adj _ hI.1 hI.2 v u, neg_neg]; exact real_inner_comm _ _
      · simp only [Quaternion.imJ_star, quat_imJ]
        rw [neg_neg, adj _ hJ.1 hJ.2 v u, neg_neg]; exact real_inner_comm _ _
      · simp only [Quaternion.imK_star, quat_imK]
        rw [neg_neg, adj _ hK.1 hK.2 v u, neg_neg]; exact real_inner_comm _ _
  · rintro ⟨f, re, lin, sym⟩ q v
    have vv : f v v = ((‖v‖ ^ 2 : ℝ) : ℍ) := by
      rw [Quaternion.star_eq_self.1 (sym v v), re, real_inner_self_eq_norm_sq]
    have e : f (rt q v) (rt q v) = ((‖v‖ ^ 2 * ‖q‖ ^ 2 : ℝ) : ℍ) := by
      rw [lin, ← sym, lin, vv, star_mul, Quaternion.star_coe, mul_assoc, Quaternion.coe_commutes,
        ← mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← pow_two,
        ← Quaternion.coe_mul, mul_comm]
    have e2 := congrArg (fun q : ℍ => q.re) e
    simp only [re, Quaternion.re_coe] at e2
    rw [real_inner_self_eq_norm_sq, ← mul_pow] at e2
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 e2

end ChainLaw
