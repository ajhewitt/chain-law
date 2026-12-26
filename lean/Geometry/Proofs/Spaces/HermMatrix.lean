import Geometry.Proofs.Spaces.Ratio
import Shared.Space.Embedding
import Shared.Space.Many

/-!
# Hermitian matrices over `ℝ`, `ℂ` and `ℍ`

The standard models of the projection postulate are made of Hermitian matrices.  This file has what is needed of
them, for the three scalars at once: the form of a matrix, the trace form, and the decomposition of a positive
matrix into matrices of rank one.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

/-! ### The real part -/

namespace Scalars

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]

/-- **the real part** of a number -/
noncomputable def re (z : K) : ℝ := (‖1 + z‖ ^ 2 - 1 - ‖z‖ ^ 2) / 2

theorem re_spec (z : K) : z + star z = algebraMap ℝ K (2 * re z) := by
  rw [two_re]; congr 1; unfold re; ring

theorem re_unique {z : K} {r : ℝ} (h : z + star z = algebraMap ℝ K (2 * r)) : re z = r := by
  rw [re_spec] at h; have := real_inj h; linarith

theorem re_real (r : ℝ) : re (algebraMap ℝ K r) = r := re_unique (by rw [star_real, ← map_add]; congr 1; ring)
theorem re_zero : re (0 : K) = 0 := by have := re_real (K := K) 0; rwa [map_zero] at this
theorem re_one : re (1 : K) = 1 := by have := re_real (K := K) 1; rwa [map_one] at this

theorem re_add (z w : K) : re (z + w) = re z + re w := re_unique (by
  rw [star_add, mul_add, map_add, ← re_spec, ← re_spec]; abel)

theorem re_star (z : K) : re (star z) = re z := re_unique (by rw [star_star, ← re_spec, add_comm])

theorem re_smul (r : ℝ) (z : K) : re (r • z) = r * re z := re_unique (by
  have h : r • z + star (r • z) = r • (z + star z) := by
    rw [Algebra.smul_def, StarMul.star_mul, star_real, ← comm_real, ← mul_add, ← Algebra.smul_def]
  rw [h, re_spec, Algebra.smul_def, ← map_mul]; congr 1; ring)

theorem re_neg (z : K) : re (-z) = -re z := by have := re_smul (-1) z; rwa [neg_one_smul, neg_one_mul] at this
theorem re_sub (z w : K) : re (z - w) = re z - re w := by rw [sub_eq_add_neg, re_add, re_neg]; ring

theorem re_sum {ι : Type*} (s : Finset ι) (f : ι → K) : re (∑ i ∈ s, f i) = ∑ i ∈ s, re (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, re_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, re_add, ih]

theorem re_star_mul (z : K) : re (star z * z) = ‖z‖ ^ 2 := by rw [star_mul, re_real]
theorem re_mul_star (z : K) : re (z * star z) = ‖z‖ ^ 2 := by rw [mul_star, re_real]

/-- **the real part of a product does not depend on the order** -/
theorem re_comm (z w : K) : re (z * w) = re (w * z) := by
  by_cases h : w = 0
  · rw [h, mul_zero, zero_mul]
  -- `w z = w (z w) w⁻¹`
  have n0 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  have inv : w⁻¹ = algebraMap ℝ K (‖w‖ ^ 2)⁻¹ * star w := by
    refine inv_eq_of_mul_eq_one_left ?_
    rw [mul_assoc, star_mul, ← map_mul, inv_mul_cancel₀ n0, map_one]
  refine re_unique ?_
  have key : ∀ x : K, w * x * w⁻¹ + star (w * x * w⁻¹) = w * (x + star x) * w⁻¹ := by
    intro x
    have s1 : star (w * x * w⁻¹) = w * star x * w⁻¹ := by
      rw [StarMul.star_mul, StarMul.star_mul, inv, StarMul.star_mul, star_star, star_real, ← comm_real, mul_assoc, mul_assoc w (star x),
        ← mul_assoc (star x), ← comm_real, mul_assoc (algebraMap ℝ K _), ← mul_assoc w (algebraMap ℝ K _), ← comm_real, mul_assoc]
    rw [s1, mul_add, add_mul]
  have e : w * z = w * (z * w) * w⁻¹ := by rw [mul_assoc, mul_assoc, mul_inv_cancel₀ h, mul_one]
  have r : w * z + star (w * z) = algebraMap ℝ K (2 * re (z * w)) := by
    rw [e, key, re_spec, ← comm_real, mul_assoc, mul_inv_cancel₀ h, mul_one]
  rw [re_unique r, re_spec]

theorem norm_sq_le_re {z : K} (h : ‖z‖ = 1) : re z ≤ 1 := by
  have := re_spec (K := K) z
  unfold re
  have t := norm_add_le (1 : K) z
  rw [norm_one, h] at t
  have n := norm_nonneg (1 + z)
  rw [h]; nlinarith

/-- `z = 0` if `re (w z) = 0` for all `w` -/
theorem eq_zero_of_re_mul {z : K} (h : re (star z * z) = 0) : z = 0 := by
  rw [re_star_mul] at h; exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)

theorem smul_def' (r : ℝ) (z : K) : r • z = algebraMap ℝ K r * z := Algebra.smul_def r z

theorem star_smul' (r : ℝ) (z : K) : star (r • z) = r • star z := by
  rw [smul_def', smul_def', StarMul.star_mul, star_real, comm_real]

end Scalars

open Scalars

/-! ### Hermitian matrices -/

variable (K : Type*) [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] (ι : Type*) [Fintype ι]

/-- **the real vector space of Hermitian matrices** -/
def HermMat : Submodule ℝ (Matrix ι ι K) where
  carrier := {A | A.conjTranspose = A}
  add_mem' {A B} hA hB := by
    show (A + B).conjTranspose = A + B
    rw [Matrix.conjTranspose_add, hA, hB]
  zero_mem' := Matrix.conjTranspose_zero
  smul_mem' r A hA := by
    show (r • A).conjTranspose = r • A
    ext i j
    show star (r • A j i) = r • A i j
    rw [star_smul']
    congr 1
    exact congrFun (congrFun hA i) j

variable {K ι}

theorem hermitian_apply (A : HermMat K ι) (i j : ι) : star (A.1 j i) = A.1 i j := congrFun (congrFun A.2 i) j

/-- **`⟨u, A w⟩ = ∑ ūᵢ (A w)ᵢ`** -/
def mform (A : Matrix ι ι K) (u w : ι → K) : K := ∑ i, star (u i) * A.mulVec w i

theorem mulVec_smul (A : Matrix ι ι K) (w : ι → K) (a : K) : A.mulVec (w <• a) = A.mulVec w <• a := by
  funext i
  show ∑ j, A i j * (w j * a) = (∑ j, A i j * w j) * a
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

theorem mform_eq (A : Matrix ι ι K) (u w : ι → K) : mform A u w = (std K ι).form u (A.mulVec w) := rfl

theorem mform_add_right (A : Matrix ι ι K) (u v w : ι → K) : mform A u (v + w) = mform A u v + mform A u w := by
  rw [mform_eq, Matrix.mulVec_add, (std K ι).add_right]; rfl
theorem mform_smul_right (A : Matrix ι ι K) (u w : ι → K) (a : K) : mform A u (w <• a) = mform A u w * a := by
  rw [mform_eq, mulVec_smul, (std K ι).smul_right]; rfl
theorem mform_add_left (A : Matrix ι ι K) (u v w : ι → K) : mform A (u + v) w = mform A u w + mform A v w := (std K ι).add_left _ _ _
theorem mform_smul_left (A : Matrix ι ι K) (u w : ι → K) (a : K) : mform A (u <• a) w = star a * mform A u w := (std K ι).smul_left _ _ _

theorem mform_add (A B : Matrix ι ι K) (u w : ι → K) : mform (A + B) u w = mform A u w + mform B u w := by
  rw [mform_eq, Matrix.add_mulVec, (std K ι).add_right]; rfl

theorem smul_mulVec' (r : ℝ) (A : Matrix ι ι K) (w : ι → K) : (r • A).mulVec w = r • A.mulVec w := by
  funext i
  show ∑ j, (r • A i j) * w j = r • ∑ j, A i j * w j
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ => smul_mul_assoc _ _ _

theorem mform_smul (r : ℝ) (A : Matrix ι ι K) (u w : ι → K) : mform (r • A) u w = r • mform A u w := by
  unfold mform
  rw [smul_mulVec', Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    show star (u i) * r • A.mulVec w i = _; rw [mul_smul_comm]

theorem mform_sum (A : Matrix ι ι K) (u w : ι → K) : mform A u w = ∑ i, ∑ j, star (u i) * A i j * w j := by
  unfold mform
  refine Finset.sum_congr rfl fun i _ => ?_
  show star (u i) * ∑ j, A i j * w j = _
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

/-- the form of a Hermitian matrix is Hermitian -/
theorem mform_symm (A : HermMat K ι) (u w : ι → K) : star (mform A.1 u w) = mform A.1 w u := by
  rw [mform_sum, mform_sum, star_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [star_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [StarMul.star_mul, StarMul.star_mul, star_star, hermitian_apply, mul_assoc]

/-- **the quadratic form `⟨v, A v⟩`**, a real number -/
noncomputable def quad (A : Matrix ι ι K) (v : ι → K) : ℝ := re (mform A v v)

theorem quad_spec (A : HermMat K ι) (v : ι → K) : mform A.1 v v = algebraMap ℝ K (quad A.1 v) := by
  obtain ⟨r, hr⟩ := Scalars.exists_real (mform_symm A v v)
  unfold quad; rw [hr, re_real]

theorem quad_add (A B : Matrix ι ι K) (v : ι → K) : quad (A + B) v = quad A v + quad B v := by unfold quad; rw [mform_add, re_add]
theorem quad_smul (r : ℝ) (A : Matrix ι ι K) (v : ι → K) : quad (r • A) v = r * quad A v := by unfold quad; rw [mform_smul, re_smul]

theorem quad_vec_smul (A : HermMat K ι) (v : ι → K) (a : K) : quad A.1 (v <• a) = quad A.1 v * ‖a‖ ^ 2 := by
  unfold quad
  rw [mform_smul_left, mform_smul_right, quad_spec, ← mul_assoc, ← comm_real, mul_assoc, Scalars.star_mul, ← map_mul, re_real, re_real]

theorem quad_vec_add (A : HermMat K ι) (u v : ι → K) : quad A.1 (u + v) = quad A.1 u + quad A.1 v + 2 * re (mform A.1 u v) := by
  unfold quad
  rw [mform_add_left, mform_add_right, mform_add_right, re_add, re_add, re_add, ← mform_symm A u v, re_star]; ring

/-- the length of a vector, as a form -/
theorem std_q (v : ι → K) : (std K ι).form v v = algebraMap ℝ K (Herm.lenSq v) := Scalars.sum_eq v

theorem lenSq_nonneg (v : ι → K) : 0 ≤ Herm.lenSq v := Finset.sum_nonneg fun i _ => sq_nonneg _
theorem lenSq_pos {v : ι → K} (h : v ≠ 0) : 0 < Herm.lenSq v := by
  refine lt_of_le_of_ne (lenSq_nonneg v) fun k => h ((std K ι).aniso v ?_)
  rw [std_q, ← k, map_zero]
theorem lenSq_zero {v : ι → K} (h : Herm.lenSq v = 0) : v = 0 := by
  by_contra k; exact (lenSq_pos k).ne' h
theorem lenSq_smul (v : ι → K) (a : K) : Herm.lenSq (v <• a) = Herm.lenSq v * ‖a‖ ^ 2 := by
  unfold Herm.lenSq; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by show ‖v i * a‖ ^ 2 = _; rw [norm_mul, mul_pow]

/-- **a positive matrix**: `⟨v, A v⟩ ≥ 0` for all `v` -/
def Psd (A : HermMat K ι) : Prop := ∀ v, 0 ≤ quad A.1 v

/-- a positive matrix vanishes at the vectors at which its form does -/
theorem Psd.null {A : HermMat K ι} (h : Psd A) {v : ι → K} (e : quad A.1 v = 0) : A.1.mulVec v = 0 := by
  set w := A.1.mulVec v with hw
  have f : mform A.1 v w = algebraMap ℝ K (Herm.lenSq w) := by
    rw [← mform_symm A w v, mform_eq, ← hw, std_q, star_real]
  have key : ∀ r : ℝ, 0 ≤ quad A.1 w * (r * r) + 2 * Herm.lenSq w * r + 0 := fun r => by
    have := h (v + w <• algebraMap ℝ K r)
    rw [quad_vec_add, e, quad_vec_smul, mform_smul_right, f, ← map_mul, re_real, norm_algebraMap', Real.norm_eq_abs, sq_abs] at this
    linarith
  have d := discrim_le_zero key
  unfold discrim at d
  have : Herm.lenSq w = 0 := by nlinarith [sq_nonneg (Herm.lenSq w)]
  exact lenSq_zero this

/-! ### Matrices of rank one -/

/-- **the matrix `u u*`** -/
def outer (u : ι → K) : HermMat K ι := ⟨fun i j => u i * star (u j), by
  show Matrix.conjTranspose _ = _
  ext i j
  show star (u j * star (u i)) = u i * star (u j)
  rw [StarMul.star_mul, star_star]⟩

theorem outer_mulVec (u w : ι → K) : (outer u).1.mulVec w = u <• (std K ι).form u w := by
  funext i
  show ∑ j, u i * star (u j) * w j = u i * ∑ j, star (u j) * w j
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

theorem outer_quad (u w : ι → K) : quad (outer u).1 w = ‖(std K ι).form u w‖ ^ 2 := by
  unfold quad
  rw [mform_eq, outer_mulVec, (std K ι).smul_right, (std K ι).symm u w, re_star_mul]

theorem outer_psd (u : ι → K) : Psd (outer u) := fun w => by rw [outer_quad]; exact sq_nonneg _

theorem outer_smul (u : ι → K) (a : K) : outer (u <• a) = ‖a‖ ^ 2 • outer u := by
  refine Subtype.ext ?_
  ext i j
  show u i * a * star (u j * a) = ‖a‖ ^ 2 • (u i * star (u j))
  rw [StarMul.star_mul, mul_assoc, ← mul_assoc a, mul_star, comm_real, ← mul_assoc, ← comm_real, smul_def']

/-- **subtracting a matrix of rank one from a positive matrix** -/
theorem Psd.peel {A : HermMat K ι} (h : Psd A) {v : ι → K} (hv : A.1.mulVec v ≠ 0) :
    ∃ u, u ≠ 0 ∧ ∃ B : HermMat K ι, Psd B ∧ A = outer u + B ∧ B.1.mulVec v = 0 ∧ ∀ w, A.1.mulVec w = 0 → B.1.mulVec w = 0 := by
  have c0 : 0 < quad A.1 v := lt_of_le_of_ne (h v) fun k => hv (h.null k.symm)
  set c := quad A.1 v with hc
  set u := A.1.mulVec v with hu
  set s := (√c)⁻¹ with hs
  have s0 : 0 < s := inv_pos.2 (Real.sqrt_pos.2 c0)
  have s2 : s ^ 2 = c⁻¹ := by rw [hs, inv_pow, Real.sq_sqrt c0.le]
  have ns : ‖algebraMap ℝ K s‖ ^ 2 = c⁻¹ := by rw [norm_algebraMap', Real.norm_eq_abs, sq_abs, s2]
  have uw : ∀ w, (std K ι).form u w = mform A.1 v w := fun w => by
    rw [← mform_symm A w v, mform_eq, ← hu]; exact (std K ι).symm _ _
  refine ⟨u <• algebraMap ℝ K s, Herm.smul_ne hv (by rw [Ne, map_eq_zero]; exact s0.ne'), A - outer (u <• algebraMap ℝ K s), fun w => ?_, by abel, ?_, fun w hw => ?_⟩
  · -- the form at `w - v z/c`
    have e : quad (A - outer (u <• algebraMap ℝ K s)).1 w = quad A.1 w - c⁻¹ * ‖mform A.1 v w‖ ^ 2 := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ, outer_smul, ns]
      show quad (A.1 + (-1 : ℝ) • (c⁻¹ • (outer u).1)) w = _
      rw [quad_add, quad_smul, quad_smul, outer_quad, uw]; ring
    rw [e]
    have := h (w + v <• (algebraMap ℝ K (-c⁻¹) * mform A.1 v w))
    rw [quad_vec_add, quad_vec_smul, mform_smul_right, ← mform_symm A v w, norm_mul, norm_algebraMap', Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.2 c0), ← mul_assoc, ← comm_real, mul_assoc, Scalars.star_mul, ← map_mul, re_real] at this
    have cc : c * (c⁻¹ * ‖mform A.1 v w‖) ^ 2 = c⁻¹ * ‖mform A.1 v w‖ ^ 2 := by field_simp
    rw [← hc, cc] at this
    linarith
  · show (A.1 - (outer (u <• algebraMap ℝ K s)).1).mulVec v = 0
    rw [Matrix.sub_mulVec, outer_smul, ns]
    show u - (c⁻¹ • (outer u).1).mulVec v = 0
    rw [smul_mulVec', outer_mulVec, uw, quad_spec, ← hc]
    funext i
    show u i - c⁻¹ • (u i * algebraMap ℝ K c) = 0
    rw [← comm_real, smul_def', ← mul_assoc, ← map_mul, inv_mul_cancel₀ c0.ne', map_one, one_mul, sub_self]
  · show (A.1 - (outer (u <• algebraMap ℝ K s)).1).mulVec w = 0
    have z : mform A.1 v w = 0 := by rw [mform_eq, hw]; exact (std K ι).zero_right v
    rw [Matrix.sub_mulVec, outer_smul, ns, hw]
    show 0 - (c⁻¹ • (outer u).1).mulVec w = 0
    rw [smul_mulVec', outer_mulVec, uw, z, Herm.smul_zero', smul_zero, sub_zero]

/-- the vectors at which a matrix vanishes -/
def nul (A : Matrix ι ι K) : Submodule Kᵐᵒᵖ (ι → K) where
  carrier := {v | A.mulVec v = 0}
  add_mem' {u v} hu hv := by
    show A.mulVec (u + v) = 0
    rw [Matrix.mulVec_add, hu, hv, add_zero]
  zero_mem' := Matrix.mulVec_zero A
  smul_mem' a v hv := by
    show A.mulVec (a • v) = 0
    have := mulVec_smul A v a.unop
    rw [MulOpposite.op_unop] at this
    rw [this]
    have hv : A.mulVec v = 0 := hv
    rw [hv, smul_zero]

/-- a Hermitian matrix that vanishes at all vectors is zero -/
theorem ext_mulVec [DecidableEq ι] {A B : HermMat K ι} (h : ∀ v, A.1.mulVec v = B.1.mulVec v) : A = B := by
  refine Subtype.ext ?_
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  rwa [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at this

/-- **A positive matrix is a sum of matrices of rank one.** -/
theorem Psd.decomp [DecidableEq ι] {A : HermMat K ι} (h : Psd A) : ∃ l : List (ι → K), (∀ u ∈ l, u ≠ 0) ∧ A = (l.map outer).sum := by
  have key : ∀ m : ℕ, ∀ A : HermMat K ι, Psd A → Fintype.card ι - Module.finrank Kᵐᵒᵖ (nul A.1) ≤ m →
      ∃ l : List (ι → K), (∀ u ∈ l, u ≠ 0) ∧ A = (l.map outer).sum := by
    intro m
    induction m with
    | zero =>
      intro A hA hm
      have d := Submodule.finrank_le (nul A.1)
      rw [Herm.finrank_vecs] at d
      have top : nul A.1 = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Herm.finrank_vecs]; omega)
      refine ⟨[], fun u hu => absurd hu List.not_mem_nil, ext_mulVec fun v => ?_⟩
      have : v ∈ nul A.1 := by rw [top]; exact Submodule.mem_top
      show A.1.mulVec v = (0 : Matrix ι ι K).mulVec v
      rw [Matrix.zero_mulVec]; exact this
    | succ m ih =>
      intro A hA hm
      by_cases z : ∀ v, A.1.mulVec v = 0
      · refine ⟨[], fun u hu => absurd hu List.not_mem_nil, ext_mulVec fun v => ?_⟩
        show A.1.mulVec v = (0 : Matrix ι ι K).mulVec v
        rw [Matrix.zero_mulVec]; exact z v
      · push Not at z
        obtain ⟨v, hv⟩ := z
        obtain ⟨u, hu, B, hB, e, bv, bw⟩ := hA.peel hv
        have lt : nul A.1 < nul B.1 := lt_of_le_of_ne bw fun k => hv (by
          have : v ∈ nul B.1 := bv
          rw [← k] at this; exact this)
        have r := Submodule.finrank_lt_finrank_of_lt lt
        have d := Submodule.finrank_le (nul B.1)
        rw [Herm.finrank_vecs] at d
        obtain ⟨l, hl, el⟩ := ih B hB (by omega)
        refine ⟨u :: l, fun w hw => ?_, by rw [List.map_cons, List.sum_cons, ← el, e]⟩
        rcases List.mem_cons.1 hw with rfl | hw
        · exact hu
        · exact hl w hw
  exact key _ A h le_rfl

/-! ### The trace form -/

/-- **the real part of the trace of `A B`** -/
noncomputable def inn (A B : HermMat K ι) : ℝ := re (Matrix.trace (A.1 * B.1))

theorem inn_eq (A B : HermMat K ι) : inn A B = ∑ i, ∑ j, re (A.1 i j * B.1 j i) := by
  unfold inn
  show re (∑ i, ∑ j, A.1 i j * B.1 j i) = _
  rw [re_sum]; exact Finset.sum_congr rfl fun i _ => re_sum _ _

theorem inn_symm (A B : HermMat K ι) : inn A B = inn B A := by
  rw [inn_eq, inn_eq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => re_comm _ _

theorem inn_add (A B C : HermMat K ι) : inn A (B + C) = inn A B + inn A C := by
  rw [inn_eq, inn_eq, inn_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  show re (A.1 i j * (B.1 j i + C.1 j i)) = _
  rw [mul_add, re_add]

theorem inn_smul (r : ℝ) (A B : HermMat K ι) : inn A (r • B) = r * inn A B := by
  rw [inn_eq, inn_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show re (A.1 i j * r • B.1 j i) = _
  rw [mul_smul_comm, re_smul]

/-- the trace form as a bilinear form -/
noncomputable def innL (A : HermMat K ι) : HermMat K ι →ₗ[ℝ] ℝ where
  toFun B := inn A B
  map_add' := inn_add A
  map_smul' r B := inn_smul r A B

theorem innL_apply (A B : HermMat K ι) : innL A B = inn A B := rfl

theorem inn_self (A : HermMat K ι) : inn A A = ∑ i, ∑ j, ‖A.1 i j‖ ^ 2 := by
  rw [inn_eq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← hermitian_apply A j i, re_mul_star]

theorem inn_zero {A : HermMat K ι} (h : inn A A = 0) : A = 0 := by
  rw [inn_self] at h
  refine Subtype.ext ?_
  ext i j
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _).1 h i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h1 j (Finset.mem_univ j)
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)

/-- **`Re tr(u u* B) = ⟨u, B u⟩`** -/
theorem inn_outer (u : ι → K) (B : HermMat K ι) : inn (outer u) B = quad B.1 u := by
  rw [inn_eq, Finset.sum_comm]
  unfold quad
  rw [mform_sum, re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  show re (u i * star (u j) * B.1 j i) = _
  rw [mul_assoc, re_comm]

/-- a Hermitian matrix with the form zero is zero -/
theorem quad_ext [DecidableEq ι] {A B : HermMat K ι} (h : ∀ v, quad A.1 v = quad B.1 v) : A = B := by
  have p : ∀ v, quad (A - B).1 v = 0 := fun v => by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ]
    show quad (A.1 + (-1 : ℝ) • B.1) v = 0
    rw [quad_add, quad_smul, h]; ring
  have psd : Psd (A - B) := fun v => (p v).ge
  have : A - B = 0 := ext_mulVec fun v => by
    rw [psd.null (p v)]; exact (Matrix.zero_mulVec v).symm
  exact sub_eq_zero.1 this

/-! ### The trace, and the unit matrix -/

/-- the trace of a Hermitian matrix, a real number -/
noncomputable def htr (A : HermMat K ι) : ℝ := re (Matrix.trace A.1)

theorem htr_outer (u : ι → K) : htr (outer u) = Herm.lenSq u := by
  unfold htr
  show re (∑ i, u i * star (u i)) = _
  rw [re_sum]; exact Finset.sum_congr rfl fun i _ => re_mul_star _

section unit

variable [DecidableEq ι]

/-- the unit matrix -/
def unitH : HermMat K ι := ⟨1, Matrix.conjTranspose_one⟩

theorem htr_eq (A : HermMat K ι) : htr A = inn A unitH := by unfold htr inn; show _ = re (Matrix.trace (A.1 * 1)); rw [Matrix.mul_one]

theorem unit_quad (v : ι → K) : quad (unitH : HermMat K ι).1 v = Herm.lenSq v := by
  unfold quad; rw [mform_eq]
  show re ((std K ι).form v ((1 : Matrix ι ι K).mulVec v)) = _
  rw [Matrix.one_mulVec, std_q, re_real]

/-! ### Projections -/

/-- the projection of a vector on a subspace -/
noncomputable def prv (P : Submodule Kᵐᵒᵖ (ι → K)) (v : ι → K) : ι → K := Classical.choose (Herm.exists_isProj (H := std K ι) P v)

theorem prv_spec (P : Submodule Kᵐᵒᵖ (ι → K)) (v : ι → K) : (std K ι).IsProj P v (prv P v) := Classical.choose_spec (Herm.exists_isProj (H := std K ι) P v)

theorem prv_add (P : Submodule Kᵐᵒᵖ (ι → K)) (u v : ι → K) : prv P (u + v) = prv P u + prv P v :=
  Herm.IsProj.unique (std K ι) (prv_spec P _) ⟨P.add_mem (prv_spec P u).1 (prv_spec P v).1, by
    rw [show u + v - (prv P u + prv P v) = (u - prv P u) + (v - prv P v) by abel]
    exact ((std K ι).perp P).add_mem (prv_spec P u).2 (prv_spec P v).2⟩

theorem prv_smul (P : Submodule Kᵐᵒᵖ (ι → K)) (v : ι → K) (a : K) : prv P (v <• a) = prv P v <• a :=
  Herm.IsProj.unique (std K ι) (prv_spec P _) ⟨P.smul_mem _ (prv_spec P v).1, by
    rw [← smul_sub]; exact ((std K ι).perp P).smul_mem _ (prv_spec P v).2⟩

theorem prv_sum (P : Submodule Kᵐᵒᵖ (ι → K)) {κ : Type*} (s : Finset κ) (f : κ → ι → K) : prv P (∑ k ∈ s, f k) = ∑ k ∈ s, prv P (f k) := by
  classical
  have z : prv P (0 : ι → K) = 0 := by have := prv_smul P 0 0; rwa [Herm.smul_zero', Herm.smul_zero'] at this
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, z]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, prv_add, ih]

/-- the form does not see the difference between a vector and its projection -/
theorem form_prv (P : Submodule Kᵐᵒᵖ (ι → K)) (u v : ι → K) : (std K ι).form u (prv P v) = (std K ι).form (prv P u) (prv P v) := by
  have h : (std K ι).form (u - prv P u) (prv P v) = 0 := (std K ι).symm0 ((prv_spec P u).2 _ (prv_spec P v).1)
  rw [(std K ι).sub_left] at h
  exact sub_eq_zero.1 h

/-- **the matrix of the orthogonal projection on `P`** -/
noncomputable def prj (P : Submodule Kᵐᵒᵖ (ι → K)) : HermMat K ι := ⟨fun i j => prv P (Pi.single j 1) i, by
  show Matrix.conjTranspose _ = _
  ext i j
  have e : ∀ (i : ι) (w : ι → K), (std K ι).form (Pi.single i 1) w = w i := fun i w => by
    show ∑ k, star ((Pi.single i 1 : ι → K) k) * w k = _
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, star_one, one_mul]
    · intro k _ ki; rw [Pi.single_eq_of_ne ki, star_zero, zero_mul]
    · intro k; exact absurd (Finset.mem_univ i) k
  show star (prv P (Pi.single i 1) j) = prv P (Pi.single j 1) i
  rw [← e j (prv P (Pi.single i 1)), ← e i (prv P (Pi.single j 1)), form_prv, form_prv P (Pi.single i 1)]
  exact ((std K ι).symm _ _).symm⟩

theorem prj_mulVec (P : Submodule Kᵐᵒᵖ (ι → K)) (v : ι → K) : (prj P).1.mulVec v = prv P v := by
  have e : v = ∑ j, (Pi.single j 1 : ι → K) <• v j := by
    funext i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · show v i = (Pi.single i 1 : ι → K) i * v i; rw [Pi.single_eq_same, one_mul]
    · intro j _ ji; show (Pi.single j 1 : ι → K) i * v j = 0; rw [Pi.single_eq_of_ne ji.symm, zero_mul]
    · intro k; exact absurd (Finset.mem_univ i) k
  conv_rhs => rw [e, prv_sum]
  funext i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [prv_smul]; rfl

theorem prj_quad (P : Submodule Kᵐᵒᵖ (ι → K)) (v : ι → K) : quad (prj P).1 v = Herm.lenSq (prv P v) := by
  unfold quad; rw [mform_eq, prj_mulVec, form_prv, std_q, re_real]

end unit

end ChainLaw
