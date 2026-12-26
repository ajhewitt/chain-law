import Mathlib.LinearAlgebra.Matrix.Hermitian
import Geometry.Proofs.Spaces.HermMatrix

/-!
# Projections of rank one and the maps `ρ ↦ P ρ P`

More on Hermitian matrices over `ℝ`, `ℂ` and `ℍ`, for the standard models of the projection postulate.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

open Scalars

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem prv_mem {P : Submodule Kᵐᵒᵖ (ι → K)} {v : ι → K} (h : v ∈ P) : prv P v = v :=
  Herm.IsProj.unique (std K ι) (prv_spec P v) ((Herm.isProj_self (H := std K ι)) h)

/-- the projection on the line of `u` -/
theorem prv_line {u : ι → K} (hu : u ≠ 0) (v : ι → K) : prv (line K u hu).1 v = (Herm.lenSq u)⁻¹ • u <• (std K ι).form u v := by
  rw [Herm.IsProj.unique (std K ι) (prv_spec _ v) ((std K ι).isProj_line hu v)]
  have : (std K ι).co u v = algebraMap ℝ K (Herm.lenSq u)⁻¹ * (std K ι).form u v := by
    unfold Herm.co; rw [show (std K ι).q u = algebraMap ℝ K (Herm.lenSq u) from std_q u, map_inv₀]
  rw [this]
  funext i
  show u i * (algebraMap ℝ K (Herm.lenSq u)⁻¹ * _) = (Herm.lenSq u)⁻¹ • (u i * _)
  rw [smul_def', ← mul_assoc, ← comm_real, mul_assoc]; rfl

/-- **the projection on the line of `u` is `u u*/|u|²`** -/
theorem prj_line {u : ι → K} (hu : u ≠ 0) : prj (line K u hu).1 = (Herm.lenSq u)⁻¹ • outer u := by
  refine ext_mulVec fun v => ?_
  rw [prj_mulVec, prv_line]
  show _ = ((Herm.lenSq u)⁻¹ • (outer u).1).mulVec v
  rw [smul_mulVec', outer_mulVec]

theorem outer_eq {u : ι → K} (hu : u ≠ 0) : outer u = Herm.lenSq u • prj (line K u hu).1 := by
  rw [prj_line, smul_inv_smul₀ (lenSq_pos hu).ne']

/-- the values of the trace form at a projection of rank one -/
theorem inn_line {u : ι → K} (hu : u ≠ 0) (B : HermMat K ι) : inn (prj (line K u hu).1) B = quad B.1 u / Herm.lenSq u := by
  rw [prj_line, inn_symm, inn_smul, inn_symm, inn_outer, div_eq_inv_mul]

/-- **the Born weight in terms of projections** -/
theorem inn_born {u : ι → K} (hu : u ≠ 0) (P : Submodule Kᵐᵒᵖ (ι → K)) : inn (prj (line K u hu).1) (prj P) = Herm.lenSq (prv P u) / Herm.lenSq u := by
  rw [inn_line, prj_quad]

theorem prj_top : prj (⊤ : Submodule Kᵐᵒᵖ (ι → K)) = unitH := ext_mulVec fun v => by
  rw [prj_mulVec, prv_mem Submodule.mem_top]; exact (Matrix.one_mulVec v).symm

theorem prj_bot : prj (⊥ : Submodule Kᵐᵒᵖ (ι → K)) = 0 := ext_mulVec fun v => by
  rw [prj_mulVec, (Submodule.mem_bot _).1 (prv_spec ⊥ v).1]; exact (Matrix.zero_mulVec v).symm

theorem prv_perp (P : Submodule Kᵐᵒᵖ (ι → K)) (v : ι → K) : prv ((std K ι).perp P) v = v - prv P v :=
  Herm.IsProj.unique (std K ι) (prv_spec _ v) (prv_spec P v).perp

/-- **the projection on the orthogonal complement** -/
theorem prj_perp (P : Submodule Kᵐᵒᵖ (ι → K)) : prj ((std K ι).perp P) = unitH - prj P := ext_mulVec fun v => by
  rw [prj_mulVec, prv_perp]
  show _ = ((1 : Matrix ι ι K) - (prj P).1).mulVec v
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, prj_mulVec]

theorem prv_len (P : Submodule Kᵐᵒᵖ (ι → K)) (v : ι → K) : Herm.lenSq v = Herm.lenSq (prv P v) + Herm.lenSq (v - prv P v) := by
  refine real_inj (K := K) ?_
  rw [map_add, ← std_q, ← std_q, ← std_q]
  have := (std K ι).q_add (u := prv P v) (v := v - prv P v) ((prv_spec P v).2 _ (prv_spec P v).1)
  rw [add_sub_cancel] at this; exact this

theorem prv_len_le (P : Submodule Kᵐᵒᵖ (ι → K)) (v : ι → K) : Herm.lenSq (prv P v) ≤ Herm.lenSq v := by
  have := prv_len P v; have := lenSq_nonneg (v - prv P v); linarith

theorem prv_len_eq {P : Submodule Kᵐᵒᵖ (ι → K)} {v : ι → K} (h : Herm.lenSq (prv P v) = Herm.lenSq v) : v ∈ P := by
  have := prv_len P v
  have z := lenSq_zero (show Herm.lenSq (v - prv P v) = 0 by linarith)
  rw [sub_eq_zero.1 z]; exact (prv_spec P v).1

theorem prj_psd (P : Submodule Kᵐᵒᵖ (ι → K)) : Psd (prj P) := fun v => by rw [prj_quad]; exact lenSq_nonneg _

/-! ### Products -/

theorem conjTranspose_mul' (A B : Matrix ι ι K) : (A * B).conjTranspose = B.conjTranspose * A.conjTranspose := Matrix.conjTranspose_mul A B

/-- **`A ↦ X A X`** -/
def sand (X : HermMat K ι) : HermMat K ι →ₗ[ℝ] HermMat K ι where
  toFun A := ⟨X.1 * A.1 * X.1, by
    show (X.1 * A.1 * X.1).conjTranspose = _
    rw [conjTranspose_mul', conjTranspose_mul', show X.1.conjTranspose = X.1 from X.2, show A.1.conjTranspose = A.1 from A.2, Matrix.mul_assoc]⟩
  map_add' A B := Subtype.ext (by
    show X.1 * (A.1 + B.1) * X.1 = X.1 * A.1 * X.1 + X.1 * B.1 * X.1
    rw [Matrix.mul_add, Matrix.add_mul])
  map_smul' r A := Subtype.ext (by
    show X.1 * (r • A.1) * X.1 = r • (X.1 * A.1 * X.1)
    rw [Matrix.mul_smul, Matrix.smul_mul])

theorem sand_mulVec (X A : HermMat K ι) (v : ι → K) : (sand X A).1.mulVec v = X.1.mulVec (A.1.mulVec (X.1.mulVec v)) := by
  show (X.1 * A.1 * X.1).mulVec v = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- a Hermitian matrix can be moved to the other side of the form -/
theorem form_mulVec (X : HermMat K ι) (u v : ι → K) : (std K ι).form (X.1.mulVec u) v = (std K ι).form u (X.1.mulVec v) := by
  have := mform_symm X v u
  rw [mform_eq, mform_eq] at this
  rw [(std K ι).symm v]; exact this

theorem sand_quad (X A : HermMat K ι) (v : ι → K) : quad (sand X A).1 v = quad A.1 (X.1.mulVec v) := by
  unfold quad; rw [mform_eq, sand_mulVec, ← form_mulVec]; rfl

/-- `X (u u*) X = (X u)(X u)*` -/
theorem sand_outer (X : HermMat K ι) (u : ι → K) : sand X (outer u) = outer (X.1.mulVec u) := ext_mulVec fun v => by
  rw [sand_mulVec, outer_mulVec, outer_mulVec, mulVec_smul, form_mulVec]

theorem sand_psd (X : HermMat K ι) {A : HermMat K ι} (h : Psd A) : Psd (sand X A) := fun v => by rw [sand_quad]; exact h _

theorem lin_sum {E : Type*} [AddCommMonoid E] [Module ℝ E] (f : HermMat K ι →ₗ[ℝ] E) (l : List (ι → K)) :
    f (l.map outer).sum = (l.map fun u => f (outer u)).sum := by
  rw [map_list_sum, List.map_map]; rfl

theorem inn_add_left (A B C : HermMat K ι) : inn (A + B) C = inn A C + inn B C := by rw [inn_symm, inn_add, inn_symm C A, inn_symm C B]
theorem inn_smul_left (r : ℝ) (A B : HermMat K ι) : inn (r • A) B = r * inn A B := by rw [inn_symm, inn_smul, inn_symm]
theorem inn_zero_right (A : HermMat K ι) : inn A 0 = 0 := by have := inn_smul (0 : ℝ) A 0; rwa [smul_zero, zero_mul] at this
theorem inn_zero_left (A : HermMat K ι) : inn 0 A = 0 := by rw [inn_symm, inn_zero_right]

theorem outer_zero : outer (0 : ι → K) = 0 := ext_mulVec fun v => by
  rw [outer_mulVec, smul_zero]; exact (Matrix.zero_mulVec v).symm

theorem re_le_norm (z : K) : |re z| ≤ ‖z‖ := by
  have h := re_spec z
  have := congrArg norm h
  rw [norm_algebraMap', Real.norm_eq_abs, abs_mul, abs_two] at this
  have t := norm_add_le z (star z)
  rw [Scalars.norm_star] at t
  linarith

/-- **every Hermitian matrix becomes positive when a multiple of the unit matrix is added** -/
theorem exists_shift (B : HermMat K ι) : ∃ r : ℝ, 0 ≤ r ∧ Psd (B + r • unitH) := by
  refine ⟨∑ i, ∑ j, ‖B.1 i j‖, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _, fun u => ?_⟩
  show 0 ≤ quad (B.1 + (∑ i, ∑ j, ‖B.1 i j‖) • (unitH : HermMat K ι).1) u
  rw [quad_add, quad_smul, unit_quad]
  have le : |quad B.1 u| ≤ (∑ i, ∑ j, ‖B.1 i j‖) * Herm.lenSq u := by
    unfold quad
    rw [mform_sum]
    refine (re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_mul, Scalars.norm_star]
    have one : ∀ k, ‖u k‖ ^ 2 ≤ Herm.lenSq u := fun k => Finset.single_le_sum (f := fun k => ‖u k‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ k)
    have h1 := one i; have h2 := one j
    have h3 : ‖u i‖ * ‖u j‖ ≤ Herm.lenSq u := by nlinarith [sq_nonneg (‖u i‖ - ‖u j‖)]
    calc ‖u i‖ * ‖B.1 i j‖ * ‖u j‖ = ‖B.1 i j‖ * (‖u i‖ * ‖u j‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
  have := neg_abs_le (quad B.1 u)
  linarith

/-- a subspace that contains all projections of rank one is everything -/
theorem eq_top_of_lines {S : Submodule ℝ (HermMat K ι)} (h : ∀ (u : ι → K) (hu : u ≠ 0), prj (line K u hu).1 ∈ S) : S = ⊤ := by
  have psd : ∀ {A : HermMat K ι}, Psd A → A ∈ S := by
    intro A hA
    obtain ⟨l, hl, rfl⟩ := hA.decomp
    refine S.list_sum_mem ?_
    intro B hB
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hB
    rw [outer_eq (hl u hu)]; exact S.smul_mem _ (h u _)
  refine eq_top_iff.2 fun B _ => ?_
  obtain ⟨r, r0, hr⟩ := exists_shift B
  have u0 : Psd (r • unitH : HermMat K ι) := fun u => by
    show 0 ≤ quad (r • (unitH : HermMat K ι).1) u
    rw [quad_smul, unit_quad]; exact mul_nonneg r0 (lenSq_nonneg u)
  have := S.sub_mem (psd hr) (psd u0)
  rwa [add_sub_cancel_right] at this

end ChainLaw
