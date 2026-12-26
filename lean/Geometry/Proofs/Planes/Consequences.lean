import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Geometry.Proofs.Planes.Translations
import Geometry.Proofs.Spaces.HermMore

/-!
# Positive kernels, and planes that are no part of others

Every transition probability on an orthocomplemented projective plane is a positive semidefinite kernel on the
points; a plane that is not Moufang carries none; and an octonion plane is no part of the planes over `ℝ`, `ℂ`
or `ℍ`.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion RightActions

universe u v

namespace ChainLaw

/-! ### Positive kernels -/

/-- a kernel that comes from a positive bilinear form -/
theorem psd_of_bilin {ι M : Type*} [AddCommGroup M] [Module ℝ M] (β : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (pos : ∀ m, 0 ≤ β m m) (x : ι → M) (r : ι → ℝ) (s : Finset ι) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, r i * r j * β (x i) (x j) := by
  have := pos (∑ i ∈ s, r i • x i)
  refine this.trans_eq ?_
  rw [LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul₂, map_sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]; ring

section hermitian

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- the trace form on Hermitian matrices -/
def innB : HermMat K ι →ₗ[ℝ] HermMat K ι →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun A B => inn A B) (fun A B C => inn_add_left A B C) (fun r A B => inn_smul_left r A B)
    (fun A B C => inn_add A B C) (fun r A B => inn_smul r A B)

theorem innB_apply (A B : HermMat K ι) : innB A B = inn A B := rfl

theorem innB_nonneg (A : HermMat K ι) : 0 ≤ innB A A := by
  rw [innB_apply, inn_self]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

/-- a unit vector on a line -/
theorem exists_unit_vec (x : Point (Submodule Kᵐᵒᵖ (ι → K))) : ∃ (u : ι → K) (hu : u ≠ 0), (std K ι).q u = 1 ∧ x = line K u hu := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  have pos := lenSq_pos hv
  have np : 0 < √(Herm.lenSq v) := Real.sqrt_pos.2 pos
  have k0 : (algebraMap ℝ K (√(Herm.lenSq v))⁻¹) ≠ 0 := fun k => by
    have := Scalars.real_inj (K := K) (k.trans (map_zero _).symm)
    exact (inv_pos.2 np).ne' this
  have ne : v <• algebraMap ℝ K (√(Herm.lenSq v))⁻¹ ≠ 0 := fun k => by
    rcases smul_eq_zero.1 k with j | j
    · exact k0 ((MulOpposite.op_eq_zero_iff _).1 j)
    · exact hv j
  refine ⟨_, ne, ?_, (line_smul hv k0).symm⟩
  show (std K ι).form _ _ = 1
  rw [std_q, lenSq_smul, norm_algebraMap', Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt pos.le, mul_inv_cancel₀ pos.ne', map_one]

end hermitian

namespace Ortho

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}

/-- **Consequence (a)**: every transition probability on an orthocomplemented projective plane is a positive
    semidefinite kernel on the points. -/
theorem IsPlane.psd (h : O.IsPlane) {p : Point L → L → ℝ} (hp : O.IsTransition p) {ι : Type*} (s : Finset ι) (x : ι → Point L) (r : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, r i * r j * p (x i) (x j).1 := by
  have herm : ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K], O.Restricts p (std K (Fin 3)).ortho (stdProb K (Fin 3)) →
      0 ≤ ∑ i ∈ s, ∑ j ∈ s, r i * r j * p (x i) (x j).1 := by
    rintro K _ _ _ _ ⟨F, f, -, h1, h2⟩
    choose u hu q e using fun y : Point L => exists_unit_vec (f y)
    have val : ∀ y z, p y z.1 = innB (outer (u y)) (outer (u z)) := by
      intro y z
      rw [h2, h1, e y, e z, stdProb_line (hu y) (hu z) (q y) (q z)]
      rw [innB_apply, inn_outer, outer_quad]
    have := psd_of_bilin (innB (K := K) (ι := Fin 3)) innB_nonneg (fun i => outer (u (x i))) r s
    refine this.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    rw [val]
  rcases h.standard hp with k | k | k | ⟨F, f, -, h1, h2⟩
  · exact herm k
  · exact herm k
  · exact herm k
  · -- octonions
    let y : Point L → OP2 := fun z => OP2.plane.pointEquiv.symm (f z)
    have val : ∀ a b, p a b.1 = ∑ i, ∑ j, ⟪(y a).x i j, (y b).x i j⟫_ℝ := by
      intro a b
      rw [h2, h1]
      obtain ⟨c, hc⟩ := PointPlane.exists_pt (f b)
      have yb : y b = c := by show OP2.plane.pointEquiv.symm (f b) = c; rw [hc, PointPlane.symm_pt]
      rw [hc, yb]
      show OP2.table.p (OP2.plane.pointEquiv.symm (f a)) c = _
      rw [OP2.table_p]; rfl
    simp only [val]
    -- entry by entry
    have : ∀ i j : ι, r i * r j * ∑ k, ∑ l, ⟪(y (x i)).x k l, (y (x j)).x k l⟫_ℝ = ∑ k, ∑ l, r i * r j * ⟪(y (x i)).x k l, (y (x j)).x k l⟫_ℝ := fun i j => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    simp only [this]
    have swap : ∑ i ∈ s, ∑ j ∈ s, ∑ k, ∑ l, r i * r j * ⟪(y (x i)).x k l, (y (x j)).x k l⟫_ℝ =
        ∑ k, ∑ l, ∑ i ∈ s, ∑ j ∈ s, r i * r j * ⟪(y (x i)).x k l, (y (x j)).x k l⟫_ℝ := by
      have e1 : ∀ i ∈ s, ∑ j ∈ s, ∑ k, ∑ l, r i * r j * ⟪(y (x i)).x k l, (y (x j)).x k l⟫_ℝ =
          ∑ k, ∑ l, ∑ j ∈ s, r i * r j * ⟪(y (x i)).x k l, (y (x j)).x k l⟫_ℝ := fun i _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
      rw [Finset.sum_congr rfl e1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [swap]
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => ?_
    have := psd_of_bilin (LinearMap.mk₂ ℝ (fun a b : Oct => ⟪a, b⟫_ℝ) inner_add_left (fun r a b => real_inner_smul_left a b r) inner_add_right
      (fun r a b => real_inner_smul_right a b r)) (fun a => by show 0 ≤ ⟪a, a⟫_ℝ; exact real_inner_self_nonneg) (fun i => (y (x i)).x k l) r s
    exact this

/-- **Consequence (b)**: an orthocomplemented projective plane that is not Moufang carries no transition
    probability. -/
theorem IsPlane.none_of_not_moufang (h : O.IsPlane) (nm : ¬ IsMoufang L) : ¬ ∃ p, O.IsTransition p := fun ⟨_, hp⟩ => nm (h.moufang hp)

end Ortho

end ChainLaw
