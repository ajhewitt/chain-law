import Geometry.Proofs.Spaces.HermMatrix
import Geometry.Words.Jordan

/-!
# The Hermitian matrices are a Euclidean Jordan algebra

With `A ∘ B = (A B + B A)/2` and `⟨A, B⟩ = Re tr(A B)`, over `ℝ`, `ℂ` and `ℍ`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions InnerProductSpace

namespace ChainLaw

open Scalars

section products

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem inn_nonneg (A : HermMat K ι) : 0 ≤ inn A A := by rw [inn_self]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
theorem matInn_add_left (A B C : HermMat K ι) : inn (A + B) C = inn A C + inn B C := by rw [inn_symm, inn_add, inn_symm C, inn_symm C]
theorem matInn_smul_left (r : ℝ) (A B : HermMat K ι) : inn (r • A) B = r * inn A B := by rw [inn_symm, inn_smul, inn_symm]

theorem conjTranspose_real (r : ℝ) (M : Matrix ι ι K) : (r • M).conjTranspose = r • M.conjTranspose := by
  ext i j; exact star_smul' r (M j i)

/-- `(A B + B A)/2` -/
def jmul (A B : HermMat K ι) : HermMat K ι := ⟨(1 / 2 : ℝ) • (A.1 * B.1 + B.1 * A.1), by
  have hA : A.1.conjTranspose = A.1 := A.2
  have hB : B.1.conjTranspose = B.1 := B.2
  show ((1 / 2 : ℝ) • (A.1 * B.1 + B.1 * A.1)).conjTranspose = _
  rw [conjTranspose_real, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hB, add_comm]⟩

theorem jmul_val (A B : HermMat K ι) : (jmul A B).1 = (1 / 2 : ℝ) • (A.1 * B.1 + B.1 * A.1) := rfl

theorem jmul_comm (A B : HermMat K ι) : jmul A B = jmul B A := Subtype.ext (by rw [jmul_val, jmul_val, add_comm])

theorem jmul_add (A B C : HermMat K ι) : jmul A (B + C) = jmul A B + jmul A C := Subtype.ext (by
  show (1 / 2 : ℝ) • (A.1 * (B.1 + C.1) + (B.1 + C.1) * A.1) = (1 / 2 : ℝ) • (A.1 * B.1 + B.1 * A.1) + (1 / 2 : ℝ) • (A.1 * C.1 + C.1 * A.1)
  rw [mul_add, add_mul]; module)

theorem jmul_smul (r : ℝ) (A B : HermMat K ι) : jmul A (r • B) = r • jmul A B := Subtype.ext (by
  show (1 / 2 : ℝ) • (A.1 * (r • B.1) + (r • B.1) * A.1) = r • ((1 / 2 : ℝ) • (A.1 * B.1 + B.1 * A.1))
  rw [mul_smul_comm, smul_mul_assoc]; module)

theorem jmul_one (A : HermMat K ι) : jmul unitH A = A := Subtype.ext (by
  show (1 / 2 : ℝ) • ((1 : Matrix ι ι K) * A.1 + A.1 * 1) = A.1
  rw [one_mul, mul_one]; module)

theorem jmul_self (A : HermMat K ι) : (jmul A A).1 = A.1 * A.1 := by rw [jmul_val]; module

theorem jmul_jordan (A B : HermMat K ι) : jmul A (jmul (jmul A A) B) = jmul (jmul A A) (jmul A B) := Subtype.ext (by
  rw [jmul_val, jmul_val, jmul_val (jmul A A), jmul_val A B, jmul_self]
  simp only [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, smul_add, mul_assoc]
  module)

/-- the trace form is associative -/
theorem inn_jmul (A B C : HermMat K ι) : inn (jmul A B) C = inn B (jmul A C) := by
  have t : ∀ X Y : Matrix ι ι K, re (Matrix.trace (X * Y)) = re (Matrix.trace (Y * X)) := fun X Y => by
    show re (∑ i, ∑ j, X i j * Y j i) = re (∑ i, ∑ j, Y i j * X j i)
    rw [re_sum, re_sum, Finset.sum_congr rfl fun i _ => re_sum _ _, Finset.sum_congr rfl fun i _ => re_sum _ _, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => re_comm _ _
  have s : ∀ (r : ℝ) (X : Matrix ι ι K), re (Matrix.trace (r • X)) = r * re (Matrix.trace X) := fun r X => by
    show re (∑ i, r • X i i) = r * re (∑ i, X i i)
    rw [re_sum, re_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => re_smul _ _
  unfold inn
  rw [jmul_val, jmul_val, smul_mul_assoc, mul_smul_comm, s, s, add_mul, mul_add, Matrix.trace_add, Matrix.trace_add, re_add, re_add, mul_assoc A.1, t A.1, mul_assoc B.1, mul_assoc B.1, add_comm]

/-- **a minimal idempotent has trace one** -/
theorem htr_minimal {P : HermMat K ι} (hP : jmul P P = P) (n : P ≠ 0) (min : ∀ D, jmul D D = D → jmul P D = D → D = 0 ∨ D = P) : htr P = 1 := by
  have sq : P.1 * P.1 = P.1 := by rw [← jmul_self, hP]
  -- a unit vector in the image
  obtain ⟨v, hv⟩ : ∃ v, P.1.mulVec v ≠ 0 := by
    by_contra k
    push Not at k
    exact n (ext_mulVec fun v => by rw [k v]; exact (Matrix.zero_mulVec v).symm)
  set w := P.1.mulVec v with hw
  have pw : P.1.mulVec w = w := by rw [hw, Matrix.mulVec_mulVec, sq]
  have lw := lenSq_pos hv
  let r : ℝ := (Herm.lenSq w)⁻¹
  let D : HermMat K ι := r • outer w
  have fw : (std K ι).form w w = algebraMap ℝ K (Herm.lenSq w) := std_q w
  have Dv : ∀ x, D.1.mulVec x = r • (w <• (std K ι).form w x) := fun x => by
    show (r • (outer w).1).mulVec x = _
    rw [smul_mulVec', outer_mulVec]
  have PD : P.1 * D.1 = D.1 := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, Dv, Matrix.mulVec_smul, mulVec_smul, pw]
  have DP : D.1 * P.1 = D.1 := by
    have := congrArg Matrix.conjTranspose PD
    rwa [Matrix.conjTranspose_mul, show D.1.conjTranspose = D.1 from D.2, show P.1.conjTranspose = P.1 from P.2] at this
  have Dw : D.1.mulVec w = w := by
    rw [Dv, fw]
    funext i
    show (Herm.lenSq w)⁻¹ • (w i * algebraMap ℝ K (Herm.lenSq w)) = w i
    rw [← comm_real, ← smul_def', smul_smul, inv_mul_cancel₀ lw.ne', one_smul]
  have DD' : ∀ x, D.1.mulVec (D.1.mulVec x) = D.1.mulVec x := fun x => by
    rw [Dv x, Matrix.mulVec_smul, mulVec_smul, Dw]
  have DD : D.1 * D.1 = D.1 := by
    refine Matrix.ext_of_mulVec_single fun j => ?_
    rw [← Matrix.mulVec_mulVec, DD']
  have tr : htr D = 1 := by
    have : htr D = r * htr (outer w) := by rw [htr_eq, matInn_smul_left, ← htr_eq]
    rw [this, htr_outer]; exact inv_mul_cancel₀ lw.ne'
  rcases min D (Subtype.ext (by rw [jmul_self, DD])) (Subtype.ext (by rw [jmul_val, PD, DP]; module)) with k | k
  · rw [k, htr_eq] at tr
    have : inn (0 : HermMat K ι) unitH = 0 := by rw [← zero_smul ℝ (0 : HermMat K ι), matInn_smul_left, zero_mul]
    rw [this] at tr; exact absurd tr zero_ne_one
  · rw [← k]; exact tr

end products

/-! ### The algebra -/

variable (K : Type*) [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- the Hermitian matrices, as a space of their own -/
def MatSp : Type _ := HermMat K ι

instance : AddCommGroup (MatSp K ι) := inferInstanceAs (AddCommGroup (HermMat K ι))
instance : Module ℝ (MatSp K ι) := inferInstanceAs (Module ℝ (HermMat K ι))

/-- the identity map -/
def MatSp.mat : MatSp K ι ≃ₗ[ℝ] HermMat K ι := LinearEquiv.refl ℝ (HermMat K ι)

/-- the inner product `Re tr(A B)` -/
@[reducible] def MatSp.core : InnerProductSpace.Core ℝ (MatSp K ι) where
  inner A B := inn (MatSp.mat K ι A) (MatSp.mat K ι B)
  conj_inner_symm A B := inn_symm _ _
  re_inner_nonneg A := inn_nonneg (MatSp.mat K ι A)
  add_left A B C := matInn_add_left (MatSp.mat K ι A) (MatSp.mat K ι B) (MatSp.mat K ι C)
  smul_left A B r := matInn_smul_left r (MatSp.mat K ι A) (MatSp.mat K ι B)
  definite A h := inn_zero (A := MatSp.mat K ι A) h

instance : NormedAddCommGroup (MatSp K ι) := (MatSp.core K ι).toNormedAddCommGroup
instance : InnerProductSpace ℝ (MatSp K ι) := InnerProductSpace.ofCore (MatSp.core K ι).toCore

theorem MatSp.finite [FiniteDimensional ℝ K] : FiniteDimensional ℝ (MatSp K ι) := by
  have : FiniteDimensional ℝ (Matrix ι ι K) := inferInstance
  exact inferInstanceAs (FiniteDimensional ℝ (HermMat K ι))

theorem MatSp.inner_eq (A B : MatSp K ι) : ⟪A, B⟫_ℝ = inn (MatSp.mat K ι A) (MatSp.mat K ι B) := rfl

/-- **The Hermitian matrices are a Euclidean Jordan algebra.** -/
def hermJordan : EuclideanJordan (MatSp K ι) where
  mul := LinearMap.mk₂ ℝ (fun A B => (MatSp.mat K ι).symm (jmul (MatSp.mat K ι A) (MatSp.mat K ι B)))
    (fun A B C => by rw [jmul_comm, map_add, jmul_add, map_add, jmul_comm, jmul_comm (MatSp.mat K ι B)])
    (fun r A B => by rw [jmul_comm, map_smul, jmul_smul, map_smul, jmul_comm])
    (fun A B C => by rw [map_add, jmul_add, map_add])
    (fun r A B => by rw [map_smul, jmul_smul, map_smul])
  one := (MatSp.mat K ι).symm unitH
  comm A B := congrArg (MatSp.mat K ι).symm (jmul_comm _ _)
  one_mul A := jmul_one (MatSp.mat K ι A)
  jordan A B := jmul_jordan (MatSp.mat K ι A) (MatSp.mat K ι B)
  assoc A B C := inn_jmul (MatSp.mat K ι A) (MatSp.mat K ι B) (MatSp.mat K ι C)
  trace P h1 h2 h3 := (htr_eq (MatSp.mat K ι P)).symm.trans (htr_minimal (P := MatSp.mat K ι P) h1 h2 h3)

theorem hermJordan_mul (A B : MatSp K ι) : MatSp.mat K ι ((hermJordan K ι).mul A B) = jmul (MatSp.mat K ι A) (MatSp.mat K ι B) := rfl

end ChainLaw
