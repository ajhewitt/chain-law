import Answers.Proofs.TensorSplit

/-!
# A maximally entangled pair

`Answers.entangled_pair`, an example for the source of the chain law: in the state `∑ eᵢ ⊗ eᵢ / √n` every question
here has a twin elsewhere.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace
open VonNeumannAlgebra

namespace ChainLaw

/-- In a Hilbert space a question makes no difference if its answer is settled by what came before. -/
theorem World.Rep.settled {𝕜 : Type*} [RCLike 𝕜] {A : Type*} {W : World A} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H] {e : H} {Qh : A → H →L[𝕜] H}
    (R : World.Rep W e Qh) : W.Settled := by
  intro u Q h v
  have z : World.apply Qh (u ++ [W.no Q]) e = 0 := by
    rw [R.born] at h
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  rw [World.apply_append] at z
  have z' : World.apply Qh u e - Qh Q (World.apply Qh u e) = 0 := by
    have : Qh (W.no Q) (World.apply Qh u e) = 0 := z
    rwa [R.no] at this
  rw [R.born, R.born, World.apply_append, World.apply_append]
  show ‖World.apply Qh v (Qh Q _)‖ ^ 2 = _
  rw [← sub_eq_zero.1 z']

section

variable {n : ℕ}

/-- The space `ℂⁿ`. -/
abbrev Cn (n : ℕ) : Type := EuclideanSpace ℂ (Fin n)

/-- The unit vectors. -/
def bv (i : Fin n) : Cn n := EuclideanSpace.single i 1

theorem bv_inner (i j : Fin n) : ⟪bv i, bv j⟫_ℂ = if i = j then 1 else 0 := by
  show ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ = _
  rw [EuclideanSpace.inner_single_left]
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem clm_bv (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A (bv j) = ∑ i, A i j • bv i := by
  ext k
  have h1 : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A (bv j)) k = A k j := by
    show (Matrix.mulVec A (WithLp.ofLp (bv j))) k = _
    show (Matrix.mulVec A (Pi.single j 1)) k = _
    rw [Matrix.mulVec_single_one]; rfl
  have h2 : (∑ i, A i j • bv i : Cn n) k = ∑ i, A i j * (if k = i then 1 else 0) := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    show A i j * (Pi.single i 1 : Fin n → ℂ) k = _
    rw [Pi.single_apply]
  rw [h1, h2]; simp

/-- `∑ eᵢ ⊗ eᵢ`. -/
def pairSum (n : ℕ) : HilbertTensor (Cn n) (Cn n) := ∑ i, tensorVector (bv i) (bv i)

theorem tensor_sum_left {ι : Type*} (s : Finset ι) (f : ι → Cn n) (y : Cn n) :
    tensorVector (∑ i ∈ s, f i) y = ∑ i ∈ s, tensorVector (f i) y :=
  map_sum (withRight (E := Cn n) y) f s

theorem tensor_sum_right {ι : Type*} (s : Finset ι) (f : ι → Cn n) (x : Cn n) :
    tensorVector x (∑ i ∈ s, f i) = ∑ i ∈ s, tensorVector x (f i) :=
  map_sum (withLeft (F := Cn n) x) f s

/-- What `A` does on the one side, its transpose does on the other. -/
theorem transpose_pair (A : Matrix (Fin n) (Fin n) ℂ) :
    leftAmp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) (pairSum n) =
      rightAmp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A.transpose) (pairSum n) := by
  unfold pairSum
  rw [map_sum, map_sum]
  simp only [leftAmp_tensorVector, rightAmp_tensorVector, clm_bv, tensor_sum_left, tensor_sum_right,
    smul_tensorVector, tensorVector_smul, Matrix.transpose_apply]
  rw [Finset.sum_comm]

theorem norm_pairSum : ‖pairSum n‖ ^ 2 = n := by
  have : ⟪pairSum n, pairSum n⟫_ℂ = n := by
    unfold pairSum
    rw [sum_inner]
    simp only [inner_sum, inner_tensorVector, bv_inner]
    simp
  rw [inner_self_eq_norm_sq_to_K] at this
  have h : ((‖pairSum n‖ ^ 2 : ℝ) : ℂ) = ((n : ℝ) : ℂ) := by push_cast; exact this
  exact Complex.ofReal_injective h

/-- **A maximally entangled pair**: every question here has a twin elsewhere. -/
theorem entangled (hn : 0 < n) : ∃ (e : HilbertTensor (Cn n) (Cn n)) (he : ‖e‖ = 1),
    (allProj (𝕜 := ℂ) e he).Settled ∧
      ∀ (Q : Proj ℂ (HilbertTensor (Cn n) (Cn n))) (M : Cn n →L[ℂ] Cn n), IsStarProjection M →
        Q.1 = leftAmp M → ∃ (R : Proj ℂ (HilbertTensor (Cn n) (Cn n))) (N : Cn n →L[ℂ] Cn n),
          IsStarProjection N ∧ R.1 = rightAmp N ∧ (allProj (𝕜 := ℂ) e he).Twin Q R := by
  have n0 : ‖pairSum n‖ ≠ 0 := by
    intro k
    have := norm_pairSum (n := n)
    rw [k] at this
    have h : (n : ℝ) = 0 := by rw [← this]; norm_num
    exact hn.ne' (by exact_mod_cast h)
  have he : ‖((‖pairSum n‖⁻¹ : ℝ) : ℂ) • pairSum n‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  refine ⟨_, he, (allProj_rep (𝕜 := ℂ) _ he).settled, fun Q M pM hQ => ?_⟩
  let ψ := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
  set A := ψ.symm M with hA
  have MA : M = ψ A := (ψ.apply_symm_apply M).symm
  have A2 : A * A = A := by rw [hA, ← map_mul, pM.isIdempotentElem.eq]
  have As : star A = A := by
    have h : ψ (star A) = ψ A := by rw [map_star, ← MA]; exact pM.isSelfAdjoint.star_eq
    have h2 := congrArg ψ.symm h
    rwa [ψ.symm_apply_apply, ψ.symm_apply_apply] at h2
  have pN : IsStarProjection (ψ A.transpose) := by
    constructor
    · show ψ A.transpose * ψ A.transpose = _
      rw [← map_mul, ← Matrix.transpose_mul, A2]
    · show star (ψ A.transpose) = _
      rw [← map_star]
      congr 1
      have h : A.conjTranspose = A := As
      show A.transpose.conjTranspose = A.transpose
      ext i j
      exact congrFun (congrFun h j) i
  refine ⟨⟨rightAmp (ψ A.transpose), rightAmp_proj pN⟩, _, pN, rfl, ?_⟩
  -- both do the same to the pair
  have key : Q.1 (((‖pairSum n‖⁻¹ : ℝ) : ℂ) • pairSum n) =
      rightAmp (ψ A.transpose) (((‖pairSum n‖⁻¹ : ℝ) : ℂ) • pairSum n) := by
    rw [map_smul, map_smul, hQ, MA]; exact congrArg _ (transpose_pair A)
  set e := ((‖pairSum n‖⁻¹ : ℝ) : ℂ) • pairSum n
  constructor
  · show ‖(1 - rightAmp (ψ A.transpose)) (Q.1 e)‖ ^ 2 = 0
    have : (1 - rightAmp (ψ A.transpose) : HilbertTensor (Cn n) (Cn n) →L[ℂ] _) (Q.1 e) = 0 := by
      show Q.1 e - rightAmp (ψ A.transpose) (Q.1 e) = 0
      rw [key, proj_twice (rightAmp_proj pN), sub_self]
    rw [this]; norm_num
  · show ‖rightAmp (ψ A.transpose) ((1 - Q.1) e)‖ ^ 2 = 0
    have : rightAmp (ψ A.transpose) ((1 - Q.1) e) = 0 := by
      show rightAmp (ψ A.transpose) (e - Q.1 e) = 0
      rw [key, map_sub, proj_twice (rightAmp_proj pN), sub_self]
    rw [this]; norm_num

end

end ChainLaw
