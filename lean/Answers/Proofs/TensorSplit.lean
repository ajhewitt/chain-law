import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Lp.lpHolder
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.SimpleRing.Congr
import Answers.Proofs.Tensor
import Answers.Words.Systems

/-!
# Every tensor product is two systems

`Answers.tensor_products`: if the answers here are the projections `M ⊗ 1` and those elsewhere the projections
`1 ⊗ N`, then each of the two sets consists of all questions that have no order with any question of the other,
and only trivial questions are in both.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace
open VonNeumannAlgebra

namespace ChainLaw

section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem tensorVector_smul (c : ℂ) (x : E) (y : F) : tensorVector x (c • y) = c • tensorVector x y := by
  unfold tensorVector; rw [TensorProduct.tmul_smul, UniformSpace.Completion.coe_smul]

/-- `x ↦ x ⊗ y` for the other factor. -/
def withLeft (x : E) : F →L[ℂ] HilbertTensor E F :=
  LinearMap.mkContinuous
    { toFun := fun y => tensorVector x y
      map_add' := fun y y' => tensorVector_add x y y'
      map_smul' := fun c y => tensorVector_smul c x y } ‖x‖ fun y => by
      show ‖tensorVector x y‖ ≤ _
      rw [norm_tensorVector]

/-- The operator `v ↦ ⟨u, v⟩ u`. -/
def ket (u : F) : F →L[ℂ] F := (innerSL ℂ u).smulRight u

theorem ket_apply (u v : F) : ket u v = ⟪u, v⟫_ℂ • u := rfl

theorem ket_proj {u : F} (hu : u ≠ 0) : ∃ (c : ℂ) (P : Proj ℂ F), ket u = c • P.1 := by
  have n : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have n' : ((‖u‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast n
  set w := ((‖u‖⁻¹ : ℝ) : ℂ) • u with hw
  have nw : ‖w‖ = 1 := by
    rw [hw, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ n]
  have uw : u = ((‖u‖ : ℝ) : ℂ) • w := by
    rw [hw, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ n, Complex.ofReal_one, one_smul]
  refine ⟨((‖u‖ : ℝ) : ℂ) * ((‖u‖ : ℝ) : ℂ), onRay w, ?_⟩
  ext v
  show ⟪u, v⟫_ℂ • u = (((‖u‖ : ℝ) : ℂ) * ((‖u‖ : ℝ) : ℂ)) • (onRay (𝕜 := ℂ) w).1 v
  rw [onRay_apply nw]
  conv_lhs => rw [uw]
  rw [inner_smul_left, Complex.conj_ofReal]; module

/-- What commutes with all `1 ⊗ N` is of the form `M ⊗ 1`. -/
theorem left_of_commutes {T : HilbertTensor E F →L[ℂ] HilbertTensor E F} {η : F} (hη : ‖η‖ = 1)
    (h : ∀ N : Proj ℂ F, T * rightAmp N.1 = rightAmp N.1 * T) : ∃ M : E →L[ℂ] E, T = leftAmp M := by
  -- it commutes with `1 ⊗ |u⟩⟨u|`
  have hk : ∀ (u : F) (v : HilbertTensor E F), T (rightAmp (ket u) v) = rightAmp (ket u) (T v) := by
    intro u v
    have lin : ∀ (c : ℂ) (N : F →L[ℂ] F),
        (rightAmp (c • N) : HilbertTensor E F →L[ℂ] _) = c • rightAmp N := fun c N =>
      tensor_ext fun x y => by
        show rightAmp (c • N) (tensorVector x y) = c • rightAmp N (tensorVector x y)
        rw [rightAmp_tensorVector, rightAmp_tensorVector, ← tensorVector_smul]; rfl
    by_cases hu : u = 0
    · have z : ket u = (0 : ℂ) • (1 : F →L[ℂ] F) := by
        ext v; show ⟪u, v⟫_ℂ • u = (0 : ℂ) • v; rw [hu, smul_zero, zero_smul]
      rw [z, lin, zero_smul]; simp
    · obtain ⟨c, P, hP⟩ := ket_proj hu
      rw [hP, lin]
      show T (c • rightAmp P.1 v) = c • rightAmp P.1 (T v)
      rw [map_smul]
      exact congrArg (fun w => c • w) (congrArg (fun B : HilbertTensor E F →L[ℂ] _ => B v) (h P))
  -- and with `1 ⊗ |y⟩⟨η|`
  let shift : F → F →L[ℂ] F := fun y => (innerSL ℂ η).smulRight y
  have hs : ∀ (y : F) (v : HilbertTensor E F), T (rightAmp (shift y) v) = rightAmp (shift y) (T v) := by
    intro y
    have pol : ∀ v : HilbertTensor E F, rightAmp (shift y) v = (4⁻¹ : ℂ) •
        (rightAmp (ket (y + η)) v - rightAmp (ket (y - η)) v +
          Complex.I • (rightAmp (ket (y + Complex.I • η)) v - rightAmp (ket (y - Complex.I • η)) v)) := by
      intro v
      have : (rightAmp (shift y) : HilbertTensor E F →L[ℂ] _) = (4⁻¹ : ℂ) •
          (rightAmp (ket (y + η)) - rightAmp (ket (y - η)) +
            Complex.I • (rightAmp (ket (y + Complex.I • η)) - rightAmp (ket (y - Complex.I • η)))) := by
        refine tensor_ext fun x z => ?_
        show rightAmp (shift y) (tensorVector x z) = (4⁻¹ : ℂ) •
          (rightAmp (ket (y + η)) (tensorVector x z) - rightAmp (ket (y - η)) (tensorVector x z) +
            Complex.I • (rightAmp (ket (y + Complex.I • η)) (tensorVector x z) -
              rightAmp (ket (y - Complex.I • η)) (tensorVector x z)))
        simp only [rightAmp_tensorVector]
        have sub : ∀ a b : F, tensorVector x a - tensorVector x b = tensorVector x (a - b) := fun a b =>
          (map_sub (withLeft (F := F) x) a b).symm
        rw [sub, sub, ← tensorVector_smul, ← tensorVector_add, ← tensorVector_smul]
        congr 1
        show ⟪η, z⟫_ℂ • y = (4⁻¹ : ℂ) • (⟪y + η, z⟫_ℂ • (y + η) - ⟪y - η, z⟫_ℂ • (y - η) +
          Complex.I • (⟪y + Complex.I • η, z⟫_ℂ • (y + Complex.I • η) -
            ⟪y - Complex.I • η, z⟫_ℂ • (y - Complex.I • η)))
        simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_I]
        generalize ⟪y, z⟫_ℂ = a
        generalize ⟪η, z⟫_ℂ = b
        have I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        simp only [smul_add, smul_sub, add_smul, sub_smul, smul_smul]
        match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
      exact congrArg (fun B : HilbertTensor E F →L[ℂ] _ => B v) this
    intro v
    rw [pol v, pol (T v)]
    simp only [map_add, map_sub, map_smul, hk]
  -- the operator on the left factor
  let J : E →L[ℂ] HilbertTensor E F := withRight η
  have JJ : ∀ v : HilbertTensor E F, J (ContinuousLinearMap.adjoint J v) = rightAmp (ket η) v := by
    intro v
    have adj : ∀ (x : E) (y : F), ContinuousLinearMap.adjoint J (tensorVector x y) = ⟪η, y⟫_ℂ • x := by
      intro x y
      refine ext_inner_left ℂ fun z => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      show ⟪tensorVector z η, tensorVector x y⟫_ℂ = _
      rw [inner_tensorVector, inner_smul_right, mul_comm]
    have : J.comp (ContinuousLinearMap.adjoint J) = rightAmp (ket η) := tensor_ext fun x y => by
      show J (ContinuousLinearMap.adjoint J (tensorVector x y)) = _
      rw [adj, rightAmp_tensorVector, map_smul]
      show ⟪η, y⟫_ℂ • tensorVector x η = tensorVector x (⟪η, y⟫_ℂ • η)
      rw [tensorVector_smul]
    exact congrArg (fun B : HilbertTensor E F →L[ℂ] _ => B v) this
  have kη : ket η η = η := by rw [ket_apply, inner_self_eq_norm_sq_to_K, hη]; simp
  refine ⟨(ContinuousLinearMap.adjoint J).comp (T.comp J), tensor_ext fun x y => ?_⟩
  rw [leftAmp_tensorVector]
  have e1 : T (tensorVector x η) = J (ContinuousLinearMap.adjoint J (T (tensorVector x η))) := by
    rw [JJ, ← hk, rightAmp_tensorVector, kη]
  have e2 : tensorVector x y = rightAmp (shift y) (tensorVector x η) := by
    rw [rightAmp_tensorVector]
    show _ = tensorVector x (⟪η, η⟫_ℂ • y)
    rw [inner_self_eq_norm_sq_to_K, hη]; simp
  rw [e2, hs, e1]
  show rightAmp (shift y) (tensorVector _ η) = _
  rw [rightAmp_tensorVector]
  show tensorVector _ (⟪η, η⟫_ℂ • y) = _
  rw [inner_self_eq_norm_sq_to_K, hη]; simp; rfl

/-- What commutes with all `M ⊗ 1` is of the form `1 ⊗ N`: the same argument for the other factor. -/
theorem right_of_commutes {T : HilbertTensor E F →L[ℂ] HilbertTensor E F} {η : E} (hη : ‖η‖ = 1)
    (h : ∀ N : Proj ℂ E, T * leftAmp N.1 = leftAmp N.1 * T) : ∃ M : F →L[ℂ] F, T = rightAmp M := by
  -- it commutes with `|u⟩⟨u| ⊗ 1`
  have hk : ∀ (u : E) (v : HilbertTensor E F), T (leftAmp (ket u) v) = leftAmp (ket u) (T v) := by
    intro u v
    have lin : ∀ (c : ℂ) (N : E →L[ℂ] E),
        (leftAmp (c • N) : HilbertTensor E F →L[ℂ] _) = c • leftAmp N := fun c N =>
      tensor_ext fun x y => by
        show leftAmp (c • N) (tensorVector x y) = c • leftAmp N (tensorVector x y)
        rw [leftAmp_tensorVector, leftAmp_tensorVector, ← smul_tensorVector]; rfl
    by_cases hu : u = 0
    · have z : ket u = (0 : ℂ) • (1 : E →L[ℂ] E) := by
        ext v; show ⟪u, v⟫_ℂ • u = (0 : ℂ) • v; rw [hu, smul_zero, zero_smul]
      rw [z, lin, zero_smul]; simp
    · obtain ⟨c, P, hP⟩ := ket_proj hu
      rw [hP, lin]
      show T (c • leftAmp P.1 v) = c • leftAmp P.1 (T v)
      rw [map_smul]
      exact congrArg (fun w => c • w) (congrArg (fun B : HilbertTensor E F →L[ℂ] _ => B v) (h P))
  -- and with `|y⟩⟨η| ⊗ 1`
  let shift : E → E →L[ℂ] E := fun y => (innerSL ℂ η).smulRight y
  have hs : ∀ (y : E) (v : HilbertTensor E F), T (leftAmp (shift y) v) = leftAmp (shift y) (T v) := by
    intro y
    have pol : ∀ v : HilbertTensor E F, leftAmp (shift y) v = (4⁻¹ : ℂ) •
        (leftAmp (ket (y + η)) v - leftAmp (ket (y - η)) v +
          Complex.I • (leftAmp (ket (y + Complex.I • η)) v - leftAmp (ket (y - Complex.I • η)) v)) := by
      intro v
      have : (leftAmp (shift y) : HilbertTensor E F →L[ℂ] _) = (4⁻¹ : ℂ) •
          (leftAmp (ket (y + η)) - leftAmp (ket (y - η)) +
            Complex.I • (leftAmp (ket (y + Complex.I • η)) - leftAmp (ket (y - Complex.I • η)))) := by
        refine tensor_ext fun z x => ?_
        show leftAmp (shift y) (tensorVector z x) = (4⁻¹ : ℂ) •
          (leftAmp (ket (y + η)) (tensorVector z x) - leftAmp (ket (y - η)) (tensorVector z x) +
            Complex.I • (leftAmp (ket (y + Complex.I • η)) (tensorVector z x) -
              leftAmp (ket (y - Complex.I • η)) (tensorVector z x)))
        simp only [leftAmp_tensorVector]
        have sub : ∀ a b : E, tensorVector a x - tensorVector b x = tensorVector (a - b) x := fun a b =>
          (map_sub (withRight (E := E) x) a b).symm
        rw [sub, sub, ← smul_tensorVector, ← add_tensorVector, ← smul_tensorVector]
        congr 1
        show ⟪η, z⟫_ℂ • y = (4⁻¹ : ℂ) • (⟪y + η, z⟫_ℂ • (y + η) - ⟪y - η, z⟫_ℂ • (y - η) +
          Complex.I • (⟪y + Complex.I • η, z⟫_ℂ • (y + Complex.I • η) -
            ⟪y - Complex.I • η, z⟫_ℂ • (y - Complex.I • η)))
        simp only [inner_add_left, inner_sub_left, inner_smul_left, Complex.conj_I]
        generalize ⟪y, z⟫_ℂ = a
        generalize ⟪η, z⟫_ℂ = b
        have I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        simp only [smul_add, smul_sub, add_smul, sub_smul, smul_smul]
        match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
      exact congrArg (fun B : HilbertTensor E F →L[ℂ] _ => B v) this
    intro v
    rw [pol v, pol (T v)]
    simp only [map_add, map_sub, map_smul, hk]
  -- the operator on the second factor
  let J : F →L[ℂ] HilbertTensor E F := withLeft η
  have JJ : ∀ v : HilbertTensor E F, J (ContinuousLinearMap.adjoint J v) = leftAmp (ket η) v := by
    intro v
    have adj : ∀ (x : E) (y : F), ContinuousLinearMap.adjoint J (tensorVector x y) = ⟪η, x⟫_ℂ • y := by
      intro x y
      refine ext_inner_left ℂ fun z => ?_
      rw [ContinuousLinearMap.adjoint_inner_right]
      show ⟪tensorVector η z, tensorVector x y⟫_ℂ = _
      rw [inner_tensorVector, inner_smul_right]
    have : J.comp (ContinuousLinearMap.adjoint J) = leftAmp (ket η) := tensor_ext fun x y => by
      show J (ContinuousLinearMap.adjoint J (tensorVector x y)) = _
      rw [adj, leftAmp_tensorVector, map_smul]
      show ⟪η, x⟫_ℂ • tensorVector η y = tensorVector (⟪η, x⟫_ℂ • η) y
      rw [smul_tensorVector]
    exact congrArg (fun B : HilbertTensor E F →L[ℂ] _ => B v) this
  have kη : ket η η = η := by rw [ket_apply, inner_self_eq_norm_sq_to_K, hη]; simp
  refine ⟨(ContinuousLinearMap.adjoint J).comp (T.comp J), tensor_ext fun x y => ?_⟩
  rw [rightAmp_tensorVector]
  have e1 : T (tensorVector η y) = J (ContinuousLinearMap.adjoint J (T (tensorVector η y))) := by
    rw [JJ, ← hk, leftAmp_tensorVector, kη]
  have e2 : tensorVector x y = leftAmp (shift x) (tensorVector η y) := by
    rw [leftAmp_tensorVector]
    show _ = tensorVector (⟪η, η⟫_ℂ • x) y
    rw [inner_self_eq_norm_sq_to_K, hη]; simp
  rw [e2, hs, e1]
  show leftAmp (shift x) (tensorVector η _) = _
  rw [leftAmp_tensorVector]
  show tensorVector (⟪η, η⟫_ℂ • x) _ = _
  rw [inner_self_eq_norm_sq_to_K, hη]; simp; rfl

/-- `1 ⊗ P` is a projection if `P` is. -/
theorem rightAmp_proj {a : F →L[ℂ] F} (h : IsStarProjection a) :
    IsStarProjection (rightAmp a : HilbertTensor E F →L[ℂ] HilbertTensor E F) := by
  constructor
  · show rightAmp a * rightAmp a = rightAmp a
    refine tensor_ext fun x y => ?_
    show rightAmp a (rightAmp a (tensorVector x y)) = _
    rw [rightAmp_tensorVector, rightAmp_tensorVector, proj_twice h]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro v w
    show ⟪rightAmp a v, w⟫_ℂ = ⟪v, rightAmp a w⟫_ℂ
    have h1 : ∀ (x : E) (y : F) (w : HilbertTensor E F),
        ⟪rightAmp a (tensorVector x y), w⟫_ℂ = ⟪tensorVector x y, rightAmp a w⟫_ℂ := by
      intro x y w
      have : (innerSL ℂ (rightAmp a (tensorVector x y)) : HilbertTensor E F →L[ℂ] ℂ) =
          (innerSL ℂ (tensorVector x y)).comp (rightAmp a) := tensor_ext fun x' y' => by
        show ⟪rightAmp a (tensorVector x y), tensorVector x' y'⟫_ℂ =
          ⟪tensorVector x y, rightAmp a (tensorVector x' y')⟫_ℂ
        rw [rightAmp_tensorVector, rightAmp_tensorVector, inner_tensorVector, inner_tensorVector,
          proj_symm h]
      exact congrArg (fun S : HilbertTensor E F →L[ℂ] ℂ => S w) this
    have : (innerSL ℂ w : HilbertTensor E F →L[ℂ] ℂ).comp (rightAmp a) =
        (innerSL ℂ (rightAmp a w)) := tensor_ext fun x y => by
      show ⟪w, rightAmp a (tensorVector x y)⟫_ℂ = ⟪rightAmp a w, tensorVector x y⟫_ℂ
      rw [← inner_conj_symm, h1, inner_conj_symm]
    have := congrArg (fun S : HilbertTensor E F →L[ℂ] ℂ => S v) this
    have h2 : ⟪w, rightAmp a v⟫_ℂ = ⟪rightAmp a w, v⟫_ℂ := this
    rw [← inner_conj_symm, h2, inner_conj_symm]

end

namespace World.Rep

variable {A : Type*} {W : World A} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {e : H} {Qh : A → H →L[ℂ] H} (R : Rep W e Qh)
include R

/-- **Every tensor product is two systems**, as in `Answers.two_systems`. -/
theorem tensor_split (g : Gapless Qh) {here elsewhere : Set A} (h : IsTensor Qh here elsewhere) :
    W.Split here elsewhere := by
  obtain ⟨H₁, H₂, _, _, _, _, _, _, U, h1, h2⟩ := h
  -- unit vectors of the two factors
  have unit : ∀ {G : Type _} [NormedAddCommGroup G] [InnerProductSpace ℂ G], (¬ ∀ x : G, x = 0) →
      ∃ x : G, ‖x‖ = 1 := by
    intro G _ _ h
    push Not at h
    obtain ⟨x, hx⟩ := h
    exact ⟨((‖x‖⁻¹ : ℝ) : ℂ) • x, by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]⟩
  have zero : (∀ (x : H₁) (y : H₂), tensorVector x y = 0) → False := by
    intro z
    have e0 : e = 0 := by
      rw [← U.apply_symm_apply e]
      have : U.symm e = 0 := by
        have := tensor_top (⊥ : Submodule ℂ (HilbertTensor H₁ H₂))
          (by exact isClosed_singleton) (fun x y => by rw [z x y, Submodule.mem_bot]) (U.symm e)
        rwa [Submodule.mem_bot] at this
      rw [this, map_zero]
    have := R.unit; rw [e0, norm_zero] at this; exact zero_ne_one this
  have null : ∀ (x : H₁) (y : H₂), x = 0 ∨ y = 0 → tensorVector x y = 0 := by
    intro x y h
    rw [← norm_eq_zero, norm_tensorVector]
    rcases h with rfl | rfl <;> simp
  obtain ⟨ξ, hξ⟩ : ∃ ξ : H₁, ‖ξ‖ = 1 := unit fun k => zero fun x y => null x y (Or.inl (k x))
  obtain ⟨η, hη⟩ : ∃ η : H₂, ‖η‖ = 1 := unit fun k => zero fun x y => null x y (Or.inr (k y))
  -- an answer as an operator on the tensor product
  let T : A → HilbertTensor H₁ H₂ →L[ℂ] HilbertTensor H₁ H₂ := fun Q =>
    (U.symm.toContinuousLinearEquiv : H →L[ℂ] HilbertTensor H₁ H₂).comp
      ((Qh Q).comp (U.toContinuousLinearEquiv : HilbertTensor H₁ H₂ →L[ℂ] H))
  have hT : ∀ Q v, U (T Q v) = Qh Q (U v) := fun Q v => U.apply_symm_apply _
  have T2 : ∀ Q v, T Q (T Q v) = T Q v := fun Q v => U.injective (by
    rw [hT, hT, proj_twice (R.proj Q)])
  have Ts : ∀ Q v w, ⟪T Q v, w⟫_ℂ = ⟪v, T Q w⟫_ℂ := fun Q v w => by
    rw [← U.inner_map_map, hT, proj_symm (R.proj Q), ← hT, U.inner_map_map]
  -- every projection `P` of the tensor product is an answer
  have ans : ∀ P : HilbertTensor H₁ H₂ →L[ℂ] HilbertTensor H₁ H₂, IsStarProjection P →
      ∃ Q, ∀ v, Qh Q (U v) = U (P v) := by
    intro P pP
    let P' : H →L[ℂ] H := (U.toContinuousLinearEquiv : HilbertTensor H₁ H₂ →L[ℂ] H).comp
      (P.comp (U.symm.toContinuousLinearEquiv : H →L[ℂ] HilbertTensor H₁ H₂))
    have hP : ∀ v, P' (U v) = U (P v) := by
      intro v; show U (P (U.symm (U v))) = _; rw [U.symm_apply_apply]
    obtain ⟨Q, hQ⟩ := g P' (by
      constructor
      · ext v
        obtain ⟨v, rfl⟩ := U.surjective v
        show P' (P' (U v)) = P' (U v)
        rw [hP, hP, proj_twice pP]
      · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
        intro v w
        obtain ⟨v, rfl⟩ := U.surjective v
        obtain ⟨w, rfl⟩ := U.surjective w
        show ⟪P' (U v), U w⟫_ℂ = ⟪U v, P' (U w)⟫_ℂ
        rw [hP, hP, U.inner_map_map, U.inner_map_map, proj_symm pP])
    exact ⟨Q, fun v => by rw [hQ, hP]⟩
  -- no order means that the operators commute
  have com : ∀ Q Q', W.NoOrder Q Q' ↔ ∀ v, T Q (T Q' v) = T Q' (T Q v) := by
    intro Q Q'
    rw [R.noOrder_iff]
    constructor
    · intro k v
      refine U.injective ?_
      rw [hT, hT, hT, hT]; exact congrArg (fun B : H →L[ℂ] H => B (U v)) k
    · intro k
      ext v
      obtain ⟨v, rfl⟩ := U.surjective v
      show Qh Q (Qh Q' (U v)) = Qh Q' (Qh Q (U v))
      rw [← hT, ← hT, ← hT, ← hT, k]
  have onto : ∀ {Q : A} {B : HilbertTensor H₁ H₂ →L[ℂ] HilbertTensor H₁ H₂},
      (∀ v, Qh Q (U v) = U (B v)) ↔ T Q = B := by
    intro Q B
    constructor
    · intro k; ext v; exact U.injective (by rw [hT, k])
    · rintro rfl v; exact (hT Q v).symm
  refine ⟨fun Q => ⟨?_, fun k => ?_⟩, fun Q => ⟨?_, fun k => ?_⟩, fun Q hQ hQ' => ?_⟩
  · intro hQ Q' hQ'
    obtain ⟨M, -, hM⟩ := (h1 Q).1 hQ
    obtain ⟨N, -, hN⟩ := (h2 Q').1 hQ'
    rw [com, onto.1 hM, onto.1 hN]
    exact fun v => congrArg (fun B : HilbertTensor H₁ H₂ →L[ℂ] _ => B v) (left_right M N)
  · obtain ⟨M, hM⟩ := left_of_commutes (T := T Q) hη fun N => by
      obtain ⟨Q', hQ'⟩ := ans _ (rightAmp_proj (E := H₁) N.2)
      have := (com Q Q').1 (k Q' ((h2 Q').2 ⟨N.1, N.2, hQ'⟩))
      rw [onto.1 hQ'] at this
      exact ContinuousLinearMap.ext this
    refine (h1 Q).2 ⟨M, ?_, onto.2 hM⟩
    have Mx : ∀ x, tensorVector (M x) η = T Q (tensorVector x η) := fun x => by
      rw [hM, leftAmp_tensorVector]
    constructor
    · ext x
      have e1 : tensorVector (M (M x)) η = tensorVector (M x) η := by rw [Mx, Mx, T2]
      have e2 : tensorVector (M (M x) - M x) η = 0 := by
        have := map_sub (withRight (E := H₁) η) (M (M x)) (M x)
        have e3 : tensorVector (M (M x) - M x) η = tensorVector (M (M x)) η - tensorVector (M x) η := this
        rw [e3, e1, sub_self]
      have e4 := congrArg norm e2
      rw [norm_tensorVector, hη, mul_one, norm_zero] at e4
      exact sub_eq_zero.1 (norm_eq_zero.1 e4)
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      show ⟪M x, y⟫_ℂ = ⟪x, M y⟫_ℂ
      have e1 := Ts Q (tensorVector x η) (tensorVector y η)
      rw [← Mx, ← Mx, inner_tensorVector, inner_tensorVector, inner_self_eq_norm_sq_to_K, hη] at e1
      simpa using e1
  · intro hQ Q' hQ'
    obtain ⟨N, -, hN⟩ := (h2 Q).1 hQ
    obtain ⟨M, -, hM⟩ := (h1 Q').1 hQ'
    rw [com, onto.1 hM, onto.1 hN]
    exact fun v => congrArg (fun B : HilbertTensor H₁ H₂ →L[ℂ] _ => B v) (left_right M N)
  · obtain ⟨N, hN⟩ := right_of_commutes (T := T Q) hξ fun M => by
      obtain ⟨Q', hQ'⟩ := ans _ (leftAmp_proj (F := H₂) M.2)
      have := (com Q' Q).1 (k Q' ((h1 Q').2 ⟨M.1, M.2, hQ'⟩))
      rw [onto.1 hQ'] at this
      exact ContinuousLinearMap.ext fun v => (this v).symm
    refine (h2 Q).2 ⟨N, ?_, onto.2 hN⟩
    have Ny : ∀ y, tensorVector ξ (N y) = T Q (tensorVector ξ y) := fun y => by
      rw [hN, rightAmp_tensorVector]
    constructor
    · ext y
      have e1 : tensorVector ξ (N (N y)) = tensorVector ξ (N y) := by rw [Ny, Ny, T2]
      have e2 : tensorVector ξ (N (N y) - N y) = 0 := by
        have := map_sub (withLeft (F := H₂) ξ) (N (N y)) (N y)
        have e3 : tensorVector ξ (N (N y) - N y) = tensorVector ξ (N (N y)) - tensorVector ξ (N y) := this
        rw [e3, e1, sub_self]
      have e4 := congrArg norm e2
      rw [norm_tensorVector, hξ, one_mul, norm_zero] at e4
      exact sub_eq_zero.1 (norm_eq_zero.1 e4)
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      show ⟪N x, y⟫_ℂ = ⟪x, N y⟫_ℂ
      have e1 := Ts Q (tensorVector ξ x) (tensorVector ξ y)
      rw [← Ny, ← Ny, inner_tensorVector, inner_tensorVector, inner_self_eq_norm_sq_to_K, hξ] at e1
      simpa using e1
  · -- in both sets there are only `0` and `1`
    obtain ⟨M, pM, hM⟩ := (h1 Q).1 hQ
    obtain ⟨N, -, hN⟩ := (h2 Q).1 hQ'
    have MN : (leftAmp M : HilbertTensor H₁ H₂ →L[ℂ] _) = rightAmp N := (onto.1 hM).symm.trans (onto.1 hN)
    have sc : ∀ x, M x = ⟪η, N η⟫_ℂ • x := by
      intro x
      have k := congrArg (fun B : HilbertTensor H₁ H₂ →L[ℂ] _ => B (tensorVector x η)) MN
      have k' : tensorVector (M x) η = tensorVector x (N η) := by
        rw [← leftAmp_tensorVector, ← rightAmp_tensorVector]; exact k
      refine ext_inner_left ℂ fun z => ?_
      have := congrArg (fun v => ⟪tensorVector z η, v⟫_ℂ) k'
      simp only [inner_tensorVector] at this
      rw [inner_self_eq_norm_sq_to_K, hη] at this
      rw [inner_smul_right, mul_comm, ← this]; simp
    set c := ⟪η, N η⟫_ℂ
    have cc : c * c = c := by
      have := proj_twice pM ξ
      rw [sc, sc, smul_smul] at this
      have h0 : (c * c - c) • ξ = 0 := by rw [sub_smul, this, sub_self]
      exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right (norm_ne_zero_iff.1 (by rw [hξ]; exact one_ne_zero)))
    have TQ : ∀ v, T Q v = c • v := by
      intro v
      have : T Q = c • (1 : HilbertTensor H₁ H₂ →L[ℂ] _) := by
        rw [onto.1 hM]
        refine tensor_ext fun x y => ?_
        rw [leftAmp_tensorVector, sc, smul_tensorVector]; rfl
      rw [this]; rfl
    refine (R.trivial_iff Q).2 ?_
    have hc : c * (c - 1) = 0 := by linear_combination cc
    rcases mul_eq_zero.1 hc with h | h
    · left; ext v
      obtain ⟨v, rfl⟩ := U.surjective v
      rw [← hT, TQ, h, zero_smul, map_zero]; rfl
    · right; ext v
      obtain ⟨v, rfl⟩ := U.surjective v
      rw [← hT, TQ, sub_eq_zero.1 h, one_smul]; rfl

end World.Rep

end ChainLaw
