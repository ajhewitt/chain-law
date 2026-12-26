import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Answers.Proofs.Tensor

/-!
# Noise comes from what is elsewhere

`Answers.noise`: a noisy question `0 ≤ E ≤ 1` on `H₁` is an ideal one
about `H₁ ⊗ H₂`.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace
open VonNeumannAlgebra

namespace ChainLaw

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Adjoint maps can be tested on pure vectors. -/
theorem adjoint_pure {A B : HilbertTensor E F →L[ℂ] HilbertTensor E F}
    (h : ∀ x y x' y', ⟪A (tensorVector x y), tensorVector x' y'⟫_ℂ =
      ⟪tensorVector x y, B (tensorVector x' y')⟫_ℂ) (v w : HilbertTensor E F) :
    ⟪A v, w⟫_ℂ = ⟪v, B w⟫_ℂ := by
  have h1 : ∀ (x : E) (y : F) (w : HilbertTensor E F),
      ⟪A (tensorVector x y), w⟫_ℂ = ⟪tensorVector x y, B w⟫_ℂ := by
    intro x y w
    have : (innerSL ℂ (A (tensorVector x y)) : HilbertTensor E F →L[ℂ] ℂ) =
        (innerSL ℂ (tensorVector x y)).comp B := tensor_ext fun x' y' => h x y x' y'
    exact congrArg (fun S : HilbertTensor E F →L[ℂ] ℂ => S w) this
  have : (innerSL ℂ w : HilbertTensor E F →L[ℂ] ℂ).comp A = (innerSL ℂ (B w)) :=
    tensor_ext fun x y => by
      show ⟪w, A (tensorVector x y)⟫_ℂ = ⟪B w, tensorVector x y⟫_ℂ
      rw [← inner_conj_symm, h1, inner_conj_symm]
  have k := congrArg (fun S : HilbertTensor E F →L[ℂ] ℂ => S v) this
  rw [← inner_conj_symm, show ⟪w, A v⟫_ℂ = ⟪B w, v⟫_ℂ from k, inner_conj_symm]

/-- **Noise.**  Let `0 ≤ N ≤ 1` on `H₁`, and let `f` and `g` be orthogonal unit vectors of `H₂`.  With
    the positive roots `S` of `N` and `S'` of `1 - N` some unitary map `U` takes `v ⊗ f` to
    `S v ⊗ f + S' v ⊗ g` for all `v`, and the ideal question of `f`, put after `U`, gets a yes in the
    state `v ⊗ f` with the probability `⟨v, N v⟩`. -/
theorem noise (N : E →L[ℂ] E) (h0 : 0 ≤ N) (h1 : N ≤ 1) (f g : F) (hf : ‖f‖ = 1) (hg : ‖g‖ = 1)
    (fg : ⟪f, g⟫_ℂ = 0) : ∃ (S S' : E →L[ℂ] E) (U : HilbertTensor E F ≃ₗᵢ[ℂ] HilbertTensor E F),
      0 ≤ S ∧ 0 ≤ S' ∧ S * S = N ∧ S' * S' = 1 - N ∧
      (∀ v, U (tensorVector v f) = tensorVector (S v) f + tensorVector (S' v) g) ∧
      ∀ v, ((‖rightAmp (onRay (𝕜 := ℂ) f).1 (U (tensorVector v f))‖ ^ 2 : ℝ) : ℂ) = ⟪v, N v⟫_ℂ := by
  have h1' : 0 ≤ 1 - N := sub_nonneg.2 h1
  set S := CFC.sqrt N with hS
  set S' := CFC.sqrt (1 - N) with hS'
  have SS : S * S = N := CFC.sqrt_mul_sqrt_self N h0
  have SS' : S' * S' = 1 - N := CFC.sqrt_mul_sqrt_self (1 - N) h1'
  have com : S * S' = S' * S := by
    have c1 : Commute N (1 - N) := (Commute.one_right N).sub_right (Commute.refl N)
    have c2 : Commute S (1 - N) := c1.cfcₙ_nnreal NNReal.sqrt
    have c3 : Commute S' S := c2.symm.cfcₙ_nnreal NNReal.sqrt
    exact c3.symm.eq
  have p0 : 0 ≤ S := CFC.sqrt_nonneg N
  have p1 : 0 ≤ S' := CFC.sqrt_nonneg (1 - N)
  have adj : ∀ {A : E →L[ℂ] E}, 0 ≤ A → ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ := by
    intro A hA x y
    have := (ContinuousLinearMap.nonneg_iff_isPositive A).1 hA
    exact this.isSymmetric x y
  have ff : ⟪f, f⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hf]; simp
  have gg : ⟪g, g⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hg]; simp
  have gf : ⟪g, f⟫_ℂ = 0 := by rw [← inner_conj_symm, fg, map_zero]
  -- the maps of the second space
  let p : F →L[ℂ] F := (innerSL ℂ f).smulRight f + (innerSL ℂ g).smulRight g
  let j : F →L[ℂ] F := (innerSL ℂ f).smulRight g - (innerSL ℂ g).smulRight f
  have hp : ∀ y, p y = ⟪f, y⟫_ℂ • f + ⟪g, y⟫_ℂ • g := fun y => rfl
  have hj : ∀ y, j y = ⟪f, y⟫_ℂ • g - ⟪g, y⟫_ℂ • f := fun y => rfl
  have pp : ∀ y, p (p y) = p y := fun y => by
    rw [hp, hp]
    simp only [inner_add_right, inner_smul_right, ff, gg, fg, gf]; module
  have pj : ∀ y, p (j y) = j y := fun y => by
    rw [hp, hj]
    simp only [inner_sub_right, inner_smul_right, ff, gg, fg, gf]; module
  have jp : ∀ y, j (p y) = j y := fun y => by
    rw [hj, hj, hp]
    simp only [inner_add_right, inner_smul_right, ff, gg, fg, gf]; module
  have jj : ∀ y, j (j y) = -p y := fun y => by
    rw [hj, hj, hp]
    simp only [inner_sub_right, inner_smul_right, ff, gg, fg, gf]; module
  have pa : ∀ y z, ⟪p y, z⟫_ℂ = ⟪y, p z⟫_ℂ := fun y z => by
    rw [hp, hp]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  have ja : ∀ y z, ⟪j y, z⟫_ℂ = -⟪y, j z⟫_ℂ := fun y z => by
    rw [hj, hj]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, inner_conj_symm]
    ring
  -- the unitary map and its inverse
  let T := HilbertTensor E F
  let U : T →L[ℂ] T := leftAmp S * rightAmp p + leftAmp S' * rightAmp j + rightAmp (1 - p)
  let V : T →L[ℂ] T := leftAmp S * rightAmp p - leftAmp S' * rightAmp j + rightAmp (1 - p)
  have hU : ∀ x y, U (tensorVector x y) = tensorVector (S x) (p y) + tensorVector (S' x) (j y) +
      tensorVector x (y - p y) := by
    intro x y
    show leftAmp S (rightAmp p _) + leftAmp S' (rightAmp j _) + rightAmp (1 - p) _ = _
    simp only [rightAmp_tensorVector, leftAmp_tensorVector]; rfl
  have hV : ∀ x y, V (tensorVector x y) = tensorVector (S x) (p y) - tensorVector (S' x) (j y) +
      tensorVector x (y - p y) := by
    intro x y
    show leftAmp S (rightAmp p _) - leftAmp S' (rightAmp j _) + rightAmp (1 - p) _ = _
    simp only [rightAmp_tensorVector, leftAmp_tensorVector]; rfl
  have UV : ∀ v w, ⟪U v, w⟫_ℂ = ⟪v, V w⟫_ℂ := by
    refine adjoint_pure fun x y x' y' => ?_
    rw [hU, hV]
    simp only [inner_add_left, inner_add_right, inner_sub_right, inner_tensorVector, inner_sub_left,
      adj p0, adj p1, pa, ja]
    ring
  have tv_sub : ∀ (x : E) (y y' : F), tensorVector x (y - y') = tensorVector x y - tensorVector x y' := by
    intro x y y'
    have := tensorVector_add x (y - y') y'
    rw [sub_add_cancel] at this
    rw [this, add_sub_cancel_right]
  have tv_zero : ∀ x : E, tensorVector x (0 : F) = 0 := fun x => by
    have := tv_sub x f f
    rwa [sub_self, sub_self] at this
  have tv_neg : ∀ (x : E) (y : F), tensorVector x (-y) = -tensorVector x y := by
    intro x y
    have := tv_sub x 0 y
    rw [zero_sub, tv_zero, zero_sub] at this; exact this
  have sum : ∀ (x : E) (y : F), tensorVector (S (S x)) y + tensorVector (S' (S' x)) y =
      tensorVector x y := by
    intro x y
    rw [← add_tensorVector]
    congr 1
    show (S * S) x + (S' * S') x = x
    rw [SS, SS']
    show N x + (x - N x) = x
    abel
  have cross : ∀ x, S (S' x) = S' (S x) := fun x => congrArg (fun A : E →L[ℂ] E => A x) com
  have VU : ∀ v, V (U v) = v := by
    intro v
    refine congrArg (fun A : T →L[ℂ] T => A v) (tensor_ext (S := V * U) (T := 1) fun x y => ?_)
    show V (U (tensorVector x y)) = tensorVector x y
    rw [hU, map_add, map_add, hV, hV, hV, pp, jp, pj, jj, map_sub, map_sub, pp, jp]
    simp only [sub_self, tv_neg, tv_sub, tv_zero, cross]
    have := sum x (p y)
    linear_combination (norm := module) this
  have UV' : ∀ v, U (V v) = v := by
    intro v
    refine congrArg (fun A : T →L[ℂ] T => A v) (tensor_ext (S := U * V) (T := 1) fun x y => ?_)
    show U (V (tensorVector x y)) = tensorVector x y
    rw [hV, map_add, map_sub, hU, hU, hU, pp, jp, pj, jj, map_sub, map_sub, pp, jp]
    simp only [sub_self, tv_neg, tv_sub, tv_zero, cross]
    have := sum x (p y)
    linear_combination (norm := module) this
  have iso : ∀ v, ‖U v‖ = ‖v‖ := by
    intro v
    have : ⟪U v, U v⟫_ℂ = ⟪v, v⟫_ℂ := by rw [UV, VU]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at this
    have h : ‖U v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  let W : T ≃ₗᵢ[ℂ] T :=
    { toLinearEquiv := LinearEquiv.ofLinearMap U.toLinearMap V.toLinearMap (LinearMap.ext UV')
        (LinearMap.ext VU)
      norm_map' := iso }
  have pf : p f = f := by rw [hp, ff, gf]; module
  have jf : j f = g := by rw [hj, ff, gf]; module
  have onF : ∀ v, W (tensorVector v f) = tensorVector (S v) f + tensorVector (S' v) g := by
    intro v
    show U (tensorVector v f) = _
    rw [hU, pf, jf, sub_self, tv_zero, add_zero]
  refine ⟨S, S', W, p0, p1, SS, SS', onF, fun v => ?_⟩
  have rf : (onRay (𝕜 := ℂ) f).1 f = f := by
    show (Submodule.span ℂ {f}).starProjection f = f
    exact Submodule.starProjection_eq_self_iff.2 (Submodule.mem_span_singleton_self f)
  have rg : (onRay (𝕜 := ℂ) f).1 g = 0 := by
    show (Submodule.span ℂ {f}).starProjection g = 0
    refine (Submodule.starProjection_apply_eq_zero_iff _).2 ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact fg
  rw [onF, map_add, rightAmp_tensorVector, rightAmp_tensorVector, rf, rg, tv_zero, add_zero,
    norm_tensorVector, hf, mul_one]
  have e := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (S v)
  rw [adj p0, show S (S v) = N v from congrArg (fun A : E →L[ℂ] E => A v) SS] at e
  rw [e]; push_cast; rfl

end ChainLaw
