import Answers.Proofs.Commute
import Canon.VonNeumann.SpatialTensor

/-!
# A Hilbert space split by a minimal corner

If a von Neumann algebra `M` on `H` has a projection `f` with `f M f = ℂ f`, and the vectors `m η`
with `m ∈ M` and `f η = η` span `H`, then `H` is a Hilbert tensor product on which the operators of
`M` are `x ⊗ 1` and those that commute with `M` are `1 ⊗ y`.

The Hilbert tensor product and the operators `x ⊗ 1` and `1 ⊗ y` are those of the library *Quantum
topology in Lean* (`Canon.VonNeumann.HilbertTensor`, `Canon.VonNeumann.SpatialTensor`).
-/

set_option autoImplicit false

open scoped InnerProductSpace TensorProduct
open VonNeumannAlgebra UniformSpace

namespace ChainLaw

section Basic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ F]

theorem inner_tensorVector (x x' : E) (y y' : F) :
    ⟪tensorVector x y, tensorVector x' y'⟫_ℂ = ⟪x, x'⟫_ℂ * ⟪y, y'⟫_ℂ := by
  unfold tensorVector
  rw [Completion.inner_coe, TensorProduct.inner_tmul]

theorem tensorVector_add (x : E) (y y' : F) :
    tensorVector x (y + y') = tensorVector x y + tensorVector x y' := by
  unfold tensorVector; rw [TensorProduct.tmul_add, Completion.coe_add]

theorem add_tensorVector (x x' : E) (y : F) :
    tensorVector (x + x') y = tensorVector x y + tensorVector x' y := by
  unfold tensorVector; rw [TensorProduct.add_tmul, Completion.coe_add]

theorem smul_tensorVector (c : ℂ) (x : E) (y : F) :
    tensorVector (c • x) y = c • tensorVector x y := by
  unfold tensorVector; rw [← TensorProduct.smul_tmul', Completion.coe_smul]

theorem norm_tensorVector (x : E) (y : F) : ‖tensorVector x y‖ = ‖x‖ * ‖y‖ := by
  have h : ‖tensorVector x y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by
    have := inner_tensorVector x x y y
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
      ← mul_pow] at this
    exact_mod_cast this
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

/-- `x ↦ x ⊗ y`, as a bounded map. -/
noncomputable def withRight (y : F) : E →L[ℂ] HilbertTensor E F :=
  LinearMap.mkContinuous
    { toFun := fun x => tensorVector x y
      map_add' := fun x x' => add_tensorVector x x' y
      map_smul' := fun c x => smul_tensorVector c x y } ‖y‖ fun x => by
      show ‖tensorVector x y‖ ≤ _
      rw [norm_tensorVector, mul_comm]

theorem withRight_apply (x : E) (y : F) : withRight y x = tensorVector x y := rfl

/-- A closed subspace that contains the pure vectors is everything. -/
theorem tensor_top (K : Submodule ℂ (HilbertTensor E F)) (hc : IsClosed (K : Set (HilbertTensor E F)))
    (h : ∀ (x : E) (y : F), tensorVector x y ∈ K) (v : HilbertTensor E F) : v ∈ K := by
  refine Completion.induction_on v hc fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => rw [Completion.coe_zero]; exact K.zero_mem
  | tmul x y => exact h x y
  | add a b ha hb => rw [Completion.coe_add]; exact K.add_mem ha hb

/-- Bounded maps that agree on the pure vectors are the same. -/
theorem tensor_ext {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {S T : HilbertTensor E F →L[ℂ] G} (h : ∀ x y, S (tensorVector x y) = T (tensorVector x y)) :
    S = T := by
  ext v
  have := tensor_top (LinearMap.ker (S - T : HilbertTensor E F →L[ℂ] G).toLinearMap)
    (S - T : HilbertTensor E F →L[ℂ] G).isClosed_ker (fun x y => by
      rw [LinearMap.mem_ker]; show S _ - T _ = 0; rw [h, sub_self]) v
  rw [LinearMap.mem_ker] at this
  exact sub_eq_zero.1 this

variable [CompleteSpace E] [CompleteSpace F]

theorem leftAmp_mul (a b : E →L[ℂ] E) :
    (leftAmp a : HilbertTensor E F →L[ℂ] HilbertTensor E F) * leftAmp b = leftAmp (a * b) :=
  tensor_ext fun x y => by
    show leftAmp a (leftAmp b (tensorVector x y)) = _
    rw [leftAmp_tensorVector, leftAmp_tensorVector, leftAmp_tensorVector]; rfl

theorem left_right (a : E →L[ℂ] E) (b : F →L[ℂ] F) :
    (leftAmp a : HilbertTensor E F →L[ℂ] HilbertTensor E F) * rightAmp b = rightAmp b * leftAmp a :=
  tensor_ext fun x y => by
    show leftAmp a (rightAmp b (tensorVector x y)) = rightAmp b (leftAmp a (tensorVector x y))
    rw [leftAmp_tensorVector, rightAmp_tensorVector, rightAmp_tensorVector, leftAmp_tensorVector]

/-- `P ⊗ 1` is a projection if `P` is. -/
theorem leftAmp_proj {a : E →L[ℂ] E} (h : IsStarProjection a) :
    IsStarProjection (leftAmp a : HilbertTensor E F →L[ℂ] HilbertTensor E F) := by
  constructor
  · show leftAmp a * leftAmp a = leftAmp a
    rw [leftAmp_mul, h.isIdempotentElem.eq]
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro v w
    show ⟪leftAmp a v, w⟫_ℂ = ⟪v, leftAmp a w⟫_ℂ
    -- both sides are determined by pure vectors
    have h1 : ∀ (x : E) (y : F) (w : HilbertTensor E F),
        ⟪leftAmp a (tensorVector x y), w⟫_ℂ = ⟪tensorVector x y, leftAmp a w⟫_ℂ := by
      intro x y w
      have : (innerSL ℂ (leftAmp a (tensorVector x y)) : HilbertTensor E F →L[ℂ] ℂ) =
          (innerSL ℂ (tensorVector x y)).comp (leftAmp a) := tensor_ext fun x' y' => by
        show ⟪leftAmp a (tensorVector x y), tensorVector x' y'⟫_ℂ =
          ⟪tensorVector x y, leftAmp a (tensorVector x' y')⟫_ℂ
        rw [leftAmp_tensorVector, leftAmp_tensorVector, inner_tensorVector, inner_tensorVector,
          proj_symm h]
      exact congrArg (fun S : HilbertTensor E F →L[ℂ] ℂ => S w) this
    have : (innerSL ℂ w : HilbertTensor E F →L[ℂ] ℂ).comp (leftAmp a) =
        (innerSL ℂ (leftAmp a w)) := tensor_ext fun x y => by
      show ⟪w, leftAmp a (tensorVector x y)⟫_ℂ = ⟪leftAmp a w, tensorVector x y⟫_ℂ
      rw [← inner_conj_symm, h1, inner_conj_symm]
    have := congrArg (fun S : HilbertTensor E F →L[ℂ] ℂ => S v) this
    have h2 : ⟪w, leftAmp a v⟫_ℂ = ⟪leftAmp a w, v⟫_ℂ := this
    rw [← inner_conj_symm, h2, inner_conj_symm]

end Basic

/-- Bounded maps that agree on a total family are the same. -/
theorem ext_fam {G G' ι : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedAddCommGroup G']
    [NormedSpace ℂ G'] {u : ι → G} (d : DenseRange (Finsupp.linearCombination ℂ u))
    {S T : G →L[ℂ] G'} (h : ∀ i, S (u i) = T (u i)) : S = T := by
  ext v
  refine d.induction_on (p := fun v => S v = T v) v (isClosed_eq S.continuous T.continuous) fun c => ?_
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, h]

/-- **The splitting.** -/
theorem split_space {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : VonNeumannAlgebra H) {f : H →L[ℂ] H} (hf : IsStarProjection f) (hfM : f ∈ M)
    (corner : ∀ a ∈ M, ∃ c : ℂ, f * a * f = c • f) {ζ : H} (hζ : ‖ζ‖ = 1) (fix : f ζ = ζ)
    (total : ∀ K : Submodule ℂ H, IsClosed (K : Set H) → (∀ m ∈ M, ∀ η, f η = η → m η ∈ K) → K = ⊤) :
    ∃ (K₁ K₂ : Submodule ℂ H) (_ : CompleteSpace K₁) (_ : CompleteSpace K₂)
      (U : HilbertTensor K₁ K₂ ≃ₗᵢ[ℂ] H),
      (∀ m ∈ M, ∃ x : K₁ →L[ℂ] K₁, (∀ ξ, (x ξ : H) = m ξ) ∧ ∀ v, m (U v) = U (leftAmp x v)) ∧
      (∀ n : H →L[ℂ] H, (∀ m ∈ M, n * m = m * n) →
        ∃ y : K₂ →L[ℂ] K₂, (∀ η, (y η : H) = n η) ∧ ∀ v, n (U v) = U (rightAmp y v)) := by
  classical
  -- the orbit of `ζ`, and the range of `f`
  let ev : (H →L[ℂ] H) →ₗ[ℂ] H :=
    { toFun := fun m => m ζ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let S : Submodule ℂ H := (M.toStarSubalgebra.toSubalgebra.toSubmodule).map ev
  have memS : ∀ m ∈ M, m ζ ∈ S := fun m hm => ⟨m, hm, rfl⟩
  let K₁ : Submodule ℂ H := S.topologicalClosure
  let K₂ : Submodule ℂ H := LinearMap.ker (1 - f : H →L[ℂ] H).toLinearMap
  have memK₂ : ∀ η, η ∈ K₂ ↔ f η = η := by
    intro η
    rw [LinearMap.mem_ker]
    show η - f η = 0 ↔ _
    rw [sub_eq_zero]; exact eq_comm
  have c₁ : CompleteSpace K₁ := S.isClosed_topologicalClosure.completeSpace_coe
  have c₂ : CompleteSpace K₂ := (1 - f : H →L[ℂ] H).isClosed_ker.completeSpace_coe
  have in₁ : ∀ m ∈ M, m ζ ∈ K₁ := fun m hm => S.le_topologicalClosure (memS m hm)
  let ι := {m // m ∈ M} × K₂
  let u : ι → HilbertTensor K₁ K₂ := fun i => tensorVector (⟨i.1.1 ζ, in₁ _ i.1.2⟩ : K₁) i.2
  let u₁ : ι → H := fun i => i.1.1 (i.2 : H)
  -- the two families have the same inner products
  have adj : ∀ (m : H →L[ℂ] H) (v w : H), ⟪m v, w⟫_ℂ = ⟪v, star m w⟫_ℂ := fun m v w =>
    (ContinuousLinearMap.adjoint_inner_right m v w).symm
  have cor : ∀ m ∈ M, ∀ m' ∈ M, ∃ c : ℂ, ∀ η η', f η = η → f η' = η' →
      ⟪m η, m' η'⟫_ℂ = c * ⟪η, η'⟫_ℂ := by
    intro m hm m' hm'
    obtain ⟨c, hc⟩ := corner (star m * m') (mul_mem (star_mem hm) hm')
    refine ⟨c, fun η η' h h' => ?_⟩
    rw [adj]
    conv_lhs => rw [← h, ← h']
    rw [proj_symm hf]
    have : f (star m (m' (f η'))) = c • f η' := congrArg (fun B : H →L[ℂ] H => B η') hc
    rw [this, inner_smul_right, h']
  have same : ∀ i j, ⟪u i, u j⟫_ℂ = ⟪u₁ i, u₁ j⟫_ℂ := by
    rintro ⟨⟨m, hm⟩, η⟩ ⟨⟨m', hm'⟩, η'⟩
    obtain ⟨c, hc⟩ := cor m hm m' hm'
    show ⟪tensorVector _ _, tensorVector _ _⟫_ℂ = ⟪m (η : H), m' (η' : H)⟫_ℂ
    rw [inner_tensorVector, hc _ _ ((memK₂ _).1 η.2) ((memK₂ _).1 η'.2)]
    show ⟪m ζ, m' ζ⟫_ℂ * ⟪(η : H), (η' : H)⟫_ℂ = _
    rw [hc _ _ fix fix, inner_self_eq_norm_sq_to_K, hζ]; simp
  -- both are total
  have d₁ : DenseRange (Finsupp.linearCombination ℂ u₁) := by
    let K := (LinearMap.range (Finsupp.linearCombination ℂ u₁)).topologicalClosure
    have : K = ⊤ := total K (Submodule.isClosed_topologicalClosure _) fun m hm η hη =>
      Submodule.le_topologicalClosure _
        ⟨Finsupp.single (⟨m, hm⟩, ⟨η, (memK₂ η).2 hη⟩) 1, by simp [u₁]⟩
    intro v
    have hv : v ∈ K := by rw [this]; trivial
    exact hv
  have d : DenseRange (Finsupp.linearCombination ℂ u) := by
    let K := (LinearMap.range (Finsupp.linearCombination ℂ u)).topologicalClosure
    have clK : IsClosed (K : Set (HilbertTensor K₁ K₂)) := Submodule.isClosed_topologicalClosure _
    intro v
    refine tensor_top K clK (fun ξ η => ?_) v
    -- `ξ` is a limit of vectors `m ζ`
    have hξ : (ξ : H) ∈ closure (S : Set H) := ξ.2
    have cl : IsClosed {ξ : K₁ | tensorVector ξ η ∈ K} :=
      clK.preimage (withRight (E := K₁) η).continuous
    have den : ξ ∈ closure {ξ : K₁ | ∃ m ∈ M, (ξ : H) = m ζ} := by
      rw [closure_subtype]
      refine closure_mono ?_ hξ
      rintro _ ⟨m, hm, rfl⟩
      exact ⟨⟨m ζ, in₁ m hm⟩, ⟨m, hm, rfl⟩, rfl⟩
    refine closure_minimal ?_ cl den
    rintro ξ ⟨m, hm, h⟩
    refine Submodule.le_topologicalClosure _ ⟨Finsupp.single (⟨m, hm⟩, η) 1, ?_⟩
    rw [Finsupp.linearCombination_single, one_smul]
    show tensorVector (⟨m ζ, _⟩ : K₁) η = tensorVector ξ η
    congr 1; exact Subtype.ext h.symm
  obtain ⟨U, hU⟩ := gramC u u₁ same d d₁
  refine ⟨K₁, K₂, c₁, c₂, U, fun m hm => ?_, fun n hn => ?_⟩
  · -- `m` maps the closure of the orbit into itself
    have inv : ∀ ξ ∈ K₁, m ξ ∈ K₁ := by
      intro ξ hξ
      have hξ' : ξ ∈ closure (S : Set H) := hξ
      have : m ξ ∈ closure (m '' (S : Set H)) :=
        image_closure_subset_closure_image m.continuous ⟨ξ, hξ', rfl⟩
      refine closure_mono ?_ this
      rintro _ ⟨_, ⟨m', hm', rfl⟩, rfl⟩
      exact memS (m * m') (mul_mem hm hm')
    let x : K₁ →L[ℂ] K₁ := (m.comp K₁.subtypeL).codRestrict K₁ fun ξ => inv ξ ξ.2
    refine ⟨x, fun ξ => rfl, fun v => ?_⟩
    have : m.comp (U.toContinuousLinearEquiv : HilbertTensor K₁ K₂ →L[ℂ] H) =
        (U.toContinuousLinearEquiv : HilbertTensor K₁ K₂ →L[ℂ] H).comp (leftAmp x) := by
      refine ext_fam d fun i => ?_
      obtain ⟨⟨m', hm'⟩, η⟩ := i
      show m (U (u _)) = U (leftAmp x (tensorVector _ _))
      rw [hU, leftAmp_tensorVector]
      have := hU (⟨m * m', mul_mem hm hm'⟩, η)
      exact this.symm
    exact congrArg (fun B : HilbertTensor K₁ K₂ →L[ℂ] H => B v) this
  · -- `n` commutes with `f`, so it maps the range of `f` into itself
    have inv : ∀ η ∈ K₂, n η ∈ K₂ := by
      intro η hη
      rw [memK₂] at hη ⊢
      have := congrArg (fun B : H →L[ℂ] H => B η) (hn f hfM)
      have h1 : n (f η) = f (n η) := this
      rw [← h1, hη]
    let y : K₂ →L[ℂ] K₂ := (n.comp K₂.subtypeL).codRestrict K₂ fun η => inv η η.2
    refine ⟨y, fun η => rfl, fun v => ?_⟩
    have : n.comp (U.toContinuousLinearEquiv : HilbertTensor K₁ K₂ →L[ℂ] H) =
        (U.toContinuousLinearEquiv : HilbertTensor K₁ K₂ →L[ℂ] H).comp (rightAmp y) := by
      refine ext_fam d fun i => ?_
      obtain ⟨⟨m', hm'⟩, η⟩ := i
      show n (U (u _)) = U (rightAmp y (tensorVector _ _))
      rw [hU, rightAmp_tensorVector]
      have h1 := hU (⟨m', hm'⟩, y η)
      have h2 : n (m' (η : H)) = m' (n (η : H)) :=
        congrArg (fun B : H →L[ℂ] H => B (η : H)) (hn m' hm')
      show n (m' (η : H)) = _
      rw [h2]; exact h1.symm
    exact congrArg (fun B : HilbertTensor K₁ K₂ →L[ℂ] H => B v) this

end ChainLaw
