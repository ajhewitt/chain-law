import Answers.Proofs.Systems

/-!
# Two systems: finite dimension, and the density operator

In finite dimension some answer here fixes all probabilities here.  In the own state the
probabilities of the sequences of answers here are given by a density operator on the factor `H₁`,
written as a sum of rays: vectors `v i` of `H₁` with `∑ ‖v i‖² = 1`.
-/

set_option autoImplicit false

universe u

open scoped InnerProductSpace
open VonNeumannAlgebra

namespace ChainLaw.World.Rep

variable {A : Type*} {W : World A}

section Finite

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : H} {Qh : A → H →L[ℂ] H} (R : Rep W e Qh)
include R

/-- **In finite dimension (ii) holds.** -/
theorem fixes_of_finite [FiniteDimensional ℂ H] (g : Gapless Qh) {here elsewhere : Set A}
    (S : W.Split here elsewhere) : W.FixesAll here := by
  classical
  set M := algebra Qh elsewhere with hM
  have memM := R.mem_algebra elsewhere
  have hereM : ∀ Q, Q ∈ here ↔ Qh Q ∈ M := by
    intro Q
    rw [S.here_iff, memM]
    refine forall₂_congr fun Q' _ => ?_
    rw [R.noOrder_iff]; exact eq_comm
  -- an answer here that is not zero, with the smallest rank
  let rk : A → ℕ := fun Q => Module.finrank ℂ (LinearMap.range (Qh Q : H →ₗ[ℂ] H))
  have ex : ∃ n, ∃ Q ∈ here, Qh Q ≠ 0 ∧ rk Q = n := by
    obtain ⟨Q, hQ⟩ := g 1 (IsStarProjection.one _)
    refine ⟨rk Q, Q, (hereM Q).2 (by rw [hQ]; exact one_mem M), ?_, rfl⟩
    rw [hQ]; intro k
    have : e = 0 := congrArg (fun B : H →L[ℂ] H => B e) k
    have h := R.unit; rw [this, norm_zero] at h; exact zero_ne_one h
  obtain ⟨Q₀, h₀, n0, r0⟩ := Nat.find_spec ex
  have least : ∀ Q ∈ here, Qh Q ≠ 0 → rk Q₀ ≤ rk Q := fun Q hQ h => by
    rw [r0]; exact Nat.find_min' ex ⟨Q, hQ, h, rfl⟩
  have pf := R.proj Q₀
  have minimal : ∀ p ∈ M, IsStarProjection p → Qh Q₀ * p = p → p = 0 ∨ p = Qh Q₀ := by
    intro p hp hp' h
    obtain ⟨Z, rfl⟩ := g p hp'
    by_cases z : Qh Z = 0
    · exact Or.inl z
    right
    have le : LinearMap.range (Qh Z : H →ₗ[ℂ] H) ≤ LinearMap.range (Qh Q₀ : H →ₗ[ℂ] H) := by
      rintro _ ⟨v, rfl⟩
      exact ⟨Qh Z v, congrArg (fun B : H →L[ℂ] H => B v) h⟩
    have eq := Submodule.eq_of_le_of_finrank_le le (least Z ((hereM Z).2 hp) z)
    -- the ranges are the same, so the projections are
    have pz : Qh Z * Qh Q₀ = Qh Q₀ := by
      ext v
      obtain ⟨w, hw⟩ : Qh Q₀ v ∈ LinearMap.range (Qh Z : H →ₗ[ℂ] H) := by rw [eq]; exact ⟨v, rfl⟩
      have hw' : Qh Z w = Qh Q₀ v := hw
      show Qh Z (Qh Q₀ v) = Qh Q₀ v
      rw [← hw', proj_twice hp']
    have := congrArg star h
    rw [star_mul, pf.isSelfAdjoint.star_eq, hp'.isSelfAdjoint.star_eq] at this
    rw [← this, pz]
  have corner : ∀ a ∈ M, ∃ c : ℂ, Qh Q₀ * a * Qh Q₀ = c • Qh Q₀ := fun a ha =>
    exists_smul_eq_of_minimalProjection M pf ((hereM Q₀).1 h₀) minimal ha
  refine ⟨Q₀, h₀, ?_, ?_⟩
  · by_contra k; push Not at k
    refine n0 (R.ext_vec fun x => ?_)
    have := le_antisymm (k x) (x.prob_nonneg _)
    rw [R.prob_vec] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  · intro Z hZ x y hx hy
    obtain ⟨c, hc⟩ := corner _ ((hereM Z).1 hZ)
    have key : ∀ x : W.State, x.prob [Q₀] = 1 → (x.prob [Z] : ℂ) = c := by
      intro x hx
      have fx := (R.certain_iff x Q₀).1 hx
      have e1 : (x.prob [Z] : ℂ) = ⟪R.vec x, Qh Z (R.vec x)⟫_ℂ := by
        rw [R.prob_vec]
        show ((‖Qh Z (R.vec x)‖ ^ 2 : ℝ) : ℂ) = _
        have : ⟪Qh Z (R.vec x), Qh Z (R.vec x)⟫_ℂ = ⟪R.vec x, Qh Z (R.vec x)⟫_ℂ := by
          rw [proj_symm (R.proj Z), proj_twice (R.proj Z)]
        rw [← this, inner_self_eq_norm_sq_to_K]; norm_cast
      have e2 : Qh Q₀ (Qh Z (Qh Q₀ (R.vec x))) = c • Qh Q₀ (R.vec x) :=
        congrArg (fun B : H →L[ℂ] H => B (R.vec x)) hc
      rw [fx] at e2
      rw [e1, ← mul_one c, ← R.vec_self x, ← inner_smul_right, ← e2, ← proj_symm pf, fx]
    have := (key x hx).trans (key y hy).symm
    exact_mod_cast this

end Finite

/-- **The density operator.**  If the answers here are the projections `M ⊗ 1`, there are vectors
    `v i` of `H₁` with `∑ ‖v i‖² = 1`, such that every sequence of answers here has the probability
    `∑ ‖M̂ₙ⋯M̂₁ (v i)‖²`: that of the density operator `∑ |v i⟩⟨v i|`. -/
theorem density {H₁ H₂ H : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {e : H} {Qh : A → H →L[ℂ] H}
    (R : Rep W e Qh) (U : HilbertTensor H₁ H₂ ≃ₗᵢ[ℂ] H) (here : Set A) (M : A → H₁ →L[ℂ] H₁)
    (hM : ∀ Q ∈ here, ∀ v, Qh Q (U v) = U (leftAmp (M Q) v)) :
    ∃ (ι : Set H₂) (v : ι → H₁), HasSum (fun i => ‖v i‖ ^ 2) 1 ∧
      ∀ w : List A, (∀ Q ∈ w, Q ∈ here) → HasSum (fun i => ‖apply M w (v i)‖ ^ 2) (W.P w) := by
  classical
  obtain ⟨ι, b, -⟩ := exists_hilbertBasis ℂ H₂
  have nb : ∀ i, ‖b i‖ = 1 := fun i => b.orthonormal.1 i
  -- the isometries `ξ ↦ ξ ⊗ b i`
  let V : ι → H₁ →ₗᵢ[ℂ] HilbertTensor H₁ H₂ := fun i =>
    { toLinearMap := (withRight (E := H₁) (b i)).toLinearMap
      norm_map' := fun x => by
        show ‖tensorVector x (b i)‖ = ‖x‖
        rw [norm_tensorVector, nb, mul_one] }
  have hV : ∀ i x, V i x = tensorVector x (b i) := fun _ _ => rfl
  have orth : OrthogonalFamily ℂ (fun _ : ι => H₁) V := by
    intro i j hij x y
    rw [hV, hV, inner_tensorVector, b.orthonormal.2 hij, mul_zero]
  have dens : ⊤ ≤ (⨆ i, LinearMap.range (V i).toLinearMap).topologicalClosure := by
    intro v _
    refine tensor_top _ (Submodule.isClosed_topologicalClosure _) (fun x y => ?_) v
    -- `y` is a limit of combinations of the `b i`
    have hy : y ∈ closure ((Submodule.span ℂ (Set.range b) : Submodule ℂ H₂) : Set H₂) := by
      have := b.dense_span
      have h2 : y ∈ (Submodule.span ℂ (Set.range b)).topologicalClosure := by rw [this]; trivial
      exact h2
    let left : H₂ →L[ℂ] HilbertTensor H₁ H₂ := LinearMap.mkContinuous
      { toFun := fun y => tensorVector x y
        map_add' := fun y y' => tensorVector_add x y y'
        map_smul' := fun c y => by
          show tensorVector x (c • y) = c • tensorVector x y
          rw [← smul_tensorVector]
          unfold tensorVector; rw [TensorProduct.smul_tmul] } ‖x‖ fun y => by
        show ‖tensorVector x y‖ ≤ _
        rw [norm_tensorVector]
    have cl : IsClosed {y : H₂ | tensorVector x y ∈
        (⨆ i, LinearMap.range (V i).toLinearMap).topologicalClosure} :=
      (Submodule.isClosed_topologicalClosure _).preimage left.continuous
    refine closure_minimal ?_ cl hy
    intro y hy
    refine Submodule.span_induction (p := fun y _ => tensorVector x y ∈
      (⨆ i, LinearMap.range (V i).toLinearMap).topologicalClosure) ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem i ⟨x, rfl⟩)
    · have : tensorVector x (0 : H₂) = 0 := by
        rw [← norm_eq_zero, norm_tensorVector, norm_zero, mul_zero]
      rw [this]; exact Submodule.zero_mem _
    · intro y y' _ _ h h'; rw [tensorVector_add]; exact Submodule.add_mem _ h h'
    · intro c y _ h
      have : tensorVector x (c • y) = c • tensorVector x y := map_smul left c y
      rw [this]; exact Submodule.smul_mem _ c h
  have hs : IsHilbertSum ℂ (fun _ : ι => H₁) V := IsHilbertSum.mk orth dens
  let L := hs.linearIsometryEquiv
  -- squares of lengths are sums
  have sq : ∀ ζ : HilbertTensor H₁ H₂, HasSum (fun i => ‖L ζ i‖ ^ 2) (‖ζ‖ ^ 2) := by
    intro ζ
    have h := lp.hasSum_norm (p := 2) (by norm_num) (L ζ)
    have n : ‖L ζ‖ = ‖ζ‖ := L.norm_map ζ
    rw [n] at h
    have e2 : (2 : ENNReal).toReal = (2 : ℕ) := by norm_num
    simpa [e2, Real.rpow_natCast] using h
  -- the operators `M ⊗ 1` work on every component
  have comp : ∀ (a : H₁ →L[ℂ] H₁) ζ i, L (leftAmp a ζ) i = a (L ζ i) := by
    intro a ζ i
    have : ∀ ζ : HilbertTensor H₁ H₂, ∀ i, ∀ x : H₁, ⟪x, L ζ i⟫_ℂ = ⟪V i x, ζ⟫_ℂ := by
      intro ζ i x
      have h1 : L (V i x) = lp.single (E := fun _ : ι => H₁) 2 i x := by
        rw [← hs.linearIsometryEquiv_symm_apply_single, L.apply_symm_apply]
      rw [← L.inner_map_map, h1, lp.inner_single_left]
    refine ext_inner_left ℂ fun x => ?_
    rw [this, hV]
    -- move `a` to the other side
    have adj : ∀ x y, ∀ ζ : HilbertTensor H₁ H₂, ⟪tensorVector x y, leftAmp a ζ⟫_ℂ =
        ⟪tensorVector (star a x) y, ζ⟫_ℂ := by
      intro x y ζ
      have : (innerSL ℂ (tensorVector x y) : HilbertTensor H₁ H₂ →L[ℂ] ℂ).comp (leftAmp a) =
          innerSL ℂ (tensorVector (star a x) y) := tensor_ext fun x' y' => by
        show ⟪tensorVector x y, leftAmp a (tensorVector x' y')⟫_ℂ =
          ⟪tensorVector (star a x) y, tensorVector x' y'⟫_ℂ
        rw [leftAmp_tensorVector, inner_tensorVector, inner_tensorVector]
        congr 1
        exact (ContinuousLinearMap.adjoint_inner_left a x' x).symm
      exact congrArg (fun S : HilbertTensor H₁ H₂ →L[ℂ] ℂ => S ζ) this
    rw [adj, ← hV, ← this]
    exact ContinuousLinearMap.adjoint_inner_left a _ x
  refine ⟨ι, fun i => L (U.symm e) i, ?_, fun w hw => ?_⟩
  · have := sq (U.symm e)
    rwa [U.symm.norm_map, R.unit, one_pow] at this
  · -- a sequence of answers here
    have run : ∀ (w : List A), (∀ Q ∈ w, Q ∈ here) → ∀ ζ : HilbertTensor H₁ H₂,
        ∃ ζ', apply Qh w (U ζ) = U ζ' ∧ ∀ i, L ζ' i = apply M w (L ζ i) := by
      intro w
      induction w with
      | nil => intro _ ζ; exact ⟨ζ, rfl, fun i => rfl⟩
      | cons Q w ih =>
        intro h ζ
        obtain ⟨ζ', h1, h2⟩ := ih (fun B hB => h B (by simp [hB])) (leftAmp (M Q) ζ)
        refine ⟨ζ', ?_, fun i => ?_⟩
        · show apply Qh w (Qh Q (U ζ)) = _
          rw [hM Q (h Q (by simp)), h1]
        · rw [h2, comp]; rfl
    obtain ⟨ζ', h1, h2⟩ := run w hw (U.symm e)
    rw [U.apply_symm_apply] at h1
    have := sq ζ'
    rw [R.born, h1, U.norm_map]
    simpa only [h2] using this

end ChainLaw.World.Rep
