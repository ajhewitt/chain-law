import Answers.Proofs.Tensor
import Answers.Words.Systems
import Canon.Lemmas.VonNeumann.MinimalProjection

/-!
# Two systems are a tensor product

`Answers.two_systems`.  A second system is not put in.  It is the questions that have no order with those here.
If there are no gaps, the space is a tensor product exactly if some answer here fixes all probabilities here.

Two things are taken from the library *Quantum topology in Lean* (Anthropic): the Hilbert tensor
product with the operators `x ⊗ 1` and `1 ⊗ y`, and the theorem that the corner of a minimal
projection of a von Neumann algebra consists of its multiples
(`VonNeumannAlgebra.exists_smul_eq_of_minimalProjection`).
-/

set_option autoImplicit false

universe u

open scoped InnerProductSpace
open VonNeumannAlgebra

namespace ChainLaw.World

variable {A : Type*}

namespace Rep

variable {W : World A} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : H} {Qh : A → H →L[ℂ] H} (R : Rep W e Qh)

/-- The operators that commute with a family of projections. -/
noncomputable def algebra (Qh : A → H →L[ℂ] H) (S : Set A) : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (Qh '' S)
  centralizer_centralizer' := Set.centralizer_centralizer_centralizer _

include R

theorem mem_algebra (S : Set A) (m : H →L[ℂ] H) :
    m ∈ algebra Qh S ↔ ∀ Q ∈ S, Qh Q * m = m * Qh Q := by
  show m ∈ StarSubalgebra.centralizer ℂ (Qh '' S) ↔ _
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h Q hQ; exact (h _ ⟨Q, hQ, rfl⟩).1
  · rintro h _ ⟨Q, hQ, rfl⟩
    rw [(R.proj Q).isSelfAdjoint.star_eq]; exact ⟨h Q hQ, h Q hQ⟩

omit [CompleteSpace H] R in
/-- A symmetric operator that maps a closed subspace into itself commutes with the projection on
    it. -/
theorem commute_of_inv {L : Submodule ℂ H} [CompleteSpace L] {n : H →L[ℂ] H}
    (sa : ∀ v w, ⟪n v, w⟫_ℂ = ⟪v, n w⟫_ℂ) (inv : ∀ v ∈ L, n v ∈ L) :
    n * L.starProjection = L.starProjection * n := by
  ext v
  show n (L.starProjection v) = L.starProjection (n v)
  have e1 : v = L.starProjection v + (v - L.starProjection v) := by abel
  have h1 : n (L.starProjection v) ∈ L := inv _ (Submodule.starProjection_apply_mem _ _)
  have h2 : n (v - L.starProjection v) ∈ Lᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [← sa]
    exact (Submodule.sub_starProjection_mem_orthogonal v) _ (inv w hw)
  conv_rhs => rw [e1, map_add, map_add, Submodule.starProjection_eq_self_iff.2 h1,
    (Submodule.starProjection_apply_eq_zero_iff _).2 h2, add_zero]

/-- **`Answers.two_systems`, from (ii) to (i).** -/
theorem tensor_of_fixes (g : Gapless Qh) {here elsewhere : Set A} (S : W.Split here elsewhere)
    (h : W.FixesAll here) : IsTensor Qh here elsewhere := by
  obtain ⟨Q₀, h₀, ⟨x₀, px₀⟩, fixes⟩ := h
  set M := algebra Qh elsewhere with hM
  have memM := R.mem_algebra elsewhere
  set f := Qh Q₀ with hf
  have pf : IsStarProjection f := R.proj Q₀
  -- the answers here are the projections of `M`
  have hereM : ∀ Q, Q ∈ here ↔ Qh Q ∈ M := by
    intro Q
    rw [S.here_iff, memM]
    refine forall₂_congr fun Q' _ => ?_
    rw [R.noOrder_iff]; exact eq_comm
  have fM : f ∈ M := (hereM Q₀).1 h₀
  have ansM : ∀ p ∈ M, IsStarProjection p → ∃ Z ∈ here, Qh Z = p := by
    intro p hp hp'
    obtain ⟨Z, hZ⟩ := g p hp'
    exact ⟨Z, (hereM Z).2 (by rw [hZ]; exact hp), hZ⟩
  -- a vector in the range of `f`
  have n0 : f (R.vec x₀) ≠ 0 := by
    intro k
    rw [R.prob_vec] at px₀
    have : ‖f (R.vec x₀)‖ ^ 2 > 0 := px₀
    rw [k] at this; simp at this
  set ζ : H := (‖f (R.vec x₀)‖⁻¹ : ℂ) • f (R.vec x₀) with hζ
  have nζ : ‖ζ‖ = 1 := by
    rw [hζ, norm_smul, norm_inv, Complex.norm_real, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 n0)]
  have ff : ∀ v, f (f v) = f v := proj_twice pf
  have fζ : f ζ = ζ := by rw [hζ, map_smul, ff]
  -- the probability of an answer here is the same on all of the range of `f`
  have const : ∀ Z ∈ here, ∀ v, f v = v → ‖v‖ = 1 → ‖Qh Z v‖ ^ 2 = ‖Qh Z ζ‖ ^ 2 := by
    intro Z hZ v hv n
    have use : ∀ v, f v = v → ‖v‖ = 1 → ∃ x : W.State, x.prob [Q₀] = 1 ∧
        x.prob [Z] = ‖Qh Z v‖ ^ 2 := by
      intro v hv n
      obtain ⟨x, z, z1, hx⟩ := R.state_ray g n
      have z0 : z ≠ 0 := by intro k; rw [k, norm_zero] at z1; exact zero_ne_one z1
      refine ⟨x, ?_, ?_⟩
      · rw [R.certain_iff]
        have : f (z • R.vec x) = z • R.vec x := by rw [← hx]; exact hv
        rw [map_smul] at this
        exact smul_right_injective H z0 this
      · rw [R.prob_vec, hx]
        show ‖Qh Z (R.vec x)‖ ^ 2 = _
        rw [map_smul, norm_smul, z1, one_mul]
    obtain ⟨x, h1, h2⟩ := use v hv n
    obtain ⟨y, h3, h4⟩ := use ζ fζ nζ
    rw [← h2, ← h4]; exact fixes Z hZ x y h1 h3
  -- so `f` is a minimal projection
  have minimal : ∀ p ∈ M, IsStarProjection p → f * p = p → p = 0 ∨ p = f := by
    intro p hp hp' hfp
    obtain ⟨Z, hZ, rfl⟩ := ansM p hp hp'
    by_cases h0 : Qh Z = 0
    · exact Or.inl h0
    right
    have hpf : Qh Z * f = Qh Z := by
      have := congrArg star hfp
      rwa [star_mul, pf.isSelfAdjoint.star_eq, hp'.isSelfAdjoint.star_eq] at this
    obtain ⟨w, hw⟩ : ∃ w, Qh Z w ≠ 0 := by
      by_contra k; push Not at k
      exact h0 (ContinuousLinearMap.ext k)
    -- a unit vector in the range of `Z`, which is in that of `f`
    set v := (‖Qh Z w‖⁻¹ : ℂ) • Qh Z w with hv
    have nv : ‖v‖ = 1 := by
      rw [hv, norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
    have Zv : Qh Z v = v := by rw [hv, map_smul, proj_twice hp']
    have fv : f v = v := by
      have : f (Qh Z w) = Qh Z w := congrArg (fun B : H →L[ℂ] H => B w) hfp
      rw [hv, map_smul, this]
    have one : ‖Qh Z ζ‖ ^ 2 = 1 := by rw [← const Z hZ v fv nv, Zv, nv, one_pow]
    -- so `Z` is certain on the range of `f`
    have all : ∀ v, f v = v → Qh Z v = v := by
      intro v hv
      by_cases v0 : v = 0
      · rw [v0, map_zero]
      set v' := (‖v‖⁻¹ : ℂ) • v with hv'
      have nv' : ‖v'‖ = 1 := by
        rw [hv', norm_smul, norm_inv, Complex.norm_real, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 v0)]
      have h1 := const Z hZ v' (by rw [hv', map_smul, hv]) nv'
      rw [one] at h1
      have a := proj_sq hp' v'
      rw [h1, nv'] at a
      have : ‖(1 - Qh Z) v'‖ ^ 2 = 0 := by linarith
      have h2 : (1 - Qh Z) v' = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      have h3 : v' - Qh Z v' = 0 := h2
      have h4 : Qh Z v' = v' := (sub_eq_zero.1 h3).symm
      rw [hv', map_smul] at h4
      exact smul_right_injective H (inv_ne_zero (by simpa using v0)) h4
    ext w
    have h1 : Qh Z (f w) = Qh Z w := congrArg (fun B : H →L[ℂ] H => B w) hpf
    rw [← h1]; exact all _ (ff w)
  -- the theorem of the library
  have corner : ∀ a ∈ M, ∃ c : ℂ, f * a * f = c • f := fun a ha =>
    exists_smul_eq_of_minimalProjection M pf fM minimal ha
  -- the vectors `m η` span `H`, because only trivial questions are in both sets
  have total : ∀ K : Submodule ℂ H, IsClosed (K : Set H) →
      (∀ m ∈ M, ∀ η, f η = η → m η ∈ K) → K = ⊤ := by
    intro K cK hK
    let T : Set H := {v | ∃ m ∈ M, ∃ η, f η = η ∧ v = m η}
    let L : Submodule ℂ H := (Submodule.span ℂ T).topologicalClosure
    have cL : IsClosed (L : Set H) := Submodule.isClosed_topologicalClosure _
    have : CompleteSpace L := cL.completeSpace_coe
    have LK : L ≤ K := Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 (by rintro _ ⟨m, hm, η, hη, rfl⟩; exact hK m hm η hη)) cK
    have invL : ∀ n : H →L[ℂ] H, (∀ v ∈ T, n v ∈ T) → ∀ v ∈ L, n v ∈ L := by
      intro n hn v hv
      have hv' : v ∈ closure ((Submodule.span ℂ T : Submodule ℂ H) : Set H) := hv
      have : n v ∈ closure (n '' ((Submodule.span ℂ T : Submodule ℂ H) : Set H)) :=
        image_closure_subset_closure_image n.continuous ⟨v, hv', rfl⟩
      refine closure_mono ?_ this
      rintro _ ⟨w, hw, rfl⟩
      have : (Submodule.span ℂ T).map (n : H →ₗ[ℂ] H) ≤ Submodule.span ℂ T := by
        rw [Submodule.map_span, Submodule.span_le]
        rintro _ ⟨w, hw, rfl⟩
        exact Submodule.subset_span (hn w hw)
      exact this ⟨w, hw, rfl⟩
    have comm : ∀ Q, (∀ v ∈ T, Qh Q v ∈ T) → Qh Q * L.starProjection = L.starProjection * Qh Q :=
      fun Q hQ => commute_of_inv (fun v w => proj_symm (R.proj Q) v w) (invL _ hQ)
    obtain ⟨Q, hQ⟩ := g L.starProjection isStarProjection_starProjection
    have q1 : Q ∈ here := by
      rw [S.here_iff]
      intro Q' hQ'
      rw [R.noOrder_iff, hQ]
      refine (comm Q' ?_).symm
      rintro _ ⟨m, hm, η, hη, rfl⟩
      refine ⟨m, hm, Qh Q' η, ?_, ?_⟩
      · have := congrArg (fun B : H →L[ℂ] H => B η) ((memM f).1 fM Q' hQ')
        have h1 : Qh Q' (f η) = f (Qh Q' η) := this
        rw [← h1, hη]
      · exact congrArg (fun B : H →L[ℂ] H => B η) ((memM m).1 hm Q' hQ')
    have q2 : Q ∈ elsewhere := by
      rw [S.elsewhere_iff]
      intro Z hZ
      rw [R.noOrder_iff, hQ]
      refine comm Z ?_
      rintro _ ⟨m, hm, η, hη, rfl⟩
      exact ⟨Qh Z * m, mul_mem ((hereM Z).1 hZ) hm, η, hη, rfl⟩
    have ζL : ζ ∈ L := Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨1, one_mem M, ζ, fζ, rfl⟩)
    have Pζ : L.starProjection ζ = ζ := Submodule.starProjection_eq_self_iff.2 ζL
    have ζ0 : ζ ≠ 0 := by intro k; rw [k, norm_zero] at nζ; exact zero_ne_one nζ
    rcases (R.trivial_iff Q).1 (S.trivial Q q1 q2) with h | h
    · rw [hQ] at h; rw [h] at Pζ; exact absurd Pζ.symm ζ0
    · rw [eq_top_iff]
      intro v _
      apply LK
      rw [← Submodule.starProjection_eq_self_iff, ← hQ, h]; rfl
  obtain ⟨K₁, K₂, c₁, c₂, U, h1, h2⟩ := split_space M pf fM corner nζ fζ total
  -- restrictions of projections are projections
  have res : ∀ {K : Submodule ℂ H} {P : H →L[ℂ] H} {x : K →L[ℂ] K} [CompleteSpace K],
      IsStarProjection P → (∀ ξ, (x ξ : H) = P ξ) → IsStarProjection x := by
    intro K P x _ hP hx
    constructor
    · ext ξ
      show ((x (x ξ) : K) : H) = x ξ
      rw [hx, hx, proj_twice hP]
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro v w
      show ⟪((x v : K) : H), (w : H)⟫_ℂ = ⟪(v : H), ((x w : K) : H)⟫_ℂ
      rw [hx, hx, proj_symm hP]
  have left : ∀ Q ∈ here, ∃ x : K₁ →L[ℂ] K₁, IsStarProjection x ∧
      ∀ v, Qh Q (U v) = U (leftAmp x v) := by
    intro Q hQ
    obtain ⟨x, a, b⟩ := h1 (Qh Q) ((hereM Q).1 hQ)
    exact ⟨x, res (R.proj Q) a, b⟩
  have right : ∀ Q ∈ elsewhere, ∃ y : K₂ →L[ℂ] K₂, IsStarProjection y ∧
      ∀ v, Qh Q (U v) = U (rightAmp y v) := by
    intro Q hQ
    obtain ⟨y, a, b⟩ := h2 (Qh Q) fun m hm => (memM m).1 hm Q hQ
    exact ⟨y, res (R.proj Q) a, b⟩
  -- what has the form `x ⊗ 1` commutes with what has the form `1 ⊗ y`
  have com : ∀ {Q Q' : A} {x : K₁ →L[ℂ] K₁} {y : K₂ →L[ℂ] K₂}, (∀ v, Qh Q (U v) = U (leftAmp x v)) →
      (∀ v, Qh Q' (U v) = U (rightAmp y v)) → Qh Q * Qh Q' = Qh Q' * Qh Q := by
    intro Q Q' x y a b
    ext v
    obtain ⟨v, rfl⟩ := U.surjective v
    show Qh Q (Qh Q' (U v)) = Qh Q' (Qh Q (U v))
    rw [b, a, a, b]
    exact congrArg U (congrArg (fun B : HilbertTensor K₁ K₂ →L[ℂ] HilbertTensor K₁ K₂ => B v)
      (left_right x y))
  refine ⟨K₁, K₂, inferInstance, inferInstance, c₁, inferInstance, inferInstance, c₂, U,
    fun Q => ⟨left Q, ?_⟩, fun Q => ⟨right Q, ?_⟩⟩
  · rintro ⟨x, -, hx⟩
    rw [S.here_iff]
    intro Q' hQ'
    obtain ⟨y, -, hy⟩ := right Q' hQ'
    exact (R.noOrder_iff Q Q').2 (com hx hy)
  · rintro ⟨y, -, hy⟩
    rw [S.elsewhere_iff]
    intro Z hZ
    obtain ⟨x, -, hx⟩ := left Z hZ
    exact (R.noOrder_iff Z Q).2 (com hx hy)

/-- **`Answers.two_systems`, from (i) to (ii).** -/
theorem fixes_of_tensor (g : Gapless Qh) {here elsewhere : Set A}
    (h : IsTensor Qh here elsewhere) : W.FixesAll here := by
  obtain ⟨H₁, H₂, _, _, _, _, _, _, U, h1, -⟩ := h
  -- a unit vector of `H₁`
  have ⟨ξ, nξ⟩ : ∃ ξ : H₁, ‖ξ‖ = 1 := by
    by_contra k; push Not at k
    have z : ∀ ξ : H₁, ξ = 0 := by
      intro ξ
      by_contra h0
      apply k ((‖ξ‖⁻¹ : ℂ) • ξ)
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    have e0 : e = 0 := by
      rw [← U.apply_symm_apply e]
      have : U.symm e = 0 := by
        have := tensor_top (⊥ : Submodule ℂ (HilbertTensor H₁ H₂))
          (by exact isClosed_singleton) (fun x y => by
            rw [z x, Submodule.mem_bot, ← norm_eq_zero, norm_tensorVector, norm_zero, zero_mul])
          (U.symm e)
        rwa [Submodule.mem_bot] at this
      rw [this, map_zero]
    have := R.unit; rw [e0, norm_zero] at this; exact zero_ne_one this
  -- the projection on `ξ`, times `1`
  let a : H₁ →L[ℂ] H₁ := (onRay (𝕜 := ℂ) ξ).1
  have ha : ∀ v, a v = ⟪ξ, v⟫_ℂ • ξ := onRay_apply nξ
  have pa : IsStarProjection (leftAmp a : HilbertTensor H₁ H₂ →L[ℂ] _) := leftAmp_proj (onRay ξ).2
  let P : H →L[ℂ] H := (U.toContinuousLinearEquiv : HilbertTensor H₁ H₂ →L[ℂ] H).comp
    ((leftAmp a).comp (U.symm.toContinuousLinearEquiv : H →L[ℂ] HilbertTensor H₁ H₂))
  have hP : ∀ v, P (U v) = U (leftAmp a v) := by
    intro v; show U (leftAmp a (U.symm (U v))) = _; rw [U.symm_apply_apply]
  have pP : IsStarProjection P := by
    constructor
    · ext v
      obtain ⟨v, rfl⟩ := U.surjective v
      show P (P (U v)) = P (U v)
      rw [hP, hP]
      exact congrArg U (congrArg (fun B : HilbertTensor H₁ H₂ →L[ℂ] _ => B v) pa.isIdempotentElem.eq)
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro v w
      obtain ⟨v, rfl⟩ := U.surjective v
      obtain ⟨w, rfl⟩ := U.surjective w
      show ⟪P (U v), U w⟫_ℂ = ⟪U v, P (U w)⟫_ℂ
      rw [hP, hP, U.inner_map_map, U.inner_map_map, proj_symm pa]
  obtain ⟨Q₀, hQ₀⟩ := g P pP
  refine ⟨Q₀, (h1 Q₀).2 ⟨a, (onRay ξ).2, fun v => by rw [hQ₀, hP]⟩, ?_, ?_⟩
  · -- it is possible in some state
    by_contra k; push Not at k
    have z : Qh Q₀ = 0 := R.ext_vec fun x => by
      have := le_antisymm (k x) (x.prob_nonneg _)
      rw [R.prob_vec] at this
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    -- then `ξ ⊗ η = 0` for all `η`, and `H = 0`
    have z2 : ∀ η : H₂, η = 0 := by
      intro η
      have h2 := hP (tensorVector ξ η)
      rw [← hQ₀, z, leftAmp_tensorVector, ha, inner_self_eq_norm_sq_to_K, nξ] at h2
      have h3 : U (tensorVector ξ η) = 0 := by simpa using h2.symm
      have h4 : ‖U (tensorVector ξ η)‖ = 0 := by rw [h3, norm_zero]
      rw [U.norm_map, norm_tensorVector, nξ, one_mul] at h4
      exact norm_eq_zero.1 h4
    have e0 : e = 0 := by
      rw [← U.apply_symm_apply e]
      have : U.symm e = 0 := by
        have := tensor_top (⊥ : Submodule ℂ (HilbertTensor H₁ H₂))
          (by exact isClosed_singleton) (fun x y => by
            rw [z2 y, Submodule.mem_bot, ← norm_eq_zero, norm_tensorVector, norm_zero, mul_zero])
          (U.symm e)
        rwa [Submodule.mem_bot] at this
      rw [this, map_zero]
    have := R.unit; rw [e0, norm_zero] at this; exact zero_ne_one this
  · -- it fixes the probability of `M ⊗ 1`
    intro Z hZ x y hx hy
    obtain ⟨m, pm, hm⟩ := (h1 Z).1 hZ
    have key : ∀ x : W.State, x.prob [Q₀] = 1 → (x.prob [Z] : ℂ) = ⟪ξ, m ξ⟫_ℂ := by
      intro x hx
      have fx : P (R.vec x) = R.vec x := by rw [← hQ₀]; exact (R.certain_iff x Q₀).1 hx
      -- `a m a = ⟪ξ, m ξ⟫ a`
      have ama : a * m * a = ⟪ξ, m ξ⟫_ℂ • a := by
        ext v
        show a (m (a v)) = ⟪ξ, m ξ⟫_ℂ • a v
        rw [ha v, map_smul, map_smul, ha (m ξ), smul_smul, smul_smul, mul_comm]
      have pzp : ∀ v, P (Qh Z (P v)) = ⟪ξ, m ξ⟫_ℂ • P v := by
        intro v
        obtain ⟨v, rfl⟩ := U.surjective v
        rw [hP, hm, hP, ← map_smul]
        congr 1
        have : (leftAmp a : HilbertTensor H₁ H₂ →L[ℂ] _) * leftAmp m * leftAmp a =
            ⟪ξ, m ξ⟫_ℂ • leftAmp a := by
          rw [leftAmp_mul, leftAmp_mul, ama]
          refine tensor_ext fun x y => ?_
          show leftAmp (⟪ξ, m ξ⟫_ℂ • a) (tensorVector x y) = ⟪ξ, m ξ⟫_ℂ • leftAmp a (tensorVector x y)
          rw [leftAmp_tensorVector, leftAmp_tensorVector, ← smul_tensorVector]; rfl
        exact congrArg (fun B : HilbertTensor H₁ H₂ →L[ℂ] _ => B v) this
      have e1 : (x.prob [Z] : ℂ) = ⟪R.vec x, Qh Z (R.vec x)⟫_ℂ := by
        rw [R.prob_vec]
        show ((‖Qh Z (R.vec x)‖ ^ 2 : ℝ) : ℂ) = _
        have : ⟪Qh Z (R.vec x), Qh Z (R.vec x)⟫_ℂ = ⟪R.vec x, Qh Z (R.vec x)⟫_ℂ := by
          rw [proj_symm (R.proj Z), proj_twice (R.proj Z)]
        rw [← this, inner_self_eq_norm_sq_to_K]; norm_cast
      rw [e1]
      have e2 : ⟪R.vec x, Qh Z (R.vec x)⟫_ℂ = ⟪R.vec x, P (Qh Z (P (R.vec x)))⟫_ℂ := by
        rw [← proj_symm pP, fx]
      rw [e2, pzp, fx, inner_smul_right, R.vec_self, mul_one]
    have := (key x hx).trans (key y hy).symm
    exact_mod_cast this

/-- **`Answers.two_systems`**: if there are no gaps, `H` is a tensor product, with the answers here on one factor and
    those elsewhere on the other, if and only if some answer here fixes all probabilities here. -/
theorem two_systems_iff (g : Gapless Qh) {here elsewhere : Set A} (S : W.Split here elsewhere) :
    IsTensor Qh here elsewhere ↔ W.FixesAll here :=
  ⟨R.fixes_of_tensor g, R.tensor_of_fixes g S⟩

end Rep

end ChainLaw.World
