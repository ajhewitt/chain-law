import Geometry.Proofs.Spaces.ModelStandard

/-!
# A model of finite dimension is determined by its lattice and its probabilities

If the propositions of two models of Axioms 2, 4 and 7 on spaces of finite dimension are isomorphic as
orthocomplemented lattices, with the same probabilities, then a linear isomorphism of the state spaces carries the
cone, the intensity, the propositions and the filters of the one to those of the other.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace ChainLaw

/-- the image of a point under an isomorphism -/
def ptMap {L : Type u} [Lattice L] [BoundedOrder L] {L' : Type v} [Lattice L'] [BoundedOrder L'] (e : L ≃o L') (x : Point L) : Point L' :=
  ⟨e x.1, (e.isAtom_iff x.1).2 x.2⟩

namespace Postulate

open StateSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}
variable {L' : Type v} [Lattice L'] [BoundedOrder L'] {O' : Ortho L'}

/-- **the same model with an isomorphic lattice of propositions** -/
def map (A : Postulate M O) (e : L ≃o L') (he : ∀ P, e (O.perp P) = O'.perp (e P)) : Postulate M O' where
  eff P := A.eff (e.symm P)
  range := by
    rw [← A.range]
    ext f
    exact ⟨fun ⟨P, hP⟩ => ⟨e.symm P, hP⟩, fun ⟨P, hP⟩ => ⟨e P, by rw [← hP]; exact congrArg A.eff (e.symm_apply_apply P)⟩⟩
  le_iff P Q := by rw [← A.le_iff, e.symm.le_iff_le]
  perp P := by
    have : e.symm (O'.perp P) = O.perp (e.symm P) := by rw [OrderIso.symm_apply_eq, he, e.apply_symm_apply]
    rw [this, A.perp]
  modular P Q hQ := by
    have h1 : ∀ P, e.symm (O'.perp P) = O.perp (e.symm P) := fun P => by rw [OrderIso.symm_apply_eq, he, e.apply_symm_apply]
    refine e.symm.injective ?_
    rw [map_inf, map_sup, h1]
    exact A.modular _ _ (by rw [← h1]; exact e.symm.monotone hQ)
  atomistic P Q h := by
    rw [← e.symm.le_iff_le]
    refine A.atomistic _ _ fun x hx => ?_
    have := h (ptMap e x) (by show e x.1 ≤ P; rw [← e.symm.le_iff_le, e.symm_apply_apply]; exact hx)
    have this : e x.1 ≤ Q := this
    rwa [← e.symm.le_iff_le, e.symm_apply_apply] at this
  strong P Q h1 h2 := by rw [← e.symm.le_iff_le]; exact A.strong _ _ h1 h2
  fil := A.fil
  S1 := A.S1
  S2 := A.S2
  Φ P := A.Φ (e.symm P)
  Φ_inj := A.Φ_inj.comp e.symm.injective
  Φ_range := by
    rw [← A.Φ_range]
    ext f
    exact ⟨fun ⟨P, hP⟩ => ⟨e.symm P, hP⟩, fun ⟨P, hP⟩ => ⟨e P, by rw [← hP]; exact congrArg A.Φ (e.symm_apply_apply P)⟩⟩
  Φ_eff P := A.Φ_eff (e.symm P)
  sub := subset_rfl
  weak_compact := effects_weak_compact
  convex := effects_convex
  rest _ _ _ h := h
  plane _ _ _ h _ := h

theorem map_st (A : Postulate M O) (e : L ≃o L') (he : ∀ P, e (O.perp P) = O'.perp (e P)) (x : Point L) : (A.map e he).st (ptMap e x) = A.st x := by
  have := ((A.map e he).st_iff (ptMap e x) (A.st_pure x)).1 (by
    show A.eff (e.symm (e x.1)) (A.st x) = 1
    rw [e.symm_apply_apply]; exact A.st_one x)
  exact this.symm

theorem map_p (A : Postulate M O) (e : L ≃o L') (he : ∀ P, e (O.perp P) = O'.perp (e P)) (x : Point L) (P : L) :
    (A.map e he).p (ptMap e x) (e P) = A.p x P := by
  unfold PostulateRest.p; rw [map_st]
  show A.eff (e.symm (e P)) _ = _
  rw [e.symm_apply_apply]

variable [FiniteDimensional ℝ W]
variable {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W'] {M' : StateSpace W'}

/-- the pure states span the space -/
theorem span_st (A : Postulate M O) (S : Submodule ℝ W) (hS : ∀ x, A.st x ∈ S) : S = ⊤ := by
  have d := A.H_of_finite.dense
  have cl : IsClosed (S : Set W) := S.closed_of_finiteDimensional
  refine eq_top_iff.2 fun w _ => ?_
  have h : closure (Submodule.span ℝ M.pure : Set W) ⊆ S := closure_minimal (Submodule.span_le.2 fun α hα => by
    obtain ⟨x, rfl⟩ := A.exists_st hα; exact hS x) cl
  exact h (by rw [d.closure_eq]; exact Set.mem_univ w)

/-- a linear map that sends pure states to pure states sends the cone to the cone -/
theorem cone_of_pure {f : W →ₗ[ℝ] W'} (h : ∀ α ∈ M.pure, f α ∈ M'.pure) {w : W} (hw : w ∈ M.cone) : f w ∈ M'.cone := by
  have cf : Continuous f := LinearMap.continuous_of_finiteDimensional f
  have cs : IsCompact M.states := states_compact
  have cl' : IsClosed M'.states := by
    have : M'.states = M'.cone ∩ {w | M'.e w = 1} := rfl
    rw [this]; exact M'.closed.inter (isClosed_eq M'.e.continuous continuous_const)
  have st : ∀ α ∈ M.states, f α ∈ M'.states := by
    have km := closure_convexHull_extremePoints cs states_convex
    intro α hα
    rw [← km] at hα
    have sub : closure (convexHull ℝ (M.states.extremePoints ℝ)) ⊆ f ⁻¹' M'.states :=
      closure_minimal (convexHull_min (fun β hβ => pure_state (h β hβ)) (states_convex.linear_preimage f)) (cl'.preimage cf)
    exact sub hα
  by_cases e0 : M.e w = 0
  · rw [eq_zero hw e0, map_zero]; exact zero_mem
  · have ep : 0 < M.e w := lt_of_le_of_ne (e_nonneg hw) (Ne.symm e0)
    have := (st ((M.e w)⁻¹ • w) ⟨M.smul_mem (inv_nonneg.2 ep.le) hw, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ e0]⟩).1
    have := M'.smul_mem ep.le this
    rwa [map_smul, smul_inv_smul₀ e0] at this

/-- **Two models of finite dimension with the same lattice and the same probabilities are isomorphic.** -/
theorem unique (A : Postulate M O) (A' : Postulate M' O') (e : L ≃o L') (hp : ∀ x P, A.p x P = A'.p (ptMap e x) (e P)) :
    ∃ Θ : W ≃ₗ[ℝ] W', (∀ w, w ∈ M.cone ↔ Θ w ∈ M'.cone) ∧ (∀ w, M.e w = M'.e (Θ w)) ∧ (∀ x, Θ (A.st x) = A'.st (ptMap e x)) ∧
      (∀ P w, A.eff P w = A'.eff (e P) (Θ w)) ∧ ∀ P w, Θ (A.Φ P w) = A'.Φ (e P) (Θ w) := by
  let R : W → W' → Prop := fun w w' => ∀ P, A.eff P w = A'.eff (e P) w'
  have uniq : ∀ {w : W} {v v' : W'}, R w v → R w v' → v = v' := by
    intro w v v' h h'
    refine sub_eq_zero.1 (A'.separates fun a => ?_)
    have h1 := h (e.symm a); have h2 := h' (e.symm a)
    rw [e.apply_symm_apply] at h1 h2
    rw [map_sub, ← h1, ← h2, sub_self]
  have ex : ∀ w, ∃ v, R w v := by
    let S : Submodule ℝ W :=
      { carrier := {w | ∃ v, R w v}
        add_mem' := fun {u v} ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨B + B', fun P => by rw [map_add, map_add, hB, hB']⟩
        zero_mem' := ⟨0, fun P => by rw [map_zero, map_zero]⟩
        smul_mem' := fun r w ⟨B, hB⟩ => ⟨r • B, fun P => by rw [map_smul, map_smul, hB]⟩ }
    have : S = ⊤ := A.span_st S fun x => ⟨A'.st (ptMap e x), fun P => hp x P⟩
    intro w
    have hw : w ∈ S := by rw [this]; exact Submodule.mem_top
    exact hw
  choose θ hθ using ex
  let Θ₀ : W →ₗ[ℝ] W' :=
    { toFun := θ
      map_add' := fun u v => uniq (hθ _) fun P => by rw [map_add, map_add, hθ u, hθ v]
      map_smul' := fun r w => uniq (hθ _) fun P => by rw [map_smul, RingHom.id_apply, map_smul, hθ w] }
  have θst : ∀ x, θ (A.st x) = A'.st (ptMap e x) := fun x => uniq (hθ _) fun P => hp x P
  have inj : Function.Injective Θ₀ := by
    refine (injective_iff_map_eq_zero Θ₀).2 fun w hw => A.separates fun a => ?_
    rw [hθ w a, show θ w = 0 from hw, map_zero]
  have surj : Function.Surjective Θ₀ := by
    refine LinearMap.range_eq_top.1 (A'.span_st _ fun y => ?_)
    refine ⟨A.st (ptMap e.symm y), ?_⟩
    show θ _ = _
    rw [θst]
    congr 1
    exact Subtype.ext (e.apply_symm_apply y.1)
  let Θ : W ≃ₗ[ℝ] W' := LinearEquiv.ofBijective Θ₀ ⟨inj, surj⟩
  have Θv : ∀ w, Θ w = θ w := fun _ => rfl
  refine ⟨Θ, fun w => ⟨fun hw => ?_, fun hw => ?_⟩, fun w => ?_, θst, fun P w => hθ w P, fun P w => ?_⟩
  · refine cone_of_pure (f := Θ.toLinearMap) (fun α hα => ?_) hw
    obtain ⟨x, rfl⟩ := A.exists_st hα
    show θ _ ∈ _
    rw [θst]; exact A'.st_pure _
  · have := cone_of_pure (M := M') (M' := M) (f := Θ.symm.toLinearMap) (fun α hα => ?_) hw
    · have this : Θ.symm (Θ w) ∈ M.cone := this
      rwa [LinearEquiv.symm_apply_apply] at this
    · obtain ⟨y, rfl⟩ := A'.exists_st hα
      have : Θ.symm (A'.st y) = A.st (ptMap e.symm y) := by
        rw [LinearEquiv.symm_apply_eq, Θv, θst]
        congr 1
        exact Subtype.ext (e.apply_symm_apply y.1).symm
      show Θ.symm _ ∈ _
      rw [this]; exact A.st_pure _
  · have := hθ w ⊤
    rw [A.eff_top, map_top, A'.eff_top] at this; exact this
  · -- the filters
    have : Θ₀ ∘ₗ A.Φ P = A'.Φ (e P) ∘ₗ Θ₀ := by
      have S : LinearMap.eqLocus (Θ₀ ∘ₗ A.Φ P) (A'.Φ (e P) ∘ₗ Θ₀) = ⊤ := A.span_st _ fun x => by
        show Θ₀ (A.Φ P (A.st x)) = A'.Φ (e P) (θ (A.st x))
        rw [θst]
        by_cases k : x.1 ≤ O.perp P
        · have k' : (ptMap e x).1 ≤ O'.perp (e P) := (A'.p_zero _ _).1 (by rw [← hp]; exact (A.p_zero x P).2 k)
          rw [A.Φ_zero k, map_zero, A'.Φ_zero k']
        · have k' : ¬ (ptMap e x).1 ≤ O'.perp (e P) := fun j => k ((A.p_zero x P).1 (by rw [hp]; exact (A'.p_zero _ _).2 j))
          obtain ⟨y, hy, h1, h2⟩ := A.proj k
          obtain ⟨y', hy', h1', h2'⟩ := A'.proj k'
          -- the two feet are the same, by the chain law at the foot
          have T := A.H_of_finite.transition
          have T' := A'.H_of_finite.transition
          have yP : y.1 ≤ P := by rw [hy]; exact inf_le_right
          have c1 := T.chain x P y.1 yP k y hy
          have c2 := T'.chain (ptMap e x) (e P) (e y.1) (e.monotone yP) k' y' hy'
          rw [(T.one_iff y y.1).2 le_rfl, mul_one] at c1
          rw [← hp, ← hp, c1] at c2
          have p0 : A.p x P ≠ 0 := fun j => k ((A.p_zero x P).1 j)
          have c3 : A'.p y' (e y.1) = 1 := mul_left_cancel₀ p0 (by rw [← c2, mul_one])
          have c4 : y' = ptMap e y := point_le ((T'.one_iff y' (ptMap e y).1).1 c3)
          rw [h2, h2', map_smul, c4]
          show A.eff P (A.st x) • θ (A.st y) = A'.eff (e P) (A'.st (ptMap e x)) • _
          rw [θst]
          congr 1
          exact hp x P
      exact LinearMap.eqLocus_eq_top.1 S
    exact congrArg (fun f : W →ₗ[ℝ] W' => f w) this

end Postulate

end ChainLaw
