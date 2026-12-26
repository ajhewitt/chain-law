import Geometry.Proofs.Spaces.ModelPlane

/-!
# What holds without the compactness of the faces

`Geometry.effects_are_determined` and `Geometry.maximum_on_a_face`, and the condition (H) in finite dimension.
-/

set_option autoImplicit false

namespace ChainLaw

namespace Postulate

open StateSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L]
variable {O : Ortho L} (A : Postulate M O)

/-- continuous linear maps that agree on the cone are equal -/
theorem ext_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : W →L[ℝ] E} (h : ∀ w ∈ M.cone, f w = 0) : f = 0 := by
  ext w
  obtain ⟨a, ha, b, hb, rfl, -⟩ := M.norm_lt (w := w) (r := ‖w‖ + 1) (by linarith)
  rw [map_sub, h a ha, h b hb]; simp

theorem wclosed_single (f : W →L[ℝ] ℝ) : WClosed ({f} : Set (W →L[ℝ] ℝ)) := by
  have e : ({f} : Set (W →L[ℝ] ℝ)) = {g | ∀ w ∈ Set.univ, g w = f w} := by
    ext g
    constructor
    · rintro rfl w _; rfl
    · intro k; exact ContinuousLinearMap.ext fun w => k w (Set.mem_univ w)
  rw [e]; exact wclosed_eq Set.univ f

end Postulate

namespace PostulateRest

open StateSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L]
variable {O : Ortho L} {E : Set (W →L[ℝ] ℝ)} (A : PostulateRest M O E)

/-- an element of `E` that is `1` at the pure states where `a ≠ 0` is `1`, and `0` at those where `a^⊥` is `1`,
    is `a` -/
theorem unique_of_ne {a : L} {f : W →L[ℝ] ℝ} (a0 : a ≠ ⊥) (hf : f ∈ E) (h1 : ∀ α ∈ M.pure, A.eff a α = 1 → f α = 1)
    (h0 : ∀ α ∈ M.pure, A.eff (O.perp a) α = 1 → f α = 0) : f = A.eff a := by
  let U : Set W := {α | α ∈ M.pure ∧ A.eff (O.perp a) α = 1}
  let V : Set W := {α | α ∈ M.pure ∧ A.eff a α = 1}
  have Us : U ⊆ M.states := fun α hα => pure_state hα.1
  have Vs : V ⊆ M.states := fun α hα => pure_state hα.1
  have ext : (cut E U V).extremePoints ℝ ⊆ {A.eff a} := by
    intro g hg
    obtain ⟨β, hβ, e1⟩ := A.exists_one a0
    obtain ⟨c, rfl⟩ := A.exists_prop (cut_extreme A.sub Us Vs hg) ⟨β, hβ, hg.1.2.2 β ⟨hβ, e1⟩⟩
    have k1 : a ≤ c := A.strong _ _ ⟨β, hβ, e1⟩ fun α hα h => hg.1.2.2 α ⟨hα, h⟩
    have k2 : O.perp a ≤ O.perp c := A.atomistic _ _ fun x hx =>
      (A.p_zero x c).1 (hg.1.2.1 _ ⟨A.st_pure x, (A.p_one x _).2 hx⟩)
    have k3 : c ≤ a := by have := O.anti k2; rwa [O.invol, O.invol] at this
    rw [le_antisymm k3 k1]; exact Set.mem_singleton _
  have mem : f ∈ cut E U V := ⟨hf, fun α hα => h0 α hα.1 hα.2, fun α hα => h1 α hα.1 hα.2⟩
  exact subset_of_extreme ((cut_sub U V).trans A.sub) (cut_closed A.wclosed U V) (cut_convex A.convex U V) (Postulate.wclosed_single _) (convex_singleton _) ext mem

end PostulateRest

namespace Postulate

open StateSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L]
variable {O : Ortho L} (A : Postulate M O)

/-- **`Geometry.effects_are_determined`**: an effect that is `1` at the pure states where `a` is `1`, and `0` at
    those where `a^⊥` is `1`, is `a`. -/
theorem effect_unique {a : L} {f : W →L[ℝ] ℝ} (hf : f ∈ M.effects) (h1 : ∀ α ∈ M.pure, A.eff a α = 1 → f α = 1)
    (h0 : ∀ α ∈ M.pure, A.eff (O.perp a) α = 1 → f α = 0) : f = A.eff a := by
  by_cases a0 : a = ⊥
  · have e : O.perp a = ⊤ := by rw [a0, ← PostulateRest.perp_top, O.invol]
    by_cases ne : O.perp a = ⊥
    · -- then the intensity is zero, and so is everything
      have z : M.e = 0 := by rw [← A.eff_top, ← e, ne, A.eff_bot]
      rw [a0, A.eff_bot]
      refine ext_cone (M := M) fun w hw => ?_
      have := hf w hw
      rw [z] at this
      exact le_antisymm this.2 this.1
    · have := A.unique_of_ne ne (compl_effect hf) (fun α hα h => by show M.e α - f α = 1; rw [h0 α hα h, pure_e hα, sub_zero])
        (fun α hα h => by rw [O.invol] at h; show M.e α - f α = 0; rw [h1 α hα h, pure_e hα, sub_self])
      rw [A.perp] at this
      have : f = M.e - (M.e - f) := by abel
      rw [this, ‹M.e - f = _›]; abel
  · exact A.unique_of_ne a0 hf h1 h0

include A in
/-- **no nonzero effect vanishes at all pure states** -/
theorem effect_zero {f : W →L[ℝ] ℝ} (hf : f ∈ M.effects) (h : ∀ α ∈ M.pure, f α = 0) : f = 0 := by
  have := A.effect_unique (a := ⊥) hf (fun α _ h => by rw [A.eff_bot] at h; exact absurd h zero_ne_one) fun α hα _ => h α hα
  rw [this, A.eff_bot]

include A in
/-- **the state space has no direct summand without pure states**: a positive map with a positive complement
    that vanishes at the pure states is zero -/
theorem no_summand {Q : W →L[ℝ] W} (h1 : ∀ w ∈ M.cone, Q w ∈ M.cone) (h2 : ∀ w ∈ M.cone, w - Q w ∈ M.cone) (h : ∀ α ∈ M.pure, Q α = 0) : Q = 0 := by
  have ef : M.e.comp Q ∈ M.effects := fun w hw => ⟨e_nonneg (h1 w hw), by
    have := e_nonneg (h2 w hw); rw [map_sub] at this; show M.e (Q w) ≤ M.e w; linarith⟩
  have z := A.effect_zero ef fun α hα => by show M.e (Q α) = 0; rw [h α hα, map_zero]
  refine ext_cone (M := M) fun w hw => ?_
  exact eq_zero (h1 w hw) (congrArg (fun f : W →L[ℝ] ℝ => f w) z)

/-- **`Geometry.maximum_on_a_face`**: if the pure states span a dense subspace, a continuous linear functional
    on the closed span of the face of a plane that attains its maximum on the face at two pure states is
    constant on the face.  -/
theorem constant_of_two (d : Dense (Submodule.span ℝ M.pure : Set W)) {T : L} (hT : IsHeightTwo T) {v w : Point L} (hv : v.1 ≤ T) (hw : w.1 ≤ T)
    (vw : v ≠ w) (g : A.spanFace T →L[ℝ] ℝ) {m : ℝ} (hm : ∀ α : A.spanFace T, (α : W) ∈ A.face T → g α ≤ m)
    (h1 : ∀ α : A.spanFace T, (α : W) = A.st v → g α = m) (h2 : ∀ α : A.spanFace T, (α : W) = A.st w → g α = m)
    (α : A.spanFace T) (hα : (α : W) ∈ A.face T) (π_id : A.π T α = α) : g α = m := by
  let π' : W →L[ℝ] A.spanFace T := (A.π T).codRestrict _ (A.π_span d)
  let F : W →L[ℝ] ℝ := g.comp π'
  have Fv : ∀ v, F v = g ⟨A.π T v, A.π_span d v⟩ := fun _ => rfl
  have FF : ∀ v, F (A.π T v) = F v := fun v => by
    rw [Fv, Fv]; congr 1; exact Subtype.ext (A.π_π T d v)
  -- `m T - F` is nonnegative on the cone, and bounded
  have up : ∀ v ∈ M.cone, F v ≤ m * A.eff T v := by
    intro v hv
    have hv' := A.π_cone T hv
    by_cases e0 : M.e (A.π T v) = 0
    · have z := eq_zero hv' e0
      have : (⟨A.π T v, A.π_span d v⟩ : A.spanFace T) = 0 := Subtype.ext z
      rw [Fv, this, map_zero, ← A.e_π T d, e0, mul_zero]
    have ep : 0 < M.e (A.π T v) := lt_of_le_of_ne (e_nonneg hv') (Ne.symm e0)
    have mem : (M.e (A.π T v))⁻¹ • A.π T v ∈ A.face T := by
      refine ⟨⟨M.smul_mem (inv_nonneg.2 ep.le) hv', by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ e0]⟩, ?_⟩
      rw [map_smul, smul_eq_mul, A.T_π T d, ← A.e_π T d, inv_mul_cancel₀ e0]
    have := hm ((M.e (A.π T v))⁻¹ • ⟨A.π T v, A.π_span d v⟩) mem
    rw [map_smul, smul_eq_mul, ← Fv, inv_mul_le_iff₀ ep] at this
    rw [← A.e_π T d, mul_comm]; exact this
  -- a number `r` with `F ≥ (m - r) e`
  set r := ‖F‖ + |m| + 1 with hr
  have r0 : 0 < r := by have := norm_nonneg F; have := abs_nonneg m; linarith
  have low : ∀ v ∈ M.cone, (m - r) * A.eff T v ≤ F v := by
    intro v hv
    have hv' := A.π_cone T hv
    have b1 := F.le_opNorm (A.π T v)
    have b2 := norm_le_e hv'
    rw [FF, Real.norm_eq_abs] at b1
    have b3 := neg_abs_le (F v)
    have b4 := le_abs_self m
    have b5 := e_nonneg hv'
    rw [← A.e_π T d]
    have b6 := norm_nonneg F
    nlinarith
  let f : W →L[ℝ] ℝ := A.eff T - r⁻¹ • (m • A.eff T - F)
  have fv : ∀ v, f v = A.eff T v - r⁻¹ * (m * A.eff T v - F v) := fun _ => rfl
  have mem : f ∈ A.planeEffects T := by
    refine ⟨fun v hv => ?_, fun v => ?_⟩
    · have h1 := up v hv; have h2 := low v hv; have h3 := (A.eff_effect T v hv)
      have h4 : 0 ≤ r⁻¹ * (m * A.eff T v - F v) := mul_nonneg (inv_nonneg.2 r0.le) (by linarith)
      have h5 : r⁻¹ * (m * A.eff T v - F v) ≤ A.eff T v := by rw [inv_mul_le_iff₀ r0]; linarith
      rw [fv]; constructor <;> linarith [h3.2]
    · rw [fv, fv, FF, A.T_π T d]
  have val : ∀ {x : Point L}, x.1 ≤ T → F (A.st x) = m → f (A.st x) = 1 := by
    intro x hx e
    have t : A.eff T (A.st x) = 1 := (A.p_one x T).2 hx
    rw [fv, t, e]; ring
  have Fst : ∀ {x : Point L}, x.1 ≤ T → (∀ α : A.spanFace T, (α : W) = A.st x → g α = m) → F (A.st x) = m := fun {x} hx h => by
    rw [Fv]; exact h _ (A.π_of_le T hx)
  -- the effects of the plane that are one at both
  let Q : Set (W →L[ℝ] ℝ) := A.planeEffects T ∩ {f | ∀ u ∈ ({A.st v, A.st w} : Set W), f u = (fun _ => (1 : ℝ)) u}
  have mQ : ∀ {f : W →L[ℝ] ℝ}, f ∈ Q ↔ f ∈ A.planeEffects T ∧ f (A.st v) = 1 ∧ f (A.st w) = 1 := by
    intro f
    refine and_congr_right fun _ => ⟨fun h => ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩, fun h => ?_⟩
    rintro u (rfl | rfl)
    · exact h.1
    · exact h.2
  have clQ : WClosed Q := (A.planeEffects_closed T).inter (wclosed_eq _ _)
  have cvQ : Convex ℝ Q := by
    intro f hf g hg a b ha hb ab
    rw [mQ] at hf hg ⊢
    refine ⟨A.planeEffects_convex T hf.1 hg.1 ha hb ab, ?_, ?_⟩
    · show a * f _ + b * g _ = 1; rw [hf.2.1, hg.2.1]; linarith
    · show a * f _ + b * g _ = 1; rw [hf.2.2, hg.2.2]; linarith
  have ext : Q.extremePoints ℝ ⊆ {A.eff T} := by
    intro h hh
    have hQ := mQ.1 hh.1
    have ex : h ∈ (A.planeEffects T).extremePoints ℝ := by
      refine ⟨hQ.1, fun g₁ h₁ g₂ h₂ hs => ?_⟩
      obtain ⟨a, b, a0, b0, ab, e⟩ := hs
      have ev : ∀ u, a * g₁ u + b * g₂ u = h u := fun u => congrArg (fun f : W →L[ℝ] ℝ => f u) e
      have q1 := ev (A.st v); have q2 := ev (A.st w)
      rw [hQ.2.1] at q1; rw [hQ.2.2] at q2
      have p1 := (effect_state h₁.1 (pure_state (A.st_pure v))).2; have p2 := (effect_state h₂.1 (pure_state (A.st_pure v))).2
      have p3 := (effect_state h₁.1 (pure_state (A.st_pure w))).2; have p4 := (effect_state h₂.1 (pure_state (A.st_pure w))).2
      exact hh.2 (mQ.2 ⟨h₁, by nlinarith, by nlinarith⟩) (mQ.2 ⟨h₂, by nlinarith, by nlinarith⟩) ⟨a, b, a0, b0, ab, e⟩
    obtain ⟨R, vR, hR⟩ := A.lift T d hT ex hv hQ.2.1
    have wR : w.1 ≤ R := by
      rw [← A.p_one]
      have := hR (A.st w)
      rw [A.π_of_le T hw, hQ.2.2] at this; exact this.symm
    -- so `T ≤ R`
    have TR : T ≤ R := by
      obtain ⟨u, hu, c⟩ := hT
      obtain ⟨v', -, e⟩ := A.plane_split ⟨u, hu, c⟩ hv
      have nw : ¬ w.1 ≤ v.1 := fun k => vw (Subtype.ext ((v.2.le_iff.1 k).resolve_left w.2.1)).symm
      have cv : v.1 ⋖ T := by
        rw [e]
        refine A.covering fun k => ?_
        have : T = v.1 := by rw [e]; exact sup_eq_left.2 k
        exact nw (by rw [← this]; exact hw)
      have := (cv.eq_or_eq le_sup_left (sup_le hv hw)).resolve_left fun k => nw (by rw [← k]; exact le_sup_right)
      rw [← this]; exact sup_le vR wR
    refine ContinuousLinearMap.ext fun u => ?_
    rw [hR u, ← A.T_π T d]
    exact A.ext_plane T d (fun x hx => ((A.p_one x R).2 (hx.trans TR)).trans ((A.p_one x T).2 hx).symm) u
  have fT : f = A.eff T := subset_of_extreme (fun f hf => hf.1.1) clQ cvQ (wclosed_single _) (convex_singleton _) ext
    (mQ.2 ⟨mem, val hv (Fst hv h1), val hw (Fst hw h2)⟩)
  have e := congrArg (fun f : W →L[ℝ] ℝ => f (α : W)) fT
  have e : f (α : W) = A.eff T (α : W) := e
  rw [fv, hα.2, mul_one] at e
  have : r⁻¹ * (m - F α) = 0 := by linarith
  have Fα : F α = g α := by rw [Fv]; congr 1; exact Subtype.ext π_id
  rcases mul_eq_zero.1 this with z | z
  · exact absurd z (inv_ne_zero r0.ne')
  · rw [← Fα]; linarith

/-! ### Finite dimension -/

theorem states_closed : IsClosed M.states := M.closed.inter (isClosed_eq M.e.continuous continuous_const)

theorem states_compact [FiniteDimensional ℝ W] : IsCompact M.states := by
  have : ProperSpace W := FiniteDimensional.proper ℝ W
  refine (isCompact_closedBall (0 : W) 1).of_isClosed_subset states_closed fun α hα => ?_
  rw [mem_closedBall_zero_iff, ← hα.2]; exact norm_le_e hα.1

theorem states_convex : Convex ℝ M.states := by
  intro s hs t ht a b ha hb ab
  refine ⟨M.add_mem (M.smul_mem ha hs.1) (M.smul_mem hb ht.1), ?_⟩
  rw [map_add, map_smul, map_smul, hs.2, ht.2]; show a * 1 + b * 1 = 1; linarith

/-- a subspace that is closed and contains the pure states of a compact set of states is everything -/
theorem dense_of_finite [FiniteDimensional ℝ W] : Dense (Submodule.span ℝ M.pure : Set W) := by
  have cl : IsClosed (Submodule.span ℝ M.pure : Set W) := Submodule.closed_of_finiteDimensional _
  have km : closure (convexHull ℝ M.pure) = M.states := closure_convexHull_extremePoints states_compact states_convex
  have st : M.states ⊆ (Submodule.span ℝ M.pure : Set W) := by
    rw [← km]
    exact closure_minimal (convexHull_min Submodule.subset_span (Submodule.convex _)) cl
  have co : M.cone ⊆ (Submodule.span ℝ M.pure : Set W) := by
    intro w hw
    by_cases h0 : M.e w = 0
    · rw [eq_zero hw h0]; exact Submodule.zero_mem _
    have := st (show (M.e w)⁻¹ • w ∈ M.states from ⟨M.smul_mem (inv_nonneg.2 (e_nonneg hw)) hw, by
      rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h0]⟩)
    have k := (Submodule.span ℝ M.pure).smul_mem (M.e w) this
    rwa [smul_inv_smul₀ h0] at k
  intro w
  refine subset_closure ?_
  obtain ⟨a, ha, b, hb, rfl, -⟩ := M.norm_lt (w := w) (r := ‖w‖ + 1) (by linarith)
  exact Submodule.sub_mem _ (co ha) (co hb)

/-- **(H) holds in finite dimension.** -/
theorem H_of_finite [FiniteDimensional ℝ W] : A.H where
  dense := dense_of_finite
  compact T _ := by
    have c : IsCompact (A.face T) := states_compact.inter_right (isClosed_eq (A.eff T).continuous continuous_const)
    exact c.image (toWeakSpaceCLM ℝ W).continuous

end Postulate

end ChainLaw
