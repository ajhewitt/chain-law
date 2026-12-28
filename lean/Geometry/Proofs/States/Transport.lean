import Geometry.Proofs.Spaces.ModelFaces

/-!
# Isomorphic state spaces

A linear isomorphism that keeps the cone and the intensity carries the postulate from one state space to the other.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

universe u w

namespace StateSpace

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {W' : Type w} [NormedAddCommGroup W'] [NormedSpace ℝ W']

/-- **an isomorphism of state spaces** -/
structure IsIso (M : StateSpace W) (M' : StateSpace W') (Ψ : W ≃L[ℝ] W') : Prop where
  cone : ∀ w, w ∈ M.cone ↔ Ψ w ∈ M'.cone
  e : ∀ w, M.e w = M'.e (Ψ w)

variable {M : StateSpace W} {M' : StateSpace W'} {Ψ : W ≃L[ℝ] W'}

/-- a map on the one space, as a map on the other -/
def pull (Ψ : W ≃L[ℝ] W') (φ : W' →ₗ[ℝ] W') : W →ₗ[ℝ] W := Ψ.symm.toLinearMap ∘ₗ φ ∘ₗ Ψ.toLinearMap

theorem pull_apply (φ : W' →ₗ[ℝ] W') (w : W) : pull Ψ φ w = Ψ.symm (φ (Ψ w)) := rfl

theorem apply_pull (φ : W' →ₗ[ℝ] W') (w : W) : Ψ (pull Ψ φ w) = φ (Ψ w) := Ψ.apply_symm_apply _

theorem pull_inj {φ ψ : W' →ₗ[ℝ] W'} (h : pull Ψ φ = pull Ψ ψ) : φ = ψ := LinearMap.ext fun w => by
  have := congrArg Ψ (LinearMap.congr_fun h (Ψ.symm w))
  rwa [apply_pull, apply_pull, Ψ.apply_symm_apply] at this

theorem pull_symm (φ : W →ₗ[ℝ] W) : pull Ψ (pull Ψ.symm φ) = φ := LinearMap.ext fun w => by
  rw [pull_apply, pull_apply, Ψ.symm_symm, Ψ.symm_apply_apply, Ψ.symm_apply_apply]

namespace IsIso

theorem symm (h : IsIso M M' Ψ) : IsIso M' M Ψ.symm where
  cone w := by rw [h.cone, Ψ.apply_symm_apply]
  e w := by rw [h.e, Ψ.apply_symm_apply]

variable (h : IsIso M M' Ψ)
include h

theorem states {α : W} : α ∈ M.states ↔ Ψ α ∈ M'.states := by
  show α ∈ M.cone ∧ M.e α = 1 ↔ Ψ α ∈ M'.cone ∧ M'.e (Ψ α) = 1
  rw [h.cone, h.e]

theorem pure {α : W} : α ∈ M.pure ↔ Ψ α ∈ M'.pure := by
  have im : Ψ '' M.states = M'.states := by
    ext β
    constructor
    · rintro ⟨α, hα, rfl⟩; exact h.states.1 hα
    · intro hβ; exact ⟨Ψ.symm β, h.states.2 (by rwa [Ψ.apply_symm_apply]), Ψ.apply_symm_apply β⟩
  have := image_extremePoints (𝕜 := ℝ) Ψ M.states
  rw [im] at this
  show α ∈ M.states.extremePoints ℝ ↔ Ψ α ∈ M'.states.extremePoints ℝ
  rw [← this]
  exact ⟨fun k => ⟨α, k, rfl⟩, fun ⟨β, k, e⟩ => Ψ.injective e ▸ k⟩

theorem effects {f : W' →L[ℝ] ℝ} : f ∈ M'.effects ↔ f.comp (Ψ : W →L[ℝ] W') ∈ M.effects := by
  constructor
  · intro k w hw
    have := k _ ((h.cone w).1 hw)
    rw [← h.e] at this; exact this
  · intro k w hw
    have := k (Ψ.symm w) ((h.symm.cone w).1 hw)
    rw [h.e, Ψ.apply_symm_apply] at this
    change 0 ≤ f (Ψ (Ψ.symm w)) ∧ f (Ψ (Ψ.symm w)) ≤ _ at this
    rwa [Ψ.apply_symm_apply] at this

omit h in
theorem comp_symm (f : W →L[ℝ] ℝ) : (f.comp (Ψ.symm : W' →L[ℝ] W)).comp (Ψ : W →L[ℝ] W') = f :=
  ContinuousLinearMap.ext fun w => by show f (Ψ.symm (Ψ w)) = f w; rw [Ψ.symm_apply_apply]

theorem extreme {f : W' →L[ℝ] ℝ} : f ∈ M'.effects.extremePoints ℝ ↔ f.comp (Ψ : W →L[ℝ] W') ∈ M.effects.extremePoints ℝ := by
  have key : ∀ {W₁ W₂ : Type w} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂] [NormedSpace ℝ W₂]
      {M₁ : StateSpace W₁} {M₂ : StateSpace W₂} {Ξ : W₁ ≃L[ℝ] W₂}, IsIso M₁ M₂ Ξ → ∀ {f : W₂ →L[ℝ] ℝ},
      f.comp (Ξ : W₁ →L[ℝ] W₂) ∈ M₁.effects.extremePoints ℝ → f ∈ M₂.effects.extremePoints ℝ := by
    intro W₁ W₂ _ _ _ _ M₁ M₂ Ξ h f k
    refine mem_extremePoints_iff_left.2 ⟨h.effects.2 k.1, fun g₁ h₁ g₂ h₂ ⟨a, b, ha, hb, ab, e⟩ => ?_⟩
    have := (mem_extremePoints_iff_left.1 k).2 (g₁.comp (Ξ : W₁ →L[ℝ] W₂)) (h.effects.1 h₁) (g₂.comp (Ξ : W₁ →L[ℝ] W₂)) (h.effects.1 h₂)
      ⟨a, b, ha, hb, ab, by rw [← e]; rfl⟩
    refine ContinuousLinearMap.ext fun w => ?_
    have := DFunLike.congr_fun this (Ξ.symm w)
    change g₁ (Ξ (Ξ.symm w)) = f (Ξ (Ξ.symm w)) at this
    rwa [Ξ.apply_symm_apply] at this
  refine ⟨fun k => key h.symm ?_, key h⟩
  have := comp_symm (Ψ := Ψ.symm) f
  rw [Ψ.symm_symm] at this
  rwa [this]

theorem props {f : W' →L[ℝ] ℝ} : f ∈ M'.props ↔ f.comp (Ψ : W →L[ℝ] W') ∈ M.props := by
  have zero : f = 0 ↔ f.comp (Ψ : W →L[ℝ] W') = 0 := by
    constructor
    · rintro rfl; rfl
    · intro k
      refine ContinuousLinearMap.ext fun w => ?_
      have := DFunLike.congr_fun k (Ψ.symm w)
      change f (Ψ (Ψ.symm w)) = 0 at this
      rwa [Ψ.apply_symm_apply] at this
  refine or_congr zero (and_congr h.extreme ⟨fun ⟨α, hα, k⟩ => ?_, fun ⟨α, hα, k⟩ => ⟨Ψ α, h.pure.1 hα, k⟩⟩)
  exact ⟨Ψ.symm α, h.symm.pure.1 hα, by show f (Ψ (Ψ.symm α)) = 1; rwa [Ψ.apply_symm_apply]⟩

theorem filter {fil : W' → (W' →ₗ[ℝ] W')} {φ : W' →ₗ[ℝ] W'} (k : M'.IsFilter fil φ) :
    M.IsFilter (fun α => pull Ψ (fil (Ψ α))) (pull Ψ φ) where
  pos w hw := by rw [h.cone, apply_pull]; exact k.pos _ ((h.cone w).1 hw)
  le w hw := by rw [h.e, apply_pull, h.e]; exact k.le _ ((h.cone w).1 hw)
  P1 α hα := by
    obtain ⟨r, hr, β, hβ, e⟩ := k.P1 _ (h.pure.1 hα)
    exact ⟨r, hr, Ψ.symm β, h.symm.pure.1 hβ, by rw [pull_apply, e, map_smul]⟩
  F1 α hα e := by
    rw [h.e, apply_pull] at e
    rw [pull_apply, k.F1 _ (h.pure.1 hα) e, Ψ.symm_apply_apply]
  F2 α hα := by
    rw [h.e, h.e, apply_pull, apply_pull]; exact k.F2 _ (h.pure.1 hα)
  I1 α hα ne := by
    have ne' : φ (Ψ α) ≠ 0 := fun z => ne (by rw [pull_apply, z, map_zero])
    have := k.I1 _ (h.pure.1 hα) ne'
    rw [h.e, apply_pull, h.e, apply_pull, map_smul, apply_pull]
    exact this

end IsIso

end StateSpace

open StateSpace

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {W' : Type w} [NormedAddCommGroup W'] [NormedSpace ℝ W']
variable {M : StateSpace W} {M' : StateSpace W'} {Ψ : W ≃L[ℝ] W'} {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}

/-- **The postulate, carried to an isomorphic state space** -/
def Postulate.transport (A : Postulate M' O) (h : IsIso M M' Ψ) : Postulate M O := PostulateBase.all
  { eff := fun a => (A.eff a).comp (Ψ : W →L[ℝ] W')
    range := by
      ext f
      constructor
      · rintro ⟨a, rfl⟩
        exact h.props.1 (by show A.eff a ∈ M'.propsOf M'.effects; rw [← A.range]; exact ⟨a, rfl⟩)
      · intro hf
        have : f.comp (Ψ.symm : W' →L[ℝ] W) ∈ M'.propsOf M'.effects := h.props.2 (by rw [IsIso.comp_symm (Ψ := Ψ) f]; exact hf)
        rw [← A.range] at this
        obtain ⟨a, ha⟩ := this
        exact ⟨a, by show (A.eff a).comp (Ψ : W →L[ℝ] W') = f; rw [ha, IsIso.comp_symm]⟩
    le_iff := fun a b => by
      rw [A.le_iff]
      refine ⟨fun k w hw => k _ ((h.cone w).1 hw), fun k w hw => ?_⟩
      have := k (Ψ.symm w) ((h.symm.cone w).1 hw)
      change A.eff a (Ψ (Ψ.symm w)) ≤ A.eff b (Ψ (Ψ.symm w)) at this
      rwa [Ψ.apply_symm_apply] at this
    perp := fun a => ContinuousLinearMap.ext fun w => by
      show A.eff (O.perp a) (Ψ w) = M.e w - A.eff a (Ψ w)
      rw [A.perp, h.e]; rfl
    modular := A.modular
    atomistic := A.atomistic
    strong := fun a b ⟨α, hα, k⟩ i => A.strong a b ⟨Ψ α, h.pure.1 hα, k⟩ fun β hβ kβ => by
      have := i (Ψ.symm β) (h.symm.pure.1 hβ) (by show A.eff a (Ψ (Ψ.symm β)) = 1; rwa [Ψ.apply_symm_apply])
      change A.eff b (Ψ (Ψ.symm β)) = 1 at this
      rwa [Ψ.apply_symm_apply] at this
    fil := fun α => pull Ψ (A.fil (Ψ α))
    S1 := fun α hα => by
      obtain ⟨k1, k2⟩ := A.S1 _ (h.pure.1 hα)
      refine ⟨h.filter k1, fun β hβ => ?_⟩
      rw [h.e, apply_pull, k2 _ (h.pure.1 hβ)]
      exact Ψ.injective.eq_iff
    S2 := fun φ hφ => by
      have := h.symm.filter hφ
      simp only [pull_symm, Ψ.symm_symm, Ψ.apply_symm_apply] at this
      have e : (fun α => pull Ψ.symm (pull Ψ (A.fil α))) = A.fil := funext fun α => by
        have := pull_symm (Ψ := Ψ.symm) (A.fil α)
        rwa [Ψ.symm_symm] at this
      rw [e] at this
      obtain ⟨φ', k, w'⟩ := A.S2 _ this
      refine ⟨pull Ψ φ', h.filter k, fun w => ?_⟩
      rw [h.e, apply_pull, w', h.e w, h.e (φ w), pull_apply, Ψ.symm_symm, Ψ.symm_apply_apply]
    Φ := fun a => pull Ψ (A.Φ a)
    Φ_inj := fun a b k => A.Φ_inj (pull_inj k)
    Φ_range := by
      ext φ
      constructor
      · rintro ⟨a, rfl⟩
        exact h.filter (by have : A.Φ a ∈ Set.range A.Φ := ⟨a, rfl⟩; rw [A.Φ_range] at this; exact this)
      · intro hφ
        have := h.symm.filter hφ
        have e : (fun α => pull Ψ.symm (pull Ψ (A.fil (Ψ (Ψ.symm α))))) = A.fil := funext fun α => by
          have := pull_symm (Ψ := Ψ.symm) (A.fil α)
          rw [Ψ.symm_symm] at this
          rw [Ψ.apply_symm_apply, this]
        rw [e] at this
        have r : pull Ψ.symm φ ∈ Set.range A.Φ := by rw [A.Φ_range]; exact this
        obtain ⟨a, ha⟩ := r
        exact ⟨a, by show pull Ψ (A.Φ a) = φ; rw [ha, pull_symm]⟩
    Φ_eff := fun a α hα => by
      show A.eff a (Ψ α) = M.e (pull Ψ (A.Φ a) α)
      rw [h.e, apply_pull]; exact A.Φ_eff a _ (h.pure.1 hα)
    sub := subset_rfl
    weak_compact := effects_weak_compact
    convex := effects_convex }

theorem Postulate.transport_eff (A : Postulate M' O) (h : IsIso M M' Ψ) (a : L) (w : W) : (A.transport h).eff a w = A.eff a (Ψ w) := rfl

theorem Postulate.transport_Φ (A : Postulate M' O) (h : IsIso M M' Ψ) (a : L) (w : W) :
    (A.transport h).Φ a w = Ψ.symm (A.Φ a (Ψ w)) := rfl

end ChainLaw
