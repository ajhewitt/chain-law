import Geometry.Proofs.Spaces.ModelEffects
import Shared.Grade.Split

/-!
# What a filter needs for the chain law

Let `φ` be an operation with the intensity of the proposition `a`, and let it leave every pure state as it is in which `a` is
certain (F1).  Then `b ∘ φ = b` for all propositions `b ≤ a` (`compose`).  The purity (P1), the condition (F2) and the
ideality (I1) are not used.  With (P1) it follows that `φ` takes the state of `x` to a multiple of the state of the foot of
`x`, and that the chain law, (F2) and (I1) hold (`foot_of_pure`, `second`, `ideal`).
-/

set_option autoImplicit false

namespace ChainLaw.Postulate

open StateSpace PostulateRest

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L]
variable {O : Ortho L} (A : Postulate M O)

/-- an effect that is one wherever `b` is certain is at least `b` -/
theorem ge_of_one {b : L} (b0 : b ≠ ⊥) {f : W →L[ℝ] ℝ} (hf : f ∈ M.effects) (h1 : ∀ α ∈ M.pure, A.eff b α = 1 → f α = 1) :
    ∀ w ∈ M.cone, A.eff b w ≤ f w := by
  let V : Set W := {α | α ∈ M.pure ∧ A.eff b α = 1}
  have Vs : V ⊆ M.states := fun α hα => pure_state hα.1
  let T : Set (W →L[ℝ] ℝ) := {g | ∀ w ∈ M.cone, A.eff b w ≤ g w}
  have cl : WClosed T := by
    have : (WeakDual.toStrongDual ⁻¹' T : Set (WeakDual ℝ W)) = ⋂ w ∈ M.cone, {g | A.eff b w ≤ g w} := by
      ext g; rw [Set.mem_iInter₂]; rfl
    rw [WClosed, this]
    exact isClosed_biInter fun w _ => isClosed_le continuous_const (WeakDual.eval_continuous w)
  have cv : Convex ℝ T := by
    intro f hf g hg r s hr hs hrs w hw
    show A.eff b w ≤ r * f w + s * g w
    have h1 := mul_le_mul_of_nonneg_left (hf w hw) hr
    have h2 := mul_le_mul_of_nonneg_left (hg w hw) hs
    have h3 : A.eff b w = r * A.eff b w + s * A.eff b w := by rw [← add_mul, hrs, one_mul]
    linarith
  have ext : (cut M.effects ∅ V).extremePoints ℝ ⊆ T := by
    intro g hg
    obtain ⟨β, hβ, e1⟩ := A.exists_one b0
    obtain ⟨c, rfl⟩ := A.exists_prop (cut_extreme A.sub (Set.empty_subset _) Vs hg) ⟨β, hβ, hg.1.2.2 β ⟨hβ, e1⟩⟩
    exact fun w hw => A.mono (A.strong _ _ ⟨β, hβ, e1⟩ fun α hα h => hg.1.2.2 α ⟨hα, h⟩) hw
  have mem : f ∈ cut M.effects ∅ V := ⟨hf, fun α hα => absurd hα (Set.notMem_empty α), fun α hα => h1 α hα.1 hα.2⟩
  exact subset_of_extreme (cut_sub ∅ V) (cut_closed A.wclosed ∅ V) (cut_convex A.convex ∅ V) cl cv ext mem

/-- **Filters compose**, from (F1) alone -/
theorem compose {a b : L} (hb : b ≤ a) {φ : W →ₗ[ℝ] W} (hop : M.IsOperation φ) (he : ∀ α ∈ M.pure, M.e (φ α) = A.eff a α)
    (F1 : ∀ α ∈ M.pure, A.eff a α = 1 → φ α = α) : ∀ w ∈ M.cone, A.eff b (φ w) = A.eff b w := by
  -- the effect `d` behind the filter
  have eff' : ∀ d : L, (A.eff d).comp hop.cont ∈ M.effects := fun d w hw => by
    have h1 := A.eff_effect d _ (hop.pos w hw)
    exact ⟨h1.1, h1.2.trans (hop.le w hw)⟩
  have low : ∀ d : L, d ≤ a → ∀ w ∈ M.cone, A.eff d w ≤ A.eff d (φ w) := fun d hd w hw => by
    by_cases d0 : d = ⊥
    · rw [d0, A.eff_bot]; simp
    refine A.ge_of_one d0 (eff' d) (fun α hα h => ?_) w hw
    have h2 : A.eff a α = 1 := le_antisymm (effect_state (A.eff_effect a) (pure_state hα)).2 (h ▸ A.mono hd (pure_state hα).1)
    show A.eff d (φ α) = 1
    rw [F1 α hα h2, h]
  -- the intensity of the filter is `a`
  have top : ∀ w ∈ M.cone, M.e (φ w) ≤ A.eff a w := by
    by_cases a0 : O.perp a = ⊥
    · have : a = ⊤ := by rw [← O.invol a, a0]; have := congrArg O.perp (perp_top (O := O)); rwa [O.invol, eq_comm] at this
      intro w hw
      rw [this, A.eff_top]
      exact hop.le w hw
    intro w hw
    have h := A.ge_of_one a0 (f := M.e - M.e.comp hop.cont) (compl_effect fun w hw => ⟨(M.e_nonneg (hop.pos w hw)), hop.le w hw⟩)
      (fun α hα h => by
        show M.e α - M.e (φ α) = 1
        rw [he α hα, ← h, A.perp_val]) w hw
    rw [A.perp_val] at h
    change _ ≤ M.e w - M.e (φ w) at h
    linarith
  intro w hw
  have hc : a ⊓ O.perp b ≤ O.perp b := inf_le_right
  have hs : ∀ v, A.eff a v = A.eff b v + A.eff (a ⊓ O.perp b) v := fun v => by
    have h := A.eff_sup (a := b) (b := a ⊓ O.perp b) (by have := O.anti hc; rwa [O.invol] at this)
    rw [A.modular.split hb] at h
    rw [h]; rfl
  have h1 := low b hb w hw
  have h2 := low (a ⊓ O.perp b) inf_le_left w hw
  have h3 := top w hw
  have h4 := (A.eff_effect a _ (hop.pos w hw)).2
  rw [hs] at h3 h4
  linarith

/-- with the purity: the foot, and the chain law -/
theorem foot_of_pure {x : Point L} {a : L} (h : ¬ x.1 ≤ O.perp a) {φ : W →ₗ[ℝ] W} (hop : M.IsOperation φ)
    (he : ∀ α ∈ M.pure, M.e (φ α) = A.eff a α) (F1 : ∀ α ∈ M.pure, A.eff a α = 1 → φ α = α)
    {r : ℝ} {β : W} (hβ : β ∈ M.pure) (e : φ (A.st x) = r • β) :
    ∃ y : Point L, y.1 = O.foot x.1 a ∧ β = A.st y ∧ r = A.p x a ∧ A.p x y.1 = A.p x a ∧
      ∀ b, b ≤ a → A.p x b = A.p x a * A.p y b := by
  have comp := fun (b : L) (hb : b ≤ a) => A.compose hb hop he F1 _ (pure_state (A.st_pure x)).1
  have pa : A.p x a = M.e (φ (A.st x)) := (he _ (A.st_pure x)).symm
  have p0 : A.p x a ≠ 0 := fun k => h ((A.p_zero x a).1 k)
  obtain ⟨y, rfl⟩ := A.exists_st hβ
  have r1 : r = A.p x a := by rw [pa, e, map_smul, pure_e hβ, smul_eq_mul, mul_one]
  rw [r1] at e
  have chain : ∀ b, b ≤ a → A.p x b = A.p x a * A.p y b := fun b hb => by
    have := comp b hb
    rw [e, map_smul, smul_eq_mul] at this
    exact this.symm
  have ya : y.1 ≤ a := by
    rw [← A.p_one]
    have := chain a le_rfl
    exact mul_left_cancel₀ p0 (by rw [mul_one]; exact this.symm)
  have py : A.p x y.1 = A.p x a := by rw [chain y.1 ya, (A.p_one y y.1).2 le_rfl, mul_one]
  refine ⟨y, ?_, rfl, r1, py, chain⟩
  -- the step in the lattice is that of `PostulateRest.proj`
  have o : y.1 ≤ O.perp (a ⊓ O.perp y.1) := by have := O.anti (inf_le_right : a ⊓ O.perp y.1 ≤ O.perp y.1); rwa [O.invol] at this
  have s := A.p_sup x o
  rw [A.modular.split ya, py] at s
  have x1 : x.1 ≤ O.perp (a ⊓ O.perp y.1) := (A.p_zero x _).1 (left_eq_add.1 s)
  have e1 : O.perp (a ⊓ O.perp y.1) = O.perp a ⊔ y.1 := by rw [O.perp_inf, O.invol]
  rw [e1] at x1
  have le : O.foot x.1 a ≤ y.1 := by
    have : O.foot x.1 a ≤ (O.perp a ⊔ y.1) ⊓ a := inf_le_inf_right _ (sup_le x1 le_sup_left)
    rwa [A.modular.cancel ya] at this
  have ne : O.foot x.1 a ≠ ⊥ := by
    intro k
    have := A.modular.split (a := O.perp a) (b := x.1 ⊔ O.perp a) le_sup_right
    rw [O.invol] at this
    unfold Ortho.foot at k
    rw [k, sup_bot_eq] at this
    exact h (by rw [this]; exact le_sup_left)
  exact ((y.2.le_iff.1 le).resolve_left ne).symm

/-- (F2) follows -/
theorem second {a : L} {φ : W →ₗ[ℝ] W} (hop : M.IsOperation φ) (he : ∀ α ∈ M.pure, M.e (φ α) = A.eff a α)
    (F1 : ∀ α ∈ M.pure, A.eff a α = 1 → φ α = α) (P1 : ∀ α ∈ M.pure, ∃ r : ℝ, 0 ≤ r ∧ ∃ β ∈ M.pure, φ α = r • β) :
    ∀ α ∈ M.pure, M.e (φ (φ α)) = M.e (φ α) := by
  intro α hα
  obtain ⟨r, r0, β, hβ, e⟩ := P1 α hα
  have k := A.compose (le_refl a) hop he F1 α (pure_state hα).1
  have h1 : M.e (φ α) = r := by rw [e, map_smul, pure_e hβ, smul_eq_mul, mul_one]
  have h2 : r * A.eff a β = r := by rw [← smul_eq_mul, ← map_smul, ← e, k, ← he α hα, h1]
  rw [h1, e, map_smul, map_smul, he β hβ, smul_eq_mul, h2]

/-- (I1) follows, too -/
theorem ideal {a : L} {φ : W →ₗ[ℝ] W} (hop : M.IsOperation φ) (he : ∀ α ∈ M.pure, M.e (φ α) = A.eff a α)
    (F1 : ∀ α ∈ M.pure, A.eff a α = 1 → φ α = α) (P1 : ∀ α ∈ M.pure, ∃ r : ℝ, 0 ≤ r ∧ ∃ β ∈ M.pure, φ α = r • β) :
    ∀ α ∈ M.pure, φ α ≠ 0 → M.e (φ α) = M.e (A.fil ((M.e (φ α))⁻¹ • φ α) α) := by
  intro α hα ne
  obtain ⟨x, rfl⟩ := A.exists_st hα
  obtain ⟨r, r0, β, hβ, e⟩ := P1 _ hα
  have h : ¬ x.1 ≤ O.perp a := fun k => ne (by
    have h1 : M.e (φ (A.st x)) = 0 := (he _ hα).trans ((A.p_zero x a).2 k)
    exact eq_zero (hop.pos _ (pure_state hα).1) h1)
  obtain ⟨y, -, rfl, hr, py, -⟩ := A.foot_of_pure h hop he F1 hβ e
  have h1 : M.e (φ (A.st x)) = A.p x a := he _ hα
  have p0 : A.p x a ≠ 0 := fun k => h ((A.p_zero x a).1 k)
  rw [h1, e, hr, inv_smul_smul₀ p0, A.fil_eq _ hα]
  exact py.symm

end ChainLaw.Postulate
