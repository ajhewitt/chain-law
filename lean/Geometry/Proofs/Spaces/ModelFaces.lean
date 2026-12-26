import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Geometry.Premises

/-!
# Faces of the set of effects

The set of effects is compact in the weak* topology, and so are its faces that are cut out by values at
states.  So such a face has extreme points, and they are extreme effects.
-/

set_option autoImplicit false

namespace ChainLaw

namespace StateSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}

theorem zero_mem : (0 : W) ∈ M.cone := by
  obtain ⟨a, ha, -⟩ := M.norm_lt (w := 0) (r := 1) (by rw [norm_zero]; exact one_pos)
  have := M.smul_mem le_rfl ha
  rwa [zero_smul] at this

theorem norm_le_e {w : W} (hw : w ∈ M.cone) : ‖w‖ ≤ M.e w := by
  have := M.norm_le hw M.zero_mem
  rwa [sub_zero, map_zero, add_zero] at this

theorem e_nonneg {w : W} (hw : w ∈ M.cone) : 0 ≤ M.e w := (norm_nonneg w).trans (norm_le_e hw)

theorem eq_zero {w : W} (hw : w ∈ M.cone) (h : M.e w = 0) : w = 0 :=
  norm_eq_zero.1 (le_antisymm ((norm_le_e hw).trans h.le) (norm_nonneg w))

theorem pure_state {α : W} (h : α ∈ M.pure) : α ∈ M.states := extremePoints_subset h
theorem pure_cone {α : W} (h : α ∈ M.pure) : α ∈ M.cone := (pure_state h).1
theorem pure_e {α : W} (h : α ∈ M.pure) : M.e α = 1 := (pure_state h).2

theorem zero_effect : (0 : W →L[ℝ] ℝ) ∈ M.effects := fun _ hw => ⟨le_rfl, e_nonneg hw⟩
theorem e_effect : M.e ∈ M.effects := fun _ hw => ⟨e_nonneg hw, le_rfl⟩
theorem compl_effect {f : W →L[ℝ] ℝ} (h : f ∈ M.effects) : M.e - f ∈ M.effects := fun w hw => by
  have := h w hw
  show 0 ≤ M.e w - f w ∧ M.e w - f w ≤ M.e w
  constructor <;> linarith

theorem effect_state {f : W →L[ℝ] ℝ} (h : f ∈ M.effects) {α : W} (hα : α ∈ M.states) : 0 ≤ f α ∧ f α ≤ 1 := by
  have := h α hα.1; rwa [hα.2] at this

/-- a functional that is nonnegative and at most `e` on the states is an effect -/
theorem effect_of {f : W →L[ℝ] ℝ} (h : ∀ α ∈ M.states, 0 ≤ f α ∧ f α ≤ 1) : f ∈ M.effects := by
  intro w hw
  by_cases h0 : M.e w = 0
  · rw [eq_zero hw h0, map_zero, map_zero]; exact ⟨le_rfl, le_rfl⟩
  have e0 : 0 < M.e w := lt_of_le_of_ne (e_nonneg hw) (Ne.symm h0)
  have := h ((M.e w)⁻¹ • w) ⟨M.smul_mem (inv_nonneg.2 e0.le) hw, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h0]⟩
  rw [map_smul, smul_eq_mul] at this
  constructor
  · have h1 := mul_nonneg e0.le this.1; rwa [mul_inv_cancel_left₀ h0] at h1
  · have h1 := mul_le_mul_of_nonneg_left this.2 e0.le; rwa [mul_inv_cancel_left₀ h0, mul_one] at h1

theorem effects_convex : Convex ℝ M.effects := by
  intro f hf g hg a b ha hb ab w hw
  have h1 := hf w hw; have h2 := hg w hw
  show 0 ≤ a * f w + b * g w ∧ a * f w + b * g w ≤ M.e w
  have : M.e w = a * M.e w + b * M.e w := by rw [← add_mul, ab, one_mul]
  constructor
  · exact add_nonneg (mul_nonneg ha h1.1) (mul_nonneg hb h2.1)
  · rw [this]; exact add_le_add (mul_le_mul_of_nonneg_left h1.2 ha) (mul_le_mul_of_nonneg_left h2.2 hb)

theorem effect_norm {f : W →L[ℝ] ℝ} (h : f ∈ M.effects) : ‖f‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound f zero_le_one fun w => ?_
  rw [one_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha, b, hb, rfl, lt⟩ := M.norm_lt (w := w) (r := ‖w‖ + ε) (by linarith)
  have h1 := h a ha; have h2 := h b hb
  rw [map_sub, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-! ### The weak* topology -/

/-- closed in the weak* topology -/
def WClosed (Q : Set (W →L[ℝ] ℝ)) : Prop := IsClosed (WeakDual.toStrongDual ⁻¹' Q : Set (WeakDual ℝ W))

theorem wclosed_effects : WClosed M.effects := by
  have : (WeakDual.toStrongDual ⁻¹' M.effects : Set (WeakDual ℝ W)) = ⋂ w ∈ M.cone, {f | 0 ≤ f w ∧ f w ≤ M.e w} := by
    ext f; rw [Set.mem_iInter₂]; rfl
  unfold WClosed
  rw [this]
  refine isClosed_biInter fun w _ => ?_
  exact (isClosed_le continuous_const (WeakDual.eval_continuous w)).inter (isClosed_le (WeakDual.eval_continuous w) continuous_const)

theorem WClosed.inter {Q R : Set (W →L[ℝ] ℝ)} (h : WClosed Q) (h' : WClosed R) : WClosed (Q ∩ R) := IsClosed.inter h h'

/-- the functionals with prescribed values on a set of vectors -/
theorem wclosed_eq (A : Set W) (r : W → ℝ) : WClosed {f : W →L[ℝ] ℝ | ∀ w ∈ A, f w = r w} := by
  have : (WeakDual.toStrongDual ⁻¹' {f : W →L[ℝ] ℝ | ∀ w ∈ A, f w = r w} : Set (WeakDual ℝ W)) = ⋂ w ∈ A, {f | f w = r w} := by
    ext f; rw [Set.mem_iInter₂]; rfl
  unfold WClosed
  rw [this]
  exact isClosed_biInter fun w _ => isClosed_eq (WeakDual.eval_continuous w) continuous_const

/-- the functionals that are kept by composition with a linear map -/
theorem wclosed_fix (φ : W → W) : WClosed {f : W →L[ℝ] ℝ | ∀ w, f (φ w) = f w} := by
  have : (WeakDual.toStrongDual ⁻¹' {f : W →L[ℝ] ℝ | ∀ w, f (φ w) = f w} : Set (WeakDual ℝ W)) = ⋂ w, {f | f (φ w) = f w} := by
    ext f; rw [Set.mem_iInter]; rfl
  unfold WClosed
  rw [this]
  exact isClosed_iInter fun w => isClosed_eq (WeakDual.eval_continuous _) (WeakDual.eval_continuous _)

theorem compact_of {Q : Set (W →L[ℝ] ℝ)} (hQ : Q ⊆ M.effects) (cl : WClosed Q) :
    IsCompact (WeakDual.toStrongDual ⁻¹' Q : Set (WeakDual ℝ W)) := by
  refine (WeakDual.isCompact_closedBall (𝕜 := ℝ) (0 : StrongDual ℝ W) 1).of_isClosed_subset cl fun f hf => ?_
  show WeakDual.toStrongDual f ∈ Metric.closedBall _ _
  rw [mem_closedBall_zero_iff]; exact effect_norm (hQ hf)

/-- **the set of all effects is weak* compact** -/
theorem effects_weak_compact : IsCompact (WeakDual.toStrongDual ⁻¹' M.effects : Set (WeakDual ℝ W)) := compact_of subset_rfl wclosed_effects

theorem extreme_iff {Q : Set (W →L[ℝ] ℝ)} (f : WeakDual ℝ W) :
    f ∈ (WeakDual.toStrongDual ⁻¹' Q : Set (WeakDual ℝ W)).extremePoints ℝ ↔ WeakDual.toStrongDual f ∈ Q.extremePoints ℝ := Iff.rfl

instance : LocallyConvexSpace ℝ (WeakDual ℝ W) := inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ W)))

/-- **a nonempty weak* closed set of effects has an extreme point** -/
theorem exists_extreme {Q : Set (W →L[ℝ] ℝ)} (hQ : Q ⊆ M.effects) (cl : WClosed Q) (ne : Q.Nonempty) : (Q.extremePoints ℝ).Nonempty := by
  obtain ⟨f, hf⟩ := ne
  have ne : (WeakDual.toStrongDual ⁻¹' Q : Set (WeakDual ℝ W)).Nonempty := ⟨StrongDual.toWeakDual f, hf⟩
  obtain ⟨g, hg⟩ := IsCompact.extremePoints_nonempty (E := WeakDual ℝ W) (compact_of hQ cl) ne
  exact ⟨WeakDual.toStrongDual g, (extreme_iff g).1 hg⟩

/-- **a weak* closed convex set of effects lies in every weak* closed convex set that contains its extreme points** -/
theorem subset_of_extreme {Q C : Set (W →L[ℝ] ℝ)} (hQ : Q ⊆ M.effects) (cl : WClosed Q) (cv : Convex ℝ Q) (cl' : WClosed C) (cv' : Convex ℝ C)
    (h : Q.extremePoints ℝ ⊆ C) : Q ⊆ C := by
  have cvw : Convex ℝ (WeakDual.toStrongDual ⁻¹' Q : Set (WeakDual ℝ W)) := cv
  have cvw' : Convex ℝ (WeakDual.toStrongDual ⁻¹' C : Set (WeakDual ℝ W)) := cv'
  have km := closure_convexHull_extremePoints (compact_of hQ cl) cvw
  intro f hf
  have hf' : StrongDual.toWeakDual f ∈ (WeakDual.toStrongDual ⁻¹' Q : Set (WeakDual ℝ W)) := hf
  rw [← km] at hf'
  have h1 : (WeakDual.toStrongDual ⁻¹' Q : Set (WeakDual ℝ W)).extremePoints ℝ ⊆ (WeakDual.toStrongDual ⁻¹' C : Set (WeakDual ℝ W)) :=
    fun g hg => h ((extreme_iff g).1 hg)
  have cl'' : IsClosed (WeakDual.toStrongDual ⁻¹' C : Set (WeakDual ℝ W)) := cl'
  have h2 : closure (convexHull ℝ ((WeakDual.toStrongDual ⁻¹' Q : Set (WeakDual ℝ W)).extremePoints ℝ)) ⊆
      (WeakDual.toStrongDual ⁻¹' C : Set (WeakDual ℝ W)) := closure_minimal (convexHull_min h1 cvw') cl''
  exact h2 hf'

/-- the elements of a set `E` of effects with the value `0` on `A` and `1` on `B` -/
def cut (E : Set (W →L[ℝ] ℝ)) (A B : Set W) : Set (W →L[ℝ] ℝ) := {f | f ∈ E ∧ (∀ α ∈ A, f α = 0) ∧ ∀ α ∈ B, f α = 1}

variable {E : Set (W →L[ℝ] ℝ)}

theorem cut_sub (A B : Set W) : cut E A B ⊆ E := fun _ h => h.1

theorem cut_closed (cl : WClosed E) (A B : Set W) : WClosed (cut E A B) := by
  have : cut E A B = E ∩ ({f | ∀ w ∈ A, f w = (fun _ => (0 : ℝ)) w} ∩ {f | ∀ w ∈ B, f w = (fun _ => (1 : ℝ)) w}) := rfl
  rw [this]
  exact cl.inter ((wclosed_eq A _).inter (wclosed_eq B _))

theorem cut_convex (cv : Convex ℝ E) (A B : Set W) : Convex ℝ (cut E A B) := by
  intro f hf g hg a b ha hb ab
  refine ⟨cv hf.1 hg.1 ha hb ab, fun α hα => ?_, fun α hα => ?_⟩
  · show a * f α + b * g α = 0; rw [hf.2.1 α hα, hg.2.1 α hα]; ring
  · show a * f α + b * g α = 1; rw [hf.2.2 α hα, hg.2.2 α hα]; linarith

/-- **an extreme point of such a face is an extreme point of `E`** -/
theorem cut_extreme (sub : E ⊆ M.effects) {A B : Set W} (hA : A ⊆ M.states) (hB : B ⊆ M.states) {f : W →L[ℝ] ℝ} (h : f ∈ (cut E A B).extremePoints ℝ) :
    f ∈ E.extremePoints ℝ := by
  refine ⟨h.1.1, fun g hg k hk hs => ?_⟩
  obtain ⟨a, b, a0, b0, ab, e⟩ := hs
  have val : ∀ w, a * g w + b * k w = f w := fun w => by rw [← e]; rfl
  have g' : g ∈ cut E A B ∧ k ∈ cut E A B := by
    refine ⟨⟨hg, fun α hα => ?_, fun α hα => ?_⟩, ⟨hk, fun α hα => ?_, fun α hα => ?_⟩⟩
    all_goals
      have v := val α
      have h1 := effect_state (sub hg) (α := α)
      have h2 := effect_state (sub hk) (α := α)
    · rw [h.1.2.1 α hα] at v; have h1 := h1 (hA hα); have h2 := h2 (hA hα); nlinarith
    · rw [h.1.2.2 α hα] at v; have h1 := h1 (hB hα); have h2 := h2 (hB hα); nlinarith
    · rw [h.1.2.1 α hα] at v; have h1 := h1 (hA hα); have h2 := h2 (hA hα); nlinarith
    · rw [h.1.2.2 α hα] at v; have h1 := h1 (hB hα); have h2 := h2 (hB hα); nlinarith
  exact h.2 g'.1 g'.2 ⟨a, b, a0, b0, ab, e⟩

/-! ### Operations are continuous -/

theorem IsOperation.norm_le {φ : W →ₗ[ℝ] W} (h : M.IsOperation φ) (w : W) : ‖φ w‖ ≤ 1 * ‖w‖ := by
  rw [one_mul]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha, b, hb, rfl, lt⟩ := M.norm_lt (w := w) (r := ‖w‖ + ε) (by linarith)
  rw [map_sub]
  have := M.norm_le (h.pos a ha) (h.pos b hb)
  have h1 := h.le a ha; have h2 := h.le b hb
  linarith

/-- an operation as a continuous linear map -/
noncomputable def IsOperation.cont {φ : W →ₗ[ℝ] W} (h : M.IsOperation φ) : W →L[ℝ] W := φ.mkContinuous 1 h.norm_le

theorem IsOperation.cont_apply {φ : W →ₗ[ℝ] W} (h : M.IsOperation φ) (w : W) : h.cont w = φ w := rfl

end StateSpace

end ChainLaw
