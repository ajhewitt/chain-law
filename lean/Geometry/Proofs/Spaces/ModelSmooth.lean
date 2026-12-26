import Geometry.Proofs.Spaces.ModelFree

/-!
# The faces of planes are smooth, without compactness

`Geometry.functionals_on_a_face_weaker`: what `Geometry.functionals_on_a_face` says holds with less than (H).
It is enough that the pure states span a dense subspace, and that the filter of the plane is the identity on its
face.  The chain law, which holds without any of this, takes the place of the compactness.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

namespace Postulate

open StateSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L]
variable {O : Ortho L} (A : Postulate M O) (d : Dense (Submodule.span ℝ M.pure : Set W)) {T : L}

include A in
/-- two different atoms of a plane span it -/
theorem plane_join (hT : IsHeightTwo T) {y w : Point L} (hy : y.1 ≤ T) (hw : w.1 ≤ T) (ne : y ≠ w) : y.1 ⊔ w.1 = T := by
  obtain ⟨w', e', s⟩ := A.plane_split hT hw
  have c : w.1 ⋖ T := by
    rw [s]
    have n : ¬ w'.1 ≤ w.1 := fun k => w'.2.1 (le_bot_iff.1 ((le_inf k (by rw [e']; exact inf_le_right)).trans (O.disj w.1).le))
    exact A.covering n
  refine (c.eq_or_eq le_sup_right (sup_le hy hw)).resolve_left fun k => ne ?_
  exact Subtype.ext ((w.2.le_iff.1 (by rw [← k]; exact le_sup_left)).resolve_left y.2.1)

/-- **the probability of a proposition orthogonal to `w`**, on the plane `T = w ∨ w'` -/
theorem plane_prob (hT : IsHeightTwo T) {w w' : Point L} (hw : w.1 ≤ T) (e' : w'.1 = T ⊓ O.perp w.1) {R : L} (hR : R ≤ O.perp w.1) {y : Point L} (hy : y.1 ≤ T) :
    A.p y R = A.p w' R * A.p y w'.1 := by
  have ch := A.transition.chain
  by_cases yw : y = w
  · rw [yw, (A.p_zero w R).2 (by have := O.anti hR; rwa [O.invol] at this), (A.p_zero w w'.1).2 (by rw [e']; exact (O.anti inf_le_right |>.trans' (by rw [O.invol])))]; ring
  · -- `w'` is the projection of `y` on `w^⊥`
    have n : ¬ y.1 ≤ O.perp (O.perp w.1) := fun k => yw (Subtype.ext ((w.2.le_iff.1 (by rwa [O.invol] at k)).resolve_left y.2.1))
    have f : w'.1 = O.foot y.1 (O.perp w.1) := by
      show _ = (y.1 ⊔ O.perp (O.perp w.1)) ⊓ O.perp w.1
      rw [O.invol, A.plane_join hT hy hw yw, e']
    have h1 := ch y (O.perp w.1) R hR n w' f
    have h2 := ch y (O.perp w.1) w'.1 (by rw [e']; exact inf_le_right) n w' f
    rw [(A.p_one w' w'.1).2 le_rfl, mul_one] at h2
    rw [h1, h2, mul_comm]

include d

/-- **The faces of planes are smooth, for effects**, if the pure states span a dense subspace -/
theorem smooth_free (hT : IsHeightTwo T) {w w' : Point L} (hw : w.1 ≤ T) (e' : w'.1 = T ⊓ O.perp w.1) {f : W →L[ℝ] ℝ}
    (hf : f ∈ A.planeEffects T) (h0 : f (A.st w) = 0) (v : W) : f v = f (A.st w') * A.eff w'.1 (A.π T v) := by
  have w'T : w'.1 ≤ T := by rw [e']; exact inf_le_left
  -- the face of the effects that vanish at `α_w`
  let K : Set (W →L[ℝ] ℝ) := A.planeEffects T ∩ {f | ∀ v ∈ ({A.st w} : Set W), f v = (fun _ => (0 : ℝ)) v}
  have mK : ∀ {f : W →L[ℝ] ℝ}, f ∈ K ↔ f ∈ A.planeEffects T ∧ f (A.st w) = 0 := by
    intro f
    refine and_congr_right fun _ => ⟨fun h => h _ rfl, fun h => ?_⟩
    rintro v rfl; exact h
  have clK : WClosed K := (A.planeEffects_closed T).inter (wclosed_eq _ _)
  have cvK : Convex ℝ K := by
    intro f hf g hg a b ha hb ab
    rw [mK] at hf hg ⊢
    refine ⟨A.planeEffects_convex T hf.1 hg.1 ha hb ab, ?_⟩
    show a * f _ + b * g _ = 0; rw [hf.2, hg.2]; ring
  let C : Set (W →L[ℝ] ℝ) := {f | ∀ v, f v = f (A.st w') * A.eff w'.1 (A.π T v)}
  have clC : WClosed C := by
    have : (WeakDual.toStrongDual ⁻¹' C : Set (WeakDual ℝ W)) = ⋂ v, {f | f v = f (A.st w') * A.eff w'.1 (A.π T v)} := by
      ext f; rw [Set.mem_iInter]; rfl
    unfold WClosed
    rw [this]
    exact isClosed_iInter fun v => isClosed_eq (WeakDual.eval_continuous _) ((WeakDual.eval_continuous _).mul continuous_const)
  have cvC : Convex ℝ C := by
    intro f hf g hg a b _ _ _ v
    show a * f v + b * g v = (a * f (A.st w') + b * g (A.st w')) * _
    rw [hf v, hg v]; ring
  refine subset_of_extreme (fun f hf => hf.1.1) clK cvK clC cvC ?_ (mK.2 ⟨hf, h0⟩) v
  -- the extreme points
  intro h hh
  have hK := mK.1 hh.1
  have ex : h ∈ (A.planeEffects T).extremePoints ℝ := by
    refine ⟨hK.1, fun g₁ h₁ g₂ h₂ hs => ?_⟩
    obtain ⟨a, b, a0, b0, ab, e⟩ := hs
    have ev : a * g₁ (A.st w) + b * g₂ (A.st w) = 0 := by
      have := congrArg (fun f : W →L[ℝ] ℝ => f (A.st w)) e
      have this : a * g₁ (A.st w) + b * g₂ (A.st w) = h (A.st w) := this
      rw [this, hK.2]
    have p1 := (effect_state h₁.1 (pure_state (A.st_pure w))).1
    have p2 := (effect_state h₂.1 (pure_state (A.st_pure w))).1
    refine hh.2 (mK.2 ⟨h₁, by nlinarith⟩) (mK.2 ⟨h₂, by nlinarith⟩) ⟨a, b, a0, b0, ab, e⟩
  -- the complement in `T` is a proposition `P ≥ w` after the filter
  have wn : A.eff T (A.st w) = 1 := (A.p_one w T).2 hw
  obtain ⟨P, wP, hP⟩ := A.lift T d hT (A.compl_extreme T d ex) hw (by show A.eff T _ - h _ = 1; rw [wn, hK.2, sub_zero])
  have hR : ∀ v, h v = A.eff (O.perp P) (A.π T v) := by
    intro v
    have this : A.eff T v - h v = A.eff P (A.π T v) := hP v
    rw [A.perp_val, A.e_π T d]; linarith
  have Rw : O.perp P ≤ O.perp w.1 := O.anti wP
  intro v
  rw [hR v, hR (A.st w'), A.π_of_le T w'T]
  -- at the pure states of the plane both sides agree, by the chain law
  have key : (A.eff (O.perp P)).comp (A.π T) = (A.p w' (O.perp P)) • (A.eff w'.1).comp (A.π T) := A.ext_pure d fun x => by
    show A.eff (O.perp P) (A.π T (A.st x)) = A.p w' (O.perp P) * A.eff w'.1 (A.π T (A.st x))
    by_cases k : x.1 ≤ O.perp T
    · rw [A.π_zero T k, map_zero, map_zero, mul_zero]
    · obtain ⟨y, -, yT, e⟩ := A.π_proj T k
      have q : A.eff (O.perp P) (A.st y) = A.p w' (O.perp P) * A.eff w'.1 (A.st y) := A.plane_prob hT hw e' Rw yT
      rw [e, map_smul, map_smul, smul_eq_mul, smul_eq_mul, q]; ring
  exact congrArg (fun f : W →L[ℝ] ℝ => f v) key

/-- **`Geometry.functionals_on_a_face_weaker`**: the pure states span a dense subspace, and `Φ(T)` is the identity on
    `S_T`. -/
theorem smooth_span_free (id : ∀ α ∈ A.face T, A.π T α = α) (hT : IsHeightTwo T) {w : Point L} (hw : w.1 ≤ T) (g : A.spanFace T →L[ℝ] ℝ)
    (h1 : ∀ v : A.spanFace T, (v : W) ∈ A.face T → 0 ≤ g v) (h0 : ∀ v : A.spanFace T, (v : W) = A.st w → g v = 0) :
    ∃ c : ℝ, ∀ v : A.spanFace T, g v = c * A.eff (T ⊓ O.perp w.1) v := by
  refine A.smooth_span_of d (fun v hv => ?_) hT hw (fun _ e' _ hf h0 v => A.smooth_free d hT hw e' hf h0 v) g h1 h0
  have cl : IsClosed {v | A.π T v = v} := isClosed_eq (A.π T).continuous continuous_id
  have : closure (Submodule.span ℝ (A.face T) : Set W) ⊆ {v | A.π T v = v} := by
    refine closure_minimal ?_ cl
    show Submodule.span ℝ (A.face T) ≤ LinearMap.eqLocus (A.π T).toLinearMap LinearMap.id
    exact Submodule.span_le.2 fun α hα => id α hα
  exact this hv

end Postulate

end ChainLaw
