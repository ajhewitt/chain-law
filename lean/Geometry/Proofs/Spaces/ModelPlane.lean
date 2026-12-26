import Geometry.Proofs.Spaces.ModelLattice

/-!
# The projection postulate: the faces of planes are smooth

`Geometry.functionals_on_a_face`.  It is
proved from the weaker conditions of `Geometry.faces_of_pure_states`: the pure states span a
dense subspace, the face of the plane is the closed convex hull of its pure states, and a proposition that
meets the plane in `0` has probabilities on the atoms of the plane that stay away from `1`.
-/

set_option autoImplicit false

namespace ChainLaw

namespace PostulateRest

open StateSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L]
variable {O : Ortho L} {E : Set (W →L[ℝ] ℝ)} (A : PostulateRest M O E)

/-! ### Planes -/

include A in
theorem exists_atom {a : L} (h : a ≠ ⊥) : ∃ x : Point L, x.1 ≤ a := by
  by_contra k
  push Not at k
  exact h (le_bot_iff.1 (A.atomistic a ⊥ fun x hx => absurd hx (k x)))

include A in
/-- an atom `w` of a plane `T` has the partner `w' = T ∧ w^⊥`, an atom, and `T = w ∨ w'` -/
theorem plane_split {T : L} (hT : IsHeightTwo T) {w : Point L} (h : w.1 ≤ T) :
    ∃ w' : Point L, w'.1 = T ⊓ O.perp w.1 ∧ T = w.1 ⊔ w'.1 := by
  obtain ⟨u, hu, c⟩ := hT
  -- `T` covers `w`
  have cw : w.1 ⋖ T := by
    by_cases e : u = w.1
    · rwa [← e]
    have nw : ¬ w.1 ≤ u := fun k => e ((hu.le_iff.1 k).resolve_left w.2.1).symm
    have t1 : u ⊔ w.1 = T := (c.eq_or_eq le_sup_left (sup_le c.le h)).resolve_left fun k => nw (by rw [← k]; exact le_sup_right)
    have nu : ¬ u ≤ w.1 := fun k => e ((w.2.le_iff.1 k).resolve_left hu.1)
    have := A.covering (x := ⟨u, hu⟩) nu
    rwa [sup_comm, t1] at this
  have ne : T ⊓ O.perp w.1 ≠ ⊥ := fun k => by
    have := A.modular.split h; rw [k, sup_bot_eq] at this; exact cw.ne this
  obtain ⟨v, hv⟩ := A.exists_atom ne
  have vw : v.1 ≤ O.perp w.1 := hv.trans inf_le_right
  have t2 : w.1 ⊔ v.1 = T := (cw.eq_or_eq le_sup_left (sup_le h (hv.trans inf_le_left))).resolve_left fun k => by
    have : v.1 ≤ w.1 := by rw [← k]; exact le_sup_right
    exact v.2.1 (le_bot_iff.1 ((le_inf this vw).trans (O.disj _).le))
  exact ⟨v, by rw [← t2, A.modular w.1 v.1 vw], t2.symm⟩

include A in
/-- the join of two orthogonal atoms is a plane -/
theorem plane_sup {u w : Point L} (h : u.1 ≤ O.perp w.1) : IsHeightTwo (u.1 ⊔ w.1) :=
  ⟨u.1, u.2, A.covering fun k => w.2.1 (le_bot_iff.1 ((le_inf k (O.anti h |>.trans' (by rw [O.invol]))).trans (O.disj _).le))⟩

/-! ### The filter of a plane -/

variable (T : L)

/-- the filter `Φ(T)` as a continuous map -/
noncomputable def π : W →L[ℝ] W := (A.filter T).toIsOperation.cont

theorem π_apply (w : W) : A.π T w = A.Φ T w := rfl

theorem π_cone {w : W} (h : w ∈ M.cone) : A.π T w ∈ M.cone := (A.filter T).pos w h

theorem π_zero {x : Point L} (h : x.1 ≤ O.perp T) : A.π T (A.st x) = 0 := A.Φ_zero h

theorem π_proj {x : Point L} (h : ¬ x.1 ≤ O.perp T) : ∃ y : Point L, y.1 = O.foot x.1 T ∧ y.1 ≤ T ∧ A.π T (A.st x) = A.p x T • A.st y := by
  obtain ⟨y, hy, -, e⟩ := A.proj h
  exact ⟨y, hy, by rw [hy]; exact inf_le_right, e⟩

theorem π_of_le {x : Point L} (h : x.1 ≤ T) : A.π T (A.st x) = A.st x := by
  have n : ¬ x.1 ≤ O.perp T := fun k => x.2.1 (le_bot_iff.1 ((le_inf h k).trans (O.disj T).le))
  obtain ⟨y, hy, -, e⟩ := A.π_proj T n
  have : y = x := Subtype.ext (by rw [hy, A.modular.foot_of_le h])
  rw [e, this, (A.p_one x T).2 h, one_smul]

variable (d : Dense (Submodule.span ℝ M.pure : Set W))
include d

theorem π_π (w : W) : A.π T (A.π T w) = A.π T w := by
  have : (A.π T).comp (A.π T) = A.π T := A.ext_pure d fun x => by
    show A.π T (A.π T (A.st x)) = A.π T (A.st x)
    by_cases k : x.1 ≤ O.perp T
    · rw [A.π_zero T k, map_zero]
    · obtain ⟨y, -, yT, e⟩ := A.π_proj T k
      rw [e, map_smul, A.π_of_le T yT]
  exact congrArg (fun f : W →L[ℝ] W => f w) this

/-- `e ∘ Φ(T) = T` -/
theorem e_π (w : W) : M.e (A.π T w) = A.eff T w := by
  have : M.e.comp (A.π T) = A.eff T := A.ext_pure d fun x => (A.Φ_eff T _ (A.st_pure x)).symm
  exact congrArg (fun f : W →L[ℝ] ℝ => f w) this

theorem T_π (w : W) : A.eff T (A.π T w) = A.eff T w := by rw [← A.e_π T d, A.π_π T d, A.e_π T d]

/-- two functionals that agree at the pure states of the plane agree after the filter -/
theorem ext_plane {f g : W →L[ℝ] ℝ} (h : ∀ x : Point L, x.1 ≤ T → f (A.st x) = g (A.st x)) (w : W) : f (A.π T w) = g (A.π T w) := by
  have : f.comp (A.π T) = g.comp (A.π T) := A.ext_pure d fun x => by
    show f (A.π T (A.st x)) = g (A.π T (A.st x))
    by_cases k : x.1 ≤ O.perp T
    · rw [A.π_zero T k, map_zero, map_zero]
    · obtain ⟨y, -, yT, e⟩ := A.π_proj T k
      rw [e, map_smul, map_smul, h y yT]
  exact congrArg (fun f : W →L[ℝ] ℝ => f w) this

omit d in
/-- the effects that see a state only through the filter of `T` -/
def planeEffects : Set (W →L[ℝ] ℝ) := M.effects ∩ {f | ∀ w, f (A.π T w) = f w}

omit d in
theorem planeEffects_closed : WClosed (A.planeEffects T) := wclosed_effects.inter (wclosed_fix (A.π T))

omit d in
theorem planeEffects_convex : Convex ℝ (A.planeEffects T) := by
  intro f hf g hg a b ha hb ab
  refine ⟨effects_convex hf.1 hg.1 ha hb ab, fun w => ?_⟩
  show a * f (A.π T w) + b * g (A.π T w) = a * f w + b * g w
  rw [hf.2 w, hg.2 w]

/-- composition with the filter gives such an effect -/
theorem comp_mem {f : W →L[ℝ] ℝ} (h : f ∈ M.effects) : f.comp (A.π T) ∈ A.planeEffects T := by
  refine ⟨fun w hw => ?_, fun w => ?_⟩
  · have h1 := h _ (A.π_cone T hw)
    have h2 := (A.filter T).le w hw
    exact ⟨h1.1, h1.2.trans h2⟩
  · show f (A.π T (A.π T w)) = f (A.π T w); rw [A.π_π T d]

theorem T_mem : A.eff T ∈ A.planeEffects T := ⟨A.eff_effect T, A.T_π T d⟩

theorem le_T {f : W →L[ℝ] ℝ} (h : f ∈ A.planeEffects T) {w : W} (hw : w ∈ M.cone) : f w ≤ A.eff T w := by
  rw [← h.2 w, ← A.e_π T d]; exact (h.1 _ (A.π_cone T hw)).2

theorem compl_mem {f : W →L[ℝ] ℝ} (h : f ∈ A.planeEffects T) : A.eff T - f ∈ A.planeEffects T := by
  refine ⟨fun w hw => ?_, fun w => ?_⟩
  · have h1 := (h.1 w hw).1; have h2 := A.le_T T d h hw; have h3 := (A.eff_effect T w hw).2
    show 0 ≤ A.eff T w - f w ∧ A.eff T w - f w ≤ M.e w
    constructor <;> linarith
  · show A.eff T (A.π T w) - f (A.π T w) = A.eff T w - f w; rw [A.T_π T d, h.2 w]

/-- the complement in `T` of an extreme point is an extreme point -/
theorem compl_extreme {f : W →L[ℝ] ℝ} (h : f ∈ (A.planeEffects T).extremePoints ℝ) : A.eff T - f ∈ (A.planeEffects T).extremePoints ℝ := by
  refine ⟨A.compl_mem T d h.1, fun g hg k hk hs => ?_⟩
  obtain ⟨a, b, a0, b0, ab, e⟩ := hs
  have := h.2 (A.compl_mem T d hg) (A.compl_mem T d hk) ⟨a, b, a0, b0, ab, by
    ext w
    have := congrArg (fun f : W →L[ℝ] ℝ => f w) e
    have this : a * g w + b * k w = A.eff T w - f w := this
    show a * (A.eff T w - g w) + b * (A.eff T w - k w) = f w
    have t : A.eff T w = a * A.eff T w + b * A.eff T w := by rw [← add_mul, ab, one_mul]
    linarith⟩
  rw [← this]; abel

end PostulateRest

namespace PostulateOn

open StateSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L]
variable {O : Ortho L} {E : Set (W →L[ℝ] ℝ)} (A : PostulateOn M O E) (T : L) (d : Dense (Submodule.span ℝ M.pure : Set W))

include d

/-- **Lifting**: an extreme point `h` of these effects with `h(α_y) = 1` is `P ∘ Φ(T)` for a proposition `P ≥ y`. -/
theorem lift (hT : IsHeightTwo T) {h : W →L[ℝ] ℝ} (hh : h ∈ (A.planeEffects T).extremePoints ℝ) {y : Point L} (yT : y.1 ≤ T) (h1 : h (A.st y) = 1) :
    ∃ P : L, y.1 ≤ P ∧ ∀ w, h w = A.eff P (A.π T w) := by
  -- the effects that restrict to `h`
  let F : Set (W →L[ℝ] ℝ) := E ∩ {f | ∀ v ∈ Set.range (A.π T), f v = h v}
  have clF : WClosed F := A.wclosed.inter (wclosed_eq (Set.range (A.π T)) h)
  -- here it is used that the effects of the plane belong to `E`
  have ne : F.Nonempty := ⟨h, A.plane T hT h hh.1.1 hh.1.2, fun _ _ => rfl⟩
  obtain ⟨g, hg⟩ := exists_extreme (Set.inter_subset_left.trans A.sub) clF ne
  have val : ∀ w, g (A.π T w) = h w := fun w => by rw [hg.1.2 _ ⟨w, rfl⟩, hh.1.2 w]
  -- it is an extreme point of `E`
  have ex : g ∈ E.extremePoints ℝ := by
    refine ⟨hg.1.1, fun g₁ h₁ g₂ h₂ hs => ?_⟩
    obtain ⟨a, b, a0, b0, ab, e⟩ := hs
    have ev : ∀ w, a * g₁ w + b * g₂ w = g w := fun w => congrArg (fun f : W →L[ℝ] ℝ => f w) e
    have m₁ := A.comp_mem T d (A.sub h₁)
    have m₂ := A.comp_mem T d (A.sub h₂)
    have r₁ : g₁.comp (A.π T) = h := hh.2 m₁ m₂ ⟨a, b, a0, b0, ab, by
      ext w; show a * g₁ (A.π T w) + b * g₂ (A.π T w) = h w; rw [ev, val]⟩
    have r₂ : g₂.comp (A.π T) = h := hh.2 m₂ m₁ ⟨b, a, b0, a0, by rw [add_comm]; exact ab, by
      ext w; show b * g₂ (A.π T w) + a * g₁ (A.π T w) = h w; rw [add_comm, ev, val]⟩
    have mem : ∀ {k : W →L[ℝ] ℝ}, k ∈ E → k.comp (A.π T) = h → k ∈ F := by
      intro k hk hc
      refine ⟨hk, ?_⟩
      rintro _ ⟨w, rfl⟩
      rw [← hc]; show k (A.π T w) = k (A.π T (A.π T w)); rw [A.π_π T d]
    exact hg.2 (mem h₁ r₁) (mem h₂ r₂) ⟨a, b, a0, b0, ab, e⟩
  have g1 : g (A.st y) = 1 := by have := val (A.st y); rw [A.π_of_le T yT] at this; rw [this, h1]
  obtain ⟨P, rfl⟩ := A.exists_prop ex ⟨_, A.st_pure y, g1⟩
  exact ⟨P, (A.p_one y P).1 g1, fun w => (val w).symm⟩

/-- **the hypotheses on the face of a plane**: it is the closed convex hull of its pure states, and a
    proposition that meets the plane in `0` has probabilities on the atoms of the plane that stay away from `1`.
    -/
structure Good (T : L) : Prop where
  hull : A.face T ⊆ closure (convexHull ℝ {α | ∃ x : Point L, x.1 ≤ T ∧ α = A.st x})
  gap : ∀ R : L, R ⊓ T = ⊥ → ∃ c < (1 : ℝ), ∀ y : Point L, y.1 ≤ T → A.p y R ≤ c

variable {T}

omit d in
/-- a continuous linear functional that is at most `c` at the pure states of the face is at most `c` on the face -/
theorem Good.le (G : A.Good T) {f : W →L[ℝ] ℝ} {c : ℝ} (h : ∀ x : Point L, x.1 ≤ T → f (A.st x) ≤ c) {α : W} (hα : α ∈ A.face T) : f α ≤ c := by
  have cl : IsClosed {α | f α ≤ c} := isClosed_le f.continuous continuous_const
  have cv : Convex ℝ {α | f α ≤ c} := convex_halfSpace_le f.toLinearMap.isLinear c
  exact closure_minimal (convexHull_min (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) cv) cl (G.hull hα)

/-- and then it is at most `c e` on the cone, if it sees the states through the filter -/
theorem Good.le_cone (G : A.Good T) {f : W →L[ℝ] ℝ} (hf : f ∈ A.planeEffects T) {c : ℝ} (c0 : 0 ≤ c) (h : ∀ x : Point L, x.1 ≤ T → f (A.st x) ≤ c)
    {w : W} (hw : w ∈ M.cone) : f w ≤ c * M.e w := by
  have hv := A.π_cone T hw
  have ev : M.e (A.π T w) ≤ M.e w := (A.filter T).le w hw
  by_cases h0 : M.e (A.π T w) = 0
  · rw [← hf.2 w, eq_zero hv h0, map_zero]; exact mul_nonneg c0 (e_nonneg hw)
  have e0 : 0 < M.e (A.π T w) := lt_of_le_of_ne (e_nonneg hv) (Ne.symm h0)
  have mem : (M.e (A.π T w))⁻¹ • A.π T w ∈ A.face T := by
    refine ⟨⟨M.smul_mem (inv_nonneg.2 e0.le) hv, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ h0]⟩, ?_⟩
    rw [map_smul, smul_eq_mul, A.T_π T d, ← A.e_π T d, inv_mul_cancel₀ h0]
  have := G.le A h mem
  rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ e0, hf.2 w] at this
  calc f w ≤ M.e (A.π T w) * c := this
    _ ≤ M.e w * c := mul_le_mul_of_nonneg_right ev c0
    _ = c * M.e w := mul_comm _ _

/-- **The faces of planes are smooth, for effects**: an effect that sees the states through the filter of the
    plane `T` and vanishes at `α_w` is a multiple of `w' ∘ Φ(T)`, where `w' = T ∧ w^⊥`. -/
theorem Good.smooth (G : A.Good T) (hT : IsHeightTwo T) {w w' : Point L} (hw : w.1 ≤ T) (e' : w'.1 = T ⊓ O.perp w.1) {f : W →L[ℝ] ℝ}
    (hf : f ∈ A.planeEffects T) (h0 : f (A.st w) = 0) (v : W) : f v = f (A.st w') * A.eff w'.1 (A.π T v) := by
  have w'T : w'.1 ≤ T := by rw [e']; exact inf_le_left
  have split : T = w.1 ⊔ w'.1 := by obtain ⟨v, hv, h⟩ := A.plane_split hT hw; rw [h, e', ← hv]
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
  -- the multiples of `w' ∘ Φ(T)`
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
  by_cases hz : h = 0
  · intro v; rw [hz]; show (0 : ℝ) = 0 * _; rw [zero_mul]
  have hK := mK.1 hh.1
  -- the supremum on the plane is one
  have sup : ∀ c < (1 : ℝ), ∃ y : Point L, y.1 ≤ T ∧ c < h (A.st y) := by
    intro c c1
    by_contra k
    push Not at k
    set c' := max c (1 / 2) with hc'
    have c0' : 0 < c' := lt_max_of_lt_right (by norm_num)
    have c1' : c' < 1 := max_lt c1 (by norm_num)
    have b := fun {v : W} (hv : v ∈ M.cone) => G.le_cone A d hK.1 c0'.le (fun x hx => (k x hx).trans (le_max_left _ _)) hv
    have m1 : c'⁻¹ • h ∈ K := mK.2 ⟨⟨fun v hv => by
        have := (hK.1.1 v hv).1
        show 0 ≤ c'⁻¹ * h v ∧ c'⁻¹ * h v ≤ M.e v
        exact ⟨mul_nonneg (inv_nonneg.2 c0'.le) this, by rw [inv_mul_le_iff₀ c0']; exact b hv⟩, fun v => by
        show c'⁻¹ * h (A.π T v) = c'⁻¹ * h v; rw [hK.1.2 v]⟩, by show c'⁻¹ * h _ = 0; rw [hK.2, mul_zero]⟩
    have m0 : (0 : W →L[ℝ] ℝ) ∈ K := mK.2 ⟨⟨zero_effect, fun _ => rfl⟩, rfl⟩
    have := hh.2 m1 m0 ⟨c', 1 - c', c0', by linarith, by ring, by rw [smul_zero, add_zero, smul_inv_smul₀ c0'.ne']⟩
    refine hz ?_
    ext v
    have e : c'⁻¹ * h v = h v := congrArg (fun f : W →L[ℝ] ℝ => f v) this
    have : (c'⁻¹ - 1) * h v = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with z | z
    · have : c'⁻¹ = 1 := by linarith
      rw [inv_eq_one] at this; exact absurd this c1'.ne
    · exact z
  -- `h` is extreme among all effects of the plane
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
  -- so its complement is a proposition
  have wn : A.eff T (A.st w) = 1 := (A.p_one w T).2 hw
  obtain ⟨P, wP, hP⟩ := A.lift T d hT (A.compl_extreme T d ex) hw (by show A.eff T _ - h _ = 1; rw [wn, hK.2, sub_zero])
  have hR : ∀ v, h v = A.eff (O.perp P) (A.π T v) := by
    intro v
    have := hP v
    have this : A.eff T v - h v = A.eff P (A.π T v) := this
    rw [A.perp_val, A.e_π T d]; linarith
  have Rw : O.perp P ≤ O.perp w.1 := O.anti wP
  have meet : O.perp P ⊓ T ≠ ⊥ := by
    intro k
    obtain ⟨c, c1, hc⟩ := G.gap _ k
    obtain ⟨y, yT, hy⟩ := sup c c1
    have := hc y yT
    rw [hR, A.π_of_le T yT] at hy
    exact absurd this (not_le.2 hy)
  have w'R : w'.1 ≤ O.perp P := by
    have le : O.perp P ⊓ T ≤ w'.1 := by rw [e']; exact le_inf inf_le_right (inf_le_left.trans Rw)
    rw [← (w'.2.le_iff.1 le).resolve_left meet]; exact inf_le_left
  -- on the atoms of `T` it is `w'`
  have same : ∀ x : Point L, x.1 ≤ T → A.eff (O.perp P) (A.st x) = A.eff w'.1 (A.st x) := by
    intro x hx
    have s := A.p_sup x (a := w'.1) (b := O.perp P ⊓ O.perp w'.1) (by
      have := O.anti (inf_le_right : O.perp P ⊓ O.perp w'.1 ≤ O.perp w'.1); rwa [O.invol] at this)
    rw [A.modular.split w'R] at s
    have z : A.p x (O.perp P ⊓ O.perp w'.1) = 0 := by
      rw [A.p_zero]
      refine hx.trans ?_
      rw [split]
      refine sup_le ?_ ?_
      · have := O.anti (inf_le_left : O.perp P ⊓ O.perp w'.1 ≤ O.perp P); rw [O.invol] at this; exact wP.trans this
      · have := O.anti (inf_le_right : O.perp P ⊓ O.perp w'.1 ≤ O.perp w'.1); rwa [O.invol] at this
    rw [z, add_zero] at s; exact s
  have hw' : ∀ v, h v = A.eff w'.1 (A.π T v) := fun v => by rw [hR v, A.ext_plane T d same]
  intro v
  rw [hw' (A.st w'), A.π_of_le T w'T, A.st_one, one_mul, hw' v]

/-! ### The closed span of a face -/

omit d in
variable (T) in
/-- **`W_T`**, the closed span of the face of `T` -/
def spanFace : Submodule ℝ W := (Submodule.span ℝ (A.face T)).topologicalClosure

omit d in
theorem mem_spanFace {α : W} (h : α ∈ A.face T) : α ∈ A.spanFace T := Submodule.le_topologicalClosure _ (Submodule.subset_span h)

omit d in
theorem st_face {x : Point L} (h : x.1 ≤ T) : A.st x ∈ A.face T := ⟨pure_state (A.st_pure x), (A.p_one x T).2 h⟩

/-- the filter maps into `W_T` -/
theorem π_span (v : W) : A.π T v ∈ A.spanFace T := by
  have cl : IsClosed (A.spanFace T : Set W) := Submodule.isClosed_topologicalClosure _
  have : closure (Submodule.span ℝ M.pure : Set W) ⊆ (A.π T) ⁻¹' (A.spanFace T : Set W) := by
    refine closure_minimal ?_ (cl.preimage (A.π T).continuous)
    show Submodule.span ℝ M.pure ≤ (A.spanFace T).comap (A.π T).toLinearMap
    refine Submodule.span_le.2 fun α hα => ?_
    obtain ⟨x, rfl⟩ := A.exists_st hα
    show A.π T (A.st x) ∈ A.spanFace T
    by_cases k : x.1 ≤ O.perp T
    · rw [A.π_zero T k]; exact Submodule.zero_mem _
    · obtain ⟨y, -, yT, e⟩ := A.π_proj T k
      rw [e]; exact Submodule.smul_mem _ _ (A.mem_spanFace (A.st_face yT))
  exact this (by rw [d.closure_eq]; exact Set.mem_univ v)

omit d in
/-- the filter is the identity on `W_T` -/
theorem Good.π_id (G : A.Good T) {v : W} (hv : v ∈ A.spanFace T) : A.π T v = v := by
  have cl : IsClosed {v | A.π T v = v} := isClosed_eq (A.π T).continuous continuous_id
  have cv : Convex ℝ {v | A.π T v = v} := by
    intro u hu v hv a b _ _ _
    have hu : A.π T u = u := hu
    have hv : A.π T v = v := hv
    show A.π T (a • u + b • v) = _
    rw [map_add, map_smul, map_smul, hu, hv]
  have face : A.face T ⊆ {v | A.π T v = v} := G.hull.trans (closure_minimal (convexHull_min (by
    rintro _ ⟨x, hx, rfl⟩; exact A.π_of_le T hx) cv) cl)
  have : closure (Submodule.span ℝ (A.face T) : Set W) ⊆ {v | A.π T v = v} := by
    refine closure_minimal ?_ cl
    show Submodule.span ℝ (A.face T) ≤ LinearMap.eqLocus (A.π T).toLinearMap LinearMap.id
    exact Submodule.span_le.2 fun α hα => face hα
  exact this hv

/-- **`Geometry.functionals_on_a_face`, from the smoothness for effects**, if the filter is the identity on `W_T` -/
theorem smooth_span_of (id : ∀ v ∈ A.spanFace T, A.π T v = v) (hT : IsHeightTwo T) {w : Point L} (hw : w.1 ≤ T)
    (sm : ∀ w' : Point L, w'.1 = T ⊓ O.perp w.1 → ∀ f ∈ A.planeEffects T, f (A.st w) = 0 → ∀ v, f v = f (A.st w') * A.eff w'.1 (A.π T v)) (g : A.spanFace T →L[ℝ] ℝ)
    (h1 : ∀ v : A.spanFace T, (v : W) ∈ A.face T → 0 ≤ g v) (h0 : ∀ v : A.spanFace T, (v : W) = A.st w → g v = 0) :
    ∃ c : ℝ, ∀ v : A.spanFace T, g v = c * A.eff (T ⊓ O.perp w.1) v := by
  obtain ⟨w', e', -⟩ := A.plane_split hT hw
  let π' : W →L[ℝ] A.spanFace T := (A.π T).codRestrict _ (A.π_span d)
  let F : W →L[ℝ] ℝ := g.comp π'
  have Fv : ∀ v, F v = g ⟨A.π T v, A.π_span d v⟩ := fun _ => rfl
  have pos : ∀ v ∈ M.cone, 0 ≤ F v := by
    intro v hv
    have hv' := A.π_cone T hv
    by_cases e0 : M.e (A.π T v) = 0
    · rw [Fv]
      have : (⟨A.π T v, A.π_span d v⟩ : A.spanFace T) = 0 := Subtype.ext (eq_zero hv' e0)
      rw [this, map_zero]
    have ep : 0 < M.e (A.π T v) := lt_of_le_of_ne (e_nonneg hv') (Ne.symm e0)
    have mem : (M.e (A.π T v))⁻¹ • A.π T v ∈ A.face T := by
      refine ⟨⟨M.smul_mem (inv_nonneg.2 ep.le) hv', by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ e0]⟩, ?_⟩
      rw [map_smul, smul_eq_mul, A.T_π T d, ← A.e_π T d, inv_mul_cancel₀ e0]
    have := h1 ((M.e (A.π T v))⁻¹ • ⟨A.π T v, A.π_span d v⟩) mem
    rw [map_smul, smul_eq_mul, ← Fv] at this
    exact (mul_nonneg_iff_of_pos_left (inv_pos.2 ep)).1 this
  set m := ‖F‖ + 1 with hm
  have m0 : 0 < m := by have := norm_nonneg F; linarith
  have mem : m⁻¹ • F ∈ A.planeEffects T := by
    refine ⟨fun v hv => ⟨mul_nonneg (inv_nonneg.2 m0.le) (pos v hv), ?_⟩, fun v => ?_⟩
    · show m⁻¹ * F v ≤ M.e v
      rw [inv_mul_le_iff₀ m0]
      have b1 := F.le_opNorm v
      have b2 := norm_le_e hv
      have b3 := le_abs_self (F v)
      rw [Real.norm_eq_abs] at b1
      have b4 := norm_nonneg F
      have b5 := e_nonneg hv
      nlinarith
    · show m⁻¹ * F (A.π T v) = m⁻¹ * F v
      rw [Fv, Fv]
      congr 2
      exact Subtype.ext (A.π_π T d v)
  have z : (m⁻¹ • F) (A.st w) = 0 := by
    show m⁻¹ * F (A.st w) = 0
    rw [Fv, h0 _ (A.π_of_le T hw), mul_zero]
  have key := sm w' e' _ mem z
  refine ⟨F (A.st w'), fun v => ?_⟩
  have k := key v
  have k : m⁻¹ * F v = m⁻¹ * F (A.st w') * A.eff w'.1 (A.π T v) := k
  have k' : F v = F (A.st w') * A.eff w'.1 (A.π T v) := by
    have : m⁻¹ ≠ 0 := inv_ne_zero m0.ne'
    refine mul_left_cancel₀ this ?_
    rw [k]; ring
  have id := id v.1 v.2
  rw [id, Fv] at k'
  rw [← e', ← k']
  congr 1
  exact Subtype.ext id.symm

/-- **`Geometry.functionals_on_a_face`**: a continuous linear functional on the closed span of the face of a
    plane `T` that is nonnegative on the face and vanishes at `α_w` is a multiple of the restriction of
    `T ∧ w^⊥`. -/
theorem Good.smooth_span (G : A.Good T) (hT : IsHeightTwo T) {w : Point L} (hw : w.1 ≤ T) (g : A.spanFace T →L[ℝ] ℝ)
    (h1 : ∀ v : A.spanFace T, (v : W) ∈ A.face T → 0 ≤ g v) (h0 : ∀ v : A.spanFace T, (v : W) = A.st w → g v = 0) :
    ∃ c : ℝ, ∀ v : A.spanFace T, g v = c * A.eff (T ⊓ O.perp w.1) v :=
  A.smooth_span_of d (fun _ hv => G.π_id A hv) hT hw (fun _ e' _ hf h0 v => G.smooth A d hT hw e' hf h0 v) g h1 h0

end PostulateOn

end ChainLaw
