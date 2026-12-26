import Geometry.Proofs.Spaces.ModelFree

/-!
# What a filter keeps

For a proposition `Q ≠ 1` every effect, taken after the filter `Φ(Q)`, vanishes at the pure states where `Q` is
impossible.  The effects that do so form a face of the set of all effects, its extreme points are the
propositions below `Q`, and by the theorem of Krein and Milman they determine the face.  So a vector at which
all propositions below `Q` vanish is sent to zero by `Φ(Q)`.  No compactness of the state space is used, and no
density.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

namespace StateSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}

/-- the effects separate the vectors -/
theorem effects_separate {v : W} (h : ∀ g ∈ M.effects, g v = 0) : v = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun f => ?_
  set C := ‖f‖ + 1 with hC
  have C0 : 0 < C := by have := norm_nonneg f; linarith
  have mem : (2 * C)⁻¹ • (f + C • M.e) ∈ M.effects := by
    intro u hu
    have h1 := (le_abs_self _).trans (f.le_opNorm u)
    have h2 := (neg_abs_le _).trans' (neg_le_neg (f.le_opNorm u))
    have h3 := norm_le_e (M := M) hu
    have h4 : ‖f‖ * ‖u‖ ≤ C * M.e u := mul_le_mul (by linarith) h3 (norm_nonneg _) C0.le
    show 0 ≤ (2 * C)⁻¹ * (f u + C * M.e u) ∧ (2 * C)⁻¹ * (f u + C * M.e u) ≤ M.e u
    constructor
    · refine mul_nonneg (by positivity) ?_; linarith
    · rw [inv_mul_le_iff₀ (by positivity)]; linarith
  have h1 := h _ mem
  have h2 := h _ (e_effect (M := M))
  have h1 : (2 * C)⁻¹ * (f v + C * M.e v) = 0 := h1
  rw [h2, mul_zero, add_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (by positivity)

/-- the complement of an extreme effect is an extreme effect -/
theorem compl_extreme {f : W →L[ℝ] ℝ} (h : f ∈ M.effects.extremePoints ℝ) : M.e - f ∈ M.effects.extremePoints ℝ := by
  refine ⟨compl_effect h.1, fun g hg k hk hs => ?_⟩
  obtain ⟨a, b, a0, b0, ab, e⟩ := hs
  have := h.2 (compl_effect hg) (compl_effect hk) ⟨a, b, a0, b0, ab, by
    have : a • (M.e - g) + b • (M.e - k) = (a + b) • M.e - (a • g + b • k) := by rw [smul_sub, smul_sub, add_smul]; abel
    rw [this, e, ab, one_smul, sub_sub_cancel]⟩
  rw [← this, sub_sub_cancel]

end StateSpace

namespace Postulate

open StateSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O)

/-- the pure states where `Q` is impossible -/
def off (Q : L) : Set W := {α | α ∈ M.pure ∧ A.eff (O.perp Q) α = 1}

theorem off_sub (Q : L) : A.off Q ⊆ M.states := fun _ hα => pure_state hα.1

theorem mem_cut {Q : L} {f : W →L[ℝ] ℝ} (hf : f ∈ M.effects) (f0 : ∀ x : Point L, x.1 ≤ O.perp Q → f (A.st x) = 0) : f ∈ cut M.effects (A.off Q) ∅ := by
  refine ⟨hf, fun α hα => ?_, fun α hα => absurd hα (Set.notMem_empty α)⟩
  obtain ⟨x, rfl⟩ := A.exists_st hα.1
  exact f0 x ((A.p_one x _).1 hα.2)

/-- the extreme points of the face of the effects that vanish where `Q ≠ 1` is impossible are the propositions
    below `Q` -/
theorem extreme_prop {Q : L} (hQ : Q ≠ ⊤) {g : W →L[ℝ] ℝ} (hg : g ∈ (cut M.effects (A.off Q) ∅).extremePoints ℝ) : ∃ c ≤ Q, A.eff c = g := by
  have ne : O.perp Q ≠ ⊥ := fun k => hQ (by rw [← O.invol Q, k, O.perp_bot])
  obtain ⟨β, hβ, e1⟩ := A.exists_one ne
  have he := cut_extreme (M := M) le_rfl (A.off_sub Q) (Set.empty_subset _) hg
  -- the complement of `g` is a proposition
  obtain ⟨c, hc⟩ := A.exists_prop (compl_extreme he) ⟨β, hβ, by show M.e β - g β = 1; rw [hg.1.2.1 β ⟨hβ, e1⟩, pure_e hβ, sub_zero]⟩
  have k : O.perp Q ≤ c := A.atomistic _ _ fun x hx => (A.p_one x c).1 (by
    show A.eff c (A.st x) = 1
    rw [hc]
    show M.e _ - g _ = 1
    rw [hg.1.2.1 _ ⟨A.st_pure x, (A.p_one x _).2 hx⟩, pure_e (A.st_pure x), sub_zero])
  refine ⟨O.perp c, by have := O.anti k; rwa [O.invol] at this, ?_⟩
  rw [A.perp, hc]; abel

/-- **an effect that vanishes at the pure states where `Q ≠ 1` is impossible** lies in every closed convex set
    that contains the propositions below `Q` -/
theorem effect_mem {Q : L} (hQ : Q ≠ ⊤) {C : Set (W →L[ℝ] ℝ)} (cl : WClosed C) (cv : Convex ℝ C) (z : ∀ c ≤ Q, A.eff c ∈ C) {f : W →L[ℝ] ℝ} (hf : f ∈ M.effects)
    (f0 : ∀ x : Point L, x.1 ≤ O.perp Q → f (A.st x) = 0) : f ∈ C := by
  refine subset_of_extreme (cut_sub (A.off Q) ∅) (cut_closed wclosed_effects _ ∅) (cut_convex effects_convex _ ∅) cl cv (fun g hg => ?_) (A.mem_cut hf f0)
  obtain ⟨c, hc, rfl⟩ := A.extreme_prop hQ hg
  exact z c hc

/-- such an effect is determined by the propositions below `Q` -/
theorem effect_eq_zero {Q : L} (hQ : Q ≠ ⊤) {v : W} (z : ∀ c ≤ Q, A.eff c v = 0) {f : W →L[ℝ] ℝ} (hf : f ∈ M.effects) (f0 : ∀ x : Point L, x.1 ≤ O.perp Q → f (A.st x) = 0) : f v = 0 := by
  let C : Set (W →L[ℝ] ℝ) := {g | ∀ w ∈ ({v} : Set W), g w = (fun _ => (0 : ℝ)) w}
  have cvC : Convex ℝ C := by
    intro g hg k hk a b _ _ _ w hw
    show a * g w + b * k w = 0
    rw [hg w hw, hk w hw]; ring
  exact A.effect_mem hQ (wclosed_eq _ _) cvC (fun c hc w hw => by rw [Set.mem_singleton_iff.1 hw]; exact z c hc) hf f0 v rfl

/-- **the value at a vector is largest at a proposition**, among the effects that vanish where `Q ≠ 1` is
    impossible -/
theorem exists_prop_max {Q : L} (hQ : Q ≠ ⊤) (w : W) : ∃ c ≤ Q, ∀ f ∈ M.effects, (∀ x : Point L, x.1 ≤ O.perp Q → f (A.st x) = 0) → f w ≤ A.eff c w := by
  set N : Set (W →L[ℝ] ℝ) := cut M.effects (A.off Q) ∅ with hN
  have cN : IsCompact (WeakDual.toStrongDual ⁻¹' N : Set (WeakDual ℝ W)) := compact_of (cut_sub _ ∅) (cut_closed wclosed_effects _ ∅)
  have ev : Continuous fun f : WeakDual ℝ W => f w := WeakDual.eval_continuous w
  have ne : (WeakDual.toStrongDual ⁻¹' N : Set (WeakDual ℝ W)).Nonempty := ⟨0, zero_effect, fun _ _ => rfl, fun _ h => absurd h (Set.notMem_empty _)⟩
  obtain ⟨m, hm, mx⟩ := cN.exists_isMaxOn ne ev.continuousOn
  -- the part where the maximum is attained
  let N' : Set (WeakDual ℝ W) := (WeakDual.toStrongDual ⁻¹' N) ∩ {f | f w = m w}
  have cN' : IsCompact N' := cN.inter_right (isClosed_eq ev continuous_const)
  obtain ⟨g, hg⟩ := cN'.extremePoints_nonempty ⟨m, hm, rfl⟩
  have gN : WeakDual.toStrongDual g ∈ N.extremePoints ℝ := by
    refine ⟨hg.1.1, fun s hs t ht hst => ?_⟩
    obtain ⟨a, b, a0, b0, ab, e⟩ := hst
    have ev : a * s w + b * t w = m w := by
      have := congrArg (fun f : W →L[ℝ] ℝ => f w) e
      have this : a * s w + b * t w = g w := this
      rw [this]; exact hg.1.2
    have h1 : s w ≤ m w := mx (show WeakDual.toStrongDual.symm s ∈ (WeakDual.toStrongDual ⁻¹' N : Set (WeakDual ℝ W)) from hs)
    have h2 : t w ≤ m w := mx (show WeakDual.toStrongDual.symm t ∈ (WeakDual.toStrongDual ⁻¹' N : Set (WeakDual ℝ W)) from ht)
    have es : a * m w + b * m w = m w := by rw [← add_mul, ab, one_mul]
    exact hg.2 (show WeakDual.toStrongDual.symm s ∈ N' from ⟨hs, by show s w = m w; nlinarith⟩) (show WeakDual.toStrongDual.symm t ∈ N' from ⟨ht, by show t w = m w; nlinarith⟩) ⟨a, b, a0, b0, ab, e⟩
  obtain ⟨c, hc, e⟩ := A.extreme_prop hQ gN
  refine ⟨c, hc, fun f hf f0 => ?_⟩
  have h1 : f w ≤ m w := mx (show WeakDual.toStrongDual.symm f ∈ (WeakDual.toStrongDual ⁻¹' N : Set (WeakDual ℝ W)) from A.mem_cut hf f0)
  have h2 : A.eff c w = m w := by rw [e]; exact hg.1.2
  rw [h2]; exact h1

/-- **the norm of a vector that `Φ(Q)` fixes** is at most twice the largest value of a proposition below `Q`, if
    its intensity is zero -/
theorem norm_le_of_props {Q : L} (hQ : Q ≠ ⊤) {w : W} (fix : A.π Q w = w) (e0 : M.e w = 0) {δ : ℝ} (h : ∀ c ≤ Q, |A.eff c w| ≤ δ) : ‖w‖ ≤ 2 * δ := by
  -- effects
  have key : ∀ g ∈ M.effects, |g w| ≤ δ := by
    intro g hg
    have cl : WClosed {f : W →L[ℝ] ℝ | |f w| ≤ δ} := isClosed_le (continuous_abs.comp (WeakDual.eval_continuous w)) continuous_const
    have cv : Convex ℝ {f : W →L[ℝ] ℝ | |f w| ≤ δ} := by
      intro f hf k hk a b a0 b0 ab
      show |a * f w + b * k w| ≤ δ
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg b0]
      have hf : |f w| ≤ δ := hf
      have hk : |k w| ≤ δ := hk
      calc a * |f w| + b * |k w| ≤ a * δ + b * δ := add_le_add (mul_le_mul_of_nonneg_left hf a0) (mul_le_mul_of_nonneg_left hk b0)
        _ = δ := by rw [← add_mul, ab, one_mul]
    have := A.effect_mem hQ cl cv h (f := g.comp (A.π Q)) (fun u hu => by
      have h1 := hg _ (A.π_cone Q hu)
      exact ⟨h1.1, h1.2.trans ((A.filter Q).le u hu)⟩) fun x hx => by show g (A.π Q (A.st x)) = 0; rw [A.π_zero Q hx, map_zero]
    have this : |g (A.π Q w)| ≤ δ := this
    rwa [fix] at this
  obtain ⟨f, f1, fw⟩ := exists_dual_vector'' ℝ w
  have mem : (1 / 2 : ℝ) • (f + M.e) ∈ M.effects := by
    intro u hu
    have h1 := (le_abs_self _).trans (f.le_opNorm u)
    have h2 := (neg_abs_le _).trans' (neg_le_neg (f.le_opNorm u))
    have h3 := norm_le_e (M := M) hu
    have h4 : ‖f‖ * ‖u‖ ≤ M.e u := (mul_le_of_le_one_left (norm_nonneg _) f1).trans h3
    show 0 ≤ (1 / 2 : ℝ) * (f u + M.e u) ∧ (1 / 2 : ℝ) * (f u + M.e u) ≤ M.e u
    constructor <;> linarith
  have := (le_abs_self _).trans (key _ mem)
  have this : (1 / 2 : ℝ) * (f w + M.e w) ≤ δ := this
  rw [e0, fw] at this
  have this : (1 / 2 : ℝ) * (‖w‖ + 0) ≤ δ := this
  linarith

/-- **the propositions below `Q ≠ 1` determine what the filter of `Q` gives** -/
theorem filter_eq_zero {Q : L} (hQ : Q ≠ ⊤) {v : W} (z : ∀ c ≤ Q, A.eff c v = 0) : A.π Q v = 0 := by
  refine effects_separate (M := M) fun f hf => ?_
  refine A.effect_eq_zero hQ z (f := f.comp (A.π Q)) (fun w hw => ?_) fun x hx => ?_
  · have h1 := hf _ (A.π_cone Q hw)
    exact ⟨h1.1, h1.2.trans ((A.filter Q).le w hw)⟩
  · show f (A.π Q (A.st x)) = 0
    rw [A.π_zero Q hx, map_zero]

/-- `e ∘ Φ(Q) = Q` on all vectors -/
theorem e_after (Q : L) (w : W) : M.e (A.π Q w) = A.eff Q w := by
  have : M.e.comp (A.π Q) = A.eff Q := A.effect_unique (fun w hw => ⟨e_nonneg (A.π_cone Q hw), (A.filter Q).le w hw⟩)
    (fun α hα h => by
      obtain ⟨x, rfl⟩ := A.exists_st hα
      show M.e (A.π Q (A.st x)) = 1
      rw [A.π_of_le Q ((A.p_one x Q).1 h), pure_e hα]) fun α hα h => by
      obtain ⟨x, rfl⟩ := A.exists_st hα
      show M.e (A.π Q (A.st x)) = 0
      rw [A.π_zero Q ((A.p_one x _).1 h), map_zero]
  exact congrArg (fun f : W →L[ℝ] ℝ => f w) this

/-- the filters compose, `Φ(Q) Φ(Q') = Φ(Q)` for `Q ≤ Q'` -/
theorem after_after {Q Q' : L} (h : Q ≤ Q') (hQ : Q ≠ ⊤) (w : W) : A.π Q (A.π Q' w) = A.π Q w := by
  rw [← sub_eq_zero, ← map_sub]
  refine A.filter_eq_zero hQ fun c hc => ?_
  rw [map_sub, A.undisturbed (hc.trans h) (A.after_effect Q' c), sub_self]

/-- after the filter of `Q` a proposition orthogonal to `Q` is impossible -/
theorem zero_after {Q y : L} (h : y ≤ O.perp Q) (w : W) : A.eff y (A.π Q w) = 0 := by
  have : (A.eff y).comp (A.π Q) = 0 := A.effect_zero (A.after_effect Q y) fun α hα => by
    obtain ⟨x, rfl⟩ := A.exists_st hα
    show A.eff y (A.π Q (A.st x)) = 0
    by_cases k : x.1 ≤ O.perp Q
    · rw [A.π_zero Q k, map_zero]
    · obtain ⟨s, -, sQ, e⟩ := A.π_proj Q k
      have : A.eff y (A.st s) = 0 := (A.p_zero s y).2 (sQ.trans (by have := O.anti h; rwa [O.invol] at this))
      rw [e, map_smul, this, smul_zero]
  exact congrArg (fun f : W →L[ℝ] ℝ => f w) this

/-- **an atom after a filter**: if `z` is the projection of the atom `y` on `Q`, then `y ∘ Φ(Q) = p(z, y) z` on
    all vectors -/
theorem atom_after {Q : L} {y z : Point L} (hz : z.1 ≤ Q) (hy : y.1 ≤ z.1 ⊔ O.perp Q) (z1 : z.1 ≠ ⊤) (w : W) : A.eff y.1 (A.π Q w) = A.p z y.1 * A.eff z.1 w := by
  have key := A.effect_eq_zero z1 (v := w - A.eff z.1 w • A.st z) (fun c hc => ?_) (A.after_effect Q y.1) fun x hx => ?_
  · have key : A.eff y.1 (A.π Q (w - A.eff z.1 w • A.st z)) = 0 := key
    rw [map_sub, map_smul, A.π_of_le Q hz, map_sub, map_smul, sub_eq_zero] at key
    rw [key, smul_eq_mul, mul_comm]; rfl
  · rcases z.2.le_iff.1 hc with k | k
    · rw [k, A.eff_bot]; rfl
    · have : A.eff z.1 (A.st z) = 1 := A.st_one z
      rw [k, map_sub, map_smul, this, smul_eq_mul, mul_one, sub_self]
  · show A.eff y.1 (A.π Q (A.st x)) = 0
    by_cases k : x.1 ≤ O.perp Q
    · rw [A.π_zero Q k, map_zero]
    · obtain ⟨s, hs, sQ, e⟩ := A.π_proj Q k
      have s1 : s.1 ≤ O.perp z.1 := by rw [hs]; exact inf_le_left.trans (sup_le hx (O.anti hz))
      have h1 : z.1 ≤ O.perp s.1 := by have := O.anti s1; rwa [O.invol] at this
      have : A.eff y.1 (A.st s) = 0 := (A.p_zero s y.1).2 (by have := O.anti (hy.trans (sup_le h1 (O.anti sQ))); rwa [O.invol] at this)
      rw [e, map_smul, this, smul_zero]

variable (d : Dense (Submodule.span ℝ M.pure : Set W))

include d in
/-- **a vector that every filter of a finite join of atoms sends to zero is zero**, if the pure states span a
    dense subspace -/
theorem eq_zero_of_filters {v : W} (h : ∀ s : Finset (Point L), A.π (s.sup fun x => x.1) v = 0) : v = 0 := by
  classical
  have key : ∀ u ∈ Submodule.span ℝ M.pure, ∃ s : Finset (Point L), ∀ t : Finset (Point L), s ⊆ t → A.π (t.sup fun x => x.1) u = u := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨x, rfl⟩ := A.exists_st hu
      exact ⟨{x}, fun t ht => A.π_of_le _ (Finset.le_sup (f := fun x : Point L => x.1) (ht (Finset.mem_singleton_self x)))⟩
    | zero => exact ⟨∅, fun t _ => map_zero _⟩
    | add a b _ _ ha hb =>
      obtain ⟨s, hs⟩ := ha
      obtain ⟨t, ht⟩ := hb
      exact ⟨s ∪ t, fun r hr => by rw [map_add, hs r (Finset.union_subset_left hr), ht r (Finset.union_subset_right hr)]⟩
    | smul c a _ ha =>
      obtain ⟨s, hs⟩ := ha
      exact ⟨s, fun r hr => by rw [map_smul, hs r hr]⟩
  rw [← norm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg v)
  obtain ⟨u, hu, lt⟩ := Metric.mem_closure_iff.1 (d v) (ε / 2) (by linarith)
  rw [dist_eq_norm] at lt
  obtain ⟨s, hs⟩ := key u hu
  have e : A.π (s.sup fun x => x.1) (u - v) = u := by rw [map_sub, hs s subset_rfl, h s, sub_zero]
  have b : ‖u‖ ≤ ‖u - v‖ := by
    conv_lhs => rw [← e]
    have := (A.filter (s.sup fun x => x.1)).toIsOperation.norm_le (u - v)
    rwa [one_mul] at this
  rw [norm_sub_rev] at b
  have t : ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by have := norm_add_le (v - u) u; rwa [sub_add_cancel] at this
  linarith

end Postulate

end ChainLaw
