import Geometry.Proofs.Spaces.ModelPlane

/-!
# The chain law by way of (H)

For models with fewer effects (`Geometry.fewer_effects`); and the proof that (H) gives what is used of the
faces.  The shorter way, without (H), is in `Geometry/Proofs/Spaces/ModelFree.lean`.
-/

set_option autoImplicit false

namespace ChainLaw

/-! ### Finite joins of atoms -/

section lattice

variable {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L}

/-- `c` is a join of at most `n` atoms -/
def JoinOf (n : ℕ) (c : L) : Prop := ∃ s : Finset (Point L), s.card ≤ n ∧ s.sup (fun x => x.1) = c

/-- **the exchange property** for a finite join of atoms -/
theorem exchange_join (F : O.Feet) (cov : ∀ (x : Point L) (a : L), ¬ x.1 ≤ a → a ⋖ a ⊔ x.1) [DecidableEq (Point L)] {y : Point L} :
    ∀ s : Finset (Point L), y.1 ≤ s.sup (fun x => x.1) → ∃ x ∈ s, s.sup (fun x => x.1) = y.1 ⊔ (s.erase x).sup (fun x => x.1) := by
  intro s
  induction s using Finset.induction_on with
  | empty => intro h; rw [Finset.sup_empty] at h; exact absurd (le_bot_iff.1 h) y.2.1
  | insert a t ha ih =>
    intro h
    by_cases k : y.1 ≤ t.sup (fun x => x.1)
    · obtain ⟨x, hx, e⟩ := ih k
      refine ⟨x, Finset.mem_insert_of_mem hx, ?_⟩
      have ne : a ≠ x := fun e => ha (by rw [e]; exact hx)
      rw [Finset.erase_insert_of_ne ne, Finset.sup_insert, Finset.sup_insert, e, sup_left_comm]
    · refine ⟨a, Finset.mem_insert_self _ _, ?_⟩
      rw [Finset.erase_insert ha, Finset.sup_insert]
      rw [Finset.sup_insert] at h
      have na : ¬ a.1 ≤ t.sup (fun x => x.1) := fun m => k (h.trans (sup_le m le_rfl))
      have c := cov a _ na
      have lt : t.sup (fun x => x.1) < t.sup (fun x => x.1) ⊔ y.1 := lt_of_le_of_ne le_sup_left fun e => k (by rw [e]; exact le_sup_right)
      have := (c.eq_or_eq lt.le (sup_le le_sup_left (by rw [sup_comm]; exact h))).resolve_left lt.ne'
      rw [sup_comm a.1, ← this, sup_comm]

/-- **the projection of a finite join** -/
theorem foot_join (m : O.Modular) {y : L} (t : Finset (Point L)) :
    (y ⊔ t.sup (fun x => x.1)) ⊓ O.perp y = t.sup (fun x => O.foot x.1 (O.perp y)) := by
  have e : ∀ x : L, y ⊔ O.foot x (O.perp y) = y ⊔ x := fun x => by
    have := m.split (a := y) (b := x ⊔ y) le_sup_right
    unfold Ortho.foot; rw [O.invol, this, sup_comm]
  have s1 : y ⊔ t.sup (fun x => O.foot x.1 (O.perp y)) = y ⊔ t.sup (fun x => x.1) := by
    refine le_antisymm (sup_le le_sup_left (Finset.sup_le fun x hx => ?_)) (sup_le le_sup_left (Finset.sup_le fun x hx => ?_))
    · refine (le_sup_right : _ ≤ y ⊔ O.foot x.1 (O.perp y)).trans ?_
      rw [e]; exact sup_le_sup_left (Finset.le_sup (f := fun x : Point L => x.1) hx) _
    · refine (le_sup_right : _ ≤ y ⊔ x.1).trans ?_
      rw [← e]; exact sup_le_sup_left (Finset.le_sup (f := fun x : Point L => O.foot x.1 (O.perp y)) hx) _
  rw [← s1]
  exact m y _ (Finset.sup_le fun x _ => inf_le_right)

/-- **the part of a finite join orthogonal to one of its atoms is a join of fewer atoms** -/
theorem JoinOf.pred (F : O.Feet) (cov : ∀ (x : Point L) (a : L), ¬ x.1 ≤ a → a ⋖ a ⊔ x.1) {n : ℕ} {c : L} (h : JoinOf (n + 1) c) {y : Point L}
    (hy : y.1 ≤ c) : JoinOf n (c ⊓ O.perp y.1) := by
  classical
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨x, hx, e⟩ := exchange_join F cov s hy
  rw [e, foot_join F.mod]
  -- the feet that are not zero
  let f : Point L → Finset (Point L) := fun z => if h : ¬ z.1 ≤ O.perp (O.perp y.1) then {⟨O.foot z.1 (O.perp y.1), F.atom z _ h⟩} else ∅
  refine ⟨(s.erase x).biUnion f, ?_, ?_⟩
  · refine (Finset.card_biUnion_le).trans ?_
    calc ∑ z ∈ s.erase x, (f z).card ≤ ∑ z ∈ s.erase x, 1 := Finset.sum_le_sum fun z _ => by
          show (if h : ¬ z.1 ≤ O.perp (O.perp y.1) then _ else ∅ : Finset (Point L)).card ≤ 1
          split_ifs
          · rw [Finset.card_empty]; exact zero_le_one
          · rw [Finset.card_singleton]
      _ = (s.erase x).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
      _ ≤ n := by rw [Finset.card_erase_of_mem hx]; omega
  · rw [Finset.sup_biUnion]
    refine Finset.sup_congr rfl fun z _ => ?_
    show (if h : ¬ z.1 ≤ O.perp (O.perp y.1) then _ else ∅ : Finset (Point L)).sup (fun x => x.1) = _
    split_ifs with h
    · rw [Finset.sup_empty, eq_comm, ← le_bot_iff]
      -- `z ≤ y`, so its projection on `y^⊥` is zero
      rw [O.invol] at h
      have := O.disj y.1
      rw [← this]
      unfold Ortho.foot
      rw [O.invol]
      exact inf_le_inf_right _ (sup_le h le_rfl)
    · rw [Finset.sup_singleton]

end lattice

namespace PostulateOn

open StateSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L]
variable {O : Ortho L} {E : Set (W →L[ℝ] ℝ)} (A : PostulateOn M O E) (d : Dense (Submodule.span ℝ M.pure : Set W)) (G : ∀ T, IsHeightTwo T → A.Good T)

include d G in
/-- **the chain law for an atom** `y ≤ a` -/
theorem chain_atom {a : L} {y : Point L} (hy : y.1 ≤ a) : A.ChainAt a y.1 := by
  intro x hx u hu
  obtain ⟨u', hu', pu, -⟩ := A.proj hx
  have : u' = u := Subtype.ext (by rw [hu, hu'])
  subst this
  by_cases xa : x.1 ≤ a
  · have : u' = x := Subtype.ext (by rw [hu, A.modular.foot_of_le xa])
    rw [this, (A.p_one x a).2 xa, one_mul]
  obtain ⟨w, hw, pw, -⟩ := A.proj (x := x) (a := O.perp a) (by rw [O.invol]; exact xa)
  have ua : u'.1 ≤ a := by rw [hu]; exact inf_le_right
  have wa : w.1 ≤ O.perp a := by rw [hw]; exact inf_le_right
  have uw : u'.1 ≤ O.perp w.1 := by have := O.anti wa; rw [O.invol] at this; exact ua.trans this
  -- the plane of the two projections contains `x`
  have hT := A.plane_sup uw
  set T := u'.1 ⊔ w.1 with hTe
  have xT : x.1 ≤ T := by
    rw [← A.p_one, hTe, A.p_sup x uw, pu, pw, A.p_perp]; ring
  have wT : w.1 ≤ T := le_sup_right
  have uT : u'.1 ≤ T := le_sup_left
  have eu : u'.1 = T ⊓ O.perp w.1 := by rw [hTe, sup_comm]; exact (A.modular w.1 u'.1 uw).symm
  have key := (G T hT).smooth A d hT wT eu (A.comp_mem T d (A.eff_effect y.1)) (by
    show A.eff y.1 (A.π T (A.st w)) = 0
    rw [A.π_of_le T wT]
    exact (A.p_zero w y.1).2 (wa.trans (O.anti hy))) (A.st x)
  have key : A.eff y.1 (A.π T (A.st x)) = A.eff y.1 (A.π T (A.st u')) * A.eff u'.1 (A.π T (A.st x)) := key
  rw [A.π_of_le T xT, A.π_of_le T uT] at key
  show A.p x y.1 = _
  have e : A.p x y.1 = A.p u' y.1 * A.p x u'.1 := key
  rw [e, pu, mul_comm]

include d G in
/-- the chain law below a finite join of atoms -/
theorem chain_finite {a : L} : ∀ (n : ℕ) (c b : L), JoinOf n c → b ≤ c → b ≤ a → A.ChainAt a b := by
  intro n
  induction n with
  | zero =>
    rintro c b ⟨s, hs, rfl⟩ hb -
    have : s = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hs)
    rw [this, Finset.sup_empty] at hb
    intro x _ y _
    rw [le_bot_iff.1 hb]
    show A.eff ⊥ _ = _ * A.eff ⊥ _
    rw [A.eff_bot]; simp
  | succ n ih =>
    intro c b hc hb ba x hx u hu
    by_cases b0 : b = ⊥
    · rw [b0]; show A.eff ⊥ _ = _ * A.eff ⊥ _
      rw [A.eff_bot]; simp
    obtain ⟨y, hy⟩ := A.exists_atom b0
    have r := ih (c ⊓ O.perp y.1) (b ⊓ O.perp y.1) (hc.pred A.feet (fun x a h => A.covering h) (hy.trans hb)) (inf_le_inf_right _ hb)
      (inf_le_left.trans ba) x hx u hu
    have t := A.chain_atom d G (hy.trans ba) x hx u hu
    have o : y.1 ≤ O.perp (b ⊓ O.perp y.1) := by have := O.anti (inf_le_right : b ⊓ O.perp y.1 ≤ O.perp y.1); rwa [O.invol] at this
    have s := A.modular.split hy
    rw [← s, A.p_sup x o, A.p_sup u o, t, r]; ring

include d G in
/-- **The chain law** holds for `b ≤ a` whenever `b` or `b^⊥` is a join of finitely many atoms. -/
theorem chain_of_good {a b : L} (hb : b ≤ a) (h : (∃ n, JoinOf n b) ∨ ∃ n, JoinOf n (O.perp b)) : A.ChainAt a b := by
  rcases h with ⟨n, h⟩ | ⟨n, h⟩
  · exact A.chain_finite d G n b b h le_rfl hb
  · intro x hx u hu
    have r := A.chain_finite d G n (O.perp b) (a ⊓ O.perp b) h inf_le_right inf_le_left x hx u hu
    have o : b ≤ O.perp (a ⊓ O.perp b) := by have := O.anti (inf_le_right : a ⊓ O.perp b ≤ O.perp b); rwa [O.invol] at this
    have s := A.modular.split hb
    have e1 := A.p_sup x o
    have e2 := A.p_sup u o
    rw [s] at e1 e2
    have ua : u.1 ≤ a := by rw [hu]; exact inf_le_right
    rw [(A.p_one u a).2 ua] at e2
    have : A.p x b = A.p x a - A.p x (a ⊓ O.perp b) := by linarith
    rw [this, r]
    have : A.p u (a ⊓ O.perp b) = 1 - A.p u b := by linarith
    rw [this]; ring

/-! ### The hypothesis (H) -/

instance : LocallyConvexSpace ℝ (WeakSpace ℝ W) := inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ W).flip))

/-- the extreme points of the face are its pure states -/
theorem face_extreme (T : L) {α : W} (h : α ∈ (A.face T).extremePoints ℝ) : ∃ x : Point L, x.1 ≤ T ∧ α = A.st x := by
  have : α ∈ M.pure := by
    refine ⟨h.1.1, fun s hs t ht hst => ?_⟩
    obtain ⟨a, b, a0, b0, ab, e⟩ := hst
    have ev : a * A.eff T s + b * A.eff T t = 1 := by
      have := congrArg (A.eff T) e
      rw [map_add, map_smul, map_smul] at this
      rw [← h.1.2, ← this]; rfl
    have h1 := (effect_state (A.eff_effect T) hs).2
    have h2 := (effect_state (A.eff_effect T) ht).2
    exact h.2 ⟨hs, by nlinarith⟩ ⟨ht, by nlinarith⟩ ⟨a, b, a0, b0, ab, e⟩
  obtain ⟨x, rfl⟩ := A.exists_st this
  exact ⟨x, (A.p_one x T).1 h.1.2, rfl⟩

theorem face_convex (T : L) : Convex ℝ (A.face T) := by
  intro s hs t ht a b ha hb ab
  refine ⟨⟨M.add_mem (M.smul_mem ha hs.1.1) (M.smul_mem hb ht.1.1), ?_⟩, ?_⟩
  · rw [map_add, map_smul, map_smul, hs.1.2, ht.1.2]; show a * 1 + b * 1 = 1; linarith
  · rw [map_add, map_smul, map_smul, hs.2, ht.2]; show a * 1 + b * 1 = 1; linarith

/-- **a weakly compact face is good**: it is the closed convex hull of its pure states, by the theorems of
    Krein-Milman and Mazur, and a continuous linear functional attains its maximum on it at a pure state. -/
theorem good_of_compact {T : L} (hT : IsHeightTwo T) (c : IsCompact (toWeakSpace ℝ W '' A.face T)) : A.Good T := by
  set K : Set (WeakSpace ℝ W) := toWeakSpace ℝ W '' A.face T with hK
  have cvK : Convex ℝ K := (A.face_convex T).linear_image (toWeakSpace ℝ W).toLinearMap
  have ext : K.extremePoints ℝ ⊆ toWeakSpace ℝ W '' {α | ∃ x : Point L, x.1 ≤ T ∧ α = A.st x} := by
    have : K.extremePoints ℝ = toWeakSpace ℝ W '' (A.face T).extremePoints ℝ := (image_extremePoints (toWeakSpace ℝ W) (A.face T)).symm
    rw [this]
    exact Set.image_mono fun α hα => A.face_extreme T hα
  refine ⟨?_, fun R hR => ?_⟩
  · -- the hull
    have km := closure_convexHull_extremePoints c cvK
    set C : Set W := convexHull ℝ {α | ∃ x : Point L, x.1 ≤ T ∧ α = A.st x} with hC
    have e : toWeakSpace ℝ W '' C = convexHull ℝ (toWeakSpace ℝ W '' {α | ∃ x : Point L, x.1 ≤ T ∧ α = A.st x}) :=
      LinearMap.image_convexHull (toWeakSpace ℝ W).toLinearMap _
    have mz : toWeakSpace ℝ W '' closure C = closure (toWeakSpace ℝ W '' C) := (convex_convexHull ℝ _).toWeakSpace_closure ℝ
    have sub : K ⊆ toWeakSpace ℝ W '' closure C := by
      rw [mz, e, ← km]
      exact closure_mono (convexHull_mono ext)
    intro α hα
    obtain ⟨β, hβ, h⟩ := sub ⟨α, hα, rfl⟩
    rwa [← (toWeakSpace ℝ W).injective h]
  · -- the maximum of `R` is attained at a pure state
    have contR : Continuous fun v : WeakSpace ℝ W => A.eff R ((toWeakSpace ℝ W).symm v) := WeakBilin.eval_continuous (topDualPairing ℝ W).flip (A.eff R)
    have ne : K.Nonempty := by
      obtain ⟨u, hu, cu⟩ := hT
      exact ⟨_, A.st ⟨u, hu⟩, A.st_face (x := ⟨u, hu⟩) cu.le, rfl⟩
    obtain ⟨m, hm, mx⟩ := c.exists_isMaxOn ne contR.continuousOn
    set c₀ := A.eff R ((toWeakSpace ℝ W).symm m) with hc₀
    -- the part where the maximum is attained
    let K' : Set (WeakSpace ℝ W) := K ∩ {v | A.eff R ((toWeakSpace ℝ W).symm v) = c₀}
    have cK' : IsCompact K' := c.inter_right (isClosed_eq contR continuous_const)
    obtain ⟨z, hz⟩ := cK'.extremePoints_nonempty ⟨m, hm, rfl⟩
    have zK : z ∈ K.extremePoints ℝ := by
      refine ⟨hz.1.1, fun s hs t ht hst => ?_⟩
      obtain ⟨a, b, a0, b0, ab, e⟩ := hst
      have ev : a * A.eff R ((toWeakSpace ℝ W).symm s) + b * A.eff R ((toWeakSpace ℝ W).symm t) = c₀ := by
        have := congrArg (fun v => A.eff R ((toWeakSpace ℝ W).symm v)) e
        simp only [map_add, map_smul, smul_eq_mul] at this
        rw [this]; exact hz.1.2
      have h1 : A.eff R ((toWeakSpace ℝ W).symm s) ≤ c₀ := mx hs
      have h2 : A.eff R ((toWeakSpace ℝ W).symm t) ≤ c₀ := mx ht
      have es : a * c₀ + b * c₀ = c₀ := by rw [← add_mul, ab, one_mul]
      exact hz.2 ⟨hs, by show _ = c₀; nlinarith⟩ ⟨ht, by show _ = c₀; nlinarith⟩ ⟨a, b, a0, b0, ab, e⟩
    obtain ⟨α, ⟨x, xT, rfl⟩, ez⟩ := ext zK
    have val : A.p x R = c₀ := by
      have := hz.1.2
      rw [← ez] at this
      have this : A.eff R ((toWeakSpace ℝ W).symm (toWeakSpace ℝ W (A.st x))) = c₀ := this
      rwa [LinearEquiv.symm_apply_apply] at this
    refine ⟨c₀, ?_, fun y hy => ?_⟩
    · -- the value one would put `x` below `R ∧ T = 0`
      refine lt_of_le_of_ne (by rw [← val]; exact (A.p_bounds x R).2) fun k => ?_
      have := (A.p_one x R).1 (val.trans k)
      exact x.2.1 (le_bot_iff.1 ((le_inf this xT).trans hR.le))
    · have := mx (show toWeakSpace ℝ W (A.st y) ∈ K from ⟨_, A.st_face hy, rfl⟩)
      have this : A.eff R ((toWeakSpace ℝ W).symm (toWeakSpace ℝ W (A.st y))) ≤ c₀ := this
      rwa [LinearEquiv.symm_apply_apply] at this

theorem H.good {A : PostulateOn M O E} (h : A.H) (T : L) (hT : IsHeightTwo T) : A.Good T := A.good_of_compact hT (h.compact T hT)

/-- **The projection postulate implies the chain law**, under (H) -/
theorem H.chain {A : PostulateOn M O E} (h : A.H) {a b : L} (hb : b ≤ a) (f : (∃ n, JoinOf n b) ∨ ∃ n, JoinOf n (O.perp b)) : A.ChainAt a b :=
  A.chain_of_good h.dense h.good hb f

include d G in
/-- **The chain law holds for all `b ≤ a`.**  The projection `y` of `x` on `b` is an atom with
    `p(x, y) = p(x, b)`, it is also the projection of `x_a` on `b`, and the chain law holds for the atom
    `y ≤ a`. -/
theorem chain_all {a b : L} (hb : b ≤ a) : A.ChainAt a b := by
  intro x hx u hu
  obtain ⟨f1, f2⟩ := A.foot_foot hb hu
  by_cases k : x.1 ≤ O.perp b
  · rw [(A.p_zero x b).2 k, (A.p_zero u b).2 (f2.1 k), mul_zero]
  · obtain ⟨y, hy, py, -⟩ := A.proj k
    obtain ⟨y', hy', py', -⟩ := A.proj fun m => k (f2.2 m)
    have : y' = y := Subtype.ext (by rw [hy, hy', f1])
    subst this
    rw [← py, ← py']
    exact A.chain_atom d G ((show y'.1 ≤ b by rw [hy]; exact inf_le_right).trans hb) x hx u hu

include d G in
/-- **so `p` is a transition probability**, in every dimension, from the hypotheses of
    `Geometry.faces_of_pure_states` -/
theorem transition_of_good : O.IsTransition A.p where
  nonneg x P := (A.p_bounds x P).1
  le_one x P := (A.p_bounds x P).2
  one_iff := A.p_one
  zero_iff := A.p_zero
  add x P := by rw [A.p_perp]; ring
  chain x P Q hQ hx y hy := A.chain_all d G hQ x hx y hy

/-- the same from (H) -/
theorem H.transition {A : PostulateOn M O E} (h : A.H) : O.IsTransition A.p := A.transition_of_good h.dense h.good

end PostulateOn

end ChainLaw
