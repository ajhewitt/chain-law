import Shared.Grade.Tables

/-!
# The three cases in every height

`Geometry.three_cases_high`.  The points of
such a lattice carry a table of grades, so `Geometry.table_geometry` applies to them.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

/-- `c` commutes with every element -/
def Ortho.IsCentral {L : Type u} [Lattice L] [BoundedOrder L] (O : Ortho L) (c : L) : Prop :=
  ∀ P, P = (P ⊓ c) ⊔ (P ⊓ O.perp c)

/-- **The lattices of `Geometry.three_cases_high`**: complete, atomistic, orthomodular, with the covering property,
    irreducible, with three mutually orthogonal atoms -/
structure Ortho.IsHigh {L : Type u} [CompleteLattice L] (O : Ortho L) : Prop where
  atomistic : ∀ P Q : L, (∀ x : Point L, x.1 ≤ P → x.1 ≤ Q) → P ≤ Q
  mod : O.Modular
  cover : ∀ (x : Point L) (P : L), x.1 ⊓ P = ⊥ → P ⋖ P ⊔ x.1
  irred : ∀ c, O.IsCentral c → c = ⊥ ∨ c = ⊤
  three : ∃ a b c : Point L, a.1 ≤ O.perp b.1 ∧ a.1 ≤ O.perp c.1 ∧ b.1 ≤ O.perp c.1

namespace Ortho

variable {L : Type u} [CompleteLattice L] {O : Ortho L}

namespace IsHigh

variable (H : O.IsHigh)

include H

/-- a nonzero element contains a point -/
theorem exists_point {P : L} (hP : P ≠ ⊥) : ∃ x : Point L, x.1 ≤ P := by
  by_contra k
  push Not at k
  exact hP (le_bot_iff.1 (H.atomistic P ⊥ fun x hx => absurd hx (k x)))

theorem feet : O.Feet := by
  refine ⟨H.mod, fun x P hx => ?_⟩
  have cov : O.perp P ⋖ O.perp P ⊔ x.1 := H.cover x _ (((x.2.le_iff).1 inf_le_left).resolve_right
    fun e => hx (inf_eq_left.1 e))
  -- the projection is not zero
  have e1 : O.perp P ⊔ O.foot x.1 P = x.1 ⊔ O.perp P := by
    have := H.mod.split (a := O.perp P) (b := x.1 ⊔ O.perp P) le_sup_right
    rwa [O.invol] at this
  have ne : O.foot x.1 P ≠ ⊥ := fun k => by
    rw [k, sup_bot_eq, sup_comm] at e1
    exact cov.lt.ne e1
  obtain ⟨s, hs⟩ := H.exists_point ne
  have sP : s.1 ≤ P := hs.trans inf_le_right
  have ns : ¬ s.1 ≤ O.perp P := fun k => s.2.1 (le_bot_iff.1 ((le_inf sP k).trans (O.disj P).le))
  have lt : O.perp P < O.perp P ⊔ s.1 := lt_of_le_of_ne le_sup_left fun e =>
    ns (by rw [e]; exact le_sup_right)
  have le : O.perp P ⊔ s.1 ≤ O.perp P ⊔ x.1 := by
    refine sup_le le_sup_left (hs.trans (inf_le_left.trans ?_))
    rw [sup_comm]
  have e2 : O.perp P ⊔ s.1 = O.perp P ⊔ x.1 := (cov.eq_or_eq le_sup_left le).resolve_left lt.ne'
  have : O.foot x.1 P = s.1 := by
    unfold foot
    rw [sup_comm, ← e2]
    exact H.mod.cancel sP
  rw [this]; exact s.2

/-- **the points are connected** by steps between points that are not orthogonal -/
theorem conn (x y : Point L) : Relation.ReflTransGen (fun x y : Point L => ¬ x.1 ≤ O.perp y.1) x y := by
  by_contra hy
  set e : L := ⨆ z : {z : Point L // Relation.ReflTransGen (fun x y : Point L => ¬ x.1 ≤ O.perp y.1) x z},
    z.1.1 with he
  -- every point is below `e` or orthogonal to it
  have out : ∀ r : Point L, ¬ Relation.ReflTransGen (fun x y : Point L => ¬ x.1 ≤ O.perp y.1) x r →
      r.1 ≤ O.perp e := by
    intro r hr
    refine O.perp_le.1 (iSup_le fun z => ?_)
    by_contra k
    exact hr (z.2.tail k)
  have cen : O.IsCentral e := by
    intro P
    refine le_antisymm (H.atomistic _ _ fun r hr => ?_) (sup_le inf_le_left inf_le_left)
    by_cases k : Relation.ReflTransGen (fun x y : Point L => ¬ x.1 ≤ O.perp y.1) x r
    · exact (le_inf hr (le_iSup_of_le ⟨r, k⟩ le_rfl)).trans le_sup_left
    · exact (le_inf hr (out r k)).trans le_sup_right
  rcases H.irred e cen with k | k
  · have : x.1 ≤ e := le_iSup_of_le ⟨x, .refl⟩ le_rfl
    rw [k] at this
    exact x.2.1 (le_bot_iff.1 this)
  · have := out y hy
    rw [k, O.perp_top] at this
    exact y.2.1 (le_bot_iff.1 this)

/-- the partner of a point on a line -/
theorem exists_partner {a : Point L} {l : L} (hl : IsLine l) (al : a.1 ≤ l) :
    ∃ b : Point L, b.1 = l ⊓ O.perp a.1 ∧ a.1 ⊔ b.1 = l := by
  obtain ⟨x, y, xy, rfl⟩ := hl
  -- a point of the line other than `a`
  have key : ∃ c : Point L, c ≠ a ∧ c.1 ⊔ a.1 = x.1 ⊔ y.1 := by
    by_cases ax : a = x
    · subst ax; exact ⟨y, xy.symm, sup_comm _ _⟩
    · refine ⟨x, fun e => ax e.symm, ?_⟩
      have cov : x.1 ⋖ x.1 ⊔ y.1 := H.cover y x.1 (Ortho.inf_pt xy.symm)
      refine (cov.eq_or_eq le_sup_left (sup_le le_sup_left al)).resolve_left fun e => ax ?_
      exact point_le (by rw [← e]; exact le_sup_right)
  obtain ⟨c, ca, e⟩ := key
  have F := H.feet.atom c (O.perp a.1) fun k => ca (point_le (by rwa [O.invol] at k))
  have f : O.foot c.1 (O.perp a.1) = (x.1 ⊔ y.1) ⊓ O.perp a.1 := by unfold foot; rw [O.invol, e]
  refine ⟨⟨_, F⟩, f, ?_⟩
  show a.1 ⊔ O.foot c.1 (O.perp a.1) = _
  rw [f]; exact H.mod.split al

variable {g : Point L → L → ℝ} (hg : O.IsGrade g)

include hg

/-- **The points carry a table of grades.** -/
theorem table : IsGTable fun x y : Point L => g x y.1 where
  nonneg x y := hg.nonneg _ _
  le_one x y := hg.le_one _ _
  self_pos x := by rw [hg.of_le H.mod le_rfl]; exact one_pos
  symm0 x y k := (hg.zero_iff _ _).2 (O.perp_le.1 ((hg.zero_iff _ _).1 k))
  conn x y := by
    induction H.conn x y with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail fun k => h ((hg.zero_iff _ _).1 k)
  three := by
    obtain ⟨a, b, c, ab, ac, bc⟩ := H.three
    exact ⟨a, b, c, (hg.zero_iff _ _).2 ab, (hg.zero_iff _ _).2 ac, (hg.zero_iff _ _).2 bc⟩
  single x a xa := by
    have nx : ¬ x.1 ≤ O.perp (O.perp a.1) := fun k => xa (point_le (by rwa [O.invol] at k))
    let z : Point L := ⟨_, H.feet.atom x _ nx⟩
    have e : g x z.1 = g x (O.perp a.1) := hg.foot H.mod nx rfl
    refine ⟨z, (hg.zero_iff _ _).2 inf_le_right, ?_, fun y hy => ?_⟩
    · show 0 < g x z.1
      rw [e]
      exact lt_of_le_of_ne (hg.nonneg _ _) fun k => nx ((hg.zero_iff _ _).1 k.symm)
    · show g x y.1 = g x z.1 * g z y.1
      rw [e]
      exact hg.chain x (O.perp a.1) y.1 ((hg.zero_iff _ _).1 hy) nx z rfl

theorem orth_iff (x y : Point L) : (H.table hg).space.orth x y ↔ x.1 ≤ O.perp y.1 := hg.zero_iff x y.1

/-- the points below a line -/
theorem span2_iff {a b z : Point L} : (H.table hg).space.Span2 a b z ↔ z.1 ≤ a.1 ⊔ b.1 := by
  constructor
  · intro k
    rw [← O.perp_le_perp]
    refine H.atomistic _ _ fun t ht => ?_
    rw [O.perp_sup] at ht
    exact (H.orth_iff hg _ _).1 (k t ((H.orth_iff hg _ _).2 (ht.trans inf_le_left))
      ((H.orth_iff hg _ _).2 (ht.trans inf_le_right)))
  · intro k t t1 t2
    rw [H.orth_iff hg] at t1 t2 ⊢
    refine O.perp_le.1 (k.trans (sup_le (O.perp_le.1 t1) (O.perp_le.1 t2)))

/-- two orthogonal points lie in a plane -/
theorem exists_tri {a b : Point L} (ab : a.1 ≤ O.perp b.1) : ∃ c, (H.table hg).space.Tri a b c := by
  obtain ⟨u, v, U⟩ := (H.table hg).exists_tri' a
  have ab' := (H.orth_iff hg a b).2 ab
  by_cases k : u = b
  · subst k; exact ⟨v, U⟩
  · obtain ⟨w, w1, w2⟩ := (H.table hg).space.ex k
    exact ⟨w, ab', (w2 a ab').1 U.ab, (H.table hg).space.symm w1⟩

/-- **`Geometry.three_cases_high`.** -/
theorem trichotomy : O.CaseM g ∨ (∃ α, O.CaseA g α) ∨ O.CaseV g := by
  set T := H.table hg with hT
  have p1 : ∀ a b c : Point L, T.space.Span3 a b c a := fun _ _ _ _ k _ _ => k
  have p2 : ∀ a b c : Point L, T.space.Span3 a b c b := fun _ _ _ _ _ k _ => k
  -- `h` and `m` from the values on the line
  have row : ∀ {a : Point L} {l : L} {v : ℝ}, IsLine l → a.1 ≤ l →
      (∀ y y' : Point L, y'.1 ≤ O.perp y.1 → a.1 ≤ y.1 ⊔ y'.1 → v ≤ max (g a y.1) (g a y'.1)) →
      (∀ b : Point L, a.1 ≤ O.perp b.1 → ∀ ε > 0, ∃ z z', T.space.Span2 a b z ∧ T.space.Span2 a b z' ∧
        T.space.orth z' z ∧ max (g a z.1) (g a z'.1) < v + ε) → O.hRow g a l = v := by
    intro a l v hl al h1 h2
    have : Nonempty {y : Point L // y.1 ≤ l} := ⟨⟨a, al⟩⟩
    refine inf_eq_of (fun y => ?_) fun ε hε => ?_
    · obtain ⟨y', e1, e2⟩ := H.exists_partner hl y.2
      rw [← e1]
      exact h1 y.1 y' (by rw [e1]; exact inf_le_right) (by rw [e2]; exact al)
    · obtain ⟨b, e1, e2⟩ := H.exists_partner hl al
      obtain ⟨z, z', hz, hz', zz, lt⟩ := h2 b (O.perp_le.1 (by rw [e1]; exact inf_le_right)) ε hε
      have hz := (H.span2_iff hg).1 hz
      have hz' := (H.span2_iff hg).1 hz'
      rw [e2] at hz hz'
      refine ⟨⟨z, hz⟩, ?_⟩
      obtain ⟨w, f1, -⟩ := H.exists_partner hl hz
      have : z'.1 = l ⊓ O.perp z.1 := by
        have h3 : z'.1 ≤ w.1 := by rw [f1]; exact le_inf hz' ((H.orth_iff hg _ _).1 zz)
        rw [← f1]; exact congrArg Subtype.val (point_le h3)
      show max (g a z.1) (g a (l ⊓ O.perp z.1)) < v + ε
      rw [← this]; exact lt
  have pair : ∀ {a b : Point L} {v : ℝ},
      (∀ x : Point L, x.1 ≤ a.1 ⊔ b.1 → v ≤ max (g x a.1) (g x b.1)) → T.LNear v a b →
      O.mPair g a b = v := by
    intro a b v h1 h2
    have : Nonempty {x : Point L // x.1 ≤ a.1 ⊔ b.1} := ⟨⟨a, le_sup_left⟩⟩
    refine inf_eq_of (fun x => h1 x.1 x.2) fun ε hε => ?_
    obtain ⟨z, hz, lt⟩ := h2 ε hε
    exact ⟨⟨z, (H.span2_iff hg).1 hz⟩, lt⟩
  rcases T.cases with k | ⟨α, k⟩ | k
  · -- the maximum
    have mx : ∀ z u v : Point L, u.1 ≤ O.perp v.1 → z.1 ≤ u.1 ⊔ v.1 → max (g z u.1) (g z v.1) = 1 := by
      intro z u v uv hz
      obtain ⟨w, W⟩ := H.exists_tri hg uv
      exact IsGTable.line_max (T := W) (p1 _ _ _) (p2 _ _ _) W.ab (k W) z ((H.span2_iff hg).2 hz)
    refine Or.inl ⟨fun a l hl al => ?_, fun a b ab => ?_, fun x P Q hPQ => hg.max_of H.feet mx x hPQ⟩
    · refine row hl al (fun y y' yy ay => (mx a y y' (O.perp_le.1 yy) ay).ge) fun b ab ε hε => ?_
      refine ⟨a, b, fun _ k _ => k, fun _ _ k => k, (H.orth_iff hg _ _).2 (O.perp_le.1 ab), ?_⟩
      rw [mx a a b ab le_sup_left]; linarith
    · refine pair (fun x hx => (mx x a b ab hx).ge) fun ε hε => ⟨a, fun _ k _ => k, ?_⟩
      have := mx a a b ab le_sup_left
      show max (g a a.1) (g a b.1) < _
      rw [this]; linarith
  · -- the sum
    obtain ⟨a₀, b₀, c₀, ab₀, ac₀, bc₀⟩ := H.three
    have α0 : 0 < α := (k (T.exists_tri).choose_spec.choose_spec.choose_spec).pos
    have sm : ∀ z u v : Point L, u.1 ≤ O.perp v.1 → z.1 ≤ u.1 ⊔ v.1 → g z u.1 ^ α + g z v.1 ^ α = 1 := by
      intro z u v uv hz
      obtain ⟨w, W⟩ := H.exists_tri hg uv
      exact IsGTable.line_sum (T := W) (p1 _ _ _) (p2 _ _ _) W.ab (k W) z ((H.span2_iff hg).2 hz)
    have sum : ∀ x P Q, P ≤ O.perp Q → g x (P ⊔ Q) ^ α = g x P ^ α + g x Q ^ α :=
      fun x P Q hPQ => hg.sum_of H.feet α0 sm x hPQ
    refine Or.inr (Or.inl ⟨α, α0, fun a l hl al => ?_, fun a b ab => ?_, sum, fun x P e => ?_⟩)
    · refine row hl al (fun y y' yy ay => half_le α0 (hg.nonneg _ _) (hg.nonneg _ _)
        (sm a y y' (O.perp_le.1 yy) ay)) fun b ab => ?_
      obtain ⟨w, W⟩ := H.exists_tri hg ab
      refine IsGTable.line_row (T := W) (p1 _ _ _) (p2 _ _ _) W.ab ((k W).h _ _ ?_ le_sup_left)
      refine ⟨_, _, fun e => ?_, rfl⟩
      have := PointPlane.Lat.pt.inj (congrArg Subtype.val e)
      exact OSpace.ne_of_orth W.ab (congrArg Subtype.val this)
    · refine pair (fun x hx => half_le α0 (hg.nonneg _ _) (hg.nonneg _ _) (sm x a b ab hx)) ?_
      obtain ⟨w, W⟩ := H.exists_tri hg ab
      exact IsGTable.line_near (T := W) (p1 _ _ _) (p2 _ _ _) W.ab ((k W).m _ _
        (IsGTable.orth_pt W (p1 _ _ _) (p2 _ _ _) W.ab))
    · exact ((hg.transition H.feet α0 sum).one_iff x P).1 (by rw [e, Real.one_rpow])
  · -- vanishing readings
    refine Or.inr (Or.inr ⟨fun a l hl al => ?_, fun a b ab => ?_⟩)
    · refine row hl al (fun y y' _ _ => (hg.nonneg _ _).trans (le_max_left _ _)) fun b ab => ?_
      obtain ⟨w, W⟩ := H.exists_tri hg ab
      refine IsGTable.line_row (T := W) (p1 _ _ _) (p2 _ _ _) W.ab ((k W).h _ _ ?_ le_sup_left)
      refine ⟨_, _, fun e => ?_, rfl⟩
      have := PointPlane.Lat.pt.inj (congrArg Subtype.val e)
      exact OSpace.ne_of_orth W.ab (congrArg Subtype.val this)
    · refine pair (fun x hx => (hg.nonneg _ _).trans (le_max_left _ _)) ?_
      obtain ⟨w, W⟩ := H.exists_tri hg ab
      exact IsGTable.line_near (T := W) (p1 _ _ _) (p2 _ _ _) W.ab ((k W).m _ _
        (IsGTable.orth_pt W (p1 _ _ _) (p2 _ _ _) W.ab))

end IsHigh

end Ortho

end ChainLaw
