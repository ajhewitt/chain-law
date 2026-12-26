import Shared.Plane.Points

/-!
# Points, lines and embeddings

An orthocomplemented projective plane gives a plane on its points, and maps of points that respect
orthogonality extend to embeddings of the lattices.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

namespace Ortho

variable {L : Type*} [Lattice L] [BoundedOrder L] (O : Ortho L)

theorem perp_le {P Q : L} : P ≤ O.perp Q ↔ Q ≤ O.perp P :=
  ⟨fun h => by have := O.anti h; rwa [O.invol] at this,
    fun h => by have := O.anti h; rwa [O.invol] at this⟩

theorem perp_le_perp {P Q : L} : O.perp P ≤ O.perp Q ↔ Q ≤ P :=
  ⟨fun h => by have := O.anti h; rwa [O.invol, O.invol] at this, O.anti⟩

theorem perp_inj {P Q : L} (h : O.perp P = O.perp Q) : P = Q := by
  rw [← O.invol P, h, O.invol]

theorem perp_bot : O.perp ⊥ = ⊤ := by
  rw [eq_top_iff, ← O.invol ⊤]; exact O.anti bot_le

theorem perp_top : O.perp ⊤ = ⊥ := by rw [← O.perp_bot, O.invol]

theorem perp_sup (P Q : L) : O.perp (P ⊔ Q) = O.perp P ⊓ O.perp Q := by
  apply le_antisymm (le_inf (O.anti le_sup_left) (O.anti le_sup_right))
  rw [O.perp_le]
  exact sup_le (O.perp_le.1 inf_le_left) (O.perp_le.1 inf_le_right)

theorem perp_inf (P Q : L) : O.perp (P ⊓ Q) = O.perp P ⊔ O.perp Q := by
  apply O.perp_inj
  rw [O.invol, O.perp_sup, O.invol, O.invol]

theorem sup_perp (P : L) : P ⊔ O.perp P = ⊤ := by
  apply O.perp_inj
  rw [O.perp_sup, O.invol, inf_comm, O.disj, O.perp_top]

theorem perp_atom {P : L} (h : IsAtom P) : IsCoatom (O.perp P) := by
  refine ⟨fun k => h.1 (O.perp_inj (k.trans O.perp_bot.symm)), fun Q hQ => ?_⟩
  have h1 : O.perp Q < P := by
    refine lt_of_le_of_ne ?_ fun e => hQ.ne ?_
    · have := O.anti hQ.le; rwa [O.invol] at this
    · rw [← e, O.invol]
  have := h.2 _ h1
  rw [← O.invol Q, this, O.perp_bot]

theorem perp_coatom {P : L} (h : IsCoatom P) : IsAtom (O.perp P) := by
  refine ⟨fun k => h.1 (O.perp_inj (k.trans O.perp_top.symm)), fun Q hQ => ?_⟩
  have h1 : P < O.perp Q := by
    refine lt_of_le_of_ne ?_ fun e => hQ.ne ?_
    · have := O.anti hQ.le; rwa [O.invol] at this
    · rw [e, O.invol]
  have := h.2 _ h1
  rw [← O.invol Q, this, O.perp_top]

theorem point_ne {x : Point L} : ¬ x.1 ≤ O.perp x.1 := fun h => x.2.1 (by
  have := O.disj x.1
  rwa [inf_eq_left.2 h] at this)

theorem _root_.ChainLaw.point_le {x y : Point L} (h : x.1 ≤ y.1) : x = y :=
  Subtype.ext (((y.2.le_iff).1 h).resolve_left x.2.1)

namespace IsPlane

variable {O} (h : O.IsPlane)

include h

theorem not_both {P : L} (h1 : IsAtom P) (h2 : IsCoatom P) : False := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, ab, -⟩ := h.quad
  -- one of the points is not `P`
  have : ∃ x, IsAtom x ∧ x ≠ P := by
    by_cases k : a = P
    · exact ⟨b, hb, fun e => ab (k.trans e.symm)⟩
    · exact ⟨a, ha, k⟩
  obtain ⟨x, hx, xP⟩ := this
  have l := h.join P x h1 hx xP.symm
  have lt : P < P ⊔ x := by
    refine lt_of_le_of_ne le_sup_left fun e => ?_
    have : x ≤ P := by rw [e]; exact le_sup_right
    exact xP (((h1.le_iff).1 this).resolve_left hx.1)
  exact l.1 (h2.2 _ lt)

/-- the pole of the line through two points -/
theorem pole_atom {x y : Point L} (xy : x ≠ y) : IsAtom (O.perp (x.1 ⊔ y.1)) :=
  O.perp_coatom (h.join _ _ x.2 y.2 fun e => xy (Subtype.ext e))

theorem pole_unique {x y z : Point L} (xy : x ≠ y) (h1 : z.1 ≤ O.perp x.1) (h2 : z.1 ≤ O.perp y.1) :
    z.1 = O.perp (x.1 ⊔ y.1) := by
  have : z.1 ≤ O.perp (x.1 ⊔ y.1) := by rw [O.perp_sup]; exact le_inf h1 h2
  exact ((h.pole_atom xy).le_iff.1 this).resolve_left z.2.1

open Classical in
/-- **The plane of the points** -/
noncomputable def points : PointPlane (Point L) where
  orth x y := x.1 ≤ O.perp y.1
  symm h := O.perp_le.1 h
  irrefl x := O.point_ne
  pole x y := if xy : x ≠ y then ⟨O.perp (x.1 ⊔ y.1), h.pole_atom xy⟩ else x
  left {x y} xy := by rw [dif_pos xy]; exact O.anti le_sup_left
  right {x y} xy := by rw [dif_pos xy]; exact O.anti le_sup_right
  unique {x y z} xy h1 h2 := by rw [dif_pos xy]; exact Subtype.ext (h.pole_unique xy h1 h2)
  quad := by
    obtain ⟨a, b, c, d, ha, hb, hc, hd, ab, h1, h2, h3, h4⟩ := h.quad
    have ac : a ≠ c := fun e => h1 (e ▸ le_sup_left)
    have bc : b ≠ c := fun e => h1 (e ▸ le_sup_right)
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩, fun e => ab (congrArg Subtype.val e),
      fun e => ac (congrArg Subtype.val e), fun e => bc (congrArg Subtype.val e), ?_, ?_, ?_, ?_⟩
    · rw [dif_pos fun e => ab (congrArg Subtype.val e), O.invol]; exact h1
    · rw [dif_pos fun e => ab (congrArg Subtype.val e), O.invol]; exact h2
    · rw [dif_pos fun e => ac (congrArg Subtype.val e), O.invol]; exact h3
    · rw [dif_pos fun e => bc (congrArg Subtype.val e), O.invol]; exact h4

theorem points_pole {x y : Point L} (xy : x ≠ y) : (h.points.pole x y).1 = O.perp (x.1 ⊔ y.1) := by
  exact congrArg Subtype.val (dif_pos xy)

/-- the elements of the plane, by their points -/
theorem cases (P : L) : P = ⊥ ∨ (∃ x : Point L, P = x.1) ∨ (∃ x : Point L, P = O.perp x.1) ∨ P = ⊤ := by
  rcases h.rank P with k | k | k | k
  · exact Or.inl k
  · exact Or.inr (Or.inl ⟨⟨P, k⟩, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨_, O.perp_coatom k⟩, (O.invol P).symm⟩))
  · exact Or.inr (Or.inr (Or.inr k))

theorem ne_perp (x y : Point L) : x.1 ≠ O.perp y.1 := fun e =>
  h.not_both x.2 (by rw [e]; exact O.perp_atom y.2)

theorem not_perp_le (x y : Point L) : ¬ O.perp x.1 ≤ y.1 := fun e => by
  rcases (y.2.le_iff).1 e with k | k
  · -- then `x` is the whole plane
    have top : x.1 = ⊤ := O.perp_inj (k.trans O.perp_top.symm)
    obtain ⟨a, b, c, d, ha, hb, hc, hd, ab, -⟩ := h.quad
    have h1 := (x.2.le_iff.1 (le_top.trans top.ge : a ≤ x.1)).resolve_left ha.1
    have h2 := (x.2.le_iff.1 (le_top.trans top.ge : b ≤ x.1)).resolve_left hb.1
    exact ab (h1.trans h2.symm)
  · exact h.ne_perp y x k.symm

theorem point_ne_top (x : Point L) : x.1 ≠ ⊤ := fun top => by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, ab, -⟩ := h.quad
  have h1 := (x.2.le_iff.1 (le_top.trans top.ge : a ≤ x.1)).resolve_left ha.1
  have h2 := (x.2.le_iff.1 (le_top.trans top.ge : b ≤ x.1)).resolve_left hb.1
  exact ab (h1.trans h2.symm)

omit h in
theorem _root_.ChainLaw.Ortho.perp_ne_top (x : Point L) : O.perp x.1 ≠ ⊤ :=
  (O.perp_atom x.2).1

theorem perp_ne_bot (x : Point L) : O.perp x.1 ≠ ⊥ := fun k =>
  h.point_ne_top x (O.perp_inj (k.trans O.perp_top.symm))

/-- the meet of two lines -/
theorem inf_ln {x y : Point L} (xy : x ≠ y) :
    O.perp x.1 ⊓ O.perp y.1 = (h.points.pole x y).1 := by rw [h.points_pole xy, O.perp_sup]

/-- the join of two points -/
theorem sup_pt {x y : Point L} (xy : x ≠ y) :
    x.1 ⊔ y.1 = O.perp (h.points.pole x y).1 := by rw [h.points_pole xy, O.invol]

omit h in
theorem _root_.ChainLaw.Ortho.inf_pt {x y : Point L} (xy : x ≠ y) : x.1 ⊓ y.1 = ⊥ :=
  ((x.2.le_iff).1 inf_le_left).resolve_right fun e =>
    xy (Subtype.ext (((y.2.le_iff).1 (inf_eq_left.1 e)).resolve_left x.2.1))

omit h in
theorem _root_.ChainLaw.Ortho.inf_pt_ln {x y : Point L} (xy : ¬ x.1 ≤ O.perp y.1) :
    x.1 ⊓ O.perp y.1 = ⊥ :=
  ((x.2.le_iff).1 inf_le_left).resolve_right fun e => xy (inf_eq_left.1 e)

open Classical in
/-- the map of the elements that belongs to a map of the points -/
def ext {L' : Type*} [Lattice L'] [BoundedOrder L'] (O : Ortho L) (O' : Ortho L')
    (f : Point L → Point L') (P : L) : L' :=
  if P = ⊥ then ⊥ else if h : IsAtom P then (f ⟨P, h⟩).1 else
    if h : IsAtom (O.perp P) then O'.perp (f ⟨_, h⟩).1 else ⊤

section ext

variable {L' : Type*} [Lattice L'] [BoundedOrder L'] {O' : Ortho L'} (h' : O'.IsPlane)
  {f : Point L → Point L'}

omit h in
theorem ext_bot : IsPlane.ext O O' f ⊥ = ⊥ := if_pos rfl

omit h in
theorem ext_pt (x : Point L) : IsPlane.ext O O' f x.1 = (f x).1 := by
  unfold IsPlane.ext; rw [if_neg x.2.1, dif_pos x.2]

theorem ext_ln (x : Point L) : IsPlane.ext O O' f (O.perp x.1) = O'.perp (f x).1 := by
  unfold IsPlane.ext
  rw [if_neg (h.perp_ne_bot x), dif_neg fun k => h.not_both k (O.perp_atom x.2),
    dif_pos (by rw [O.invol]; exact x.2)]
  congr 3
  exact Subtype.ext (O.invol _)

theorem ext_top : IsPlane.ext O O' f ⊤ = ⊤ := by
  unfold IsPlane.ext
  obtain ⟨a, b, c, d, ha, hb, hc, hd, ab, -⟩ := h.quad
  rw [if_neg fun k => ha.1 (le_bot_iff.1 (le_top.trans k.le)), dif_neg fun k =>
    h.point_ne_top ⟨⊤, k⟩ rfl, dif_neg fun k => k.1 O.perp_top]

include h' in
/-- **A map of the points that respects orthogonality in both directions extends to an embedding.** -/
theorem ext_emb (inj : Function.Injective f)
    (orth : ∀ x y, x.1 ≤ O.perp y.1 ↔ (f x).1 ≤ O'.perp (f y).1) :
    O.Emb O' (IsPlane.ext O O' f) := by
  set F := IsPlane.ext O O' f
  have Fb : F ⊥ = ⊥ := ext_bot
  have Fp : ∀ x : Point L, F x.1 = (f x).1 := ext_pt
  have Fl : ∀ x : Point L, F (O.perp x.1) = O'.perp (f x).1 := h.ext_ln
  have Ft : F ⊤ = ⊤ := h.ext_top
  have pole : ∀ {x y}, x ≠ y → f (h.points.pole x y) = h'.points.pole (f x) (f y) := by
    intro x y xy
    refine h'.points.unique (inj.ne xy) ?_ ?_
    · exact (orth _ _).1 (h.points.left xy)
    · exact (orth _ _).1 (h.points.right xy)
  have perp : ∀ P, F (O.perp P) = O'.perp (F P) := by
    intro P
    rcases h.cases P with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ | rfl
    · rw [O.perp_bot, Ft, Fb, O'.perp_bot]
    · rw [Fl, Fp]
    · rw [O.invol, Fl, Fp, O'.invol]
    · rw [O.perp_top, Ft, Fb, O'.perp_top]
  have inf : ∀ P Q, F (P ⊓ Q) = F P ⊓ F Q := by
    -- a point and a line
    have pl : ∀ x y : Point L, F (x.1 ⊓ O.perp y.1) = F x.1 ⊓ F (O.perp y.1) := by
      intro x y
      by_cases k : x.1 ≤ O.perp y.1
      · rw [inf_eq_left.2 k, Fp, Fl, inf_eq_left.2 ((orth _ _).1 k)]
      · rw [Ortho.inf_pt_ln k, Fb, Fp, Fl, Ortho.inf_pt_ln fun e => k ((orth _ _).2 e)]
    intro P Q
    rcases h.cases P with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ | rfl
    · rw [bot_inf_eq, Fb, bot_inf_eq]
    · rcases h.cases Q with rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩ | rfl
      · rw [inf_bot_eq, Fb, inf_bot_eq]
      · by_cases k : x = y
        · rw [k, inf_idem, inf_idem]
        · rw [Ortho.inf_pt k, Fb, Fp, Fp, Ortho.inf_pt (inj.ne k)]
      · exact pl x y
      · rw [inf_top_eq, Ft, inf_top_eq]
    · rcases h.cases Q with rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩ | rfl
      · rw [inf_bot_eq, Fb, inf_bot_eq]
      · rw [inf_comm, pl, inf_comm]
      · by_cases k : x = y
        · rw [k, inf_idem, inf_idem]
        · rw [h.inf_ln k, Fp, Fl, Fl, h'.inf_ln (inj.ne k), pole k]
      · rw [inf_top_eq, Ft, inf_top_eq]
    · rw [top_inf_eq, Ft, top_inf_eq]
  refine ⟨?_, fun P Q => ?_, inf, perp⟩
  · -- injective: the order is reflected
    have refl : ∀ P Q, F P = F Q → P ≤ Q := by
      intro P Q e
      have e1 : F (P ⊓ Q) = F P := by rw [inf, e, inf_idem]
      have rank : ∀ {P Q : L}, P ≤ Q → F P = F Q → P = Q := by
        intro P Q le e
        rcases h.cases P with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ | rfl
        · rcases h.cases Q with rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩ | rfl
          · rfl
          · rw [Fb, Fp] at e; exact absurd e.symm (f y).2.1
          · rw [Fb, Fl] at e; exact absurd e.symm (h'.perp_ne_bot _)
          · rw [Fb, Ft] at e
            obtain ⟨a, b, c, d, ha, -⟩ := h'.quad
            exact absurd (le_bot_iff.1 (le_top.trans e.ge : a ≤ ⊥)) ha.1
        · rcases h.cases Q with rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩ | rfl
          · exact absurd (le_bot_iff.1 le) x.2.1
          · rw [point_le le]
          · rw [Fp, Fl] at e; exact absurd e (h'.ne_perp _ _)
          · rw [Fp, Ft] at e; exact absurd e (h'.point_ne_top _)
        · rcases h.cases Q with rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩ | rfl
          · exact absurd (le_bot_iff.1 le) (h.perp_ne_bot x)
          · exact absurd le (h.not_perp_le x y)
          · rw [point_le (O.perp_le_perp.1 le)]
          · rw [Fl, Ft] at e; exact absurd e (O'.perp_ne_top _)
        · exact (top_le_iff.1 le).symm
      have := rank inf_le_left e1
      rw [← this]; exact inf_le_right
    exact fun P Q e => le_antisymm (refl P Q e) (refl Q P e.symm)
  · apply O'.perp_inj
    rw [← perp, O.perp_sup, inf, perp, perp, O'.perp_sup]

end ext

end IsPlane

end Ortho

/-! ### The plane of its points is a plane -/

namespace PointPlane

variable {X : Type*} (G : PointPlane X)

theorem isAtom_pt (x : X) : IsAtom (.pt x : G.Lat) := by
  refine ⟨fun h => Lat.noConfusion (rfl) (heq_of_eq rfl) (heq_of_eq h), fun Q hQ => ?_⟩
  cases Q with
  | bot => rfl
  | pt y => exact absurd (congrArg _ (hQ.le : y = x)) hQ.ne
  | ln y => exact absurd hQ.le id
  | top => exact absurd hQ.le id

theorem isAtom_iff {P : G.Lat} : IsAtom P ↔ ∃ x, P = .pt x := by
  refine ⟨fun h => ?_, fun ⟨x, e⟩ => e ▸ G.isAtom_pt x⟩
  obtain ⟨a, b, c, d, ab, -⟩ := G.quad
  cases P with
  | bot => exact absurd rfl h.1
  | pt x => exact ⟨x, rfl⟩
  | ln y =>
    -- a point of the line
    have : ∃ x, G.orth x y := by
      by_cases k : y = a
      · exact ⟨_, k ▸ G.left ab⟩
      · exact ⟨_, G.left k⟩
    obtain ⟨x, hx⟩ := this
    have := h.2 (.pt x) (lt_of_le_of_ne hx (by intro e; cases e))
    cases this
  | top =>
    have := h.2 (.pt a) (lt_of_le_of_ne (G.le_top' _) (by intro e; cases e))
    cases this

theorem isCoatom_iff {P : G.Lat} : IsCoatom P ↔ ∃ x, P = .ln x := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := G.isAtom_iff.1 (G.lat.perp_coatom h)
    exact ⟨x, by rw [← G.lat.invol P, hx]; rfl⟩
  · rintro ⟨x, rfl⟩; exact G.lat.perp_atom (G.isAtom_pt x)

theorem sup_pt {x y : X} (h : x ≠ y) : (.pt x ⊔ .pt y : G.Lat) = .ln (G.pole x y) := if_neg h

theorem inf_ln {x y : X} (h : x ≠ y) : (.ln x ⊓ .ln y : G.Lat) = .pt (G.pole x y) := if_neg h

/-- **It is an orthocomplemented projective plane.** -/
theorem isPlane : G.lat.IsPlane where
  rank P := by
    cases P with
    | bot => exact Or.inl rfl
    | pt x => exact Or.inr (Or.inl (G.isAtom_pt x))
    | ln x => exact Or.inr (Or.inr (Or.inl (G.isCoatom_iff.2 ⟨x, rfl⟩)))
    | top => exact Or.inr (Or.inr (Or.inr rfl))
  join P Q hP hQ hne := by
    obtain ⟨x, rfl⟩ := G.isAtom_iff.1 hP
    obtain ⟨y, rfl⟩ := G.isAtom_iff.1 hQ
    exact G.isCoatom_iff.2 ⟨_, G.sup_pt fun e => hne (by rw [e])⟩
  meet P Q hP hQ hne := by
    obtain ⟨x, rfl⟩ := G.isCoatom_iff.1 hP
    obtain ⟨y, rfl⟩ := G.isCoatom_iff.1 hQ
    exact G.isAtom_iff.2 ⟨_, G.inf_ln fun e => hne (by rw [e])⟩
  quad := by
    obtain ⟨a, b, c, d, ab, ac, bc, h1, h2, h3, h4⟩ := G.quad
    refine ⟨.pt a, .pt b, .pt c, .pt d, G.isAtom_pt a, G.isAtom_pt b, G.isAtom_pt c, G.isAtom_pt d,
      fun e => ab (by cases e; rfl), ?_, ?_, ?_, ?_⟩
    · rw [G.sup_pt ab]; exact h1
    · rw [G.sup_pt ab]; exact h2
    · rw [G.sup_pt ac]; exact h3
    · rw [G.sup_pt bc]; exact h4

/-- the points of the lattice are the given ones -/
def pointEquiv : X ≃ Point G.Lat where
  toFun x := ⟨.pt x, G.isAtom_pt x⟩
  invFun P := (G.isAtom_iff.1 P.2).choose
  left_inv x := by
    have := (G.isAtom_iff.1 (G.isAtom_pt x)).choose_spec
    exact (Lat.pt.inj this).symm
  right_inv P := Subtype.ext (G.isAtom_iff.1 P.2).choose_spec.symm

end PointPlane

end ChainLaw
