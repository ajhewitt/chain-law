import Geometry.Proofs.Planes.OctElations
import Geometry.Words.Moufang
import Shared.Plane.Main

/-!
# Every line is a translation line

`Geometry.translation_lines`: a plane that carries a transition probability is a Moufang plane.  The plane is a
part of a standard one, and an elation of the standard plane is given by joins and meets, so it restricts to the
part.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions Quaternion

universe u

namespace ChainLaw

/-! ### Hermitian spaces -/

namespace Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
  [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)

/-- `v ↦ v + c λ ⟨u, v⟩` for `⟨u, c⟩ = 0` -/
def trans (u c : V) (t : D) (h : H.form u c = 0) : V ≃ₗ[Dᵐᵒᵖ] V where
  toFun v := v + c <• (t * H.form u v)
  invFun v := v - c <• (t * H.form u v)
  map_add' v w := by
    rw [H.add_right, mul_add, MulOpposite.op_add, add_smul]; abel
  map_smul' a v := by
    have := H.smul_right u v a.unop
    rw [MulOpposite.op_unop] at this
    rw [RingHom.id_apply, this, ← mul_assoc, Herm.smul_mul, MulOpposite.op_unop, smul_add]
  left_inv v := by
    have e : H.form u (v + c <• (t * H.form u v)) = H.form u v := by
      rw [H.add_right, H.smul_right, h, zero_mul, add_zero]
    show v + c <• (t * H.form u v) - c <• (t * H.form u (v + c <• (t * H.form u v))) = v
    rw [e, add_sub_cancel_right]
  right_inv v := by
    have e : H.form u (v - c <• (t * H.form u v)) = H.form u v := by
      rw [H.sub_right, H.smul_right, h, zero_mul, sub_zero]
    show v - c <• (t * H.form u v) + c <• (t * H.form u (v - c <• (t * H.form u v))) = v
    rw [e, sub_add_cancel]

/-- **The lines of the plane of a Hermitian space are translation lines**; more generally the subspaces
    `u^⊥`. -/
theorem translation {u : V} (hu : u ≠ 0) :
    IsTranslationLine (H.perp (Submodule.span Dᵐᵒᵖ {u})) := by
  intro c a b hc ha hb hab
  obtain ⟨vc, c0, rfl⟩ := exists_line c
  obtain ⟨va, a0, rfl⟩ := exists_line a
  obtain ⟨vb, b0, rfl⟩ := exists_line b
  rw [line_le, H.mem_perp_span] at hc ha hb
  -- `v_b = v_a α + v_c β`
  rw [line_le] at hab
  obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.1 hab
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.1 hx
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have α0 : α.unop ≠ 0 := fun k => hb (by
    have k : α = 0 := by rw [← MulOpposite.op_unop α, k, MulOpposite.op_zero]
    rw [← e, k, zero_smul, zero_add]
    have := H.smul_right u vc β.unop
    rw [MulOpposite.op_unop] at this
    rw [this, hc, zero_mul])
  set t : D := β.unop * α.unop⁻¹ * (H.form u va)⁻¹ with ht
  refine ⟨Submodule.orderIsoMapComap (H.trans u vc t hc), ⟨fun x hx => ?_, fun m _ hm => ?_⟩, ?_⟩
  · -- the axis
    show Submodule.map (H.trans u vc t hc : V →ₗ[Dᵐᵒᵖ] V) x.1 = x.1
    have fix : ∀ v ∈ x.1, H.trans u vc t hc v = v := fun v hv => by
      show v + vc <• (t * H.form u v) = v
      rw [hx hv u (Submodule.mem_span_singleton_self u), mul_zero, Herm.smul_zero', add_zero]
    ext v
    rw [Submodule.mem_map]
    exact ⟨fun ⟨w, hw, e⟩ => by
      have := fix w hw
      rw [← e]; show H.trans u vc t hc w ∈ _; rw [this]; exact hw, fun hv => ⟨v, hv, fix v hv⟩⟩
  · -- the lines through the centre
    rw [line_le] at hm
    show Submodule.map (H.trans u vc t hc : V →ₗ[Dᵐᵒᵖ] V) m = m
    ext v
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact m.add_mem hw (m.smul_mem _ hm)
    · intro hv
      exact ⟨(H.trans u vc t hc).symm v, m.sub_mem hv (m.smul_mem _ hm),
        (H.trans u vc t hc).apply_symm_apply v⟩
  · -- `a ↦ b`
    show Submodule.map (H.trans u vc t hc : V →ₗ[Dᵐᵒᵖ] V) (Submodule.span Dᵐᵒᵖ {va}) =
      Submodule.span Dᵐᵒᵖ {vb}
    rw [Submodule.map_span, Set.image_singleton]
    have : (H.trans u vc t hc : V →ₗ[Dᵐᵒᵖ] V) va = vb <• (α.unop)⁻¹ := by
      show va + vc <• (t * H.form u va) = _
      rw [ht, mul_assoc, inv_mul_cancel₀ ha, mul_one, Herm.smul_mul, ← e, MulOpposite.op_unop, smul_add]
      congr 1
      rw [smul_smul, ← MulOpposite.op_unop α, MulOpposite.unop_op, ← MulOpposite.op_mul,
        mul_inv_cancel₀ α0, MulOpposite.op_one, one_smul]
    rw [this]
    exact congrArg Subtype.val (line_smul (D := D) b0 (inv_ne_zero α0))

end Herm

/-! ### The octonion plane -/

namespace PointPlane

variable {X : Type*} {G : PointPlane X}

/-- a pair of bijections of the points and of the lines that respects incidence, on the lattice -/
def isoOf (f l : X ≃ X) (inc : ∀ x y, G.orth (f x) (l y) ↔ G.orth x y) : G.Lat ≃o G.Lat where
  toFun
    | .bot => .bot
    | .pt x => .pt (f x)
    | .ln y => .ln (l y)
    | .top => .top
  invFun
    | .bot => .bot
    | .pt x => .pt (f.symm x)
    | .ln y => .ln (l.symm y)
    | .top => .top
  left_inv P := by
    cases P with
    | bot => rfl
    | pt x => exact congrArg Lat.pt (f.symm_apply_apply x)
    | ln x => exact congrArg Lat.ln (l.symm_apply_apply x)
    | top => rfl
  right_inv P := by
    cases P with
    | bot => rfl
    | pt x => exact congrArg Lat.pt (f.apply_symm_apply x)
    | ln x => exact congrArg Lat.ln (l.apply_symm_apply x)
    | top => rfl
  map_rel_iff' {P Q} := by
    cases P with
    | bot => exact iff_of_true (G.bot_le' _) (G.bot_le' _)
    | pt x =>
      cases Q with
      | bot => exact Iff.rfl
      | pt y => exact f.injective.eq_iff
      | ln y => exact inc x y
      | top => exact Iff.rfl
    | ln x =>
      cases Q with
      | bot => exact Iff.rfl
      | pt y => exact Iff.rfl
      | ln y => exact l.injective.eq_iff
      | top => exact Iff.rfl
    | top =>
      cases Q with
      | bot => exact Iff.rfl
      | pt y => exact Iff.rfl
      | ln y => exact Iff.rfl
      | top => exact Iff.rfl

end PointPlane

/-- **The lines of the octonion plane are translation lines.** -/
theorem OP2.translation (l : OP2.plane.Lat) (hl : IsCoatom l) : IsTranslationLine l := by
  obtain ⟨k, rfl⟩ := OP2.plane.isCoatom_iff.1 hl
  intro c a b hc ha hb hab
  obtain ⟨c, rfl⟩ := PointPlane.exists_pt c
  obtain ⟨a, rfl⟩ := PointPlane.exists_pt a
  obtain ⟨b, rfl⟩ := PointPlane.exists_pt b
  let e := Pt.equivOP2.symm
  have orth : ∀ x y : OP2, OP2.plane.orth x y ↔ (e x).p (e y) = 0 := fun _ _ => Iff.rfl
  have hc : OP2.plane.orth c k := hc
  have ha : ¬ OP2.plane.orth a k := ha
  have hb : ¬ OP2.plane.orth b k := hb
  have ac : a ≠ c := fun h => ha (h ▸ hc)
  -- the line of the three points
  set y₀ := OP2.plane.pole a c
  have hab : (.pt b : OP2.plane.Lat) ≤ .ln y₀ := by
    rw [← OP2.plane.sup_pt ac]; exact hab
  have hab : OP2.plane.orth b y₀ := hab
  obtain ⟨T, t1, t2, t3⟩ := Pt.elation (k := e k) (a := e a) (b := e b) (c := e c) (y₀ := e y₀) hc ha hb
    (OP2.plane.symm (OP2.plane.left ac)) hab (OP2.plane.symm (OP2.plane.right ac))
  refine ⟨PointPlane.isoOf ((e.trans T.f).trans e.symm) ((e.trans T.l).trans e.symm) fun x y => ?_,
    ⟨fun x hx => ?_, fun m hm cm => ?_⟩, ?_⟩
  · rw [orth, orth]
    show (e (e.symm (T.f (e x)))).p (e (e.symm (T.l (e y)))) = 0 ↔ _
    rw [e.apply_symm_apply, e.apply_symm_apply]; exact T.inc _ _
  · obtain ⟨x, rfl⟩ := PointPlane.exists_pt x
    show PointPlane.Lat.pt (e.symm (T.f (e x))) = .pt x
    rw [t1 (e x) hx, e.symm_apply_apply]
  · obtain ⟨y, rfl⟩ := OP2.plane.isCoatom_iff.1 hm
    show PointPlane.Lat.ln (e.symm (T.l (e y))) = .ln y
    rw [t2 (e y) cm, e.symm_apply_apply]
  · show PointPlane.Lat.pt (e.symm (T.f (e a))) = .pt b
    rw [t3, e.symm_apply_apply]

/-! ### Parts of a plane -/

namespace Ortho

variable {L : Type u} [Lattice L] [BoundedOrder L] {L' : Type*} [Lattice L'] [BoundedOrder L']
  {O : Ortho L} {O' : Ortho L'} {F : L → L'}

section

variable (e : O.Emb O' F) (h : O.IsPlane) (h' : O'.IsPlane)

include e h h'

/-- points in general position -/
theorem Emb.elation_point {l : L} (hl : IsCoatom l) {c a b : Point L} (hc : c.1 ≤ l) (ha : ¬ a.1 ≤ l)
    (hb : ¬ b.1 ≤ l) (hab : b.1 ≤ a.1 ⊔ c.1) {σ : L' ≃o L'} (E : IsElation (F l) ⟨F c.1, e.atom h h' c⟩ σ)
    (σa : σ (F a.1) = F b.1) {x : Point L} (hx : ¬ x.1 ≤ l) (xac : ¬ x.1 ≤ a.1 ⊔ c.1) :
    ∃ y : Point L, σ (F x.1) = F y.1 := by
  have ax : a ≠ x := fun k => xac (by rw [← k]; exact le_sup_left)
  have xc : x ≠ c := fun k => hx (by rw [k]; exact hc)
  have ac : a ≠ c := fun k => ha (by rw [k]; exact hc)
  have bc : b ≠ c := fun k => hb (by rw [k]; exact hc)
  have line : ∀ {x y : Point L}, x ≠ y → IsCoatom (x.1 ⊔ y.1) := fun xy =>
    h.join _ _ (Subtype.prop _) (Subtype.prop _) fun e => xy (Subtype.ext e)
  -- a point that lies on the line of two points determines it
  have two : ∀ {x y z w : Point L}, x ≠ y → z ≠ w → x.1 ≤ z.1 ⊔ w.1 → y.1 ≤ z.1 ⊔ w.1 →
      x.1 ⊔ y.1 = z.1 ⊔ w.1 := fun xy zw h1 h2 =>
    ((line xy).le_iff.1 (sup_le h1 h2)).elim (fun k => absurd k (line zw).1) Eq.symm
  -- the point where the line of `a` and `x` meets the axis
  have axl : a.1 ⊔ x.1 ≠ l := fun k => ha (by rw [← k]; exact le_sup_left)
  let p : Point L := ⟨(a.1 ⊔ x.1) ⊓ l, h.meet _ _ (line ax) hl axl⟩
  have pl : p.1 ≤ l := inf_le_right
  have pax : p.1 ≤ a.1 ⊔ x.1 := inf_le_left
  have ap : a ≠ p := fun k => ha (by rw [k]; exact pl)
  have bp : b ≠ p := fun k => hb (by rw [k]; exact pl)
  have xap : x.1 ≤ a.1 ⊔ p.1 := by rw [two ap ax le_sup_left pax]; exact le_sup_right
  have ne : x.1 ⊔ c.1 ≠ b.1 ⊔ p.1 := fun k => by
    -- then the line would be the one of `a` and `c`
    have h1 := two bc xc (by rw [k]; exact le_sup_left) le_sup_right
    have h2 := two bc ac hab le_sup_right
    exact xac (by rw [← h2, h1]; exact le_sup_left)
  let y : Point L := ⟨(x.1 ⊔ c.1) ⊓ (b.1 ⊔ p.1), h.meet _ _ (line xc) (line bp) ne⟩
  refine ⟨y, ?_⟩
  -- lines go to lines
  have co : ∀ {m : L}, IsCoatom m → IsCoatom (F m) := fun {m} hm => by
    have := O'.perp_atom (e.atom h h' ⟨_, O.perp_coatom hm⟩)
    rwa [← e.perp, O.invol] at this
  have s1 : σ (F x.1) ≤ F (x.1 ⊔ c.1) := by
    rw [← E.centre _ (co (line xc)) ((e.le_iff).2 le_sup_right)]
    exact σ.monotone ((e.le_iff).2 le_sup_left)
  have s2 : σ (F x.1) ≤ F (b.1 ⊔ p.1) := by
    refine (σ.monotone ((e.le_iff).2 xap)).trans ?_
    rw [e.sup, map_sup, σa, e.sup, E.axis ⟨F p.1, e.atom h h' p⟩ ((e.le_iff).2 pl)]
  have s3 : σ (F x.1) ≤ F y.1 := by
    show _ ≤ F ((x.1 ⊔ c.1) ⊓ (b.1 ⊔ p.1))
    rw [e.inf]; exact le_inf s1 s2
  have at1 : IsAtom (σ (F x.1)) := (σ.isAtom_iff _).2 (e.atom h h' x)
  exact ((e.atom h h' y).le_iff.1 s3).resolve_left at1.1

/-- **An elation that takes a point of the part to a point of the part maps the part into itself.** -/
theorem Emb.elation_maps {l : L} (hl : IsCoatom l) {c a b : Point L} (hc : c.1 ≤ l) (ha : ¬ a.1 ≤ l)
    (hb : ¬ b.1 ≤ l) (hab : b.1 ≤ a.1 ⊔ c.1) {σ : L' ≃o L'} (E : IsElation (F l) ⟨F c.1, e.atom h h' c⟩ σ)
    (σa : σ (F a.1) = F b.1) (P : L) : ∃ Q, σ (F P) = F Q := by
  have ac : a ≠ c := fun k => ha (by rw [k]; exact hc)
  -- the points
  have pts : ∀ x : Point L, ∃ y : Point L, σ (F x.1) = F y.1 := by
    intro x
    by_cases hx : x.1 ≤ l
    · exact ⟨x, E.axis ⟨F x.1, e.atom h h' x⟩ ((e.le_iff).2 hx)⟩
    by_cases xac : x.1 ≤ a.1 ⊔ c.1
    · -- with another point
      obtain ⟨q, q1, q2⟩ := h.points.connect ⟨_, O.perp_coatom hl⟩ (h.points.pole a c)
      have q1 : ¬ q.1 ≤ l := fun k => q1 (O.perp_le_perp.2 k)
      have q2 : ¬ q.1 ≤ a.1 ⊔ c.1 := fun k => q2 (by rw [h.sup_pt ac] at k; exact k)
      obtain ⟨q', hq'⟩ := e.elation_point h h' hl hc ha hb hab E σa q1 q2
      have qc : q ≠ c := fun k => q1 (by rw [k]; exact hc)
      have xc : x ≠ c := fun k => hx (by rw [k]; exact hc)
      have co : ∀ {m : L}, IsCoatom m → IsCoatom (F m) := fun {m} hm => by
        have := O'.perp_atom (e.atom h h' ⟨_, O.perp_coatom hm⟩)
        rwa [← e.perp, O.invol] at this
      have line : ∀ {x y : Point L}, x ≠ y → IsCoatom (x.1 ⊔ y.1) := fun xy =>
        h.join _ _ (Subtype.prop _) (Subtype.prop _) fun e => xy (Subtype.ext e)
      have q3 : ¬ q'.1 ≤ l := fun k => q1 (by
        have h1 : σ (F q.1) ≤ F l := by rw [hq']; exact (e.le_iff).2 k
        -- the point goes to a point of the axis, which is fixed
        have h2 := E.axis ⟨σ (F q.1), (σ.isAtom_iff _).2 (e.atom h h' q)⟩ h1
        have h3 : σ (F q.1) = F q.1 := σ.injective h2
        rw [h3] at h1; exact (e.le_iff).1 h1)
      have q4 : q'.1 ≤ q.1 ⊔ c.1 := by
        rw [← e.le_iff, ← hq', ← E.centre _ (co (line qc)) ((e.le_iff).2 le_sup_right)]
        exact σ.monotone ((e.le_iff).2 le_sup_left)
      refine e.elation_point h h' hl hc q1 q3 q4 E hq' hx fun k => q2 ?_
      have h1 : x.1 ⊔ c.1 = q.1 ⊔ c.1 := ((line xc).le_iff.1 (sup_le k le_sup_right)).elim
        (fun k => absurd k (line qc).1) Eq.symm
      have h2 : x.1 ⊔ c.1 = a.1 ⊔ c.1 := ((line xc).le_iff.1 (sup_le xac le_sup_right)).elim
        (fun k => absurd k (line ac).1) Eq.symm
      rw [← h2, h1]; exact le_sup_left
    · exact e.elation_point h h' hl hc ha hb hab E σa hx xac
  rcases h.cases P with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ | rfl
  · exact ⟨⊥, by rw [e.bot, map_bot]⟩
  · obtain ⟨y, hy⟩ := pts x; exact ⟨_, hy⟩
  · -- a line is the join of two points
    obtain ⟨u, v, w, uv, -, -, hu, hv, -⟩ := h.points.three_on x
    have : O.perp x.1 = u.1 ⊔ v.1 := by
      rw [h.sup_pt uv, ← h.points.unique uv (h.points.symm hu) (h.points.symm hv)]
    obtain ⟨u', hu'⟩ := pts u
    obtain ⟨v', hv'⟩ := pts v
    exact ⟨u'.1 ⊔ v'.1, by rw [this, e.sup, map_sup, hu', hv', e.sup]⟩
  · exact ⟨⊤, by rw [e.top, map_top]⟩

/-- **A translation line of the larger plane is one of the part.** -/
theorem Emb.translation {l : L} (hl : IsCoatom l) (T : IsTranslationLine (F l)) : IsTranslationLine l := by
  intro c a b hc ha hb hab
  have bc : b ≠ c := fun k => hb (by rw [k]; exact hc)
  have ac : a ≠ c := fun k => ha (by rw [k]; exact hc)
  obtain ⟨σ, E, σa⟩ := T ⟨F c.1, e.atom h h' c⟩ ⟨F a.1, e.atom h h' a⟩ ⟨F b.1, e.atom h h' b⟩
    ((e.le_iff).2 hc) (fun k => ha ((e.le_iff).1 k)) (fun k => hb ((e.le_iff).1 k))
    (by rw [← e.sup]; exact (e.le_iff).2 hab)
  have line : ∀ {x y : Point L}, x ≠ y → IsCoatom (x.1 ⊔ y.1) := fun xy =>
    h.join _ _ (Subtype.prop _) (Subtype.prop _) fun e => xy (Subtype.ext e)
  have hba : a.1 ≤ b.1 ⊔ c.1 := by
    have : b.1 ⊔ c.1 = a.1 ⊔ c.1 := ((line bc).le_iff.1 (sup_le hab le_sup_right)).elim
      (fun k => absurd k (line ac).1) Eq.symm
    rw [this]; exact le_sup_left
  have E' : IsElation (F l) ⟨F c.1, e.atom h h' c⟩ σ.symm :=
    ⟨fun x hx => by rw [OrderIso.symm_apply_eq, E.axis x hx], fun m hm cm => by
      rw [OrderIso.symm_apply_eq, E.centre m hm cm]⟩
  have σb : σ.symm (F b.1) = F a.1 := by rw [OrderIso.symm_apply_eq]; exact σa.symm
  choose f hf using e.elation_maps h h' hl hc ha hb hab E σa
  choose k hk using e.elation_maps h h' hl hc hb ha hba E' σb
  let τ : L ≃o L :=
    { toFun := f
      invFun := k
      left_inv := fun P => e.inj (by rw [← hk, ← hf, OrderIso.symm_apply_apply])
      right_inv := fun P => e.inj (by rw [← hf, ← hk, OrderIso.apply_symm_apply])
      map_rel_iff' := fun {P Q} => by
        show f P ≤ f Q ↔ P ≤ Q
        rw [← e.le_iff, ← hf, ← hf, σ.le_iff_le, e.le_iff] }
  have co : ∀ {m : L}, IsCoatom m → IsCoatom (F m) := fun {m} hm => by
    have := O'.perp_atom (e.atom h h' ⟨_, O.perp_coatom hm⟩)
    rwa [← e.perp, O.invol] at this
  refine ⟨τ, ⟨fun x hx => e.inj ?_, fun m hm cm => e.inj ?_⟩, e.inj ?_⟩
  · show F (f x.1) = _
    rw [← hf]; exact E.axis ⟨F x.1, e.atom h h' x⟩ ((e.le_iff).2 hx)
  · show F (f m) = _
    rw [← hf]; exact E.centre _ (co hm) ((e.le_iff).2 cm)
  · show F (f a.1) = _
    rw [← hf]; exact σa

/-- a part of a Moufang plane that is closed under `∨`, `∧` and `⊥` is a Moufang plane -/
theorem Emb.moufang (M : IsMoufang L') : IsMoufang L := fun l hl => e.translation h h' hl (M _ (by
  have := O'.perp_atom (e.atom h h' ⟨_, O.perp_coatom hl⟩)
  rwa [← e.perp, O.invol] at this))

end

theorem std_moufang (K : Type) [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] :
    IsMoufang (Submodule Kᵐᵒᵖ (Fin 3 → K)) := by
  intro l hl
  obtain ⟨u, hu, e⟩ := exists_line (⟨_, (std K (Fin 3)).ortho.perp_coatom hl⟩ :
    Point (Submodule Kᵐᵒᵖ (Fin 3 → K)))
  have e : (std K (Fin 3)).ortho.perp l = Submodule.span Kᵐᵒᵖ {u} := congrArg Subtype.val e
  have : l = (std K (Fin 3)).perp (Submodule.span Kᵐᵒᵖ {u}) := by
    rw [← e, ← (std K (Fin 3)).ortho_perp, (std K (Fin 3)).ortho.invol]
  rw [this]; exact (std K (Fin 3)).translation hu

/-- **A classical plane is a Moufang plane.** -/
theorem Classical.moufang (h : O.IsPlane) (c : O.Classical) : IsMoufang L := by
  rcases c with ⟨F, e⟩ | ⟨F, e⟩ | ⟨F, e⟩ | ⟨F, e⟩
  · exact e.moufang h (std_isPlane ℝ) (std_moufang ℝ)
  · exact e.moufang h (std_isPlane ℂ) (std_moufang ℂ)
  · exact e.moufang h (std_isPlane ℍ) (std_moufang ℍ)
  · exact e.moufang h OP2.plane.isPlane OP2.translation

/-- **Every line of a plane with a transition probability is a translation line.** -/
theorem IsPlane.moufang (h : O.IsPlane) {p : Point L → L → ℝ} (hp : O.IsTransition p) : IsMoufang L :=
  (h.standard hp).classical.moufang h

end Ortho

end ChainLaw
