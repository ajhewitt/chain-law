import Geometry.Proofs.Planes.LineMaps

/-!
# Lines through a point, the space of a line, and foot maps

`Geometry.two_lines`, `Geometry.line_space`, `Geometry.foot_maps` and `Geometry.foot_chains`.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

namespace Ortho

/-! ### The space of a line exists -/

section exist

variable {L : Type u} [Lattice L] [BoundedOrder L]

/-- **The space of a line exists**, if `p` is symmetric and `p(x, x) = 1`: the free space on the points, divided
    by the radical of the form `2p(x, y) - 1`. -/
theorem exists_lineSpace {p : Point L → L → ℝ} (sym : ∀ x y : Point L, p x y.1 = p y x.1) (l : L) :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (β : On l → E), IsLineSpace p l B β := by
  classical
  let N := On l →₀ ℝ
  let C : N →ₗ[ℝ] N →ₗ[ℝ] ℝ := Finsupp.linearCombination ℝ fun x : On l => Finsupp.linearCombination ℝ fun y : On l => 2 * p x.1 y.1.1 - 1
  have Cv : ∀ x y : On l, C (Finsupp.single x 1) (Finsupp.single y 1) = 2 * p x.1 y.1.1 - 1 := fun x y => by
    have e : C (Finsupp.single x 1) = (1 : ℝ) • Finsupp.linearCombination ℝ (fun y : On l => 2 * p x.1 y.1.1 - 1) := Finsupp.linearCombination_single ℝ _ _
    rw [e, one_smul]
    exact (Finsupp.linearCombination_single ℝ _ _).trans (one_smul _ _)
  have Cs : ∀ a b, C a b = C b a := by
    have : C = C.flip := by
      refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
      refine Finsupp.lhom_ext' fun y => LinearMap.ext_ring ?_
      show C (Finsupp.single x 1) (Finsupp.single y 1) = C (Finsupp.single y 1) (Finsupp.single x 1)
      rw [Cv, Cv, sym]
    exact fun a b => congrArg (fun D : N →ₗ[ℝ] N →ₗ[ℝ] ℝ => D a b) this
  let K := LinearMap.ker C
  let B₁ : N →ₗ[ℝ] (N ⧸ K) →ₗ[ℝ] ℝ :=
    { toFun := fun a => K.liftQ (C a) fun b hb => by
        have hb : C b = 0 := hb
        show C a b = 0
        rw [Cs, hb, LinearMap.zero_apply]
      map_add' := fun a b => Submodule.linearMap_qext _ (by ext x; simp)
      map_smul' := fun r a => Submodule.linearMap_qext _ (by ext x; simp) }
  have B₁v : ∀ a b, B₁ a (Submodule.Quotient.mk b) = C a b := fun a b => rfl
  let B : (N ⧸ K) →ₗ[ℝ] (N ⧸ K) →ₗ[ℝ] ℝ := K.liftQ B₁ fun a ha => by
    have ha : C a = 0 := ha
    show B₁ a = 0
    refine Submodule.linearMap_qext _ (LinearMap.ext fun b => ?_)
    show C a b = 0
    rw [ha, LinearMap.zero_apply]
  have Bv : ∀ a b, B (Submodule.Quotient.mk a) (Submodule.Quotient.mk b) = C a b := fun a b => rfl
  refine ⟨N ⧸ K, inferInstance, inferInstance, B, fun x => Submodule.Quotient.mk (Finsupp.single x 1), ?_, ?_, ?_, ?_⟩
  · intro e f
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ e
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ f
    rw [Bv, Bv, Cs]
  · intro e he
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ e
    rw [Submodule.Quotient.mk_eq_zero]
    exact LinearMap.ext fun b => (Bv a b).symm.trans (he _)
  · refine eq_top_iff.2 fun e _ => ?_
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ e
    have : a = ∑ x ∈ a.support, a x • Finsupp.single x (1 : ℝ) := by
      conv_lhs => rw [← Finsupp.sum_single a]
      exact Finset.sum_congr rfl fun x _ => by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [this]
    show K.mkQ _ ∈ _
    rw [map_sum]
    exact Submodule.sum_mem _ fun x _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  · intro x y
    show _ = (1 + B (Submodule.Quotient.mk _) (Submodule.Quotient.mk _)) / 2
    rw [Bv, Cv]; ring

end exist

/-! ### Charts -/

namespace IsPlane

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} {p : Point L → L → ℝ} (h : O.IsPlane) (hp : O.IsTransition p)

section chart

variable {l : L} (hl : IsCoatom l) {E : Type*} [AddCommGroup E] [Module ℝ E] {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {β : On l → E} (S : IsLineSpace p l B β)

omit [BoundedOrder L] in
theorem _root_.ChainLaw.Ortho.IsLineSpace.form [BoundedOrder L] {p : Point L → L → ℝ} {l : L} {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {β : On l → E} (S : IsLineSpace p l B β) (x y : On l) :
    B (β x) (β y) = 2 * p x.1 y.1.1 - 1 := by
  rw [S.val]; ring

include h hp in
/-- `p(x, u) > 0` for a point `x` other than the partner of `u` -/
theorem chart_pos {x u : On l} (n : x ≠ h.mate hl u) : 0 < p x.1 u.1.1 := by
  refine lt_of_le_of_ne (hp.nonneg _ _) fun k => n (Subtype.ext (point_le ((hp.one_iff _ _).1 ?_)))
  have := h.mate_add hp hl x u
  linarith

include S in
theorem lineZ_eq (u x : On l) : lineZ B β u x = (2 * p x.1 u.1.1)⁻¹ • (β x - (2 * p x.1 u.1.1 - 1) • β u) := by
  unfold lineZ; rw [S.form]; congr 2; ring

include S hp in
theorem lineZ_mem (u x : On l) : lineZ B β u x ∈ lineF B (β u) := by
  rw [mem_lineF, lineZ_eq S, map_smul, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, S.form, S.form, IsPlane.p_self hp]
  simp only [smul_eq_mul]; ring

include S hp in
theorem lineZ_self (u : On l) : lineZ B β u u = 0 := by
  rw [lineZ_eq S, IsPlane.p_self hp]; module

include S h hp hl in
/-- **the values at the points of the line, in the chart** -/
theorem chart_val {u x : On l} (n : x ≠ h.mate hl u) (t : On l) :
    p x.1 t.1.1 / p x.1 u.1.1 = p u.1 t.1.1 + p x.1 (h.mate hl u).1.1 / p x.1 u.1.1 * p (h.mate hl u).1 t.1.1 + B (lineZ B β u x) (β t) := by
  have pos := h.chart_pos hp hl n
  have e1 := h.mate_add hp hl x u
  have e2 := h.p_mate hp hl u t
  have e3 := h.mate_add hp hl u t
  rw [lineZ_eq S, map_smul, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply, S.form, S.form]
  simp only [smul_eq_mul]
  have e4 : p x.1 (h.mate hl u).1.1 = 1 - p x.1 u.1.1 := by linarith
  have e5 : p (h.mate hl u).1 t.1.1 = 1 - p u.1 t.1.1 := by linarith
  rw [e4, e5]
  field_simp
  ring

include S h hp hl in
/-- `⟨z(x), z(t)⟩` in terms of `p` -/
theorem chart_form {u x t : On l} (nx : x ≠ h.mate hl u) (nt : t ≠ h.mate hl u) :
    2 * B (lineZ B β u x) (lineZ B β u t) = p x.1 t.1.1 / (p x.1 u.1.1 * p t.1 u.1.1) - 1 - (p x.1 (h.mate hl u).1.1 / p x.1 u.1.1) * (p t.1 (h.mate hl u).1.1 / p t.1 u.1.1) := by
  have px := h.chart_pos hp hl nx
  have pt := h.chart_pos hp hl nt
  have v := h.chart_val hp hl S nx t
  have m := lineZ_mem hp S u x
  rw [mem_lineF] at m
  rw [lineZ_eq S u t, map_smul, map_sub, map_smul, m]
  have e2 := h.mate_add hp hl t u
  have e3 := h.p_mate hp hl u t
  have e4 := h.mate_add hp hl u t
  rw [h.symm hp u.1 t.1] at *
  have e5 : B (lineZ B β u x) (β t) = p x.1 t.1.1 / p x.1 u.1.1 - p t.1 u.1.1 - p x.1 (h.mate hl u).1.1 / p x.1 u.1.1 * p (h.mate hl u).1 t.1.1 := by linarith
  have e6 : p (h.mate hl u).1 t.1.1 = p t.1 (h.mate hl u).1.1 := h.symm hp _ _
  rw [e5, e6]
  simp only [smul_eq_mul]
  field_simp
  ring

include S h hp hl in
/-- **the charts of the points span `F_{ℓ,u}`** -/
theorem chart_span (u : On l) : Submodule.span ℝ (Set.range fun x : {x : On l // x ≠ h.mate hl u} => lineZ B β u x.1) = lineF B (β u) := by
  refine le_antisymm (Submodule.span_le.2 (by rintro _ ⟨x, rfl⟩; exact lineZ_mem hp S u x.1)) fun e he => ?_
  -- the projection along `β(u)`
  let π : E →ₗ[ℝ] E := LinearMap.id - (B.flip (β u)).smulRight (β u)
  have πv : ∀ e, π e = e - B e (β u) • β u := fun e => rfl
  have all : ∀ e, π e ∈ Submodule.span ℝ (Set.range fun x : {x : On l // x ≠ h.mate hl u} => lineZ B β u x.1) := by
    intro e
    have : e ∈ Submodule.span ℝ (Set.range β) := by rw [S.span]; exact Submodule.mem_top
    have le : Submodule.span ℝ (Set.range β) ≤ (Submodule.span ℝ (Set.range fun x : {x : On l // x ≠ h.mate hl u} => lineZ B β u x.1)).comap π := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, πv, S.form]
      by_cases n : x = h.mate hl u
      · -- `β(u') = -β(u)`
        have e : β x + β u = 0 := S.nondeg _ fun f => by
          have : f ∈ Submodule.span ℝ (Set.range β) := by rw [S.span]; exact Submodule.mem_top
          have le : Submodule.span ℝ (Set.range β) ≤ LinearMap.ker (B (β x + β u)) := Submodule.span_le.2 (by
            rintro _ ⟨t, rfl⟩
            show B (β x + β u) (β t) = 0
            rw [map_add, LinearMap.add_apply, S.form, S.form, n]
            have e2 := h.p_mate hp hl u t
            have e3 := h.mate_add hp hl u t
            linarith)
          exact le this
        have z : p x.1 u.1.1 = 0 := by rw [n, h.symm hp]; exact (hp.zero_iff _ _).2 (O.perp_le.1 inf_le_right)
        rw [z, show β x - (2 * 0 - 1 : ℝ) • β u = β x + β u by module, e]
        exact Submodule.zero_mem _
      · have pos := h.chart_pos hp hl n
        have : β x - (2 * p x.1 u.1.1 - 1) • β u = (2 * p x.1 u.1.1) • lineZ B β u x := by rw [lineZ_eq S, smul_inv_smul₀ (by positivity)]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, n⟩, rfl⟩)
    exact le this
  have := all e
  rw [πv, show B e (β u) = 0 from he, zero_smul, sub_zero] at this
  exact this

include S h hp hl in
/-- `|z(x)|² = p(x, u')/p(x, u)` -/
theorem chart_norm {u x : On l} (nx : x ≠ h.mate hl u) : B (lineZ B β u x) (lineZ B β u x) = p x.1 (h.mate hl u).1.1 / p x.1 u.1.1 := by
  have px := h.chart_pos hp hl nx
  have f := h.chart_form hp hl S nx nx
  have e := h.mate_add hp hl x u
  rw [IsPlane.p_self hp] at f
  have e' : p x.1 (h.mate hl u).1.1 = 1 - p x.1 u.1.1 := by linarith
  rw [e'] at f ⊢
  have : 2 * B (lineZ B β u x) (lineZ B β u x) = 2 * ((1 - p x.1 u.1.1) / p x.1 u.1.1) := by
    rw [f]; field_simp; ring
  linarith

include S in
/-- a vector that pairs to zero with the points is zero -/
theorem vec_zero {e : E} (k : ∀ t, B e (β t) = 0) : e = 0 := pair_zero S.nondeg S.span k

include S h hp hl in
/-- `β(x') = -β(x)` -/
theorem mate_vec (x : On l) : β (h.mate hl x) = -β x := by
  refine eq_neg_of_add_eq_zero_left (vec_zero S fun t => ?_)
  rw [map_add, LinearMap.add_apply, S.form, S.form]
  have e2 := h.p_mate hp hl x t
  have e3 := h.mate_add hp hl x t
  linarith

include S h hp hl in
/-- **`z(x') = -z(x)/|z(x)|²`** -/
theorem chart_mate {u x : On l} (nx : x ≠ h.mate hl u) (nu : x ≠ u) : lineZ B β u (h.mate hl x) = -(p x.1 u.1.1 / p x.1 (h.mate hl u).1.1) • lineZ B β u x := by
  have px := h.chart_pos hp hl nx
  have px' : 0 < p x.1 (h.mate hl u).1.1 := h.chart_pos hp hl (u := h.mate hl u) (by rw [h.mate_mate hp hl]; exact nu)
  have e := h.p_mate hp hl x u
  have e2 := h.mate_add hp hl x u
  rw [lineZ_eq S, lineZ_eq S, h.mate_vec hp hl S, e, smul_smul]
  have e3 : p x.1 u.1.1 = 1 - p x.1 (h.mate hl u).1.1 := by linarith
  have q0 : (1 : ℝ) - p x.1 (h.mate hl u).1.1 ≠ 0 := by rw [← e3]; exact px.ne'
  rw [e3]
  have c1 : -((1 - p x.1 (h.mate hl u).1.1) / p x.1 (h.mate hl u).1.1) * (2 * (1 - p x.1 (h.mate hl u).1.1))⁻¹ = -(2 * p x.1 (h.mate hl u).1.1)⁻¹ := by field_simp
  rw [c1]
  module

include S h hp hl in
/-- a vector of `F_{ℓ,u}` that pairs to zero with the charts of the points is zero -/
theorem chart_zero {u : On l} {e : E} (he : B e (β u) = 0) (k : ∀ x, x ≠ h.mate hl u → B e (lineZ B β u x) = 0) : e = 0 := by
  refine vec_zero S fun t => ?_
  by_cases n : t = h.mate hl u
  · rw [n, h.mate_vec hp hl S, map_neg, he, neg_zero]
  · have pos := h.chart_pos hp hl n
    have := k t n
    rw [lineZ_eq S, map_smul, map_sub, map_smul, he, smul_zero, sub_zero, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_left (by positivity)

end chart

/-! ### `Geometry.two_lines` -/

/-- **Two lines** `g ≠ m` through the point `c` that are not perpendicular, with the partners `a` and `b` of `c`
    on them -/
structure _root_.ChainLaw.Ortho.TwoLines (O : Ortho L) (g m : L) (c a b : Point L) : Prop where
  hg : IsCoatom g
  hm : IsCoatom m
  ne : g ≠ m
  cg : c.1 ≤ g
  cm : c.1 ≤ m
  np : ¬ O.perp m ≤ g
  ha : a.1 = g ⊓ O.perp c.1
  hb : b.1 = m ⊓ O.perp c.1

section two

theorem _root_.ChainLaw.Ortho.TwoLines.np' {g m : L} {c a b : Point L} (T : O.TwoLines g m c a b) : ¬ O.perp g ≤ m := fun k => T.np (by have := O.anti k; rwa [O.invol] at this)

theorem _root_.ChainLaw.Ortho.TwoLines.swap {g m : L} {c a b : Point L} (T : O.TwoLines g m c a b) : O.TwoLines m g c b a := ⟨T.hm, T.hg, T.ne.symm, T.cm, T.cg, T.np', T.hb, T.ha⟩

variable {g m : L} {c a b : Point L} (T : O.TwoLines g m c a b)

/-- `c` as a point of `g` -/
def _root_.ChainLaw.Ortho.TwoLines.c₁ {g m : L} {c a b : Point L} (T : O.TwoLines g m c a b) : On g := ⟨c, T.cg⟩
/-- `c` as a point of `m` -/
def _root_.ChainLaw.Ortho.TwoLines.c₂ {g m : L} {c a b : Point L} (T : O.TwoLines g m c a b) : On m := ⟨c, T.cm⟩

theorem mate₁ : (h.mate T.hg T.c₁).1 = a := Subtype.ext T.ha.symm
theorem mate₂ : (h.mate T.hm T.c₂).1 = b := Subtype.ext T.hb.symm

include h hp T

/-- `p(b, x) = p(b, a) p(a, x)` for `x` on `g` -/
theorem two_right (x : On g) : p b x.1.1 = p b a.1 * p a x.1.1 := by
  -- the foot of `b` on `g` is `a`
  let B' : On m := h.mate T.hm T.c₂
  have hB : B'.1 = b := h.mate₂ T
  set A := h.step T.hg T.np' B' with hA
  have pos := p_line_pos hp T.hg T.np' B'
  have e0 : p b c.1 = 0 := (hp.zero_iff _ _).2 (by rw [T.hb]; exact inf_le_right)
  have e1 := h.p_step hp T.hg T.np' B' T.c₁
  rw [hB] at e1 pos
  have e2 : p A.1 c.1 = 0 := by
    have : p b c.1 = p b g * p A.1 c.1 := e1
    rw [e0] at this; exact (mul_eq_zero.1 this.symm).resolve_left pos.ne'
  have eA : A.1 = a := point_le (by rw [T.ha]; exact le_inf A.2 ((hp.zero_iff _ _).1 e2))
  have e3 := h.p_step hp T.hg T.np' B' x
  have e4 := h.p_step hp T.hg T.np' B' ⟨a, by rw [T.ha]; exact inf_le_left⟩
  rw [hB, ← hA, eA] at e3 e4
  have e4 : p b a.1 = p b g * p a a.1 := e4
  rw [IsPlane.p_self hp, mul_one] at e4
  rw [e3, e4]

/-- `p(x, b) = p(x, a) p(a, b)` for `x` on `g` -/
theorem two_left (x : On g) : p x.1 b.1 = p x.1 a.1 * p a b.1 := by
  rw [h.symm hp, h.two_right hp T, h.symm hp b a, h.symm hp a x.1, mul_comm]

/-- `p(a, b) > 0` -/
theorem two_pos : 0 < p a b.1 := by
  refine lt_of_le_of_ne (hp.nonneg _ _) fun k => ?_
  -- otherwise `b` is orthogonal to `g`
  have all : ∀ x : On g, p b x.1.1 = 0 := fun x => by rw [h.two_right hp T, h.symm hp b a, ← k, zero_mul]
  have e := h.p_step hp T.hg T.np' (h.mate T.hm T.c₂) (h.step T.hg T.np' (h.mate T.hm T.c₂))
  rw [h.mate₂ T, all, IsPlane.p_self hp, mul_one] at e
  have := p_line_pos hp T.hg T.np' (h.mate T.hm T.c₂)
  rw [h.mate₂ T] at this
  exact this.ne e

/-- the odds of a foot: `p(φx, b)/p(φx, c) = p(a, b) p(x, a)/p(x, c)` -/
theorem two_odds (x : On g) : p (h.step T.hm T.np x).1 b.1 * p x.1 c.1 = p a b.1 * (p x.1 a.1 * p (h.step T.hm T.np x).1 c.1) := by
  have e1 := h.p_step hp T.hm T.np x (h.mate T.hm T.c₂)
  have e2 := h.p_step hp T.hm T.np x T.c₂
  rw [h.mate₂ T, h.two_left hp T] at e1
  have e2 : p x.1 c.1 = p x.1 m * p (h.step T.hm T.np x).1 c.1 := e2
  have pos := p_line_pos hp T.hm T.np x
  have : p x.1 m * (p (h.step T.hm T.np x).1 b.1 * p x.1 c.1) = p x.1 m * (p a b.1 * (p x.1 a.1 * p (h.step T.hm T.np x).1 c.1)) := by
    rw [e2]; linear_combination -(p x.1 m * p (h.step T.hm T.np x).1 c.1) * e1
  exact mul_left_cancel₀ pos.ne' this

/-- **`Geometry.two_lines`.** -/
theorem column : (∀ x : On g, p c x.1.1 + p a x.1.1 = 1) ∧ p a b.1 = p b a.1 ∧
    ∀ x : On g, x.1 ≠ a → x.1 ≠ c → (p c (m ⊓ O.perp (O.foot x.1.1 m)) / p c (O.foot x.1.1 m)) / (p c (g ⊓ O.perp x.1.1) / p c x.1.1) = p b a.1 := by
  have add : ∀ x : On g, p x.1 c.1 + p x.1 a.1 = 1 := fun x => by have := h.mate_add hp T.hg x T.c₁; rwa [h.mate₁ T] at this
  have add' : ∀ x : On m, p x.1 c.1 + p x.1 b.1 = 1 := fun x => by have := h.mate_add hp T.hm x T.c₂; rwa [h.mate₂ T] at this
  refine ⟨fun x => by rw [h.symm hp c, h.symm hp a]; exact add x, h.symm hp a b, fun x xa xc => ?_⟩
  set y := h.step T.hm T.np x with hy
  have e1 : p c (g ⊓ O.perp x.1.1) = p x.1 a.1 := by
    have := h.mate_add hp T.hg T.c₁ x
    have this : p c x.1.1 + p c (g ⊓ O.perp x.1.1) = 1 := this
    rw [h.symm hp c x.1] at this; linarith [add x]
  have e2 : p c (m ⊓ O.perp y.1.1) = p y.1 b.1 := by
    have := h.mate_add hp T.hm T.c₂ y
    have this : p c y.1.1 + p c (m ⊓ O.perp y.1.1) = 1 := this
    rw [h.symm hp c y.1] at this; linarith [add' y]
  show (p c (m ⊓ O.perp y.1.1) / p c y.1.1) / (p c (g ⊓ O.perp x.1.1) / p c x.1.1) = p b a.1
  have o := h.two_odds hp T x
  rw [← hy] at o
  have pa : 0 < p x.1 a.1 := lt_of_le_of_ne (hp.nonneg _ _) fun k => xc (point_le ((hp.one_iff _ _).1 (by linarith [add x])))
  have pc : 0 < p x.1 c.1 := lt_of_le_of_ne (hp.nonneg _ _) fun k => xa (point_le ((hp.one_iff _ _).1 (by linarith [add x])))
  have py : p y.1 c.1 ≠ 0 := fun k => by
    have := h.p_step hp T.hm T.np x T.c₂
    have this : p x.1 c.1 = p x.1 m * p y.1 c.1 := this
    rw [k, mul_zero] at this; exact pc.ne' this
  rw [e1, e2, h.symm hp c y.1, h.symm hp c x.1, h.symm hp b a]
  rw [div_div_div_eq, div_eq_iff (mul_ne_zero py pa.ne')]
  linear_combination o

/-! ### `Geometry.foot_maps` -/

omit T in
theorem add_c {l : L} (hl : IsCoatom l) {u v : On l} (e : h.mate hl u = v) (x : On l) : p x.1 u.1.1 + p x.1 v.1.1 = 1 := by rw [← e]; exact h.mate_add hp hl x u

/-- the numbers of a point of `g` other than `a` are positive at `c`, and so are those of its foot -/
theorem two_c {x : On g} (n : x.1 ≠ a) : 0 < p x.1 c.1 ∧ 0 < p (h.step T.hm T.np x).1 c.1 := by
  have h1 : 0 < p x.1 c.1 := h.chart_pos hp T.hg (u := T.c₁) fun k => n (by rw [k]; exact h.mate₁ T)
  refine ⟨h1, lt_of_le_of_ne (hp.nonneg _ _) fun k => h1.ne ?_⟩
  have e : p x.1 c.1 = p x.1 m * p (h.step T.hm T.np x).1 c.1 := h.p_step hp T.hm T.np x T.c₂
  rw [e, ← k, mul_zero]

theorem two_ne {x : On g} (n : x.1 ≠ a) : (h.step T.hm T.np x).1 ≠ b := fun k => by
  have := (h.two_c hp T n).2
  rw [k] at this
  exact this.ne' ((hp.zero_iff _ _).2 (by rw [T.hb]; exact inf_le_right))

theorem two_a {x : On g} (n : x.1 ≠ c) : 0 < p x.1 a.1 := by
  have e := h.mate_add hp T.hg x T.c₁
  rw [h.mate₁ T] at e
  refine lt_of_le_of_ne (hp.nonneg _ _) fun k => n (point_le ((hp.one_iff _ _).1 ?_))
  have e : p x.1 c.1 + p x.1 a.1 = 1 := e
  linarith

theorem two_ne' {x : On g} (na : x.1 ≠ a) (n : x.1 ≠ c) : (h.step T.hm T.np x).1 ≠ c := fun k => by
  have o := h.two_odds hp T x
  have h1 := h.two_a hp T n
  have h2 := h.two_c hp T na
  have h3 := h.two_pos hp T
  have z : p (h.step T.hm T.np x).1 b.1 = 0 := by rw [k]; exact (hp.zero_iff _ _).2 (O.perp_le.1 (by rw [T.hb]; exact inf_le_right))
  rw [z, zero_mul] at o
  exact (mul_pos h3 (mul_pos h1 h2.2)).ne o

variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂] {B₁ : E₁ →ₗ[ℝ] E₁ →ₗ[ℝ] ℝ} {β₁ : On g → E₁} (S₁ : IsLineSpace p g B₁ β₁)
  {B₂ : E₂ →ₗ[ℝ] E₂ →ₗ[ℝ] ℝ} {β₂ : On m → E₂} (S₂ : IsLineSpace p m B₂ β₂)

include S₁ S₂

/-- **`Geometry.foot_maps` (b)** -/
theorem map_pair {x y : On g} (nx : x.1 ≠ a) (ny : y.1 ≠ a) :
    B₂ (lineZ B₂ β₂ T.c₂ (h.step T.hm T.np x)) (lineZ B₂ β₂ T.c₂ (h.step T.hm T.np y)) =
      B₁ (lineZ B₁ β₁ T.c₁ x) (lineZ B₁ β₁ T.c₁ (h.step T.hg T.np' (h.step T.hm T.np y))) := by
  set X := h.step T.hm T.np x with hX
  set Y := h.step T.hm T.np y with hY
  have nX : X.1 ≠ b := h.two_ne hp T nx
  have nY : Y.1 ≠ b := h.two_ne hp T ny
  set D := h.step T.hg T.np' Y with hD
  have nD : D.1 ≠ a := h.two_ne hp T.swap nY
  have c1 : ∀ {z : On g}, z.1 ≠ a → z ≠ h.mate T.hg T.c₁ := fun n k => n (by rw [k]; exact h.mate₁ T)
  have c2 : ∀ {z : On m}, z.1 ≠ b → z ≠ h.mate T.hm T.c₂ := fun n k => n (by rw [k]; exact h.mate₂ T)
  have f1 := h.chart_form hp T.hm S₂ (c2 nX) (c2 nY)
  have f2 := h.chart_form hp T.hg S₁ (c1 nx) (c1 nD)
  rw [h.mate₂ T] at f1
  rw [h.mate₁ T] at f2
  have f1 : 2 * B₂ (lineZ B₂ β₂ T.c₂ X) (lineZ B₂ β₂ T.c₂ Y) = p X.1 Y.1.1 / (p X.1 c.1 * p Y.1 c.1) - 1 - p X.1 b.1 / p X.1 c.1 * (p Y.1 b.1 / p Y.1 c.1) := f1
  have f2 : 2 * B₁ (lineZ B₁ β₁ T.c₁ x) (lineZ B₁ β₁ T.c₁ D) = p x.1 D.1.1 / (p x.1 c.1 * p D.1 c.1) - 1 - p x.1 a.1 / p x.1 c.1 * (p D.1 a.1 / p D.1 c.1) := f2
  obtain ⟨px, pX⟩ := h.two_c hp T nx
  obtain ⟨pY, pD⟩ := h.two_c hp T.swap nY
  have o1 := h.two_odds hp T x
  have o2 := h.two_odds hp T.swap Y
  have o2 : p D.1 a.1 * p Y.1 c.1 = p b a.1 * (p Y.1 b.1 * p D.1 c.1) := o2
  rw [← hX] at o1 pX
  have pD : 0 < p D.1 c.1 := pD
  have r1 : p x.1 Y.1.1 = p x.1 m * p X.1 Y.1.1 := h.p_step hp T.hm T.np x Y
  have r2 : p x.1 c.1 = p x.1 m * p X.1 c.1 := h.p_step hp T.hm T.np x T.c₂
  have r3 : p Y.1 x.1.1 = p Y.1 g * p D.1 x.1.1 := h.p_step hp T.hg T.np' Y x
  have r4 : p Y.1 c.1 = p Y.1 g * p D.1 c.1 := h.p_step hp T.hg T.np' Y T.c₁
  have m1 := p_line_pos hp T.hm T.np x
  have m2 := p_line_pos hp T.hg T.np' Y
  have n1 : p X.1 b.1 / p X.1 c.1 = p a b.1 * (p x.1 a.1 / p x.1 c.1) := by
    rw [div_eq_iff pX.ne']; field_simp; linear_combination o1
  have n2 : p D.1 a.1 / p D.1 c.1 = p a b.1 * (p Y.1 b.1 / p Y.1 c.1) := by
    rw [div_eq_iff pD.ne', h.symm hp a b]; field_simp; linear_combination o2
  have n3 : p X.1 Y.1.1 / (p X.1 c.1 * p Y.1 c.1) = p x.1 D.1.1 / (p x.1 c.1 * p D.1 c.1) := by
    rw [div_eq_div_iff (mul_pos pX pY).ne' (mul_pos px pD).ne']
    have s1 : p x.1 m * p X.1 Y.1.1 = p Y.1 g * p x.1 D.1.1 := by rw [← r1, h.symm hp x.1 Y.1, r3, h.symm hp D.1 x.1]
    rw [r2, r4]
    linear_combination (p X.1 c.1 * p D.1 c.1) * s1
  have : 2 * B₂ (lineZ B₂ β₂ T.c₂ X) (lineZ B₂ β₂ T.c₂ Y) = 2 * B₁ (lineZ B₁ β₁ T.c₁ x) (lineZ B₁ β₁ T.c₁ D) := by
    rw [f1, f2, n1, n2, n3]; ring
  linarith

/-- **`Geometry.foot_maps` (a)** -/
theorem map_norm {x : On g} (nx : x.1 ≠ a) : B₂ (lineZ B₂ β₂ T.c₂ (h.step T.hm T.np x)) (lineZ B₂ β₂ T.c₂ (h.step T.hm T.np x)) =
    p a b.1 * B₁ (lineZ B₁ β₁ T.c₁ x) (lineZ B₁ β₁ T.c₁ x) := by
  have nX := h.two_ne hp T nx
  rw [h.chart_norm hp T.hm S₂ fun k => nX (by rw [k]; exact h.mate₂ T), h.chart_norm hp T.hg S₁ fun k => nx (by rw [k]; exact h.mate₁ T), h.mate₁ T, h.mate₂ T]
  obtain ⟨px, pX⟩ := h.two_c hp T nx
  have o := h.two_odds hp T x
  show p (h.step T.hm T.np x).1 b.1 / p (h.step T.hm T.np x).1 c.1 = p a b.1 * (p x.1 a.1 / p x.1 c.1)
  rw [div_eq_iff pX.ne']; field_simp; linear_combination o

/-- the foot map multiplies the form by `K = p(a, b)` -/
theorem map_scale {s x : On g} (ns : s.1 ≠ a) (nx : x.1 ≠ a) : B₂ (lineZ B₂ β₂ T.c₂ (h.step T.hm T.np s)) (lineZ B₂ β₂ T.c₂ (h.step T.hm T.np x)) =
    p a b.1 * B₁ (lineZ B₁ β₁ T.c₁ s) (lineZ B₁ β₁ T.c₁ x) := by
  by_cases xc : x.1 = c
  · -- both charts are zero at `c`
    have e1 : x = T.c₁ := Subtype.ext xc
    have e2 : h.step T.hm T.np x = T.c₂ := on_ext (by
      show O.foot x.1.1 m = c.1
      rw [xc]; exact h.regular.feet.mod.foot_of_le T.cm)
    rw [e2, e1, lineZ_self hp S₂, lineZ_self hp S₁, map_zero, map_zero, mul_zero]
  set y := h.step T.hm T.np x with hy
  have ny : y.1 ≠ b := h.two_ne hp T nx
  have nyc : y.1 ≠ c := h.two_ne' hp T nx xc
  -- the partner of `y` is the foot of the partner of `D x`
  set v := h.mate T.hg (h.step T.hg T.np' y) with hv
  have fv : h.step T.hm T.np v = h.mate T.hm y := by
    have := h.step_back hp T.hm T.hg T.np' T.np y
    rw [← hv] at this
    rw [← this, h.mate_mate hp]
  have bv : h.step T.hg T.np' (h.mate T.hm y) = h.mate T.hg x := by
    have := h.step_back hp T.hg T.hm T.np T.np' x
    rw [← hy] at this
    conv_rhs => rw [← this]
    rw [h.mate_mate hp]
  have nv : v.1 ≠ a := fun k => by
    have e : h.step T.hg T.np' y = T.c₁ := by
      have h1 : v = h.mate T.hg T.c₁ := Subtype.ext (k.trans (h.mate₁ T).symm)
      have := congrArg (h.mate T.hg) h1
      rwa [hv, h.mate_mate hp, h.mate_mate hp] at this
    exact h.two_ne' hp T.swap ny nyc (congrArg Subtype.val e)
  have key := h.map_pair hp T S₁ S₂ ns nv
  rw [fv, bv] at key
  have ey := h.chart_mate hp T.hm S₂ (u := T.c₂) (x := y) (fun k => ny (by rw [k]; exact h.mate₂ T)) fun k => nyc (by rw [k]; rfl)
  have ex := h.chart_mate hp T.hg S₁ (u := T.c₁) (x := x) (fun k => nx (by rw [k]; exact h.mate₁ T)) fun k => xc (by rw [k]; rfl)
  rw [h.mate₂ T] at ey
  rw [h.mate₁ T] at ex
  rw [ey, ex, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at key
  have key : -(p y.1 c.1 / p y.1 b.1) * _ = -(p x.1 c.1 / p x.1 a.1) * _ := key
  obtain ⟨px, py⟩ := h.two_c hp T nx
  have o := h.two_odds hp T x
  rw [← hy] at o py
  have pa := h.two_a hp T xc
  have pb : 0 < p y.1 b.1 := h.two_a hp T.swap nyc
  have K := h.two_pos hp T
  have q : p y.1 b.1 / p y.1 c.1 * (p x.1 c.1 / p x.1 a.1) = p a b.1 := by
    rw [div_mul_div_comm, div_eq_iff (mul_pos py pa).ne']; linear_combination o
  have q' : p y.1 b.1 / p y.1 c.1 * (p y.1 c.1 / p y.1 b.1) = 1 := by field_simp
  set U := B₂ (lineZ B₂ β₂ T.c₂ (h.step T.hm T.np s)) (lineZ B₂ β₂ T.c₂ y)
  set W := B₁ (lineZ B₁ β₁ T.c₁ s) (lineZ B₁ β₁ T.c₁ x)
  calc U = p y.1 b.1 / p y.1 c.1 * (p y.1 c.1 / p y.1 b.1) * U := by rw [q', one_mul]
    _ = p y.1 b.1 / p y.1 c.1 * (p x.1 c.1 / p x.1 a.1) * W := by linear_combination -(p y.1 b.1 / p y.1 c.1) * key
    _ = p a b.1 * W := by rw [q]

include S₂ in
/-- **`Geometry.foot_maps` (c)**: `z_g(D x) = K z_g(x)` -/
theorem map_twice {x : On g} (nx : x.1 ≠ a) : lineZ B₁ β₁ T.c₁ (h.step T.hg T.np' (h.step T.hm T.np x)) = p a b.1 • lineZ B₁ β₁ T.c₁ x := by
  rw [← sub_eq_zero]
  refine h.chart_zero hp T.hg S₁ (u := T.c₁) ?_ fun s ns => ?_
  · have h1 := lineZ_mem hp S₁ T.c₁ (h.step T.hg T.np' (h.step T.hm T.np x))
    have h2 := lineZ_mem hp S₁ T.c₁ x
    rw [mem_lineF] at h1 h2
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, h1, h2, smul_zero, sub_zero]
  · have ns : s.1 ≠ a := fun k => ns (Subtype.ext (k.trans (h.mate₁ T).symm))
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, S₁.symm, S₁.symm (lineZ B₁ β₁ T.c₁ x), ← h.map_pair hp T S₁ S₂ ns nx, h.map_scale hp T S₁ S₂ ns nx]
    exact sub_self _

omit S₁ S₂ T in
/-- the charts of the points span `F_{ℓ,u}`, as a space of its own -/
theorem chart_top {l : L} (hl : IsCoatom l) {E : Type*} [AddCommGroup E] [Module ℝ E] {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {β : On l → E} (S : IsLineSpace p l B β) (u : On l) {ι : Type*} (i : ι → On l)
    (hi : ∀ x, x ≠ h.mate hl u → ∃ k, i k = x) : Submodule.span ℝ (Set.range fun k : ι => (⟨lineZ B β u (i k), lineZ_mem hp S u (i k)⟩ : lineF B (β u))) = ⊤ := by
  refine Submodule.map_injective_of_injective (lineF B (β u)).injective_subtype ?_
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype]
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩; exact lineZ_mem hp S u (i k)
  · conv_lhs => rw [← h.chart_span hp hl S u]
    refine Submodule.span_mono ?_
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨k, hk⟩ := hi x hx
    exact ⟨_, ⟨k, rfl⟩, by show lineZ B β u (i k) = _; rw [hk]⟩

omit S₁ S₂ T in
/-- the form of `F_{ℓ,u}` is not degenerate -/
theorem chart_nondeg {l : L} (hl : IsCoatom l) {E : Type*} [AddCommGroup E] [Module ℝ E] {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {β : On l → E} (S : IsLineSpace p l B β) (u : On l) (e : lineF B (β u))
    (k : ∀ f : lineF B (β u), B e.1 f.1 = 0) : e = 0 :=
  Subtype.ext (h.chart_zero hp hl S e.2 fun x _ => k ⟨_, lineZ_mem hp S u x⟩)

/-- **`Geometry.foot_maps` (d)**: a linear bijection `A` of `F_{g,c}` onto `F_{m,c}` that preserves the forms, with
    `z_m(φ x) = √K A z_g(x)` -/
theorem map_linear : ∃ A : lineF B₁ (β₁ T.c₁) ≃ₗ[ℝ] lineF B₂ (β₂ T.c₂), (∀ e f, B₂ (A e).1 (A f).1 = B₁ e.1 f.1) ∧
    ∀ x : On g, x.1 ≠ a → lineZ B₂ β₂ T.c₂ (h.step T.hm T.np x) = √(p a b.1) • (A ⟨lineZ B₁ β₁ T.c₁ x, lineZ_mem hp S₁ T.c₁ x⟩).1 := by
  have K := h.two_pos hp T
  have rK := Real.sqrt_pos.2 K
  let ι := {x : On g // x.1 ≠ a}
  let F₁ := lineF B₁ (β₁ T.c₁)
  let F₂ := lineF B₂ (β₂ T.c₂)
  let C₁ : F₁ →ₗ[ℝ] F₁ →ₗ[ℝ] ℝ := B₁.compl₁₂ F₁.subtype F₁.subtype
  let C₂ : F₂ →ₗ[ℝ] F₂ →ₗ[ℝ] ℝ := B₂.compl₁₂ F₂.subtype F₂.subtype
  let v : ι → F₁ := fun x => ⟨lineZ B₁ β₁ T.c₁ x.1, lineZ_mem hp S₁ T.c₁ x.1⟩
  let w' : ι → F₂ := fun x => ⟨lineZ B₂ β₂ T.c₂ (h.step T.hm T.np x.1), lineZ_mem hp S₂ T.c₂ _⟩
  let w : ι → F₂ := fun x => (√(p a b.1))⁻¹ • w' x
  have sv : Submodule.span ℝ (Set.range v) = ⊤ := h.chart_top hp T.hg S₁ T.c₁ (fun x : ι => x.1) fun x hx => ⟨⟨x, fun k => hx (Subtype.ext (k.trans (h.mate₁ T).symm))⟩, rfl⟩
  have sw' : Submodule.span ℝ (Set.range w') = ⊤ := h.chart_top hp T.hm S₂ T.c₂ (fun x : ι => h.step T.hm T.np x.1) fun y hy => by
    -- `y` is the foot of the partner of the foot of its partner
    have e := h.step_back hp T.hm T.hg T.np' T.np (h.mate T.hm y)
    set x := h.mate T.hg (h.step T.hg T.np' (h.mate T.hm y)) with hx
    have e : h.step T.hm T.np x = y := by
      have := congrArg (h.mate T.hm) e
      rwa [h.mate_mate hp, h.mate_mate hp] at this
    refine ⟨⟨x, fun k => hy ?_⟩, e⟩
    -- the foot of `a` is `b`
    rw [← e]
    refine Subtype.ext (Eq.trans ?_ (h.mate₂ T).symm)
    have r : p x.1 c.1 = p x.1 m * p (h.step T.hm T.np x).1 c.1 := h.p_step hp T.hm T.np x T.c₂
    have z : p x.1 c.1 = 0 := by rw [k]; exact (hp.zero_iff _ _).2 (by rw [T.ha]; exact inf_le_right)
    rw [z] at r
    have := (mul_eq_zero.1 r.symm).resolve_left (p_line_pos hp T.hm T.np x).ne'
    exact point_le (by rw [T.hb]; exact le_inf (h.step T.hm T.np x).2 ((hp.zero_iff _ _).1 this))
  have sw : Submodule.span ℝ (Set.range w) = ⊤ := by
    refine eq_top_iff.2 (sw'.ge.trans (Submodule.span_le.2 ?_))
    rintro _ ⟨x, rfl⟩
    have : w' x = √(p a b.1) • w x := (smul_inv_smul₀ rK.ne' _).symm
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  obtain ⟨A, hA, iso⟩ := exists_isometry (B := C₁) (B' := C₂) (fun e k => h.chart_nondeg hp T.hg S₁ T.c₁ e k) (fun e k => h.chart_nondeg hp T.hm S₂ T.c₂ e k) sv sw fun x y => by
    show B₁ (lineZ B₁ β₁ T.c₁ x.1) (lineZ B₁ β₁ T.c₁ y.1) = B₂ ((√(p a b.1))⁻¹ • lineZ B₂ β₂ T.c₂ (h.step T.hm T.np x.1)) ((√(p a b.1))⁻¹ • lineZ B₂ β₂ T.c₂ (h.step T.hm T.np y.1))
    rw [map_smul, map_smul, LinearMap.smul_apply, h.map_scale hp T S₁ S₂ x.2 y.2, smul_smul, smul_eq_mul, ← mul_inv, Real.mul_self_sqrt K.le, inv_mul_cancel_left₀ K.ne']
  refine ⟨A, iso, fun x nx => ?_⟩
  have e : A ⟨lineZ B₁ β₁ T.c₁ x, lineZ_mem hp S₁ T.c₁ x⟩ = w ⟨x, nx⟩ := hA ⟨x, nx⟩
  rw [e]
  exact (smul_inv_smul₀ rK.ne' (lineZ B₂ β₂ T.c₂ (h.step T.hm T.np x))).symm

end two

/-! ### `Geometry.foot_chains` -/

/-- **A chain of foot maps** and of inverses of foot maps between lines, each different from the next and not
    perpendicular to it -/
inductive _root_.ChainLaw.Ortho.FootChain (O : Ortho L) : (l m : L) → (On l → On m) → Prop
  | refl (l : L) (hl : IsCoatom l) : FootChain O l l id
  | foot {l m n : L} {f : On l → On m} (T : FootChain O l m f) (hn : IsCoatom n) (mn : m ≠ n) (np : ¬ O.perp m ≤ n) (k : On m → On n) (hk : ∀ x, (k x).1.1 = O.foot x.1.1 n) :
      FootChain O l n (k ∘ f)
  | inv {l m n : L} {f : On l → On m} (T : FootChain O l m f) (hn : IsCoatom n) (mn : m ≠ n) (np : ¬ O.perp m ≤ n) (k : On m → On n) (hk : ∀ x, x.1.1 = O.foot (k x).1.1 m) :
      FootChain O l n (k ∘ f)

/-- a map with a partner on the other side -/
def Paired (p : Point L → L → ℝ) {l m : L} (f : On l → On m) (f' : On m → On l) : Prop :=
  ∃ (r : On l → ℝ) (r' : On m → ℝ), (∀ x, 0 < r x) ∧ (∀ y, 0 < r' y) ∧ ∀ x y, r x * p (f x).1 y.1.1 = r' y * p x.1 (f' y).1.1

theorem Paired.comp {l m n : L} {f : On l → On m} {f' : On m → On l} {k : On m → On n} {k' : On n → On m} (P : Paired p f f') (Q : Paired p k k') : Paired p (k ∘ f) (f' ∘ k') := by
  obtain ⟨r, r', r0, r0', hr⟩ := P
  obtain ⟨s, s', s0, s0', hs⟩ := Q
  refine ⟨fun x => r x * s (f x), fun z => s' z * r' (k' z), fun x => mul_pos (r0 _) (s0 _), fun z => mul_pos (s0' _) (r0' _), fun x z => ?_⟩
  show r x * s (f x) * p (k (f x)).1 z.1.1 = s' z * r' (k' z) * p x.1 (f' (k' z)).1.1
  linear_combination r x * hs (f x) z + s' z * hr x (k' z)

include h hp

/-- every chain of foot maps has a partner -/
theorem _root_.ChainLaw.Ortho.FootChain.paired {l m : L} {f : On l → On m} (T : O.FootChain l m f) : IsCoatom l ∧ IsCoatom m ∧ ∃ f', Paired p f f' := by
  induction T with
  | refl hl => exact ⟨hl, hl, id, fun _ => 1, fun _ => 1, fun _ => one_pos, fun _ => one_pos, fun _ _ => rfl⟩
  | @foot m n f T hn mn np k hk ih =>
    obtain ⟨hl, hm, f', P⟩ := ih
    have np' : ¬ O.perp n ≤ m := fun j => np (by have := O.anti j; rwa [O.invol] at this)
    refine ⟨hl, hn, _, P.comp (k' := h.step hm np) ⟨fun x => p x.1 n, fun y => p y.1 m, fun x => p_line_pos hp hn np' x, fun y => p_line_pos hp hm np y, fun x y => ?_⟩⟩
    have e : k x = h.step hn np' x := on_ext (hk x)
    rw [e, ← h.p_step hp hn np' x y, h.symm hp x.1 (h.step hm np y).1, ← h.p_step hp hm np y x, h.symm hp]
  | @inv m n f T hn mn np k hk ih =>
    obtain ⟨hl, hm, f', P⟩ := ih
    have np' : ¬ O.perp n ≤ m := fun j => np (by have := O.anti j; rwa [O.invol] at this)
    have e : ∀ x, k x = h.mate hn (h.step hn np' (h.mate hm x)) := fun x => by
      have := h.step_back hp hn hm np np' (k x)
      rw [show h.step hm np (k x) = x from on_ext (hk x).symm] at this
      exact this.symm
    refine ⟨hl, hn, _, P.comp (k' := fun y => h.mate hm (h.step hm np (h.mate hn y))) ⟨fun x => p (h.mate hm x).1 n, fun y => p (h.mate hn y).1 m, fun x => p_line_pos hp hn np' _,
      fun y => p_line_pos hp hm np _, fun x y => ?_⟩⟩
    rw [e, h.p_mate hp hn, ← h.p_step hp hn np' (h.mate hm x) (h.mate hn y), h.symm hp x.1, h.p_mate hp hm, ← h.p_step hp hm np (h.mate hn y) (h.mate hm x), h.symm hp]

section affine

variable {l m : L} (hl : IsCoatom l) (hm : IsCoatom m) {f : On l → On m} {f' : On m → On l} (P : Paired p f f') {u : On l} {w : On m} (uw : f (h.mate hl u) = h.mate hm w)
variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂] {B₁ : E₁ →ₗ[ℝ] E₁ →ₗ[ℝ] ℝ} {β₁ : On l → E₁} (S₁ : IsLineSpace p l B₁ β₁)
  {B₂ : E₂ →ₗ[ℝ] E₂ →ₗ[ℝ] ℝ} {β₂ : On m → E₂} (S₂ : IsLineSpace p m B₂ β₂)

include P uw S₁ S₂

/-- the image of a point in the chart is affine in the chart of the point -/
theorem affine_pair : (∀ x, x ≠ h.mate hl u → f x ≠ h.mate hm w) ∧ ∀ y, y ≠ h.mate hm w → ∃ v : E₁, ∀ x, x ≠ h.mate hl u →
    B₂ (lineZ B₂ β₂ w (f x) - lineZ B₂ β₂ w (f u)) (lineZ B₂ β₂ w y) = B₁ (lineZ B₁ β₁ u x) v := by
  obtain ⟨r, r', r0, r0', hr⟩ := P
  set u' := h.mate hl u with hu'
  set w' := h.mate hm w with hw'
  have zz : p w'.1 w.1.1 = 0 := (hp.zero_iff _ _).2 inf_le_right
  -- the partner map takes `w` to `u`
  have fw : f' w = u := by
    have e := hr u' w
    rw [uw, zz, mul_zero] at e
    have e0 := (mul_eq_zero.1 e.symm).resolve_left (r0' w).ne'
    have e1 := h.mate_add hp hl (f' w) u
    rw [← hu', h.symm hp _ u'.1, e0, add_zero] at e1
    exact Subtype.ext (point_le ((hp.one_iff _ _).1 e1))
  have pos : ∀ x, x ≠ u' → 0 < p (f x).1 w.1.1 := fun x hx => by
    have e := hr x w
    rw [fw] at e
    have := mul_pos (r0' w) (h.chart_pos hp hl hx)
    rw [← e] at this
    exact (mul_pos_iff_of_pos_left (r0 x)).1 this
  have ne : ∀ x, x ≠ u' → f x ≠ w' := fun x hx k => by have := pos x hx; rw [k, zz] at this; exact lt_irrefl _ this
  refine ⟨ne, fun y hy => ?_⟩
  have py := h.chart_pos hp hm hy
  -- the constants
  set C₁ := r' y / (r' w * p y.1 w.1.1) with hC₁
  set C₂ := r' w' / r' w * (p y.1 w'.1.1 / p y.1 w.1.1) with hC₂
  have key : ∀ x, x ≠ u' → 2 * B₂ (lineZ B₂ β₂ w (f x)) (lineZ B₂ β₂ w y) =
      (C₁ * p u.1 (f' y).1.1 - C₂ * p u.1 (f' w').1.1 - 1) + B₁ (lineZ B₁ β₁ u x) (C₁ • β₁ (f' y) - C₂ • β₁ (f' w')) := by
    intro x hx
    have px := h.chart_pos hp hl hx
    have pf := pos x hx
    rw [h.chart_form hp hm S₂ (ne x hx) hy, ← hw']
    have v1 := h.chart_val hp hl S₁ hx (f' y)
    have v2 := h.chart_val hp hl S₁ hx (f' w')
    rw [← hu'] at v1 v2
    have a1 := hr x y
    have a2 := hr x w
    have a3 := hr x w'
    rw [fw] at a2
    -- the values at `u'`
    have b1 := hr u' y
    have b2 := hr u' w'
    rw [uw] at b1 b2
    rw [IsPlane.p_self hp, mul_one] at b2
    have q1 : p (f x).1 y.1.1 / (p (f x).1 w.1.1 * p y.1 w.1.1) = C₁ * (p x.1 (f' y).1.1 / p x.1 u.1.1) := by
      rw [hC₁, div_mul_div_comm, div_eq_div_iff (mul_pos pf py).ne' (mul_pos (mul_pos (r0' w) py) px).ne']
      refine mul_left_cancel₀ (r0 x).ne' ?_
      linear_combination (r' w * p y.1 w.1.1 * p x.1 u.1.1) * a1 - (r' y * p x.1 (f' y).1.1 * p y.1 w.1.1) * a2
    have q2 : p (f x).1 w'.1.1 / p (f x).1 w.1.1 * (p y.1 w'.1.1 / p y.1 w.1.1) = C₂ * (p x.1 (f' w').1.1 / p x.1 u.1.1) := by
      have : p (f x).1 w'.1.1 / p (f x).1 w.1.1 = r' w' / r' w * (p x.1 (f' w').1.1 / p x.1 u.1.1) := by
        rw [div_mul_div_comm, div_eq_div_iff pf.ne' (mul_pos (r0' w) px).ne']
        refine mul_left_cancel₀ (r0 x).ne' ?_
        linear_combination (r' w * p x.1 u.1.1) * a3 - (r' w' * p x.1 (f' w').1.1) * a2
      rw [this, hC₂]; ring
    rw [q1, q2, v1, v2, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    -- the terms with `|z(x)|²` cancel
    have c : C₁ * p u'.1 (f' y).1.1 = C₂ * p u'.1 (f' w').1.1 := by
      rw [hC₁, hC₂]
      have s1 : r' y * p u'.1 (f' y).1.1 = r u' * p y.1 w'.1.1 := by rw [← b1, h.symm hp y.1 w'.1]
      have w0 := (r0' w).ne'
      field_simp
      rw [s1]
      linear_combination (p y.1 w'.1.1) * b2
    linear_combination (p x.1 u'.1.1 / p x.1 u.1.1) * c
  refine ⟨(1 / 2 : ℝ) • (C₁ • β₁ (f' y) - C₂ • β₁ (f' w')), fun x hx => ?_⟩
  have nu : u ≠ u' := fun k => by
    have : p u'.1 u.1.1 = 0 := (hp.zero_iff _ _).2 inf_le_right
    rw [← k, IsPlane.p_self hp] at this; exact one_ne_zero this
  have k1 := key x hx
  have k2 := key u nu
  rw [lineZ_self hp S₁, map_zero, LinearMap.zero_apply, add_zero] at k2
  rw [map_sub, LinearMap.sub_apply, map_smul, smul_eq_mul]
  linarith

/-- **`Geometry.foot_chains`.** -/
theorem affine : (∀ x, x ≠ h.mate hl u → f x ≠ h.mate hm w) ∧ ∃ (e₀ : lineF B₂ (β₂ w)) (A : lineF B₁ (β₁ u) →ₗ[ℝ] lineF B₂ (β₂ w)),
    (∀ x, x ≠ h.mate hl u → lineZ B₂ β₂ w (f x) = (e₀ + A ⟨lineZ B₁ β₁ u x, lineZ_mem hp S₁ u x⟩ : lineF B₂ (β₂ w)).1) ∧
    ∀ x, x ≠ h.mate hl u → x ≠ u → lineZ B₂ β₂ w (f u) = p u.1 x.1.1 • lineZ B₂ β₂ w (f x) + p u.1 (h.mate hl x).1.1 • lineZ B₂ β₂ w (f (h.mate hl x)) := by
  obtain ⟨ne, pair⟩ := h.affine_pair hp hl hm P uw S₁ S₂
  let F₁ := lineF B₁ (β₁ u)
  let F₂ := lineF B₂ (β₂ w)
  let ι := {x : On l // x ≠ h.mate hl u}
  let v : ι → F₁ := fun x => ⟨lineZ B₁ β₁ u x.1, lineZ_mem hp S₁ u x.1⟩
  let t : ι → F₂ := fun x => ⟨lineZ B₂ β₂ w (f x.1) - lineZ B₂ β₂ w (f u), F₂.sub_mem (lineZ_mem hp S₂ w _) (lineZ_mem hp S₂ w _)⟩
  have sv : Submodule.span ℝ (Set.range v) = ⊤ := h.chart_top hp hl S₁ u (fun x : ι => x.1) fun x hx => ⟨⟨x, hx⟩, rfl⟩
  obtain ⟨A, hA⟩ := exists_linear (v := v) sv (w := t) fun c hc => by
    refine Subtype.ext (h.chart_zero hp hm S₂ (Finsupp.linearCombination ℝ t c).2 fun y hy => ?_)
    obtain ⟨V, hV⟩ := pair y hy
    have e1 : (Finsupp.linearCombination ℝ t c).1 = ∑ x ∈ c.support, c x • (t x).1 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum]; exact F₂.coe_sum _ _
    have e2 : ∑ x ∈ c.support, c x • (v x).1 = 0 := by
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at hc
      have := congrArg Subtype.val hc
      rw [F₁.coe_sum] at this; exact this
    rw [e1, map_sum, LinearMap.sum_apply]
    have e3 : ∀ x ∈ c.support, B₂ (c x • (t x).1) (lineZ B₂ β₂ w y) = B₁ (c x • (v x).1) V := fun x _ => by
      rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply]
      exact congrArg _ (hV x.1 x.2)
    rw [Finset.sum_congr rfl e3, ← LinearMap.sum_apply, ← map_sum, e2, map_zero, LinearMap.zero_apply]
  let e₀ : F₂ := ⟨lineZ B₂ β₂ w (f u), lineZ_mem hp S₂ w _⟩
  have val : ∀ x, x ≠ h.mate hl u → lineZ B₂ β₂ w (f x) = (e₀ + A ⟨lineZ B₁ β₁ u x, lineZ_mem hp S₁ u x⟩ : F₂).1 := fun x hx => by
    have : A ⟨lineZ B₁ β₁ u x, lineZ_mem hp S₁ u x⟩ = t ⟨x, hx⟩ := hA ⟨x, hx⟩
    rw [this]
    exact (add_sub_cancel _ _).symm
  refine ⟨ne, e₀, A, val, fun x hx xu => ?_⟩
  -- the partner of `x`
  have hx' : h.mate hl x ≠ h.mate hl u := fun k => xu (by have := congrArg (h.mate hl) k; rwa [h.mate_mate hp, h.mate_mate hp] at this)
  have z := h.chart_mate hp hl S₁ hx xu
  have px' : 0 < p x.1 (h.mate hl u).1.1 := h.chart_pos hp hl (u := h.mate hl u) (by rw [h.mate_mate hp hl]; exact xu)
  have s1 : p u.1 (h.mate hl x).1.1 = p x.1 (h.mate hl u).1.1 := by rw [h.symm hp, h.p_mate hp hl]
  have s2 : p u.1 x.1.1 = p x.1 u.1.1 := h.symm hp _ _
  have one := h.mate_add hp hl x u
  have ev : (⟨lineZ B₁ β₁ u (h.mate hl x), lineZ_mem hp S₁ u _⟩ : F₁) = -(p x.1 u.1.1 / p x.1 (h.mate hl u).1.1) • ⟨lineZ B₁ β₁ u x, lineZ_mem hp S₁ u x⟩ := Subtype.ext z
  rw [val x hx, val _ hx', ev, map_smul, s1, s2]
  set a := A ⟨lineZ B₁ β₁ u x, lineZ_mem hp S₁ u x⟩
  show e₀.1 = p x.1 u.1.1 • (e₀.1 + a.1) + p x.1 (h.mate hl u).1.1 • (e₀.1 + -(p x.1 u.1.1 / p x.1 (h.mate hl u).1.1) • a.1)
  rw [smul_add, smul_add, smul_smul, mul_neg, mul_div_cancel₀ _ px'.ne']
  have : e₀.1 = (p x.1 u.1.1 + p x.1 (h.mate hl u).1.1) • e₀.1 := by rw [one, one_smul]
  conv_lhs => rw [this]
  module

end affine

end IsPlane

end Ortho

end ChainLaw
