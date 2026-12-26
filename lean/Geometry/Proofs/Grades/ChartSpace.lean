import Geometry.Proofs.Grades.Projectivity
import Geometry.Proofs.Grades.Returns

/-!
# A line without a point as a dense part of a Hilbert space

`Geometry.line_as_space` and `Geometry.partner_as_origin`, in the
words of the lattice, and the equivalences of `Geometry.chain_constant`.
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped ENNReal

namespace ChainLaw

namespace Ortho

namespace IsPlane

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} {g : Point L → L → ℝ} (h : O.IsPlane) (hg : O.IsGrade g)

include h hg

/-- **The chain constant is `h(a, l)⁻²`**, for every point and every line -/
theorem chain_ne_top_iff {l m : L} {a c : Point L} (hl : IsLine l) (al : a.1 ≤ l) (hm : IsLine m) (cm : c.1 ≤ m) : O.chainF g m c ≠ ⊤ ↔ 0 < O.hRow g a l := by
  obtain ⟨p, rfl⟩ := h.line_pole hl
  have al' : h.points.orth a p := al
  obtain ⟨-, -, e⟩ := h.returns_three hg (a := a) (b := h.points.pole a p) hl al (h.partner_eq al').symm
  have e := e m c hm cm
  have n0 : 0 ≤ O.hRow g a (O.perp p.1) := Real.iInf_nonneg fun y => (hg.nonneg _ _).trans (le_max_left _ _)
  constructor
  · intro k
    refine lt_of_le_of_ne n0 fun z => k ?_
    rw [← z, zero_pow two_ne_zero, ENNReal.ofReal_zero] at e
    exact ENNReal.inv_eq_zero.1 e.symm
  · intro k t
    rw [t, ENNReal.inv_top, ENNReal.ofReal_eq_zero] at e
    exact absurd e (not_le.2 (by positivity))

/-- if the chain constant is finite and more than one, the plane is in the middle case, and the constant gives
    the exponent -/
theorem exists_mid {b c : Point L} (hb : h.points.orth b c) (h1 : 1 < O.chainF g (O.perp c.1) b) (h2 : O.chainF g (O.perp c.1) b ≠ ⊤) :
    ∃ e : ℝ, 0 < e ∧ O.chainF g (O.perp c.1) b = ENNReal.ofReal (2 ^ (1 / e)) ∧ (h.grade hg).Mid ∧ (h.grade hg).ex hb = e := by
  have key : ∃ α : ℝ, 0 < α ∧ ∀ {l b : Point L} (hb : h.points.orth b l), ((h.grade hg).kern hb).Bd 2 ((2 : ℝ) ^ (2 / α)) ∧ ((h.grade hg).kern hb).F 2 = (2 : ℝ) ^ (2 / α) := by
    rcases (h.grade hg).cases_F with ⟨-, F⟩ | ⟨α, ⟨k, -⟩, F⟩ | ⟨-, F⟩
    · have := (h.chainF_le hg hb zero_le_one).2 (F hb)
      rw [ENNReal.ofReal_one] at this
      exact absurd h1 (not_lt.2 this)
    · exact ⟨α, k.pos, F⟩
    · exact absurd ⟨_, ENNReal.toReal_nonneg, (h.chainF_le hg hb ENNReal.toReal_nonneg).1 (ENNReal.ofReal_toReal h2).ge⟩ (F hb)
  obtain ⟨α, α0, F⟩ := key
  have gt : (1 : ℝ) < 2 ^ (2 / α) := Real.one_lt_rpow one_lt_two (by positivity)
  have M : (h.grade hg).Mid := ⟨⟨2 ^ (2 / α), by positivity, fun hb => (F hb).1⟩, fun hb => by rw [(F hb).2]; exact gt⟩
  have ex : (h.grade hg).ex hb = α / 2 := by
    unfold PGrade.ex Kern.expo
    rw [(F hb).2, Real.logb_rpow (by norm_num) (by norm_num), inv_div]
  refine ⟨α / 2, by positivity, ?_, M, ex⟩
  have K0 : (0 : ℝ) < 2 ^ (2 / α) := by positivity
  rw [show 1 / (α / 2) = 2 / α by field_simp]
  refine le_antisymm ((h.chainF_le hg hb K0.le).2 (F hb).1) ?_
  by_contra lt
  push Not at lt
  have e := ENNReal.ofReal_toReal h2
  have b' := (h.chainF_le hg hb (ENNReal.toReal_nonneg (a := O.chainF g (O.perp c.1) b))).1 e.ge
  have := Kern.F_le ENNReal.toReal_nonneg b'
  rw [(F hb).2] at this
  have := ENNReal.ofReal_le_ofReal this
  rw [e] at this
  exact absurd lt (not_lt.2 this)

/-- **`Geometry.partner_as_origin`.**  If the chain constant is finite and more than one, the points of a line
    other than `b` form a dense part of a real Hilbert space with origin the partner `a` of `b`; the distance is
    a power of the kernel, the partner map is `x ↦ -x/|x|²`, and `g(x, a)^2e = 1/(1 + |x|²)`. -/
theorem chart_space {l : L} {a b : Point L} (hl : IsLine l) (bl : b.1 ≤ l) (ha : a.1 = l ⊓ O.perp b.1) (h1 : 1 < O.chainF g l b) (h2 : O.chainF g l b ≠ ⊤) :
    ∃ e : ℝ, 0 < e ∧ O.chainF g l b = ENNReal.ofReal (2 ^ (1 / e)) ∧
      ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E) (ι : {x : Point L // x.1 ≤ l ∧ x ≠ b} → E), DenseRange ι ∧
        (∀ x y, ‖ι x - ι y‖ = O.qK g b x.1 y.1 ^ e) ∧ (∀ x, ι x = 0 ↔ x.1 = a) ∧
        (∀ x y, x.1 ≠ a → y.1.1 = l ⊓ O.perp x.1.1 → ι y = -(1 / ‖ι x‖ ^ 2) • ι x) ∧ ∀ x, g x.1 a.1 ^ (2 * e) * (1 + ‖ι x‖ ^ 2) = 1 := by
  obtain ⟨c, rfl⟩ := h.line_pole hl
  have hb : h.points.orth b c := bl
  have ea : a = h.points.pole b c := Subtype.ext (by rw [ha, h.partner_eq hb])
  have hac : h.points.orth a c := by rw [ea]; exact PointPlane.partner_on hb
  have hab : h.points.orth a b := by rw [ea]; exact PointPlane.partner_orth hb
  obtain ⟨e, e0, eF, M, ex⟩ := h.exists_mid hg hb h1 h2
  obtain ⟨E, i1, i2, i3, ι, dense, iso, zero, inv, val⟩ := M.chart hac hb hab
  refine ⟨e, e0, eF, E, i1, i2, i3, ι, dense, fun x y => ?_, zero, fun x y xa hy => ?_, fun x => ?_⟩
  · rw [iso x y, h.qK_eq hg hb x.2.1 y.2.1]
    show _ ^ (h.grade hg).ex hb = _
    rw [ex]
  · refine inv x y xa (Subtype.ext ?_)
    rw [hy, h.partner_eq x.2.1]
  · have := val x
    rw [ex] at this
    exact this

omit hg in
/-- a composition of perspectivities on the points is one in the lattice -/
theorem projectivity {l m : Point L} {f : Point L → Point L} (T : h.points.IsProj l m f) :
    ∃ F, IsProjectivity (O.perp l.1) (O.perp m.1) F ∧ ∀ x : Point L, h.points.orth x l → F x.1 = (f x).1 := by
  have line : ∀ c : Point L, IsLine (O.perp c.1) := fun c => by
    obtain ⟨x, hx, -, -⟩ := h.points.third c c c
    exact ⟨x, h.points.pole x c, (PointPlane.partner_ne hx).symm, by rw [h.sup_pt (PointPlane.partner_ne hx).symm, PointPlane.pole_line hx (PointPlane.partner_on hx) (PointPlane.partner_ne hx).symm]⟩
  induction T with
  | @persp l m c hl hm =>
    refine ⟨_, .persp c (line l) (line m) hl hm, fun x hx => ?_⟩
    have xc : x ≠ c := PointPlane.ne_of_not hl hx
    show (x.1 ⊔ c.1) ⊓ O.perp m.1 = (h.points.pole (h.points.pole x c) m).1
    rw [h.sup_pt xc, h.inf_ln (PointPlane.pole_ne hm xc)]
  | comp T T' i i' =>
    obtain ⟨F, hF, eF⟩ := i
    obtain ⟨F', hF', eF'⟩ := i'
    exact ⟨_, .comp hF hF', fun x hx => by rw [eF x hx, eF' _ (T.on hx)]⟩

/-- **`Geometry.line_as_space`.**  If the chain constant is finite and more than one, the points of a line other
    than `b` form a dense additive subgroup of a real Hilbert space, with any of them as origin; the
    translations by these points are restrictions of projectivities that fix `b`, and the similarities extend.
    -/
theorem chart_group {l : L} {b : Point L} (hl : IsLine l) (bl : b.1 ≤ l) (o : {x : Point L // x.1 ≤ l ∧ x ≠ b}) (h1 : 1 < O.chainF g l b) (h2 : O.chainF g l b ≠ ⊤) :
    ∃ e : ℝ, 0 < e ∧ O.chainF g l b = ENNReal.ofReal (2 ^ (1 / e)) ∧
      ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E) (ι : {x : Point L // x.1 ≤ l ∧ x ≠ b} → E), DenseRange ι ∧
        (∀ x y, ‖ι x - ι y‖ = O.qK g b x.1 y.1 ^ e) ∧ ι o = 0 ∧ ((∀ x y, ∃ z, ι z = ι x + ι y) ∧ ∀ x, ∃ z, ι z = -ι x) ∧
        (∀ k, ∃ T, IsProjectivity l l T ∧ T b.1 = b.1 ∧ ∀ x, ∃ y, y.1.1 = T x.1.1 ∧ ι y = ι x + ι k) ∧
        ∀ (σ : {x : Point L // x.1 ≤ l ∧ x ≠ b} ≃ {x : Point L // x.1 ≤ l ∧ x ≠ b}) (r : ℝ), 0 < r → (∀ x y, O.qK g b (σ x).1 (σ y).1 = r * O.qK g b x.1 y.1) →
          ∃ (κ : ℝ) (A : E →ₗᵢ[ℝ] E) (c : E), 0 < κ ∧ (∀ x, ι (σ x) = κ • A (ι x) + c) ∧ ∀ F : E → E, Continuous F → (∀ x, F (ι x) = ι (σ x)) → ∀ z, F z = κ • A z + c := by
  obtain ⟨c, rfl⟩ := h.line_pole hl
  have hb : h.points.orth b c := bl
  obtain ⟨e, e0, eF, M, ex⟩ := h.exists_mid hg hb h1 h2
  obtain ⟨E, i1, i2, i3, ι₀, dense₀, iso₀, -, -, -⟩ := M.chart (PointPlane.partner_on hb) hb (PointPlane.partner_orth hb)
  -- the origin is moved to `o`
  let ι : (h.grade hg).Chart c b → E := fun x => ι₀ x - ι₀ o
  have sub : ∀ x y, ι x - ι y = ι₀ x - ι₀ y := fun x y => sub_sub_sub_cancel_right _ _ _
  have sur : Function.Surjective fun z : E => z - ι₀ o := fun y => ⟨y + ι₀ o, add_sub_cancel_right _ _⟩
  have dense : DenseRange ι := sur.denseRange.comp dense₀ (continuous_id.sub continuous_const)
  have q : ∀ x y, ‖ι x - ι y‖ = O.qK g b x.1 y.1 ^ e := fun x y => by
    rw [sub, iso₀ x y, h.qK_eq hg hb x.2.1 y.2.1]
    show _ ^ (h.grade hg).ex hb = _
    rw [ex]
  have q0 : ∀ x y : (h.grade hg).Chart c b, 0 ≤ O.qK g b x.1 y.1 := fun x y => by rw [h.qK_eq hg hb x.2.1 y.2.1]; exact PGrade.q_nonneg _ _ _ _
  obtain ⟨group, trans⟩ := M.translation hb (ι := ι) (fun x y => by rw [sub]; exact iso₀ x y) dense (o := o) (sub_self _)
  refine ⟨e, e0, eF, E, i1, i2, i3, ι, dense, q, sub_self _, group, fun k => ?_, fun σ r r0 hσ => ?_⟩
  · obtain ⟨τ, hτ, τb, val⟩ := trans k
    obtain ⟨T, hT, eT⟩ := h.projectivity hτ
    refine ⟨T, hT, by rw [eT b hb, τb], fun x => ?_⟩
    obtain ⟨y, hy, e⟩ := val x
    exact ⟨y, by rw [eT x.1 x.2.1, hy], e⟩
  · have κ0 : 0 < r ^ e := Real.rpow_pos_of_pos r0 e
    obtain ⟨A, c, h1, h2⟩ := similarity_extends dense σ κ0 fun x y =>
      ((q (σ x) (σ y)).trans (congrArg (fun z : ℝ => z ^ e) (hσ x y))).trans ((Real.mul_rpow r0.le (q0 x y)).trans (congrArg (r ^ e * ·) (q x y).symm))
    exact ⟨r ^ e, A, c, κ0, h1, h2⟩

end IsPlane

end Ortho

end ChainLaw
