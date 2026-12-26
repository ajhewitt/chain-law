import Shared.Plane.PlaneTable
import Shared.Table.OctonionTable

/-!
# The octonion plane

The points of `𝕆P²` are the idempotents of trace one of `H₃(𝕆)`.  With the standard transition
probability `tr(x ∘ y)` they form a table of rank three, so they are the points of an orthocomplemented
projective plane.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw

namespace Pt

theorem toOP2_inj : Function.Injective toOP2 := fun x y h => by
  have : x.p y = 1 := by rw [← toOP2_p, h, toOP2_p, p_self]
  exact eq_of_one this

/-- the points by their entries -/
def equivOP2 : Pt ≃ OP2 := Equiv.ofBijective toOP2 ⟨toOP2_inj, toOP2_surj⟩

/-- Two points that exclude one another leave room for only one more. -/
theorem rank3 : table.Rank3 := by
  intro a b c d ab ca cb da db
  have ab : a.p b = 0 := ab
  have ca : c.p a = 0 := ca
  have cb : c.p b = 0 := cb
  have da : d.p a = 0 := da
  have db : d.p b = 0 := db
  obtain ⟨φ, ψ, S, hz⟩ := homogeneous a
  have pp : ∀ x y, (φ x).p (φ y) = x.p y := S.1
  -- for the points orthogonal to `(1, 0, 0)`
  have key : ∀ {b c : Pt}, b.d0 = 0 → c.d0 = 0 → c.p b = 0 → c.d1 = b.d2 ∧ c.d2 = b.d1 ∧ c.b = -b.b ∧
      c.a = 0 ∧ c.c = 0 := by
    intro b c hb hc h
    have za : ∀ {x : Pt}, x.d0 = 0 → x.a = 0 ∧ x.c = 0 := by
      intro x h
      have h1 := x.sq.1
      have h2 := x.sq.2.2
      rw [h, zero_mul] at h1 h2
      exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1),
        norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)⟩
    have h1 := (za hb).1
    have h2 := (za hb).2
    have h3 := (za hc).1
    have h4 := (za hc).2
    have e : c.p b = c.d1 * b.d1 + c.d2 * b.d2 + 2 * ⟪c.b, b.b⟫_ℝ := by
      unfold Pt.p
      rw [hb, h1, h2, inner_zero_right, inner_zero_right]; ring
    have tb : b.d1 + b.d2 = 1 := by have := b.tr; rw [hb] at this; linarith
    have tc : c.d1 + c.d2 = 1 := by have := c.tr; rw [hc] at this; linarith
    have sb := b.sq.2.1
    have sc := c.sq.2.1
    have ex : ‖c.b + b.b‖ ^ 2 = ‖c.b‖ ^ 2 + 2 * ⟪c.b, b.b⟫_ℝ + ‖b.b‖ ^ 2 := norm_add_sq_real _ _
    have sum : (c.d1 - b.d2) ^ 2 + ‖c.b + b.b‖ ^ 2 = 0 := by
      rw [ex, sb, sc]
      rw [e] at h
      have e1 : b.d2 = 1 - b.d1 := by linarith
      have e2 : c.d2 = 1 - c.d1 := by linarith
      rw [e1, e2] at h ⊢
      linear_combination h
    have q1 : (c.d1 - b.d2) ^ 2 = 0 := by nlinarith [sq_nonneg (c.d1 - b.d2), sq_nonneg ‖c.b + b.b‖]
    have q2 : ‖c.b + b.b‖ ^ 2 = 0 := by nlinarith [sq_nonneg (c.d1 - b.d2), sq_nonneg ‖c.b + b.b‖]
    have q3 := (pow_eq_zero_iff two_ne_zero).1 q1
    have q4 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 q2)
    exact ⟨by linarith, by linarith, eq_neg_of_add_eq_zero_left q4, h3, h4⟩
  have z : ∀ {x : Pt}, x.p a = 0 → (φ x).d0 = 0 := by
    intro x h
    rw [← pp, hz, p_o] at h; exact h
  have b0 := z (by rw [p_comm]; exact ab)
  have c1 := key b0 (z ca) (by rw [pp]; exact cb)
  have d1 := key b0 (z da) (by rw [pp]; exact db)
  have e : φ c = φ d := Pt.ext' ((z ca).trans (z da).symm) (c1.1.trans d1.1.symm)
    (c1.2.1.trans d1.2.1.symm) (c1.2.2.2.1.trans d1.2.2.2.1.symm) (c1.2.2.1.trans d1.2.2.1.symm)
    (c1.2.2.2.2.trans d1.2.2.2.2.symm)
  refine eq_of_one ?_
  rw [← pp, e, p_self]

theorem three : table.Three := by
  have e : ∀ x : Pt, x.p o = x.d0 := p_o
  have h1 : o.p o1 = 0 := by rw [p_comm, e]; rfl
  have h2 : o.p (swap o1) = 0 := by rw [p_comm, e]; rfl
  have h3 : o1.p (swap o1) = 0 := by
    have s0 : o1.d0 = 0 := rfl
    have s1 : (swap o1).d1 = 0 := rfl
    have s2 : o1.d2 = 0 := rfl
    have a : o1.a = 0 := rfl
    have b : o1.b = 0 := rfl
    have c : o1.c = 0 := rfl
    unfold p
    rw [s0, s1, s2, a, b, c, inner_zero_left, inner_zero_left, inner_zero_left]; ring
  exact ⟨o, o1, swap o1, h1, h2, h3⟩

end Pt

/-- a table on another set with the same numbers -/
def Table.transport {X Y : Type*} (T : Table X) (e : X ≃ Y) : Table Y where
  p x y := T.p (e.symm x) (e.symm y)
  nonneg _ _ := T.nonneg _ _
  le_one _ _ := T.le_one _ _
  self _ := T.self _
  eq_of_one h := e.symm.injective (T.eq_of_one h)
  symm0 h := T.symm0 h
  lv b x := e (T.lv (e.symm b) (e.symm x))
  lv_self b := by rw [T.lv_self, e.apply_symm_apply]
  lv_perp h := by rw [e.symm_apply_apply]; exact T.lv_perp (e.symm.injective.ne h)
  p_lv h := by rw [e.symm_apply_apply]; exact T.p_lv (e.symm.injective.ne h)
  single h k := by rw [e.symm_apply_apply]; exact T.single (e.symm.injective.ne h) k
  own := e T.own
  reach x := by
    have := T.reach (e.symm x)
    have k : ∀ {a b : X}, Relation.ReflTransGen (fun x y => T.p x y ≠ 0) a b →
        Relation.ReflTransGen (fun x y => T.p (e.symm x) (e.symm y) ≠ 0) (e a) (e b) := by
      intro a b h
      induction h with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail (by rwa [e.symm_apply_apply, e.symm_apply_apply])
    have := k this
    rwa [e.apply_symm_apply] at this

namespace OP2

/-- the table of the points of `𝕆P²`, with `p(x, y) = tr(x ∘ y)` -/
def table : Table OP2 := Pt.table.transport Pt.equivOP2

theorem table_p (x y : OP2) : table.p x y = x.p y := by
  show (Pt.equivOP2.symm x).p (Pt.equivOP2.symm y) = x.p y
  rw [← Pt.toOP2_p]
  have e : ∀ x, (Pt.equivOP2.symm x).toOP2 = x := Pt.equivOP2.apply_symm_apply
  rw [e, e]

theorem three : table.Three := by
  obtain ⟨a, b, c, h1, h2, h3⟩ := Pt.three
  refine ⟨Pt.equivOP2 a, Pt.equivOP2 b, Pt.equivOP2 c, ?_, ?_, ?_⟩ <;>
    show Pt.table.p _ _ = 0 <;> rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem rank3 : table.Rank3 := fun h1 h2 h3 h4 h5 =>
  Pt.equivOP2.symm.injective (Pt.rank3 h1 h2 h3 h4 h5)

/-- **The octonion plane**: its points are the idempotents `x` of trace one of `H₃(𝕆)`, and `x` and
    `y` are orthogonal if `tr(x ∘ y) = 0`. -/
def plane : PointPlane OP2 := table.plane three rank3

theorem plane_orth (x y : OP2) : plane.orth x y ↔ x.p y = 0 := by
  rw [← table_p]; exact Iff.rfl

/-- The standard transition probability of the octonion plane: `tr(x ∘ y)` at a point `y`, and
    `1 - tr(x ∘ y)` at the line `1 - y`. -/
def std : Point plane.Lat → plane.Lat → ℝ := plane.prob table

theorem std_transition : plane.lat.IsTransition std :=
  PointPlane.prob_transition fun _ _ => Iff.rfl

end OP2

end ChainLaw
