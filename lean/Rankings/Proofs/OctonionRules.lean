import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Subadditive
import Rankings.Proofs.ByValue
import Shared.Plane.OctPlane

/-!
# The octonion plane satisfies the rules

`Rankings.octonion_plane`: on the points of the octonion plane, with orthogonality as exclusion, the ranking by
the products of the numbers `tr(x ∘ y)` satisfies the six rules.  So `Rankings.three_states` cannot leave the
octonion plane out, and condition (X3) is needed for `Rankings.hilbert_space`.
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped InnerProductSpace

namespace ChainLaw

/-- the exclusion of a table -/
def Table.excl {X : Type u} (T : Table X) : Excl X where
  perp x y := T.p x y = 0
  symm k := T.symm0 k
  irrefl x k := by rw [T.self] at k; exact one_ne_zero k

namespace Table

variable {X : Type u} {T : Table X} (sym : ∀ x y, T.p x y = T.p y x)

include sym

/-- **implied states and the numbers of a table** -/
theorem implied_mul {x z y : X} (h : T.excl.Implied x z y) : T.p z y * T.p x z = T.p x y := by
  rcases h with rfl | ⟨zx, w, ⟨wz, xw, hw⟩, yw⟩
  · rw [T.self, mul_one]
  · have wz : T.p w z = 0 := wz
    have xw : T.p x w ≠ 0 := xw
    have yw : T.p y w = 0 := yw
    -- `w` is what the no to `z` leaves of `x`
    have e : w = T.lv z x := by
      by_contra ne
      set l := T.lv z x with hl
      have lz : T.p l z = 0 := T.lv_perp zx.symm
      have ml : T.p (T.lv l w) l = 0 := T.lv_perp ne
      have mz : T.p (T.lv l w) z = 0 := T.symm0 (T.perp_lv ne (T.symm0 lz) wz |> T.symm0)
      have xm : T.p x (T.lv l w) = 0 := by rw [T.single zx.symm mz, ← hl, T.symm0 ml, mul_zero]
      have wm : T.p w (T.lv l w) = 0 := (hw _ mz).2 xm
      rw [T.p_lv ne] at wm
      exact absurd (T.lt_one ne) (by linarith)
    have pw : T.p x w = 1 - T.p x z := by rw [e]; exact T.p_lv zx.symm
    by_cases xw' : x = w
    · -- then `x` excludes `z` and `y`
      rw [xw', wz, mul_zero, T.symm0 yw]
    · have l : T.lv w x = z := T.lv_line (T.symm0 wz) (by linarith) xw'
      rw [T.single xw' yw, l, pw]; ring

omit sym in
/-- on a line two alternatives have the sum one -/
theorem alternatives {a b y y' : X} (ab : T.p a b = 0) (hy : y ∈ T.excl.Line a b) (hy' : y' ∈ T.excl.Line a b) (yy : T.p y y' = 0) {z : X}
    (hz : z ∈ T.excl.Line a b) : T.p z y + T.p z y' = 1 := by
  have on : ∀ {z}, z ∈ T.excl.Line a b → T.p z a + T.p z b = 1 := fun hz => (T.line_iff ab _).2 hz
  obtain ⟨v, yv, h1, h2⟩ := T.opp ab (on hy)
  have : T.p y' y + T.p y' v = 1 := (h2 y').2 (on hy')
  rw [T.symm0 yy, zero_add] at this
  rw [T.eq_of_one this]
  exact (h2 z).2 (on hz)

/-- **the six rules for the products of the numbers of a symmetric table**, if there are states near to every state -/
theorem rules (two : ∀ a, ∃ b, T.p a b = 0) (near : ∀ x, ∀ μ < 1, ∃ y, y ≠ x ∧ T.p x y ≠ 0 ∧ μ < T.p x y) (a : X) :
    let R : T.excl.Ranking a := Excl.Ranking.byProd T.p
    R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6 := by
  have W : Excl.Wts T.excl T.p := ⟨T.self, sym, fun h => lt_of_le_of_ne (T.nonneg _ _) (Ne.symm h), fun ne _ => T.lt_one ne, near⟩
  have half : Excl.Half T.excl T.p a := by
    obtain ⟨b, ab⟩ := two a
    have ba : b ≠ a := (T.ne_of_zero ab).symm
    have ha : a ∈ T.excl.Line a b := fun t h _ => h
    -- a state with probability at most one half
    obtain ⟨v, v1, v2, v3⟩ := T.third ab
    have hv : v ∈ T.excl.Line a b := (T.line_iff ab v).1 v1
    obtain ⟨u, au, u2⟩ : ∃ u, T.p a u ≠ 0 ∧ T.p a u ≤ 1 / 2 := by
      by_cases k : T.p a v ≤ 1 / 2
      · exact ⟨v, by rw [sym]; exact v2, k⟩
      · obtain ⟨v', vv, h1, h2⟩ := T.opp ab v1
        have s : T.p a v + T.p a v' = 1 := (h2 a).2 (by rw [T.self, ab, add_zero])
        refine ⟨v', fun z => ?_, by linarith⟩
        rw [z, add_zero] at s
        have := T.eq_of_one s
        rw [← this, ab] at v3; exact v3 rfl
    refine ⟨b, u, ba, au, fun y y' hy hy' yy _ _ _ => ?_⟩
    have s := alternatives ab hy hy' yy ha
    by_contra k
    push Not at k
    linarith [k.1, k.2]
  exact ⟨Excl.Ranking.byVal_total _, W.r1 (implied_mul sym), W.r2, W.r3, W.r4, W.r5, W.r6 half⟩

omit sym in
/-- (X1), (X2) and three states that exclude one another -/
theorem excl_rich3 (three : T.Three) : T.excl.Rich3 where
  conn x y := by
    obtain ⟨w, h1, h2⟩ := T.link x y
    exact ⟨(Excl.Seq.step (E := T.excl) fun k => h1 (T.symm0 k)).app (Excl.Seq.step h2)⟩
  leaves {x z} xz := by
    have lt := T.lt_one xz
    refine ⟨T.lv z x, T.lv_perp xz, fun k => ?_, fun y hy => ?_⟩
    · have k : T.p x (T.lv z x) = 0 := k
      rw [T.p_lv xz] at k; linarith
    · show T.p (T.lv z x) y = 0 ↔ T.p x y = 0
      rw [T.single xz hy, mul_eq_zero, or_iff_right (by linarith)]
  three := three

end Table

namespace Pt

/-- the point `(k, l, 0)` -/
def cs (k l : ℝ) (h : k ^ 2 + l ^ 2 = 1) : Pt where
  d0 := k ^ 2
  d1 := l ^ 2
  d2 := 0
  a := (k * l) • Oct.num.one
  b := 0
  c := 0
  h0 := by
    rw [norm_smul, Oct.num.norm_one, norm_zero, Real.norm_eq_abs, mul_one, sq_abs]
    have : l ^ 2 = 1 - k ^ 2 := by linarith
    rw [mul_pow, this]; ring
  h1 := by
    rw [norm_smul, Oct.num.norm_one, norm_zero, Real.norm_eq_abs, mul_one, sq_abs]
    have : k ^ 2 = 1 - l ^ 2 := by linarith
    rw [mul_pow, this]; ring
  h2 := by rw [norm_zero]; norm_num
  ha := by simp
  hb := by simp
  hc := by simp
  tr := by rw [add_zero]; exact h

theorem cs_o (k l : ℝ) (h : k ^ 2 + l ^ 2 = 1) : o.p (cs k l h) = k ^ 2 := by rw [p_comm, p_o]; rfl

/-- **every point has points near to it** -/
theorem near (x : Pt) {μ : ℝ} (hμ : μ < 1) : ∃ y, y ≠ x ∧ x.p y ≠ 0 ∧ μ < x.p y := by
  obtain ⟨φ, ψ, S, hx⟩ := homogeneous x
  set r := max μ 0 with hr
  have r0 : 0 ≤ r := le_max_right _ _
  have r1 : r < 1 := max_lt hμ one_pos
  set q := (1 + r) / 2 with hq
  have q0 : 0 < q := by linarith
  have q1 : q < 1 := by linarith
  have h : (√q) ^ 2 + (√(1 - q)) ^ 2 = 1 := by rw [Real.sq_sqrt q0.le, Real.sq_sqrt (by linarith)]; ring
  have val : x.p (ψ (cs _ _ h)) = q := by
    rw [← S.1, hx, S.2.2, cs_o, Real.sq_sqrt q0.le]
  refine ⟨ψ (cs _ _ h), fun k => ?_, by rw [val]; exact q0.ne', ?_⟩
  · rw [k, p_self] at val; linarith
  · rw [val]
    have : μ ≤ r := le_max_left _ _
    linarith

end Pt

namespace OP2

/-- **The octonion plane satisfies the six rules** (`Rankings.octonion_plane`): on its points, with `tr(x ∘ y) = 0` as
    exclusion, (X1) and (X2) hold, there are three states that exclude one another but not four, and at every
    point `a` the ranking by the products of the numbers `tr(x ∘ y)` satisfies (R1)–(R6). -/
theorem rules (a : OP2) : table.excl.Rich3 ∧ ¬ table.excl.Rich ∧
    let R : table.excl.Ranking a := Excl.Ranking.byProd table.p
    R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6 := by
  have sym : ∀ x y, table.p x y = table.p y x := fun x y => Pt.p_comm _ _
  refine ⟨Table.excl_rich3 three, fun h => ?_, Table.rules sym (fun a => ?_) (fun x μ hμ => ?_) a⟩
  · obtain ⟨p, q, r, s, pq, pr, ps, qr, qs, rs⟩ := h.four
    have : r = s := rank3 pq (table.symm0 pr) (table.symm0 qr) (table.symm0 ps) (table.symm0 qs)
    rw [this] at rs
    exact table.excl.irrefl s rs
  · obtain ⟨b, c, d, bc, bd, cd⟩ := three
    by_cases k : a = b
    · exact ⟨c, by rw [k]; exact bc⟩
    · exact ⟨table.lv a b, table.symm0 (table.lv_perp (Ne.symm k))⟩
  · obtain ⟨y, h1, h2, h3⟩ := Pt.near (Pt.equivOP2.symm x) hμ
    refine ⟨Pt.equivOP2 y, fun k => h1 (by rw [← k, Equiv.symm_apply_apply]), ?_, ?_⟩
    · show (Pt.equivOP2.symm x).p (Pt.equivOP2.symm (Pt.equivOP2 y)) ≠ 0
      rw [Equiv.symm_apply_apply]; exact h2
    · show μ < (Pt.equivOP2.symm x).p (Pt.equivOP2.symm (Pt.equivOP2 y))
      rw [Equiv.symm_apply_apply]; exact h3

end OP2

end ChainLaw
