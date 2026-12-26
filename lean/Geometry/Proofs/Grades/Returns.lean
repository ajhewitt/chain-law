import Geometry.Proofs.Planes.Translations
import Shared.Grade.PlaneCases

/-!
# Returns and the chain constant

`Geometry.larger_return`: the
infimum of the returns from a point on a line, the squares of `h` and of `m`, and the reciprocal of the
chain constant `F(2)` are one number.
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped ENNReal

namespace ChainLaw

namespace Ortho

variable {L : Type u} [Lattice L] [BoundedOrder L] (O : Ortho L) (g : Point L → L → ℝ)

/-- **The return** from `a` through `y` -/
def ret (_ : Ortho L) (g : Point L → L → ℝ) (a y : Point L) : ℝ := g a y.1 * g y a.1

/-- the infimum of `max{R_a(y), R_a(y')}` over the points `y` of `l` with their partners `y' = l ∧ y^⊥` -/
def returns (a : Point L) (l : L) : ℝ :=
  ⨅ y : {y : Point L × Point L // y.1.1 ≤ l ∧ y.2.1 = l ⊓ O.perp y.1.1}, max (O.ret g a y.1.1) (O.ret g a y.1.2)

/-- `d(x, y) = g(x, y^⊥)` -/
def dist' (x y : Point L) : ℝ := g x (O.perp y.1)

/-- the kernel `q_b(x, y) = d(x, y)/(d(x, b) d(b, y))` of a chart -/
def qK (b x y : Point L) : ℝ := O.dist' g x y / (O.dist' g x b * O.dist' g b y)

/-- **The chain constant** `F(2)`, the supremum of `q_b(x, y)/max{q_b(x, z), q_b(z, y)}` over the points
    `x ≠ y` and `z` of `l` other than `b` -/
def chainF (l : L) (b : Point L) : ℝ≥0∞ :=
  ⨆ (x : Point L) (z : Point L) (y : Point L) (_ : (x.1 ≤ l ∧ x ≠ b) ∧ (z.1 ≤ l ∧ z ≠ b) ∧ (y.1 ≤ l ∧ y ≠ b) ∧ x ≠ y),
    ENNReal.ofReal (O.qK g b x y / max (O.qK g b x z) (O.qK g b z y))

namespace IsPlane

variable {O} {g} (h : O.IsPlane) (hg : O.IsGrade g)

include h hg

/-- On a line, `g(x, y^⊥)` is the reading of the partner of `y` -/
theorem dist_eq {x y c : Point L} (hx : x.1 ≤ O.perp c.1) (hy : y.1 ≤ O.perp c.1) :
    O.dist' g x y = (h.grade hg).D c x y := by
  show g x (O.perp y.1) = g x (h.points.pole y c).1
  by_cases xy : x = y
  · subst xy
    rw [(hg.zero_iff x _).2 (by rw [O.invol])]
    exact ((hg.zero_iff x _).2 (h.points.symm (PointPlane.partner_orth (G := h.points) hy))).symm
  · have f : h.points.foot y x = h.points.pole y c := by
      refine (h.points.persp_unique (h.points.irrefl y) xy (PointPlane.partner_orth (G := h.points) hy) ?_).symm
      rw [h.points.pole_line hx hy xy]
      exact PointPlane.partner_on (G := h.points) hy
    refine (hg.foot h.modular (x := x) (y := h.points.pole y c) (P := O.perp y.1)
      (fun k => xy (point_le (by rwa [O.invol] at k))) (by rw [← f]; exact h.foot_points xy)).symm

theorem qK_eq {b x y c : Point L} (hb : h.points.orth b c) (hx : h.points.orth x c) (hy : h.points.orth y c) :
    O.qK g b x y = (h.grade hg).q c b x y := by
  unfold Ortho.qK PGrade.q
  rw [h.dist_eq hg hx hy, h.dist_eq hg hx hb, h.dist_eq hg hb hy]

/-- a bound for the chain constant is a bound for chains of two steps -/
theorem chainF_le {b c : Point L} (hb : h.points.orth b c) {K : ℝ} (hK : 0 ≤ K) :
    O.chainF g (O.perp c.1) b ≤ ENNReal.ofReal K ↔ ((h.grade hg).kern hb).Bd 2 K := by
  unfold Ortho.chainF
  simp only [iSup_le_iff]
  constructor
  · intro k x M hM
    have h0 : ((h.grade hg).kern hb).q (x 0) (x 1) ≤ M := hM 0 (by norm_num)
    have h1 : ((h.grade hg).kern hb).q (x 1) (x 2) ≤ M := hM 1 (by norm_num)
    have M0 : 0 ≤ M := (((h.grade hg).kern hb).nonneg _ _).trans h0
    by_cases ne : x 0 = x 2
    · rw [ne, (((h.grade hg).kern hb).zero _ _).2 rfl]; positivity
    have := k (x 0).1 (x 1).1 (x 2).1 ⟨⟨(x 0).2.1, (x 0).2.2⟩, ⟨(x 1).2.1, (x 1).2.2⟩, ⟨(x 2).2.1, (x 2).2.2⟩,
      fun e => ne (Subtype.ext e)⟩
    rw [ENNReal.ofReal_le_ofReal_iff hK, h.qK_eq hg hb (x 0).2.1 (x 2).2.1, h.qK_eq hg hb (x 0).2.1 (x 1).2.1,
      h.qK_eq hg hb (x 1).2.1 (x 2).2.1] at this
    have pos : 0 < max ((h.grade hg).q c b (x 0).1 (x 1).1) ((h.grade hg).q c b (x 1).1 (x 2).1) := by
      by_cases e : x 0 = x 1
      · refine lt_max_of_lt_right (PGrade.q_pos hb (x 1).2.1 (x 2).2.1 (x 1).2.2 (x 2).2.2 fun k => ne ?_)
        rw [e]; exact Subtype.ext k
      · exact lt_max_of_lt_left (PGrade.q_pos hb (x 0).2.1 (x 1).2.1 (x 0).2.2 (x 1).2.2 fun k => e (Subtype.ext k))
    rw [div_le_iff₀ pos] at this
    exact this.trans (mul_le_mul_of_nonneg_left (max_le h0 h1) hK)
  · intro k x z y ⟨⟨hx, xb⟩, ⟨hz, zb⟩, ⟨hy, yb⟩, xy⟩
    rw [ENNReal.ofReal_le_ofReal_iff hK, h.qK_eq hg hb hx hy, h.qK_eq hg hb hx hz, h.qK_eq hg hb hz hy]
    have m0 : 0 ≤ max ((h.grade hg).q c b x z) ((h.grade hg).q c b z y) := (PGrade.q_nonneg _ _ _ _).trans (le_max_left _ _)
    refine div_le_of_le_mul₀ m0 hK ?_
    let s : ℕ → (h.grade hg).Chart c b := fun n => if n = 0 then ⟨x, hx, xb⟩ else if n = 1 then ⟨z, hz, zb⟩ else ⟨y, hy, yb⟩
    exact k s _ fun i hi => by
      interval_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _

/-- the infimum of the returns -/
theorem returns_eq {a c : Point L} (ha : h.points.orth a c) {v : ℝ}
    (h1 : ∀ y, h.points.orth y c → v ≤ max (O.ret g a y) (O.ret g a (h.points.pole y c)))
    (h2 : ∀ ε > 0, ∃ y, h.points.orth y c ∧ max (O.ret g a y) (O.ret g a (h.points.pole y c)) < v + ε) :
    O.returns g a (O.perp c.1) = v := by
  have : Nonempty {y : Point L × Point L // y.1.1 ≤ O.perp c.1 ∧ y.2.1 = O.perp c.1 ⊓ O.perp y.1.1} :=
    ⟨⟨(a, h.points.pole a c), ha, (h.partner_eq ha).symm⟩⟩
  refine inf_eq_of (fun y => ?_) fun ε hε => ?_
  · obtain ⟨⟨y, y'⟩, hy, e⟩ := y
    have e' : y' = h.points.pole y c := Subtype.ext (by rw [← h.partner_eq hy]; exact e)
    subst e'; exact h1 y hy
  · obtain ⟨y, hy, lt⟩ := h2 ε hε
    exact ⟨⟨(y, h.points.pole y c), hy, (h.partner_eq hy).symm⟩, lt⟩

/-- **Proposition (three equal numbers)**: for a point `a` of a line `l`, and `b` its partner on `l`, the infimum of
    the returns is `h(a, l)² = m(a, b)² = 1/F(2)`, where `F(2)` may be infinite and is taken in any chart. -/
theorem returns_three {a b : Point L} {l : L} (hl : IsLine l) (al : a.1 ≤ l) (hb : b.1 = l ⊓ O.perp a.1) :
    O.returns g a l = O.hRow g a l ^ 2 ∧ O.hRow g a l ^ 2 = O.mPair g a b ^ 2 ∧
      ∀ (m : L) (c : Point L), IsLine m → c.1 ≤ m → ENNReal.ofReal (O.hRow g a l ^ 2) = (O.chainF g m c)⁻¹ := by
  obtain ⟨c, rfl⟩ := h.line_pole hl
  have al : h.points.orth a c := al
  have eb : b = h.points.pole a c := Subtype.ext (by rw [hb, h.partner_eq al])
  have ab : a.1 ≤ O.perp b.1 := by rw [eb]; exact h.points.symm (PointPlane.partner_orth (G := h.points) al)
  have mem : ∀ x, 0 ≤ g x a.1 := fun x => hg.nonneg _ _
  -- the square of a maximum
  have sq : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → max (s * s) (t * t) = max s t ^ 2 := by
    intro s t hs ht
    rcases le_total s t with k | k
    · rw [max_eq_right k, max_eq_right (mul_self_le_mul_self hs k), pow_two]
    · rw [max_eq_left k, max_eq_left (mul_self_le_mul_self ht k), pow_two]
  rcases (h.grade hg).cases_F with ⟨k, F⟩ | ⟨α, ⟨k, near⟩, F⟩ | ⟨k, F⟩
  · -- the maximum: all numbers are `1`
    have C := h.caseM hg k
    have e1 : O.hRow g a (O.perp c.1) = 1 := C.h a _ hl al
    have e2 : O.mPair g a b = 1 := C.m a b ab
    rw [e1, e2]
    have r1 : ∀ y, h.points.orth y c → 1 ≤ max (O.ret g a y) (O.ret g a (h.points.pole y c)) := fun y hy => by
      have := PGrade.returns' (g := h.grade hg) le_rfl (fun hb => F hb) al hy
      rw [one_mul] at this; exact this
    refine ⟨?_, rfl, fun m d hm hd => ?_⟩
    · rw [one_pow]
      refine h.returns_eq hg al r1 fun ε hε => ⟨a, al, ?_⟩
      have l1 : ∀ y, O.ret g a y ≤ 1 := fun y => mul_le_one₀ (hg.le_one _ _) (hg.nonneg _ _) (hg.le_one _ _)
      exact (max_le (l1 _) (l1 _)).trans_lt (by linarith)
    · obtain ⟨p, rfl⟩ := h.line_pole hm
      have hd : h.points.orth d p := hd
      have u := (h.chainF_le hg hd zero_le_one).2 (F hd)
      have v : (1 : ℝ≥0∞) ≤ O.chainF g (O.perp p.1) d := by
        obtain ⟨x, y, xy⟩ := PGrade.exists_two (g := h.grade hg) hd
        refine le_trans ?_ (le_iSup₂_of_le x.1 y.1 (le_iSup₂_of_le y.1 ⟨⟨x.2.1, x.2.2⟩, ⟨y.2.1, y.2.2⟩, ⟨y.2.1, y.2.2⟩,
          fun e => xy (Subtype.ext e)⟩ le_rfl))
        rw [h.qK_eq hg hd x.2.1 y.2.1, h.qK_eq hg hd y.2.1 y.2.1, PGrade.q_self y.2.1]
        have p := PGrade.q_pos (g := h.grade hg) hd x.2.1 y.2.1 x.2.2 y.2.2 fun e => xy (Subtype.ext e)
        rw [max_eq_left p.le, div_self p.ne', ENNReal.ofReal_one]
      rw [ENNReal.ofReal_one] at u
      rw [le_antisymm u v, one_pow, ENNReal.ofReal_one, inv_one]
  · -- the sum
    have C := h.caseA hg k near
    have e1 : O.hRow g a (O.perp c.1) = 2 ^ (-1 / α) := C.h a _ hl al
    have e2 : O.mPair g a b = 2 ^ (-1 / α) := C.m a b ab
    have v0 : (0 : ℝ) < 2 ^ (-1 / α) := by positivity
    rw [e1, e2]
    have rs : ∀ y, O.ret g a y = g a y.1 * g a y.1 := fun y => by
      show g a y.1 * g y a.1 = _
      rw [show g y a.1 = g a y.1 from k.symm y a]
    refine ⟨?_, rfl, fun m d hm hd => ?_⟩
    · refine h.returns_eq hg al (fun y hy => ?_) fun ε hε => ?_
      · rw [rs, rs, sq (hg.nonneg _ _) (hg.nonneg _ _)]
        exact pow_le_pow_left₀ v0.le (half_le k.pos (hg.nonneg _ _) (hg.nonneg _ _) (k.row al hy)) 2
      · -- a point where the maximum is near to its infimum
        set v : ℝ := 2 ^ (-1 / α)
        obtain ⟨y, hy, lt⟩ : ∃ y, h.points.orth y c ∧ max (g a y.1) (g a (h.points.pole y c).1) < v + min 1 (ε / (2 * v + 1)) := by
          have ne : Nonempty {y : Point L // y.1 ≤ O.perp c.1} := ⟨⟨a, al⟩⟩
          have : O.hRow g a (O.perp c.1) < v + min 1 (ε / (2 * v + 1)) := by
            rw [e1]; have : 0 < min 1 (ε / (2 * v + 1)) := lt_min one_pos (by positivity)
            linarith
          obtain ⟨⟨y, hy⟩, lt⟩ := exists_lt_of_ciInf_lt this
          rw [h.partner_eq hy] at lt
          exact ⟨y, hy, lt⟩
        refine ⟨y, hy, ?_⟩
        rw [rs, rs, sq (hg.nonneg _ _) (hg.nonneg _ _)]
        set δ := min 1 (ε / (2 * v + 1))
        have d0 : 0 < δ := lt_min one_pos (by positivity)
        have d1 : δ ≤ 1 := min_le_left _ _
        have d2 : δ * (2 * v + 1) ≤ ε := by
          have : δ ≤ ε / (2 * v + 1) := min_le_right _ _
          rwa [le_div_iff₀ (by positivity)] at this
        have m0 : 0 ≤ max (g a y.1) (g a (h.points.pole y c).1) := (hg.nonneg _ _).trans (le_max_left _ _)
        have := pow_lt_pow_left₀ lt m0 two_ne_zero
        nlinarith
    · obtain ⟨p, rfl⟩ := h.line_pole hm
      have hd : h.points.orth d p := hd
      obtain ⟨F1, F2⟩ := F hd
      have K0 : (0 : ℝ) < 2 ^ (2 / α) := by positivity
      have u := (h.chainF_le hg hd K0.le).2 F1
      have v : ENNReal.ofReal (2 ^ (2 / α)) ≤ O.chainF g (O.perp p.1) d := by
        by_contra lt
        push Not at lt
        have ft : O.chainF g (O.perp p.1) d ≠ ⊤ := (lt.trans ENNReal.ofReal_lt_top).ne
        have e := ENNReal.ofReal_toReal ft
        have b := (h.chainF_le hg hd (ENNReal.toReal_nonneg (a := O.chainF g (O.perp p.1) d))).1 e.ge
        have := Kern.F_le ENNReal.toReal_nonneg b
        rw [F2] at this
        have := ENNReal.ofReal_le_ofReal this
        rw [e] at this
        exact absurd lt (not_lt.2 this)
      rw [le_antisymm u v, ← ENNReal.ofReal_inv_of_pos K0]
      congr 1
      rw [← Real.rpow_neg two_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]
      congr 1; push_cast; ring
  · -- readings that vanish
    have C := h.caseV hg k
    have e1 : O.hRow g a (O.perp c.1) = 0 := C.h a _ hl al
    have e2 : O.mPair g a b = 0 := C.m a b ab
    rw [e1, e2]
    refine ⟨?_, rfl, fun m d hm hd => ?_⟩
    · rw [zero_pow two_ne_zero]
      refine h.returns_eq hg al (fun y hy => (mul_nonneg (hg.nonneg _ _) (hg.nonneg _ _)).trans (le_max_left _ _))
        fun ε hε => ?_
      obtain ⟨y, hy, lt⟩ := k.row al ε hε
      refine ⟨y, hy, lt_of_le_of_lt ?_ (by rw [zero_add]; exact lt)⟩
      have l1 : ∀ y, O.ret g a y ≤ g a y.1 := fun y => mul_le_of_le_one_right (hg.nonneg _ _) (hg.le_one _ _)
      exact max_le_max (l1 _) (l1 _)
    · obtain ⟨p, rfl⟩ := h.line_pole hm
      have hd : h.points.orth d p := hd
      have : O.chainF g (O.perp p.1) d = ⊤ := by
        by_contra ft
        exact F hd ⟨_, ENNReal.toReal_nonneg, (h.chainF_le hg hd ENNReal.toReal_nonneg).1 (ENNReal.ofReal_toReal ft).ge⟩
      rw [this, ENNReal.inv_top, zero_pow two_ne_zero, ENNReal.ofReal_zero]

/-- **Proposition (Moufang)**: with a finite chain constant greater than one the plane is a Moufang plane. -/
theorem moufang_of_chain {l : L} {b : Point L} (hl : IsLine l) (bl : b.1 ≤ l) (h1 : 1 < O.chainF g l b)
    (h2 : O.chainF g l b ≠ ⊤) : IsMoufang L := by
  -- a partner of `b`
  obtain ⟨c, rfl⟩ := h.line_pole hl
  have bl : h.points.orth b c := bl
  obtain ⟨-, -, e⟩ := h.returns_three hg (a := b) (b := h.points.pole b c) hl bl (h.partner_eq bl).symm
  have e := e _ b hl bl
  have n0 : 0 ≤ O.hRow g b (O.perp c.1) := Real.iInf_nonneg fun y => (hg.nonneg _ _).trans (le_max_left _ _)
  have p0 : O.hRow g b (O.perp c.1) ≠ 0 := fun k => by
    rw [k, zero_pow two_ne_zero, ENNReal.ofReal_zero] at e
    exact h2 (ENNReal.inv_eq_zero.1 e.symm)
  have p1 : O.hRow g b (O.perp c.1) ≠ 1 := fun k => by
    rw [k, one_pow, ENNReal.ofReal_one] at e
    have := congrArg (·⁻¹) e
    simp only [inv_one, inv_inv] at this
    exact h1.ne this
  rcases h.trichotomy hg with k | ⟨α, k⟩ | k
  · exact absurd (k.h b _ hl bl) p1
  · exact h.moufang (hg.transition h.feet k.pos k.sum)
  · exact absurd (k.h b _ hl bl) p0

end IsPlane

end Ortho

end ChainLaw
