import Shared.Grade.PointCases
import Shared.Grade.Split
import Shared.Words.Grades

/-!
# The three cases on a plane

`Geometry.three_cases` and `Geometry.strict_grades`.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

namespace Ortho

/-! ### From the points to the numbers `h` and `m` -/

section general

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} {g : Point L → L → ℝ}

/-- how an infimum is found -/
theorem inf_eq_of {ι : Type*} [Nonempty ι] {f : ι → ℝ} {v : ℝ} (h1 : ∀ i, v ≤ f i)
    (h2 : ∀ ε > 0, ∃ i, f i < v + ε) : ⨅ i, f i = v :=
  ciInf_eq_of_forall_ge_of_forall_gt_exists_lt h1 fun w hw => by
    obtain ⟨i, hi⟩ := h2 (w - v) (by linarith)
    exact ⟨i, by linarith⟩

/-- the larger of two numbers whose powers add up to one -/
theorem half_le {α s t : ℝ} (h : 0 < α) (s0 : 0 ≤ s) (t0 : 0 ≤ t) (e : s ^ α + t ^ α = 1) :
    2 ^ (-1 / α) ≤ max s t := by
  have key : ∀ r : ℝ, 0 ≤ r → 1 / 2 ≤ r ^ α → 2 ^ (-1 / α) ≤ r := by
    intro r r0 hr
    have h1 := Real.rpow_le_rpow (by norm_num) hr (inv_pos.2 h).le
    rw [← Real.rpow_mul r0, mul_inv_cancel₀ h.ne', Real.rpow_one] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1; rw [neg_div, one_div]
  rcases le_total (1 / 2) (s ^ α) with k | k
  · exact (key s s0 k).trans (le_max_left _ _)
  · exact (key t t0 (by linarith)).trans (le_max_right _ _)

/-- numbers whose powers are close to one half -/
theorem half_near {α : ℝ} (h : 0 < α) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
    s ^ α < 1 / 2 + δ → t ^ α < 1 / 2 + δ → max s t < 2 ^ (-1 / α) + ε := by
  have p : (0 : ℝ) < 2 ^ (-1 / α) := Real.rpow_pos_of_pos (by norm_num) _
  have e : ((2 : ℝ) ^ (-1 / α)) ^ α = 1 / 2 := by
    rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ h.ne', Real.rpow_neg_one, one_div]
  have lt := Real.rpow_lt_rpow p.le (show (2 : ℝ) ^ (-1 / α) < 2 ^ (-1 / α) + ε by linarith) h
  rw [e] at lt
  refine ⟨(2 ^ (-1 / α) + ε) ^ α - 1 / 2, by linarith, fun s t s0 t0 hs ht => max_lt ?_ ?_⟩
  · rw [add_sub_cancel] at hs
    exact (Real.rpow_lt_rpow_iff s0 (by linarith) h).1 hs
  · rw [add_sub_cancel] at ht
    exact (Real.rpow_lt_rpow_iff t0 (by linarith) h).1 ht

theorem two_rpow_lt {α : ℝ} (h : 0 < α) : 0 < (2 : ℝ) ^ (-1 / α) ∧ (2 : ℝ) ^ (-1 / α) < 1 :=
  ⟨Real.rpow_pos_of_pos (by norm_num) _, Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (by norm_num) h)⟩

/-- the exponent is determined by the value of `h` -/
theorem two_rpow_inj {α β : ℝ} (h : 0 < α) (h' : 0 < β) (e : (2 : ℝ) ^ (-1 / α) = 2 ^ (-1 / β)) :
    α = β := by
  have := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num)).1 e
  rw [neg_div, neg_div, neg_inj, one_div, one_div, inv_inj] at this
  exact this

/-- **from the values on the lines to the values at orthogonal joins** -/
theorem IsGrade.max_of (hg : O.IsGrade g) (F : O.Feet)
    (h : ∀ z u v : Point L, u.1 ≤ O.perp v.1 → z.1 ≤ u.1 ⊔ v.1 → max (g z u.1) (g z v.1) = 1)
    (x : Point L) {P Q : L} (hPQ : P ≤ O.perp Q) : g x (P ⊔ Q) = max (g x P) (g x Q) := by
  obtain ⟨s, t, e1, e2, k⟩ := hg.split F x hPQ
  have : max s t = 1 := by
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨z, u, v, h1, h2, rfl, rfl⟩
    · exact max_eq_left zero_le_one
    · exact max_eq_right zero_le_one
    · exact h z u v h1 h2
  rw [e1, e2, ← mul_max_of_nonneg _ _ (hg.nonneg _ _), this, mul_one]

theorem IsGrade.sum_of (hg : O.IsGrade g) (F : O.Feet) {α : ℝ} (α0 : 0 < α)
    (h : ∀ z u v : Point L, u.1 ≤ O.perp v.1 → z.1 ≤ u.1 ⊔ v.1 → g z u.1 ^ α + g z v.1 ^ α = 1)
    (x : Point L) {P Q : L} (hPQ : P ≤ O.perp Q) : g x (P ⊔ Q) ^ α = g x P ^ α + g x Q ^ α := by
  obtain ⟨s, t, e1, e2, k⟩ := hg.split F x hPQ
  have : (0 ≤ s ∧ 0 ≤ t) ∧ s ^ α + t ^ α = 1 := by
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨z, u, v, h1, h2, rfl, rfl⟩
    · exact ⟨⟨zero_le_one, le_rfl⟩, by rw [Real.one_rpow, Real.zero_rpow α0.ne', add_zero]⟩
    · exact ⟨⟨le_rfl, zero_le_one⟩, by rw [Real.one_rpow, Real.zero_rpow α0.ne', zero_add]⟩
    · exact ⟨⟨hg.nonneg _ _, hg.nonneg _ _⟩, h z u v h1 h2⟩
  obtain ⟨⟨s0, t0⟩, st⟩ := this
  rw [e1, e2, Real.mul_rpow (hg.nonneg _ _) s0, Real.mul_rpow (hg.nonneg _ _) t0, ← mul_add, st, mul_one]

/-- **A power with the sum rule at orthogonal joins is a transition probability.** -/
theorem IsGrade.transition (hg : O.IsGrade g) (F : O.Feet) {α : ℝ} (α0 : 0 < α)
    (h : ∀ x P Q, P ≤ O.perp Q → g x (P ⊔ Q) ^ α = g x P ^ α + g x Q ^ α) :
    O.IsTransition fun x P => g x P ^ α := by
  have zero : ∀ x P, g x P ^ α = 0 ↔ x.1 ≤ O.perp P := fun x P => by
    rw [Real.rpow_eq_zero (hg.nonneg _ _) α0.ne', hg.zero_iff]
  have add : ∀ x P, g x P ^ α + g x (O.perp P) ^ α = 1 := fun x P => by
    have := h x P (O.perp P) (by rw [O.invol])
    rw [← this, sup_perp, hg.of_le F.mod le_top, Real.one_rpow]
  refine ⟨fun x P => Real.rpow_nonneg (hg.nonneg _ _) _,
    fun x P => Real.rpow_le_one (hg.nonneg _ _) (hg.le_one _ _) α0.le, fun x P => ?_, zero, add, ?_⟩
  · have h1 := zero x (O.perp P)
    rw [O.invol] at h1
    rw [← h1]
    have := add x P
    constructor <;> intro k <;> linarith
  · intro x P Q hQ hx y hy
    show g x Q ^ α = g x P ^ α * g y Q ^ α
    rw [hg.chain x P Q hQ hx y hy, Real.mul_rpow (hg.nonneg _ _) (hg.nonneg _ _)]

end general

/-! ### Planes -/

namespace IsPlane

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (h : O.IsPlane)
  {g : Point L → L → ℝ} (hg : O.IsGrade g)

theorem foot_points {x c : Point L} (xc : x ≠ c) :
    (h.points.foot c x).1 = O.foot x.1 (O.perp c.1) := by
  have h1 := h.points_pole xc
  have ne : h.points.pole x c ≠ c := fun e => h.points.irrefl c (by
    have := h.points.right xc; rwa [e] at this)
  show (h.points.pole (h.points.pole x c) c).1 = _
  rw [h.points_pole ne, h1, O.perp_sup, O.invol]
  unfold Ortho.foot; rw [O.invol]

/-- the grade on the points -/
def grade : PGrade h.points where
  g x y := g x y.1
  nonneg x y := hg.nonneg x y.1
  le_one x y := hg.le_one x y.1
  zero x y := hg.zero_iff x y.1
  chain {x c y} xc hy := by
    have nx : ¬ x.1 ≤ O.perp (O.perp c.1) := fun k => xc (point_le (by rwa [O.invol] at k))
    have e := h.foot_points xc
    have := hg.chain x (O.perp c.1) y.1 hy nx _ e
    rw [this, hg.foot h.modular nx e]

include h

/-- every line is the polar of a point -/
theorem line_pole {l : L} (hl : IsLine l) : ∃ c : Point L, l = O.perp c.1 := by
  obtain ⟨x, y, xy, rfl⟩ := hl
  exact ⟨⟨_, O.perp_coatom (h.join _ _ x.2 y.2 fun e => xy (Subtype.ext e))⟩, (O.invol _).symm⟩

theorem partner_eq {c y : Point L} (hy : y.1 ≤ O.perp c.1) :
    O.perp c.1 ⊓ O.perp y.1 = (h.points.pole y c).1 := by
  have yc : y ≠ c := fun e => O.point_ne (x := c) (by rw [← e] at hy ⊢; exact hy)
  rw [← h.inf_ln yc, inf_comm]

/-- a line through a point -/
theorem exists_line (a : Point L) : ∃ l, IsLine l ∧ a.1 ≤ l := by
  obtain ⟨x, -, xa, -⟩ := h.points.third a a a
  exact ⟨a.1 ⊔ x.1, ⟨a, x, xa.symm, rfl⟩, le_sup_left⟩

/-- the line of two orthogonal points -/
theorem pair_line {a b : Point L} (ab : a.1 ≤ O.perp b.1) :
    a.1 ⊔ b.1 = O.perp (h.points.pole a b).1 := h.sup_pt (h.points.ne_of_orth ab)

include hg

theorem hRow_eq {a c : Point L} (ha : a.1 ≤ O.perp c.1) {v : ℝ}
    (h1 : ∀ y, h.points.orth y c → v ≤ max (g a y.1) (g a (h.points.pole y c).1))
    (h2 : ∀ ε > 0, ∃ y, h.points.orth y c ∧ max (g a y.1) (g a (h.points.pole y c).1) < v + ε) :
    O.hRow g a (O.perp c.1) = v := by
  have : Nonempty {y : Point L // y.1 ≤ O.perp c.1} := ⟨⟨a, ha⟩⟩
  refine inf_eq_of (fun y => ?_) fun ε hε => ?_
  · rw [h.partner_eq y.2]; exact h1 y.1 y.2
  · obtain ⟨y, hy, lt⟩ := h2 ε hε
    exact ⟨⟨y, hy⟩, by rw [h.partner_eq hy]; exact lt⟩

theorem mPair_eq {a b : Point L} (ab : a.1 ≤ O.perp b.1) {v : ℝ}
    (h1 : ∀ x, h.points.orth x (h.points.pole a b) → v ≤ max (g x a.1) (g x b.1))
    (h2 : ∀ ε > 0, ∃ x, h.points.orth x (h.points.pole a b) ∧ max (g x a.1) (g x b.1) < v + ε) :
    O.mPair g a b = v := by
  have e := h.pair_line ab
  have : Nonempty {x : Point L // x.1 ≤ a.1 ⊔ b.1} := ⟨⟨a, le_sup_left⟩⟩
  refine inf_eq_of (fun x => ?_) fun ε hε => ?_
  · exact h1 x.1 (x.2.trans e.le)
  · obtain ⟨x, hx, lt⟩ := h2 ε hε
    exact ⟨⟨x, by rw [e]; exact hx⟩, lt⟩

/-! ### The three cases -/

theorem caseM (k : (h.grade hg).IsMax) : O.CaseM g where
  h a l hl al := by
    obtain ⟨c, rfl⟩ := h.line_pole hl
    exact h.hRow_eq hg al (fun y hy => (k.row (y := y) al hy).ge) fun ε hε =>
      ⟨a, al, lt_of_eq_of_lt (k.row (y := a) al al) (by linarith)⟩
  m a b ab := by
    have ne := h.points.ne_of_orth ab
    have ha := h.points.symm (h.points.left ne)
    have hb := h.points.symm (h.points.right ne)
    exact h.mPair_eq hg ab (fun x hx => (k.out ha hb ab hx).ge) fun ε hε =>
      ⟨a, ha, lt_of_eq_of_lt (k.out ha hb ab ha) (by linarith)⟩
  max x P Q hPQ := by
    refine hg.max_of h.feet (fun z u v uv hz => ?_) x hPQ
    have ne := h.points.ne_of_orth uv
    exact k.out (h.points.symm (h.points.left ne)) (h.points.symm (h.points.right ne)) uv
      (by rw [h.pair_line uv] at hz; exact hz)

theorem caseV (k : (h.grade hg).IsVan) : O.CaseV g where
  h a l hl al := by
    obtain ⟨c, rfl⟩ := h.line_pole hl
    refine h.hRow_eq hg al (fun y hy => (hg.nonneg _ _).trans (le_max_left _ _)) fun ε hε => ?_
    obtain ⟨y, hy, lt⟩ := k.row al ε hε
    exact ⟨y, hy, by rw [zero_add]; exact lt⟩
  m a b ab := by
    have ne := h.points.ne_of_orth ab
    refine h.mPair_eq hg ab (fun x hx => (hg.nonneg _ _).trans (le_max_left _ _)) fun ε hε => ?_
    obtain ⟨y, hy, lt⟩ := k.out (h.points.symm (h.points.left ne)) (h.points.symm (h.points.right ne))
      ab ε hε
    exact ⟨y, hy, by rw [zero_add]; exact lt⟩

theorem caseA {α : ℝ} (k : (h.grade hg).IsSum α)
    (near : ∀ {l a b : Point L}, h.points.orth a l → h.points.orth b l → h.points.orth a b → ∀ ε > 0,
      ∃ x, h.points.orth x l ∧ g x a.1 ^ α < 1 / 2 + ε ∧ g x b.1 ^ α < 1 / 2 + ε) :
    O.CaseA g α := by
  have sum : ∀ x P Q, P ≤ O.perp Q → g x (P ⊔ Q) ^ α = g x P ^ α + g x Q ^ α := by
    intro x P Q hPQ
    refine hg.sum_of h.feet k.pos (fun z u v uv hz => ?_) x hPQ
    have ne := h.points.ne_of_orth uv
    exact k.sum (h.points.symm (h.points.left ne)) (h.points.symm (h.points.right ne)) uv
      (by rw [h.pair_line uv] at hz; exact hz)
  refine ⟨k.pos, fun a l hl al => ?_, fun a b ab => ?_, sum, fun x P e => ?_⟩
  · obtain ⟨c, rfl⟩ := h.line_pole hl
    refine h.hRow_eq hg al (fun y hy => half_le k.pos (hg.nonneg _ _) (hg.nonneg _ _) (k.row al hy))
      fun ε hε => ?_
    obtain ⟨δ, δ0, hδ⟩ := half_near k.pos hε
    -- a point at which both readings of `a` and of its partner are small
    have hb := h.points.right (h.points.ne_of_orth al)
    have ab := h.points.symm (h.points.left (h.points.ne_of_orth al))
    obtain ⟨y, hy, h1, h2⟩ := near al hb ab δ δ0
    have s1 : g a y.1 = g y a.1 := k.symm a y
    have r1 : g a y.1 ^ α + g a (h.points.pole y c).1 ^ α = 1 := k.row al hy
    have r2 : g y a.1 ^ α + g y (h.points.pole a c).1 ^ α = 1 := k.sum al hb ab hy
    refine ⟨y, hy, hδ _ _ (hg.nonneg _ _) (hg.nonneg _ _) (by rw [s1]; exact h1) ?_⟩
    rw [s1] at r1
    linarith
  · have ne := h.points.ne_of_orth ab
    have ha := h.points.symm (h.points.left ne)
    have hb := h.points.symm (h.points.right ne)
    refine h.mPair_eq hg ab (fun x hx => half_le k.pos (hg.nonneg _ _) (hg.nonneg _ _)
      (k.sum ha hb ab hx)) fun ε hε => ?_
    obtain ⟨δ, δ0, hδ⟩ := half_near k.pos hε
    obtain ⟨y, hy, h1, h2⟩ := near ha hb ab δ δ0
    exact ⟨y, hy, hδ _ _ (hg.nonneg _ _) (hg.nonneg _ _) h1 h2⟩
  · have := (hg.transition h.feet k.pos sum).one_iff x P
    exact this.1 (by rw [e, Real.one_rpow])

/-- **One of the three cases holds.** -/
theorem trichotomy : O.CaseM g ∨ (∃ α, O.CaseA g α) ∨ O.CaseV g := by
  rcases (h.grade hg).cases with k | ⟨α, k, near⟩ | k
  · exact Or.inl (h.caseM hg k)
  · exact Or.inr (Or.inl ⟨α, h.caseA hg k near⟩)
  · exact Or.inr (Or.inr (h.caseV hg k))

/-- **The value of `h` at one point and one line decides.** -/
theorem decide {a : Point L} {l : L} (hl : IsLine l) (al : a.1 ≤ l) :
    (O.CaseM g ↔ O.hRow g a l = 1) ∧
      ((∃ α, O.CaseA g α) ↔ 0 < O.hRow g a l ∧ O.hRow g a l < 1) ∧
      (O.CaseV g ↔ O.hRow g a l = 0) := by
  have M : O.CaseM g → O.hRow g a l = 1 := fun k => k.h a l hl al
  have A : (∃ α, O.CaseA g α) → 0 < O.hRow g a l ∧ O.hRow g a l < 1 := fun ⟨α, k⟩ => by
    rw [k.h a l hl al]; exact two_rpow_lt k.pos
  have V : O.CaseV g → O.hRow g a l = 0 := fun k => k.h a l hl al
  refine ⟨⟨M, fun e => ?_⟩, ⟨A, fun e => ?_⟩, ⟨V, fun e => ?_⟩⟩
  · rcases h.trichotomy hg with k | k | k
    · exact k
    · have := A k; linarith
    · have := V k; linarith
  · rcases h.trichotomy hg with k | k | k
    · have := M k; linarith
    · exact k
    · have := V k; linarith
  · rcases h.trichotomy hg with k | k | k
    · have := M k; linarith
    · have := A k; linarith
    · exact k

/-- the same for the comparison of two orthogonal points -/
theorem decide_m {a b : Point L} (ab : a.1 ≤ O.perp b.1) :
    (O.CaseM g ↔ O.mPair g a b = 1) ∧
      ((∃ α, O.CaseA g α) ↔ 0 < O.mPair g a b ∧ O.mPair g a b < 1) ∧
      (O.CaseV g ↔ O.mPair g a b = 0) := by
  have M : O.CaseM g → O.mPair g a b = 1 := fun k => k.m a b ab
  have A : (∃ α, O.CaseA g α) → 0 < O.mPair g a b ∧ O.mPair g a b < 1 := fun ⟨α, k⟩ => by
    rw [k.m a b ab]; exact two_rpow_lt k.pos
  have V : O.CaseV g → O.mPair g a b = 0 := fun k => k.m a b ab
  refine ⟨⟨M, fun e => ?_⟩, ⟨A, fun e => ?_⟩, ⟨V, fun e => ?_⟩⟩
  · rcases h.trichotomy hg with k | k | k
    · exact k
    · have := A k; linarith
    · have := V k; linarith
  · rcases h.trichotomy hg with k | k | k
    · have := M k; linarith
    · exact k
    · have := V k; linarith
  · rcases h.trichotomy hg with k | k | k
    · have := M k; linarith
    · have := A k; linarith
    · exact k

/-- **In the case of the sum**: `g^α` is a transition probability, for one exponent only, it is the
    restriction of a standard one, and the grade is symmetric. -/
theorem caseA_full {α : ℝ} (k : O.CaseA g α) :
    O.IsTransition (fun x P => g x P ^ α) ∧
      (∀ β, 0 < β → O.IsTransition (fun x P => g x P ^ β) → β = α) ∧
      (∀ x y : Point L, g x y.1 = g y x.1) ∧ O.IsStandard fun x P => g x P ^ α := by
  have T := hg.transition h.feet k.pos k.sum
  refine ⟨T, fun β β0 T' => ?_, fun x y => ?_, h.standard T⟩
  · obtain ⟨a, b, c, ab, ac, bc⟩ := h.points.triple
    have S : ∀ {γ : ℝ}, 0 < γ → O.IsTransition (fun x P => g x P ^ γ) → (h.grade hg).IsSum γ := by
      intro γ γ0 T
      refine ⟨γ0, fun {l a b x} ha hb ab hx => ?_⟩
      -- `x` lies on the line of `a` and `b`
      have ne := h.points.ne_of_orth ab
      have e := T.add x a.1
      show g x a.1 ^ γ + g x b.1 ^ γ = 1
      rw [← e]
      congr 1
      by_cases xa : x = a
      · rw [xa, (hg.zero_iff a b.1).2 ab, (hg.zero_iff a _).2 (by rw [O.invol])]
      · have f : h.points.foot a x = b := by
          refine (h.points.persp_unique (h.points.irrefl a) xa (h.points.symm ab) ?_).symm
          rw [h.points.pole_line hx ha xa]; exact hb
        have := hg.foot h.modular (x := x) (y := b) (P := O.perp a.1)
          (fun k => xa (point_le (by rwa [O.invol] at k))) (by rw [← f]; exact h.foot_points xa)
        rw [this]
    have s1 := S k.pos T
    have s2 := S β0 T'
    exact s1.unique β0 ac bc ab fun hx => s2.sum ac bc ab hx
  · exact (Real.rpow_left_inj (hg.nonneg _ _) (hg.nonneg _ _) k.pos.ne').1 (h.symm T x y)

/-! ### `Geometry.strict_grades` -/

/-- (a) a strict grade is not in the case of the maximum -/
theorem strict_not_max (strict : ∀ x P, g x P = 1 → x.1 ≤ P) : ¬ O.CaseM g := by
  intro k
  obtain ⟨a, b, c, ab, ac, bc⟩ := h.points.triple
  obtain ⟨x, hx, xa, xb⟩ := h.points.third c a b
  have := k.max x a.1 b.1 ab
  rw [hg.of_le h.modular (P := a.1 ⊔ b.1) (by
    rw [h.pair_line ab, ← h.points.unique (h.points.ne_of_orth ab) (h.points.symm ac)
      (h.points.symm bc)]; exact hx)] at this
  rcases max_choice (g x a.1) (g x b.1) with e | e
  · exact xa (point_le (strict _ _ (by rw [← e, ← this])))
  · exact xb (point_le (strict _ _ (by rw [← e, ← this])))

/-- a transition probability is a grade in the case of the sum with exponent one -/
theorem caseA_one (T : O.IsTransition g) : O.CaseA g 1 := by
  have nM := h.strict_not_max hg fun x P e => (T.one_iff x P).1 e
  -- a third point of a line keeps both readings away from zero
  have sum : ∀ x P Q, P ≤ O.perp Q → g x (P ⊔ Q) = g x P + g x Q := by
    intro x P Q hPQ
    obtain ⟨s, t, e1, e2, k⟩ := hg.split h.feet x hPQ
    have : s + t = 1 := by
      rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨z, u, v, uv, hz, rfl, rfl⟩
      · norm_num
      · norm_num
      · by_cases zu : z = u
        · rw [zu, (T.one_iff u u.1).2 le_rfl, (T.zero_iff u v.1).2 uv, add_zero]
        have ne := h.points.ne_of_orth uv
        have f : h.points.foot u z = v := by
          refine (h.points.persp_unique (h.points.irrefl u) zu (h.points.symm uv) ?_).symm
          rw [h.points.pole_line (l := h.points.pole u v) (by rw [h.pair_line uv] at hz; exact hz)
            (h.points.symm (h.points.left ne)) zu]
          exact h.points.symm (h.points.right ne)
        have := hg.foot h.modular (x := z) (y := v) (P := O.perp u.1)
          (fun k => zu (point_le (by rwa [O.invol] at k))) (by rw [← f]; exact h.foot_points zu)
        rw [this]; exact T.add z u.1
    rw [e1, e2, ← mul_add, this, mul_one]
  rcases h.trichotomy hg with k | ⟨α, k⟩ | k
  · exact absurd k nM
  · have e := (h.caseA_full hg k).2.1 1 one_pos (by simpa using T)
    rw [e]; exact k
  · -- readings that add up to one do not both vanish
    exfalso
    obtain ⟨a, b, c, ab, ac, bc⟩ := h.points.triple
    have m0 := k.m a b ab
    have : (1 : ℝ) / 2 ≤ O.mPair g a b := by
      have : Nonempty {x : Point L // x.1 ≤ a.1 ⊔ b.1} := ⟨⟨a, le_sup_left⟩⟩
      refine le_ciInf fun x => ?_
      have := sum x.1 a.1 b.1 ab
      rw [(T.one_iff _ _).2 x.2] at this
      rcases le_total (1 / 2) (g x.1 a.1) with k | k
      · exact k.trans (le_max_left _ _)
      · exact le_trans (by linarith) (le_max_right _ _)
    linarith

theorem rpow_half : (2 : ℝ) ^ (-1 / (1 : ℝ)) = 1 / 2 := by
  rw [div_one, Real.rpow_neg_one, one_div]

omit hg h in
/-- (b) **the sum rule is the equation `h(a, l) = 1/2`**, for one point and one line -/
theorem transition_iff (h : O.IsPlane) (hg : O.IsGrade g) {a : Point L} {l : L} (hl : IsLine l)
    (al : a.1 ≤ l) : O.IsTransition g ↔ O.hRow g a l = 1 / 2 := by
  constructor
  · intro T
    rw [(h.caseA_one hg T).h a l hl al]
    exact h.rpow_half hg
  · intro e
    obtain ⟨α, k⟩ := (h.decide hg hl al).2.1.2 (by rw [e]; norm_num)
    have e1 := k.h a l hl al
    rw [e, ← h.rpow_half hg] at e1
    have := two_rpow_inj one_pos k.pos e1
    have T := (h.caseA_full hg k).1
    rw [← this] at T
    simpa using T

/-- (c) **the case of the sum, from the order of the readings of one point along one line** -/
theorem order_iff {a : Point L} {l : L} (hl : IsLine l) (al : a.1 ≤ l) :
    (∃ α, O.CaseA g α) ↔ ∃ y₀ : Point L, y₀.1 ≤ l ∧ 0 < g a y₀.1 ∧ g a y₀.1 < 1 ∧
      0 < g a (l ⊓ O.perp y₀.1) ∧ g a (l ⊓ O.perp y₀.1) < 1 ∧
      ¬ ∃ y : Point L, y.1 ≤ l ∧ g a y.1 < g a y₀.1 ∧ g a (l ⊓ O.perp y.1) < g a (l ⊓ O.perp y₀.1) := by
  obtain ⟨c, rfl⟩ := h.line_pole hl
  have ne : Nonempty {y : Point L // y.1 ≤ O.perp c.1} := ⟨⟨a, al⟩⟩
  constructor
  · rintro ⟨α, k⟩
    have sum : ∀ y : Point L, y.1 ≤ O.perp c.1 → g a y.1 ^ α + g a (O.perp c.1 ⊓ O.perp y.1) ^ α = 1 := by
      intro y hy
      have h1 : y.1 ≤ O.perp (O.perp c.1 ⊓ O.perp y.1) := O.perp_le.1 inf_le_right
      rw [← k.sum a y.1 (O.perp c.1 ⊓ O.perp y.1) h1,
        h.modular.split (a := y.1) (b := O.perp c.1) hy, hg.of_le h.modular al, Real.one_rpow]
    obtain ⟨y₀, hy, ya, yb⟩ := h.points.third c a (h.points.pole a c)
    have p1 : 0 < g a y₀.1 := lt_of_le_of_ne (hg.nonneg _ _) fun e =>
      yb (h.points.partner_unique al hy (h.points.symm ((hg.zero_iff _ _).1 e.symm)))
    have p2 : 0 < g a (O.perp c.1 ⊓ O.perp y₀.1) := by
      rw [h.partner_eq hy]
      refine lt_of_le_of_ne (hg.nonneg _ _) fun e => ya ?_
      have := h.points.partner_unique (h.points.partner_on hy) al ((hg.zero_iff _ _).1 e.symm)
      rw [this, h.points.partner_partner hy]
    have s := sum y₀ hy
    have q1 := Real.rpow_pos_of_pos p1 α
    have q2 := Real.rpow_pos_of_pos p2 α
    refine ⟨y₀, hy, p1, ?_, p2, ?_, ?_⟩
    · refine lt_of_le_of_ne (hg.le_one _ _) fun e => ?_
      rw [e, Real.one_rpow] at s; linarith
    · refine lt_of_le_of_ne (hg.le_one _ _) fun e => ?_
      rw [e, Real.one_rpow] at s; linarith
    · rintro ⟨y, hy', l1, l2⟩
      have s' := sum y hy'
      have := Real.rpow_lt_rpow (hg.nonneg _ _) l1 k.pos
      have := Real.rpow_lt_rpow (hg.nonneg _ _) l2 k.pos
      linarith
  · rintro ⟨y₀, hy, p1, q1, p2, q2, no⟩
    refine (h.decide hg hl al).2.1.2 ⟨?_, ?_⟩
    · refine lt_of_lt_of_le (lt_min p1 p2) (le_ciInf fun y => ?_)
      by_contra k
      push Not at k
      exact no ⟨y.1, y.2, lt_of_le_of_lt (le_max_left _ _) (k.trans_le (min_le_left _ _)),
        lt_of_le_of_lt (le_max_right _ _) (k.trans_le (min_le_right _ _))⟩
    · refine lt_of_le_of_lt (ciInf_le ⟨0, ?_⟩ (⟨y₀, hy⟩ : {y : Point L // y.1 ≤ O.perp c.1}))
        (max_lt q1 q2)
      rintro _ ⟨y, rfl⟩
      exact (hg.nonneg _ _).trans (le_max_left _ _)

end IsPlane

end Ortho

end ChainLaw
