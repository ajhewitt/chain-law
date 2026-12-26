import Shared.Grade.Binary
import Shared.Plane.Main

/-!
# The three cases, for the points of a plane

In terms of the
points alone.  In the case of the sum a power of the grade is a table with single exclusion, so it is
symmetric by the classification of the tables.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

namespace PGrade

open PointPlane

variable {X : Type u} {G : PointPlane X} (g : PGrade G)

/-- **The sum rule for a power, on all lines** -/
structure IsSum (α : ℝ) : Prop where
  pos : 0 < α
  sum : ∀ {l a b x}, G.orth a l → G.orth b l → G.orth a b → G.orth x l →
    g.g x a ^ α + g.g x b ^ α = 1

/-- **The maximum, on all lines** -/
structure IsMax : Prop where
  out : ∀ {l a b x}, G.orth a l → G.orth b l → G.orth a b → G.orth x l → max (g.g x a) (g.g x b) = 1
  row : ∀ {l a y}, G.orth a l → G.orth y l → max (g.g a y) (g.g a (G.pole y l)) = 1

/-- **Readings that vanish, on all lines** -/
structure IsVan : Prop where
  out : ∀ {l a b}, G.orth a l → G.orth b l → G.orth a b → ∀ ε > 0, ∃ x, G.orth x l ∧
    max (g.g x a) (g.g x b) < ε
  row : ∀ {l a}, G.orth a l → ∀ ε > 0, ∃ y, G.orth y l ∧ max (g.g a y) (g.g a (G.pole y l)) < ε

variable {g}

open Classical in
/-- the table of a power of the grade -/
def IsSum.table {α : ℝ} (h : g.IsSum α) (own : X) : Table X where
  p x y := g.g x y ^ α
  nonneg x y := Real.rpow_nonneg (g.nonneg x y) _
  le_one x y := Real.rpow_le_one (g.nonneg x y) (g.le_one x y) h.pos.le
  self x := by rw [g.self, Real.one_rpow]
  eq_of_one {x y} e := by
    by_contra xy
    have hy := G.symm (G.right xy)
    have hx := G.symm (G.left xy)
    have s := h.sum hy (partner_on hy) (G.symm (partner_orth hy)) hx
    have z : g.g x (G.pole y (G.pole x y)) ^ α = 0 := by linarith
    rw [Real.rpow_eq_zero (g.nonneg _ _) h.pos.ne', g.zero] at z
    exact xy ((partner_unique (partner_on hy) hx z).trans (partner_partner hy))
  symm0 {x y} e := by
    rw [Real.rpow_eq_zero (g.nonneg _ _) h.pos.ne', g.zero] at e ⊢
    exact G.symm e
  lv b x := if x = b then b else G.foot b x
  lv_self b := if_pos rfl
  lv_perp {b x} xb := by
    rw [if_neg xb, Real.rpow_eq_zero (g.nonneg _ _) h.pos.ne', g.zero]
    exact persp_on (G.irrefl b) xb
  p_lv {b x} xb := by
    rw [if_neg xb]
    have := h.sum (l := G.pole x b) (a := b) (b := G.foot b x) (x := x) (G.symm (G.right xb))
      (persp_line (G.irrefl b) xb) (G.symm (persp_on (G.irrefl b) xb)) (G.symm (G.left xb))
    linarith
  single {b x y} xb hy := by
    rw [if_neg xb]
    rw [Real.rpow_eq_zero (g.nonneg _ _) h.pos.ne', g.zero] at hy
    have := h.sum (l := G.pole x b) (a := b) (b := G.foot b x) (x := x) (G.symm (G.right xb))
      (persp_line (G.irrefl b) xb) (G.symm (persp_on (G.irrefl b) xb)) (G.symm (G.left xb))
    rw [g.chain xb hy, Real.mul_rpow (g.nonneg _ _) (g.nonneg _ _)]
    congr 1; linarith
  own := own
  reach x := by
    obtain ⟨w, h1, h2⟩ := G.connect own x
    have step : ∀ {x y}, ¬ G.orth x y → g.g x y ^ α ≠ 0 := fun k => by
      rw [Ne, Real.rpow_eq_zero (g.nonneg _ _) h.pos.ne', g.zero]; exact k
    have r1 : Relation.ReflTransGen (fun x y => g.g x y ^ α ≠ 0) own w := .single (step h1)
    exact r1.tail (step h2)

theorem IsSum.table_p {α : ℝ} (h : g.IsSum α) (own x y : X) : (h.table own).p x y = g.g x y ^ α := rfl

/-- **In the case of the sum the grade is symmetric.** -/
theorem IsSum.symm {α : ℝ} (h : g.IsSum α) (x y : X) : g.g x y = g.g y x := by
  have orth : ∀ x' y', G.orth x' y' ↔ (h.table x).p x' y' = 0 := fun x' y' => by
    rw [h.table_p, Real.rpow_eq_zero (g.nonneg _ _) h.pos.ne', g.zero]
  have := G.isPlane.symm (G.prob_transition orth) ⟨.pt x, G.isAtom_pt x⟩ ⟨.pt y, G.isAtom_pt y⟩
  have : (h.table x).p (G.pointEquiv.symm ⟨.pt x, G.isAtom_pt x⟩) y =
    (h.table x).p (G.pointEquiv.symm ⟨.pt y, G.isAtom_pt y⟩) x := this
  rw [symm_pt, symm_pt, h.table_p, h.table_p] at this
  exact (Real.rpow_left_inj (g.nonneg _ _) (g.nonneg _ _) h.pos.ne').1 this

/-- the sum rule for the readings from one point -/
theorem IsSum.row {α : ℝ} (h : g.IsSum α) {l a y : X} (ha : G.orth a l) (hy : G.orth y l) :
    g.g a y ^ α + g.g a (G.pole y l) ^ α = 1 :=
  h.sum hy (partner_on hy) (G.symm (partner_orth hy)) ha

/-- **The exponent is unique**, already on one line. -/
theorem IsSum.unique {α β : ℝ} (h : g.IsSum α) (h0 : 0 < β) {l a b : X} (ha : G.orth a l)
    (hb : G.orth b l) (ab : G.orth a b)
    (h' : ∀ {x}, G.orth x l → g.g x a ^ β + g.g x b ^ β = 1) : β = α := by
  obtain ⟨z, hz, za, zb⟩ := G.third l a b
  have pa : 0 < g.g z a := g.pos fun k => zb ((partner_unique ha hz k).trans (pole_a ha hb ab))
  have pb : 0 < g.g z b := g.pos fun k => za ((partner_unique hb hz k).trans (pole_b ha hb ab))
  have s := h.sum ha hb ab hz
  have s' := h' hz
  have qa := Real.rpow_pos_of_pos pa α
  have qb := Real.rpow_pos_of_pos pb α
  have la : g.g z a < 1 := by
    rcases (g.le_one z a).lt_or_eq with k | k
    · exact k
    · rw [k, Real.one_rpow] at s; linarith
  have lb : g.g z b < 1 := by
    rcases (g.le_one z b).lt_or_eq with k | k
    · exact k
    · rw [k, Real.one_rpow] at s; linarith
  rcases lt_trichotomy α β with k | k | k
  · have h1 := Real.rpow_lt_rpow_of_exponent_gt pa la k
    have h2 := Real.rpow_lt_rpow_of_exponent_gt pb lb k
    linarith
  · exact k.symm
  · have h1 := Real.rpow_lt_rpow_of_exponent_gt pa la k
    have h2 := Real.rpow_lt_rpow_of_exponent_gt pb lb k
    linarith

variable (g)

/-- **The trichotomy, for the points**, with the chain constant `F 2` -/
theorem cases_F : (g.IsMax ∧ ∀ {l b : X} (hb : G.orth b l), (g.kern hb).Bd 2 1) ∨
    (∃ α, (g.IsSum α ∧ ∀ {l a b : X}, G.orth a l → G.orth b l → G.orth a b → ∀ ε > 0, ∃ x, G.orth x l ∧
      g.g x a ^ α < 1 / 2 + ε ∧ g.g x b ^ α < 1 / 2 + ε) ∧
      ∀ {l b : X} (hb : G.orth b l), (g.kern hb).Bd 2 (2 ^ (2 / α)) ∧ (g.kern hb).F 2 = 2 ^ (2 / α)) ∨
    (g.IsVan ∧ ∀ {l b : X} (hb : G.orth b l), ¬ ∃ K, 0 ≤ K ∧ (g.kern hb).Bd 2 K) := by
  by_cases fin : ∃ K, 0 ≤ K ∧ ∀ {l b : X} (hb : G.orth b l), (g.kern hb).Bd 2 K
  · obtain ⟨K, K0, bd⟩ := fin
    obtain ⟨a₀, b₀, l₀, ab₀, al₀, bl₀⟩ := G.triple
    have F1 := Kern.one_le_F K0 (bd al₀) (kern_two al₀) (n := 2) (by norm_num)
    have F2 : ∀ {l b : X} (hb : G.orth b l), (g.kern hb).Bd 2 ((g.kern al₀).F 2) := fun hb =>
      bd_transfer al₀ hb (by norm_num) (Kern.bd_F K0 (bd al₀) (by norm_num))
    rcases F1.eq_or_lt with one | gt
    · -- the maximum
      rw [← one] at F2
      refine Or.inl ⟨?_, F2⟩
      constructor
      · intro l a b x ha hb ab hx
        have := m_ge ha hb ab le_rfl (F2 hb) hx
        rw [one_mul] at this
        exact le_antisymm (max_le (g.le_one _ _) (g.le_one _ _)) this
      · intro l a y ha hy
        have := h_ge le_rfl F2 ha hy
        rw [one_mul] at this
        exact le_antisymm (max_le (g.le_one _ _) (g.le_one _ _)) this
    · -- the sum
      have M : g.Mid := ⟨⟨K, K0, bd⟩, fun hb => by rw [F_same hb al₀ (by norm_num)]; exact gt⟩
      refine Or.inr (Or.inl ⟨2 * g.ex al₀, ⟨⟨?_, ?_⟩, ?_⟩, fun {l b} hb => ?_⟩)
      · have := M.ex_pos al₀; linarith
      · intro l a b x ha hb ab hx
        rw [ex_same al₀ hb]; exact M.binary ha hb ab hx
      · intro l a b ha hb ab ε hε
        rw [ex_same al₀ hb]; exact M.near_half ha hb ab hε
      · have e : (g.kern hb).F 2 = 2 ^ (2 / (2 * g.ex al₀)) := by
          have pos := M.ex_pos hb
          rw [ex_same al₀ hb]
          have h1 : 2 / (2 * g.ex hb) = Real.logb 2 ((g.kern hb).F 2) := by
            unfold ex Kern.expo at pos ⊢
            field_simp
          rw [h1, Real.rpow_logb two_pos (by norm_num) (one_pos.trans (M.gt hb))]
        exact ⟨by rw [← e]; exact Kern.bd_F K0 (bd hb) (by norm_num), e⟩
  · -- no bound
    refine Or.inr (Or.inr ⟨⟨fun {l a b} ha hb ab ε hε => ?_, fun {l a} ha ε hε => ?_⟩, fun {l b} hb ⟨K, K0, k⟩ =>
      fin ⟨K, K0, fun hc => bd_transfer hb hc (by norm_num) k⟩⟩)
    · by_contra k
      push Not at k
      exact fin (incoming ha hb ab hε fun hy => k _ hy)
    · by_contra k
      push Not at k
      exact fin (onerow ha hε fun hy => k _ hy)

/-- **The trichotomy, for the points** -/
theorem cases : g.IsMax ∨
    (∃ α, g.IsSum α ∧ ∀ {l a b : X}, G.orth a l → G.orth b l → G.orth a b → ∀ ε > 0, ∃ x, G.orth x l ∧
      g.g x a ^ α < 1 / 2 + ε ∧ g.g x b ^ α < 1 / 2 + ε) ∨ g.IsVan := by
  rcases g.cases_F with k | ⟨α, k, -⟩ | k
  · exact Or.inl k.1
  · exact Or.inr (Or.inl ⟨α, k⟩)
  · exact Or.inr (Or.inr k.1)

end PGrade

end ChainLaw
