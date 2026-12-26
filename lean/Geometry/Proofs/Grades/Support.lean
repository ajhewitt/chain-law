import Shared.Grade.PlaneCases

/-!
# The support, and planes of rank two and products

`Geometry.maximum_occurs`, and two examples that show why `Geometry.three_cases_high` asks for an irreducible
lattice with three orthogonal points: `Geometry.rank_two` and `Geometry.products`.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

namespace Ortho

variable {L : Type u} [Lattice L] [BoundedOrder L] (O : Ortho L)

open _root_.Classical in
/-- **The support**: `g(x, P) = 1` if `x` is not orthogonal to `P`, and `0` otherwise -/
def supp (x : Point L) (P : L) : ℝ := if x.1 ≤ O.perp P then 0 else 1

variable {O}

/-- `x ∨ P^⊥ = x_P ∨ P^⊥` -/
theorem Modular.sup_foot (m : O.Modular) (x P : L) : O.foot x P ⊔ O.perp P = x ⊔ O.perp P := by
  have := m.split (a := O.perp P) (b := x ⊔ O.perp P) le_sup_right
  rw [O.invol, sup_comm] at this; exact this

/-- the support is a grade on every orthomodular lattice -/
theorem supp_grade (m : O.Modular) : O.IsGrade O.supp where
  nonneg x P := by unfold supp; split_ifs <;> norm_num
  le_one x P := by unfold supp; split_ifs <;> norm_num
  zero_iff x P := by
    unfold supp; split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false one_ne_zero h
  chain x P Q hQ hx y hy := by
    have h1 : x.1 ≤ O.perp Q ↔ y.1 ≤ O.perp Q := by
      have h2 : O.perp P ≤ O.perp Q := O.anti hQ
      have e := m.sup_foot x.1 P
      rw [← hy] at e
      constructor
      · intro h; exact le_sup_left.trans (e.le.trans (sup_le h h2))
      · intro h; exact le_sup_left.trans (e.ge.trans (sup_le h h2))
    unfold supp
    rw [if_neg hx, one_mul]
    by_cases k : x.1 ≤ O.perp Q
    · rw [if_pos k, if_pos (h1.1 k)]
    · rw [if_neg k, if_neg fun k' => k (h1.2 k')]

/-- **Example (case (M))**: on every orthocomplemented projective plane the support is a grade in the case of the
    maximum. -/
theorem IsPlane.supp_max (h : O.IsPlane) : O.IsGrade O.supp ∧ O.CaseM O.supp := by
  have hg := supp_grade h.modular
  refine ⟨hg, ?_⟩
  obtain ⟨a, -, -, -⟩ := h.points.triple
  obtain ⟨l, hl, al⟩ := h.exists_line a
  refine (h.decide hg hl al).1.2 ?_
  obtain ⟨c, rfl⟩ := h.line_pole hl
  have one : ∀ y : Point L, h.points.orth y c → max (O.supp a y.1) (O.supp a (h.points.pole y c).1) = 1 := by
    intro y hy
    -- `a` is not orthogonal to both
    have yc := h.points.ne_of_orth hy
    have : ¬ (a.1 ≤ O.perp y.1 ∧ a.1 ≤ O.perp (h.points.pole y c).1) := by
      rintro ⟨k1, k2⟩
      -- then `a` is the pole of the line
      have k3 : h.points.orth a y := k1
      have k4 : h.points.orth a (h.points.pole y c) := k2
      have k5 : h.points.orth a c := al
      have e : h.points.pole y c = a := (h.points.unique yc k3 k5).symm
      rw [e] at k4; exact h.points.irrefl a k4
    unfold supp
    by_cases k : a.1 ≤ O.perp y.1
    · rw [if_pos k, if_neg fun k' => this ⟨k, k'⟩]; exact max_eq_right zero_le_one
    · rw [if_neg k]; split_ifs
      · exact max_eq_left zero_le_one
      · exact max_self _
  exact h.hRow_eq hg al (fun y hy => (one y hy).ge) fun ε hε => ⟨a, al, by rw [one a al]; linarith⟩

/-! ### Rank two -/

/-- **Rank two**: every element is `0`, `1` or a point. -/
def RankTwo (_ : Ortho L) : Prop := ∀ P : L, P = ⊥ ∨ P = ⊤ ∨ IsAtom P

/-- **In rank two the chain law has only trivial instances**: every map that is `1` on the points themselves and
    on `1`, and vanishes exactly at orthogonal pairs, is a grade. -/
theorem rankTwo_grade (r : O.RankTwo) {g : Point L → L → ℝ} (n : ∀ x P, 0 ≤ g x P) (l : ∀ x P, g x P ≤ 1)
    (z : ∀ x P, g x P = 0 ↔ x.1 ≤ O.perp P) (one : ∀ x, g x x.1 = 1) (top : ∀ x, g x ⊤ = 1) : O.IsGrade g where
  nonneg := n
  le_one := l
  zero_iff := z
  chain x P Q hQ hx y hy := by
    have pt : O.perp (⊤ : L) = ⊥ := by
      have := O.disj ⊤; rwa [top_inf_eq] at this
    rcases r P with rfl | rfl | hP
    · exact absurd (le_top.trans (by rw [show O.perp (⊥ : L) = ⊤ by rw [← pt, O.invol]])) hx
    · have : y = x := Subtype.ext (by rw [hy]; unfold foot; rw [pt, sup_bot_eq, inf_top_eq])
      rw [top, one_mul, this]
    · -- `y` is the point `P`
      have yP : y = ⟨P, hP⟩ := Subtype.ext ((hP.le_iff.1 (by rw [hy]; exact inf_le_right)).resolve_left y.2.1)
      rcases hP.le_iff.1 hQ with rfl | rfl
      · have b : ∀ u : Point L, g u ⊥ = 0 := fun u => (z u ⊥).2 (by
          rw [show O.perp (⊥ : L) = ⊤ by rw [← pt, O.invol]]; exact le_top)
        rw [b, b, mul_zero]
      · rw [yP, one ⟨Q, hP⟩, mul_one]

/-! ### Products -/

variable {L₁ L₂ : Type*} [Lattice L₁] [BoundedOrder L₁] [Lattice L₂] [BoundedOrder L₂]

/-- the product of two orthocomplemented lattices -/
def prod (O₁ : Ortho L₁) (O₂ : Ortho L₂) : Ortho (L₁ × L₂) where
  perp P := (O₁.perp P.1, O₂.perp P.2)
  anti h := ⟨O₁.anti h.1, O₂.anti h.2⟩
  invol P := Prod.ext (O₁.invol _) (O₂.invol _)
  disj P := Prod.ext (O₁.disj _) (O₂.disj _)

theorem prod_atom {x : L₁ × L₂} : IsAtom x ↔ x.1 = ⊥ ∧ IsAtom x.2 ∨ IsAtom x.1 ∧ x.2 = ⊥ := by
  obtain ⟨a, b⟩ := x
  constructor
  · intro h
    have key : ∀ {y : L₁ × L₂}, y ≤ (a, b) → y = ⊥ ∨ y = (a, b) := fun hy => h.le_iff.1 hy
    rcases key (y := (a, ⊥)) ⟨le_rfl, bot_le⟩ with k | k
    · have a0 : a = ⊥ := congrArg Prod.fst k
      subst a0
      refine Or.inl ⟨rfl, fun e => h.1 (Prod.ext rfl e), fun c hc => ?_⟩
      rcases key (y := (⊥, c)) ⟨le_rfl, hc.le⟩ with k | k
      · exact congrArg Prod.snd k
      · exact absurd (congrArg Prod.snd k) hc.ne
    · have b0 : (⊥ : L₂) = b := congrArg Prod.snd k
      subst b0
      refine Or.inr ⟨⟨fun e => h.1 (Prod.ext e rfl), fun c hc => ?_⟩, rfl⟩
      rcases key (y := (c, ⊥)) ⟨hc.le, le_rfl⟩ with k | k
      · exact congrArg Prod.fst k
      · exact absurd (congrArg Prod.fst k) hc.ne
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h1 : a = ⊥ := h1
      subst h1
      refine ⟨fun e => h2.1 (congrArg Prod.snd e), fun y hy => ?_⟩
      have y1 : y.1 = ⊥ := le_bot_iff.1 hy.le.1
      rcases h2.le_iff.1 hy.le.2 with k | k
      · exact Prod.ext y1 k
      · exact absurd (Prod.ext y1 k) hy.ne
    · have h2 : b = ⊥ := h2
      subst h2
      refine ⟨fun e => h1.1 (congrArg Prod.fst e), fun y hy => ?_⟩
      have y2 : y.2 = ⊥ := le_bot_iff.1 hy.le.2
      rcases h1.le_iff.1 hy.le.1 with k | k
      · exact Prod.ext k y2
      · exact absurd (Prod.ext k y2) hy.ne

/-- a point of the factor on the left -/
def inl (a : Point L₁) : Point (L₁ × L₂) := ⟨(a.1, ⊥), prod_atom.2 (Or.inr ⟨a.2, rfl⟩)⟩
/-- a point of the factor on the right -/
def inr (b : Point L₂) : Point (L₁ × L₂) := ⟨(⊥, b.1), prod_atom.2 (Or.inl ⟨rfl, b.2⟩)⟩

theorem point_cases (x : Point (L₁ × L₂)) : (∃ a, x = inl a) ∨ ∃ b, x = inr b := by
  obtain ⟨⟨a, b⟩, hx⟩ := x
  rcases prod_atom.1 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨⟨b, h2⟩, Subtype.ext (Prod.ext h1 rfl)⟩
  · exact Or.inl ⟨⟨a, h1⟩, Subtype.ext (Prod.ext rfl h2)⟩

/-- **A product can carry different exponents on its factors**: from two transition probabilities, on the points
    of the factor on the left the grade is the `γ₁`-th power of the one, and on those of the factor on the right
    the `γ₂`-th power of the other.  So the lattice in `Geometry.three_cases_high` has to be irreducible. -/
theorem prod_grade {O₁ : Ortho L₁} {O₂ : Ortho L₂} {p₁ : Point L₁ → L₁ → ℝ} {p₂ : Point L₂ → L₂ → ℝ}
    (h₁ : O₁.IsTransition p₁) (h₂ : O₂.IsTransition p₂) {γ₁ γ₂ : ℝ} (g₁ : 0 < γ₁) (g₂ : 0 < γ₂) :
    ∃ g : Point (L₁ × L₂) → L₁ × L₂ → ℝ, (O₁.prod O₂).IsGrade g ∧ (∀ a P, g (inl a) P = p₁ a P.1 ^ γ₁) ∧
      ∀ b P, g (inr b) P = p₂ b P.2 ^ γ₂ := by
  classical
  let g : Point (L₁ × L₂) → L₁ × L₂ → ℝ := fun x P =>
    if h : IsAtom x.1.1 then p₁ ⟨x.1.1, h⟩ P.1 ^ γ₁ else if h : IsAtom x.1.2 then p₂ ⟨x.1.2, h⟩ P.2 ^ γ₂ else 0
  have gl : ∀ a P, g (inl a) P = p₁ a P.1 ^ γ₁ := fun a P => dif_pos (show IsAtom (inl (L₂ := L₂) a).1.1 from a.2)
  have gr : ∀ b P, g (inr b) P = p₂ b P.2 ^ γ₂ := fun b P => by
    show (if h : IsAtom (inr (L₁ := L₁) b).1.1 then _ else _) = _
    rw [dif_neg (show ¬ IsAtom (inr (L₁ := L₁) b).1.1 from fun h => h.1 rfl)]
    exact dif_pos (show IsAtom (inr (L₁ := L₁) b).1.2 from b.2)
  refine ⟨g, ?_, gl, gr⟩
  constructor
  · intro x P
    rcases point_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [gl]; exact Real.rpow_nonneg (h₁.nonneg _ _) _
    · rw [gr]; exact Real.rpow_nonneg (h₂.nonneg _ _) _
  · intro x P
    rcases point_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [gl]; exact Real.rpow_le_one (h₁.nonneg _ _) (h₁.le_one _ _) g₁.le
    · rw [gr]; exact Real.rpow_le_one (h₂.nonneg _ _) (h₂.le_one _ _) g₂.le
  · intro x P
    rcases point_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · rw [gl, Real.rpow_eq_zero (h₁.nonneg _ _) g₁.ne', h₁.zero_iff]
      exact ⟨fun h => ⟨h, bot_le⟩, fun h => h.1⟩
    · rw [gr, Real.rpow_eq_zero (h₂.nonneg _ _) g₂.ne', h₂.zero_iff]
      exact ⟨fun h => ⟨bot_le, h⟩, fun h => h.2⟩
  · intro x P Q hQ hx y hy
    rcases point_cases x with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · have ha : ¬ a.1 ≤ O₁.perp P.1 := fun h => hx ⟨h, bot_le⟩
      have h1 : y.1.1 = O₁.foot a.1 P.1 := congrArg Prod.fst hy
      have h2 : y.1.2 = ⊥ := by
        have : y.1.2 = (⊥ ⊔ O₂.perp P.2) ⊓ P.2 := congrArg Prod.snd hy
        rw [this, bot_sup_eq, inf_comm]; exact O₂.disj _
      rcases point_cases y with ⟨a', rfl⟩ | ⟨b', rfl⟩
      · rw [gl, gl, gl, ← Real.mul_rpow (h₁.nonneg _ _) (h₁.nonneg _ _)]
        rw [h₁.chain a P.1 Q.1 hQ.1 ha a' h1]
      · exact absurd h2 b'.2.1
    · have hb : ¬ b.1 ≤ O₂.perp P.2 := fun h => hx ⟨bot_le, h⟩
      have h1 : y.1.2 = O₂.foot b.1 P.2 := congrArg Prod.snd hy
      have h2 : y.1.1 = ⊥ := by
        have : y.1.1 = (⊥ ⊔ O₁.perp P.1) ⊓ P.1 := congrArg Prod.fst hy
        rw [this, bot_sup_eq, inf_comm]; exact O₁.disj _
      rcases point_cases y with ⟨a', rfl⟩ | ⟨b', rfl⟩
      · exact absurd h2 a'.2.1
      · rw [gr, gr, gr, ← Real.mul_rpow (h₂.nonneg _ _) (h₂.nonneg _ _)]
        rw [h₂.chain b P.2 Q.2 hQ.2 hb b' h1]

end Ortho

end ChainLaw
