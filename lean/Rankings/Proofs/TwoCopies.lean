import Rankings.Proofs.RulesOneToThree
import Rankings.Proofs.Transport

/-!
# Condition (X1) is needed

If the states are two copies of the rays of a space and
every state of one copy excludes every state of the other, then only (X1) fails.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Excl

variable {X : Type*} (E : Excl X)

/-- **two copies** that exclude each other -/
def twice : Excl (X ⊕ X) where
  perp
    | .inl x, .inl y => E.perp x y
    | .inr x, .inr y => E.perp x y
    | _, _ => True
  symm {x y} h := by
    rcases x with x | x <;> rcases y with y | y
    · exact E.symm h
    · trivial
    · trivial
    · exact E.symm h
  irrefl x := by rcases x with x | x <;> exact E.irrefl x

variable {E}

theorem twice_ll {x y : X} : E.twice.perp (.inl x) (.inl y) ↔ E.perp x y := Iff.rfl
theorem twice_rr {x y : X} : E.twice.perp (.inr x) (.inr y) ↔ E.perp x y := Iff.rfl
theorem twice_lr (x y : X) : E.twice.perp (.inl x) (.inr y) := trivial
theorem twice_rl (x y : X) : E.twice.perp (.inr x) (.inl y) := trivial

/-- no step leads from one copy to the other -/
theorem twice_not_conn (x y : X) : ¬ Nonempty (E.twice.Seq (.inl x) (.inr y)) := by
  rintro ⟨U⟩
  have key : ∀ {p q : X ⊕ X} (_ : E.twice.Seq p q), p.isLeft = q.isLeft := by
    intro p q U
    induction U with
    | nil => rfl
    | cons x ne h P ih =>
      rename_i y z
      rw [← ih]
      rcases x with x | x <;> rcases y with y | y
      · rfl
      · exact absurd (twice_lr x y) h
      · exact absurd (twice_rl x y) h
      · rfl
  exact absurd (key U) (by simp)

/-- the swap of the two copies -/
theorem twice_swap {x y : X ⊕ X} : E.twice.perp x.swap y.swap ↔ E.twice.perp x y := by
  rcases x with x | x <;> rcases y with y | y <;> rfl

theorem Leaves.inl {x z w : X} (h : E.Leaves x z w) : E.twice.Leaves (.inl x) (.inl z) (.inl w) := by
  refine ⟨h.1, h.2.1, fun y hy => ?_⟩
  rcases y with y | y
  · exact h.2.2 y hy
  · exact iff_of_true (twice_lr w y) (twice_lr x y)

/-- **(X2) holds for the two copies.** -/
theorem twice_leaves (l : ∀ {x z : X}, x ≠ z → ∃ w, E.Leaves x z w) {x z : X ⊕ X} (ne : x ≠ z) : ∃ w, E.twice.Leaves x z w := by
  rcases x with x | x <;> rcases z with z | z
  · obtain ⟨w, h⟩ := l (x := x) (z := z) fun k => ne (congrArg _ k)
    exact ⟨_, h.inl⟩
  · exact ⟨.inl x, twice_lr x z, E.irrefl x, fun y _ => Iff.rfl⟩
  · exact ⟨.inr x, twice_rl x z, E.irrefl x, fun y _ => Iff.rfl⟩
  · obtain ⟨w, h⟩ := l (x := x) (z := z) fun k => ne (congrArg _ k)
    refine ⟨.inr w, h.1, h.2.1, fun y hy => ?_⟩
    rcases y with y | y
    · exact iff_of_true (twice_rl w y) (twice_rl x y)
    · exact h.2.2 y hy

/-- **(X3) holds for the two copies.** -/
theorem twice_four (h : ∃ a b c d, E.perp a b ∧ E.perp a c ∧ E.perp a d ∧ E.perp b c ∧ E.perp b d ∧ E.perp c d) :
    ∃ a b c d, E.twice.perp a b ∧ E.twice.perp a c ∧ E.twice.perp a d ∧ E.twice.perp b c ∧ E.twice.perp b d ∧ E.twice.perp c d := by
  obtain ⟨a, b, c, d, h⟩ := h
  exact ⟨.inl a, .inl b, .inl c, .inl d, h⟩

/-- the numbers of the steps, within each copy -/
def twiceVal (c : X → X → ℝ) : X ⊕ X → X ⊕ X → ℝ
  | .inl x, .inl y => c x y
  | .inr x, .inr y => c x y
  | _, _ => 0

variable {c : X → X → ℝ}

theorem twice_wts (W : Wts E c) : Wts E.twice (twiceVal c) where
  self x := by rcases x with x | x <;> exact W.self x
  comm x y := by rcases x with x | x <;> rcases y with y | y <;> first | exact W.comm x y | rfl
  pos {x y} h := by
    rcases x with x | x <;> rcases y with y | y
    · exact W.pos h
    · exact absurd (twice_lr x y) h
    · exact absurd (twice_rl x y) h
    · exact W.pos h
  lt {x y} ne h := by
    rcases x with x | x <;> rcases y with y | y
    · exact W.lt (fun k => ne (congrArg _ k)) h
    · exact absurd (twice_lr x y) h
    · exact absurd (twice_rl x y) h
    · exact W.lt (fun k => ne (congrArg _ k)) h
  near x μ hμ := by
    rcases x with x | x
    · obtain ⟨y, h1, h2, h3⟩ := W.near x μ hμ
      exact ⟨.inl y, fun k => h1 (Sum.inl.inj k), h2, h3⟩
    · obtain ⟨y, h1, h2, h3⟩ := W.near x μ hμ
      exact ⟨.inr y, fun k => h1 (Sum.inr.inj k), h2, h3⟩

theorem twice_chain (zero : ∀ {x y}, E.perp x y → c x y = 0) (ch : Chain E c) : Chain E.twice (twiceVal c) := by
  -- it is enough to begin in the copy on the left
  have key : ∀ (x : X) (z y : X ⊕ X), E.twice.Implied (.inl x) z y →
      twiceVal c z y * twiceVal c (.inl x) z = twiceVal c (.inl x) y := by
    intro x z y h
    rcases z with z | z <;> rcases y with y | y
    · -- all in the copy on the left
      refine ch ?_
      rcases h with h | ⟨ne, w, h, yw⟩
      · exact Or.inl (Sum.inl.inj h)
      · rcases w with w | w
        · exact Or.inr ⟨fun k => ne (congrArg _ k), w, ⟨h.1, h.2.1, fun y hy => h.2.2 (.inl y) hy⟩, yw⟩
        · exact absurd (twice_lr x w) h.2.1
    · show 0 * _ = 0; rw [zero_mul]
    · -- the exclusion of `z` leaves `x`
      show 0 * 0 = c x y
      rcases h with h | ⟨ne, w, h, yw⟩
      · exact absurd h (by simp)
      · rcases w with w | w
        · have : ∀ t, E.perp w t ↔ E.perp x t := fun t => h.2.2 (.inl t) (twice_lr t z)
          rw [zero ((this y).1 (E.symm yw)), mul_zero]
        · exact absurd (twice_lr x w) h.2.1
    · show _ * 0 = 0; rw [mul_zero]
  have sw : Same E.twice E.twice Sum.swap Sum.swap := ⟨Sum.swap_swap, Sum.swap_swap, fun x y => twice_swap.symm⟩
  have vs : ∀ x y : X ⊕ X, twiceVal c x.swap y.swap = twiceVal c x y := by
    intro x y; rcases x with x | x <;> rcases y with y | y <;> rfl
  intro x z y h
  rcases x with x | x
  · exact key x z y h
  · have := key x z.swap y.swap (sw.implied h)
    rw [show (Sum.inl x : X ⊕ X) = (Sum.inr x : X ⊕ X).swap from rfl, vs, vs, vs] at this
    exact this

theorem twice_half {a : X} (h : Half E c a) : Half E.twice (twiceVal c) (.inl a) := by
  obtain ⟨b, u, ba, au, h⟩ := h
  have on : ∀ y : X ⊕ X, y ∈ E.twice.Line (.inl a) (.inl b) → ∃ y₀, y = .inl y₀ ∧ y₀ ∈ E.Line a b := by
    intro y hy
    rcases y with y | y
    · exact ⟨y, rfl, fun t ta tb => hy (.inl t) ta tb⟩
    · exact absurd (hy (.inr y) (twice_rl y a) (twice_rl y b)) (E.irrefl y)
  refine ⟨.inl b, .inl u, fun k => ba (Sum.inl.inj k), au, fun y y' hy hy' yy ya ay ay' => ?_⟩
  obtain ⟨y₀, rfl, m⟩ := on y hy
  obtain ⟨y₀', rfl, m'⟩ := on y' hy'
  exact h y₀ y₀' m m' yy (fun k => ya (congrArg _ k)) ay ay'

open Herm in
/-- **(X1) is needed**: for two copies of the rays of `ℂ⁴` the other conditions hold, and the ranking by the
    Born weight satisfies the six rules. -/
theorem needed_X1 : (¬ ∀ x y, Nonempty (C4.excl.twice.Seq x y)) ∧ (∀ {x z}, x ≠ z → ∃ w, C4.excl.twice.Leaves x z w) ∧
    (∃ a b c d, C4.excl.twice.perp a b ∧ C4.excl.twice.perp a c ∧ C4.excl.twice.perp a d ∧ C4.excl.twice.perp b c ∧
      C4.excl.twice.perp b d ∧ C4.excl.twice.perp c d) ∧
    let R : C4.excl.twice.Ranking (.inl (e1 ℂ)) := Ranking.byProd (twiceVal C4.pr)
    R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6 := by
  have W := twice_wts C4_wts
  have zero : ∀ {x y}, C4.excl.perp x y → C4.pr x y = 0 := fun {x y} h => by
    have := (C4_space.perp x y).1 h
    show C4.wt _ _ = 0
    unfold wt; rw [show C4.form (vec x) (vec y) = 0 from this, norm_zero]; simp
  exact ⟨fun h => twice_not_conn (e1 ℂ) (e1 ℂ) (h _ _), fun ne => twice_leaves C4_rich.leaves ne, twice_four C4_rich.four,
    Ranking.byVal_total _, W.r1 (twice_chain zero C4_chain), W.r2, W.r3, W.r4, W.r5, W.r6 (twice_half (C4_half _))⟩

end ChainLaw.Excl
