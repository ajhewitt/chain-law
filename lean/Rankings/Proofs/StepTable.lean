import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Rankings.Proofs.Group
import Rankings.Proofs.Numbers
import Shared.Words.Grades

/-!
# From a ranking to a table of numbers

Rules (R1)–(R5) give every possible step a cost.  Measured from the least cost of the ways from `a`, the costs
give a table of grades as in `Geometry.table_geometry`.  This is a part of `Rankings.hilbert_space` and
`Rankings.three_states`.  That the cost of a step does not depend on the past follows from rule (R4) alone.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw.Excl

variable {X : Type u} {E : Excl X} {a : X}

/-- the exclusion of what is left of `x` after a no to `b` leaves `b` -/
theorem Leaves.back {x b z : X} (h : E.Leaves x b z) (xb : ¬ E.perp x b)
    (ex : ∀ {x z : X}, x ≠ z → ∃ w, E.Leaves x z w) (xz : x ≠ z) : E.Leaves x z b := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨E.symm h1, xb, fun y yz => ⟨fun k => ?_, fun k => ?_⟩⟩
  · exact (h3 y (E.symm k)).1 (E.symm yz)
  · -- the state `w` that the exclusion of `z` leaves is `b`
    obtain ⟨w, w1, w2, w3⟩ := ex xz
    by_cases e : w = b
    · rw [← e]; exact (w3 y yz).2 k
    exfalso
    obtain ⟨t, t1, t2, t3⟩ := ex e
    have tz : E.perp t z := (t3 z h1).2 w1
    have xt : E.perp x t := (h3 t t1).1 (E.symm tz)
    exact t2 ((w3 t tz).2 xt)

/-- **what is left after a no is implied**: for `x ≠ b` and `y ⊥ b`, `z` is implied between `x` and `y`. -/
theorem Leaves.implied {x b z : X} (h : E.Leaves x b z) (xb : x ≠ b)
    (ex : ∀ {x z : X}, x ≠ z → ∃ w, E.Leaves x z w) {y : X} (hy : E.perp y b) : E.Implied x z y := by
  by_cases xz : x = z
  · exact Or.inl xz.symm
  · refine Or.inr ⟨Ne.symm xz, b, h.back (fun k => ?_) ex xz, hy⟩
    -- if `x ⊥ b`, then nothing changes
    obtain ⟨t, t1, t2, t3⟩ := ex (Ne.symm xz)
    have tb : E.perp t b := by
      have := (t3 b (E.symm k)).2 h.1
      exact this
    have tz : E.perp z t := (h.2.2 t tb).2 (E.symm t1)
    exact t2 tz

variable (E) in
/-- **what a table of numbers has to do with a relation of exclusion** -/
structure Costs (a : X) (w : X → X → ℝ) : Prop where
  self : ∀ x, w x x = 0
  chain : ∀ {x z y : X}, ¬ E.perp x y → ¬ E.perp x z → ¬ E.perp z y → E.Implied x z y → w x z + w z y = w x y

/-- the cost of a sequence -/
def Seq.cost {x y : X} (w : X → X → ℝ) : E.Seq x y → ℝ
  | nil _ => 0
  | cons (y := y) x _ _ S => w x y + S.cost w

theorem Seq.cost_app {x y z : X} (w : X → X → ℝ) (U : E.Seq x y) (V : E.Seq y z) :
    (U.app V).cost w = U.cost w + V.cost w := by
  induction U with
  | nil => exact (zero_add _).symm
  | cons x ne h S ih => show w _ _ + (S.app V).cost w = w _ _ + S.cost w + _; rw [ih, add_assoc]

theorem Seq.cost_step {x y : X} {w : X → X → ℝ} (self : ∀ x, w x x = 0) (h : ¬ E.perp x y) :
    (Seq.step h).cost w = w x y := by
  by_cases e : x = y
  · subst e; rw [Seq.step_self, self]; rfl
  · rw [Seq.step_ne h e]; show w x y + 0 = _; rw [add_zero]

theorem Seq.cost_val {x y : X} (ω : X → X → Multiplicative ℝ) (U : E.Seq x y) :
    U.cost (fun x y => (ω x y).toAdd) = (U.val ω).toAdd := by
  induction U with
  | nil => rfl
  | cons x ne h S ih =>
    show (ω _ _).toAdd + S.cost _ = (S.val ω * ω _ _).toAdd
    rw [ih, toAdd_mul, add_comm]

namespace Ranking

variable {R : E.Ranking a}

/-- **Costs of the steps.**  If the returns have numbers that are added, and that rank them, then every step has a cost
    such that the returns are ranked by the sums of the costs of their steps, and the costs obey the chain law.  Used are
    (R1) and (R4). -/
theorem exists_costs_of (h1 : R.R1) (h4 : R.R4) (conn : ∀ x y, Nonempty (E.Seq x y)) {ν : E.Seq a a → ℝ}
    (add : ∀ U V, ν (U.app V) = ν U + ν V) (ord : ∀ U V : E.Seq a a, R.ge U.fr V.fr ↔ ν U ≤ ν V) (ν0 : ∀ U, 0 ≤ ν U) :
    ∃ w : X → X → ℝ, E.Costs a w ∧ (∀ U : E.Seq a a, 0 ≤ U.cost w) ∧
      ∀ U V : E.Seq a a, R.ge U.fr V.fr ↔ U.cost w ≤ V.cost w := by
  -- the difference of two ways to `a` does not depend on the past
  have swap : ∀ {x : X} (A B : E.Seq x a) (P P' : E.Seq a x),
      ν (P.app A) + ν (P'.app B) = ν (P'.app A) + ν (P.app B) := by
    intro x A B P P'
    -- `(P' A)(P A)` ties with `(P A)(P' A)`
    have key : ∀ P P' : E.Seq a x, ν (P'.app A) + ν (P.app B) ≤ ν (P.app A) + ν (P'.app B) := by
      intro P P'
      have e1 : R.ge (((P'.app A).app P).app A).fr (((P.app A).app P').app A).fr := by
        rw [ord, Seq.app_assoc, add, Seq.app_assoc, add, add_comm]
      have e2 := (h4.1 _ _ B).1 ((h4.1 _ _ A).2 e1)
      rw [ord, Seq.app_assoc, add, Seq.app_assoc, add] at e2
      exact e2
    exact le_antisymm (key P' P) (key P P')
  let φ : E.Seq a a → Multiplicative ℝ := fun U => Multiplicative.ofAdd (ν U)
  obtain ⟨ω, self, imp, val⟩ := exists_values' φ
    (fun U V => by show Multiplicative.ofAdd (ν (U.app V)) = _; rw [add, add_comm]; rfl)
    (fun {U V} h => by
      have := h1.eqv h
      exact congrArg Multiplicative.ofAdd (le_antisymm ((ord _ _).1 this.1) ((ord _ _).1 this.2))) conn
    (fun {x} A B P P' => by
      have := swap A B P P'
      apply Multiplicative.toAdd.injective
      show ν (P.app A) + -ν (P.app B) = ν (P'.app A) + -ν (P'.app B)
      linarith)
  have cost : ∀ U : E.Seq a a, U.cost (fun x y => (ω x y).toAdd) = ν U := by
    intro U
    rw [Seq.cost_val, ← val U]; rfl
  refine ⟨fun x y => (ω x y).toAdd, ⟨fun x => by rw [self]; rfl, fun xy xz zy i => ?_⟩, fun U => ?_, fun U V => ?_⟩
  · rw [← imp xy xz zy i, toAdd_mul, add_comm]
  · rw [cost]; exact ν0 U
  · rw [cost, cost]; exact ord U V

/-- **Costs of the steps**, under (R1)–(R5) -/
theorem exists_costs (t : R.Total) (h1 : R.R1) (h2 : R.R2) (h3 : R.R3) (h4 : R.R4) (h5 : R.R5)
    (conn : ∀ x y, Nonempty (E.Seq x y)) (d : ∃ L : E.Seq a a, L.length ≠ 0) :
    ∃ w : X → X → ℝ, E.Costs a w ∧ (∀ U : E.Seq a a, 0 ≤ U.cost w) ∧
      ∀ U V : E.Seq a a, R.ge U.fr V.fr ↔ U.cost w ≤ V.cost w := by
  obtain ⟨ν, add, ord, ν0, -⟩ := exists_numbers t h2 h3 h4 h5 d
  exact exists_costs_of h1 h4 conn add ord ν0

end Ranking

/-! ### The table -/

section table

variable {w : X → X → ℝ} (W : E.Costs a w) (pos : ∀ U : E.Seq a a, 0 ≤ U.cost w)
  (conn : ∀ x y, Nonempty (E.Seq x y))

/-- the least cost of the ways from `a` to `x` -/
def dist (E : Excl X) (a : X) (w : X → X → ℝ) (x : X) : ℝ := ⨅ U : E.Seq a x, U.cost w

include pos conn in
theorem bdd (x : X) : BddBelow (Set.range fun U : E.Seq a x => U.cost w) := by
  obtain ⟨G⟩ := conn x a
  refine ⟨-G.cost w, ?_⟩
  rintro _ ⟨U, rfl⟩
  have := pos (U.app G)
  rw [Seq.cost_app] at this
  show -G.cost w ≤ U.cost w
  linarith

include pos conn in
theorem dist_le {x : X} (U : E.Seq a x) : E.dist a w x ≤ U.cost w := ciInf_le (bdd pos conn x) U

include conn in
theorem exists_near (x : X) {ε : ℝ} (hε : 0 < ε) : ∃ U : E.Seq a x, U.cost w < E.dist a w x + ε := by
  have := conn a x
  exact exists_lt_of_ciInf_lt (lt_add_of_pos_right _ hε)

include W pos conn in
theorem dist_self : E.dist a w a = 0 := by
  have := conn a a
  exact le_antisymm (dist_le pos conn (.nil a)) (le_ciInf pos)

include W pos conn in
theorem dist_step {x y : X} (h : ¬ E.perp x y) : E.dist a w y ≤ E.dist a w x + w x y := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨U, hU⟩ := exists_near (w := w) (a := a) conn x hε
  have := dist_le pos conn (U.app (Seq.step h))
  rw [Seq.cost_app, Seq.cost_step W.self] at this
  linarith

open Classical in
/-- **the table of a ranking** -/
def tab (E : Excl X) (a : X) (w : X → X → ℝ) (x y : X) : ℝ :=
  if E.perp x y then 0 else Real.exp (-(E.dist a w x + w x y - E.dist a w y))

theorem tab_perp {x y : X} (h : E.perp x y) : E.tab a w x y = 0 := if_pos h
theorem tab_step {x y : X} (h : ¬ E.perp x y) :
    E.tab a w x y = Real.exp (-(E.dist a w x + w x y - E.dist a w y)) := if_neg h

theorem tab_zero {x y : X} : E.tab a w x y = 0 ↔ E.perp x y := by
  by_cases h : E.perp x y
  · exact iff_of_true (tab_perp h) h
  · rw [tab_step h]; exact iff_of_false (Real.exp_pos _).ne' h

theorem tab_pos {x y : X} (h : ¬ E.perp x y) : 0 < E.tab a w x y := by rw [tab_step h]; exact Real.exp_pos _

include W pos conn in
/-- **It is a table of grades** as in `Rankings.hilbert_space` on the trichotomy. -/
theorem tab_isGTable (rich : E.Rich3) : IsGTable (E.tab a w) where
  nonneg x y := by
    by_cases h : E.perp x y
    · rw [tab_perp h]
    · exact (tab_pos h).le
  le_one x y := by
    by_cases h : E.perp x y
    · rw [tab_perp h]; exact zero_le_one
    · rw [tab_step h, Real.exp_le_one_iff]
      have := dist_step W pos conn h
      linarith
  self_pos x := tab_pos (E.irrefl x)
  symm0 x y h := tab_perp (E.symm (tab_zero.1 h))
  conn x y := by
    obtain ⟨U⟩ := conn x y
    induction U with
    | nil => exact .refl
    | cons x ne h S ih => exact Relation.ReflTransGen.head (fun k => h (tab_zero.1 k)) ih
  three := by
    obtain ⟨b, c, d, bc, bd, cd⟩ := rich.three
    exact ⟨b, c, d, tab_perp bc, tab_perp bd, tab_perp cd⟩
  single x b xb := by
    obtain ⟨z, hz⟩ := rich.leaves xb
    have hz' := hz
    obtain ⟨z1, z2, z3⟩ := hz'
    refine ⟨z, tab_perp z1, tab_pos z2, fun y hy => ?_⟩
    have yb := tab_zero.1 hy
    by_cases xy : E.perp x y
    · rw [tab_perp xy, tab_perp ((z3 y yb).2 xy), mul_zero]
    · have zy : ¬ E.perp z y := fun k => xy ((z3 y yb).1 k)
      rw [tab_step xy, tab_step z2, tab_step zy, ← Real.exp_add]
      congr 1
      have := W.chain xy z2 zy (hz.implied xb rich.leaves yb)
      linarith

/-- the numbers along a sequence are its cost, up to the ends -/
theorem val_tab {x y : X} (U : E.Seq x y) :
    U.val (E.tab a w) = Real.exp (-(E.dist a w x + U.cost w - E.dist a w y)) := by
  induction U with
  | nil x => show (1 : ℝ) = Real.exp (-(_ + 0 - _)); rw [add_zero, sub_self, neg_zero, Real.exp_zero]
  | cons x ne h S ih =>
    show S.val _ * E.tab a w _ _ = Real.exp (-(_ + (w _ _ + S.cost w) - _))
    rw [ih, tab_step h, ← Real.exp_add]; congr 1; ring

end table

end ChainLaw.Excl
