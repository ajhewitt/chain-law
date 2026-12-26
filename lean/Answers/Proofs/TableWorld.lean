import Answers.Proofs.Sequences

/-!
# The world of a table with single exclusion

The converse of `Answers.table_of_states`: every table with single exclusion is that of a world with (1).
The questions are those for the states.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Table

variable {X : Type*} (T : Table X)

/-- The probability of a sequence of yeses and noes in the state `x`. -/
def run : X → List (X × Bool) → ℝ
  | _, [] => 1
  | x, (y, true) :: w => T.p x y * run y w
  | x, (y, false) :: w => (1 - T.p x y) * run (T.lv y x) w

/-- Where it leads. -/
def stop : X → List (X × Bool) → X
  | x, [] => x
  | _, (y, true) :: w => stop y w
  | x, (y, false) :: w => stop (T.lv y x) w

theorem run_nonneg (x : X) (w : List (X × Bool)) : 0 ≤ T.run x w := by
  induction w generalizing x with
  | nil => exact zero_le_one
  | cons l w ih =>
    obtain ⟨y, b⟩ := l
    cases b
    · exact mul_nonneg (by have := T.le_one x y; linarith) (ih _)
    · exact mul_nonneg (T.nonneg x y) (ih _)

theorem run_le_one (x : X) (w : List (X × Bool)) : T.run x w ≤ 1 := by
  induction w generalizing x with
  | nil => exact le_rfl
  | cons l w ih =>
    obtain ⟨y, b⟩ := l
    cases b
    · exact mul_le_one₀ (by have := T.nonneg x y; linarith) (T.run_nonneg _ w) (ih _)
    · exact mul_le_one₀ (T.le_one x y) (T.run_nonneg _ w) (ih _)

theorem run_append (x : X) (w v : List (X × Bool)) :
    T.run x (w ++ v) = T.run x w * T.run (T.stop x w) v := by
  induction w generalizing x with
  | nil => exact (one_mul _).symm
  | cons l w ih =>
    obtain ⟨y, b⟩ := l
    cases b
    · show (1 - T.p x y) * T.run _ (w ++ v) = (1 - T.p x y) * T.run _ w * _
      rw [ih, mul_assoc]; rfl
    · show T.p x y * T.run _ (w ++ v) = T.p x y * T.run _ w * _
      rw [ih, mul_assoc]; rfl

theorem run_yes (x y : X) : T.run x [(y, true)] = T.p x y := mul_one _
theorem run_no (x y : X) : T.run x [(y, false)] = 1 - T.p x y := mul_one _

/-- After a no to `y` the yes to `y` is impossible. -/
theorem no_yes (x y : X) : (1 - T.p x y) * T.p (T.lv y x) y = 0 := by
  by_cases h : x = y
  · subst h; rw [T.self]; ring
  · rw [T.lv_perp h, mul_zero]

/-- **The world of a table**: the answers are the yes and the no to every state. -/
def world : World (X × Bool) where
  no l := (l.1, !l.2)
  no_no l := by obtain ⟨y, b⟩ := l; show (y, !!b) = _; rw [Bool.not_not]
  no_ne l h := by
    obtain ⟨y, b⟩ := l
    have k : (!b) = b := (Prod.mk.inj h).2
    cases b
    · exact absurd k (by decide)
    · exact absurd k (by decide)
  P := T.run T.own
  nonneg := T.run_nonneg _
  le_one := T.run_le_one _
  nil := rfl
  split w l := by
    obtain ⟨y, b⟩ := l
    rw [T.run_append, T.run_append, ← mul_add]
    cases b
    · show _ * (T.run _ [(y, false)] + T.run _ [(y, true)]) = _
      rw [T.run_yes, T.run_no]; ring
    · show _ * (T.run _ [(y, true)] + T.run _ [(y, false)]) = _
      rw [T.run_yes, T.run_no]; ring
  again w l := by
    obtain ⟨y, b⟩ := l
    rw [T.run_append]
    cases b
    · show _ * ((1 - T.p _ y) * T.run (T.lv y _) [(y, true)]) = 0
      rw [T.run_yes, T.no_yes, mul_zero]
    · show _ * (T.p _ y * T.run y [(y, false)]) = 0
      rw [T.run_no, T.self]; ring

/-- Every state can be reached. -/
theorem reached (x : X) : ∃ w, 0 < T.run T.own w ∧ T.stop T.own w = x := by
  have stop_append : ∀ (x : X) (w v : List (X × Bool)), T.stop x (w ++ v) = T.stop (T.stop x w) v := by
    intro x w v
    induction w generalizing x with
    | nil => rfl
    | cons l w ih => obtain ⟨y, b⟩ := l; cases b <;> exact ih _
  induction T.reach x with
  | refl => exact ⟨[], one_pos, rfl⟩
  | tail _ h ih =>
    obtain ⟨w, hw, e⟩ := ih
    refine ⟨w ++ [(_, true)], ?_, by rw [stop_append]; rfl⟩
    rw [T.run_append, e, T.run_yes]
    exact mul_pos hw (lt_of_le_of_ne (T.nonneg _ _) (Ne.symm h))

open World

/-- **Every table with single exclusion is that of a world with (1).** -/
theorem world_one : ∃ st : X ≃ T.world.State, (∀ x v, (st x).prob v = T.run x v) ∧
    T.world.Premise1 fun s => (st.symm s, true) := by
  let f : X → T.world.State := fun x => ⟨T.run x, by
    obtain ⟨w, hw, hx⟩ := T.reached x
    refine ⟨w, hw, fun v => ?_⟩
    show T.run x v = T.run T.own (w ++ v) / T.run T.own w
    rw [T.run_append, hx, mul_div_cancel_left₀ _ hw.ne']⟩
  have hf : ∀ x v, (f x).prob v = T.run x v := fun _ _ => rfl
  have p1 : ∀ x y, (f x).prob [(y, true)] = T.p x y := fun x y => T.run_yes x y
  have inj : Function.Injective f := by
    intro x y h
    have := p1 x x
    rw [h, p1, T.self] at this
    exact (T.eq_of_one this).symm
  have sur : Function.Surjective f := by
    rintro ⟨s, w, hw, hs⟩
    refine ⟨T.stop T.own w, State.ext fun v => ?_⟩
    have hw' : 0 < T.run T.own w := hw
    show T.run _ v = s v
    rw [hs]
    show _ = T.run T.own (w ++ v) / T.run T.own w
    rw [T.run_append, mul_div_cancel_left₀ _ hw'.ne']
  let st := Equiv.ofBijective f ⟨inj, sur⟩
  refine ⟨st, hf, ⟨fun s s' => ?_, fun s Q hQ w => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := st.surjective s
    obtain ⟨y, rfl⟩ := st.surjective s'
    rw [st.symm_apply_apply]
    show (f y).prob [(x, true)] = 1 ↔ _
    rw [p1]
    exact ⟨fun h => by rw [T.eq_of_one h], fun h => by rw [st.injective h, T.self]⟩
  · obtain ⟨x, rfl⟩ := st.surjective s
    rw [st.symm_apply_apply]
    obtain ⟨y, b⟩ := Q
    show T.run T.own (w ++ [(y, b), (x, true)]) = T.run T.own (w ++ [(x, true)])
    rw [T.run_append, T.run_append, T.run_yes]
    congr 1
    have hQ' : T.run x [(y, b)] = 1 := hQ
    cases b
    · rw [T.run_no] at hQ'
      have xy : T.p x y = 0 := by linarith
      show (1 - T.p _ y) * T.run (T.lv y _) [(x, true)] = _
      rw [T.run_yes, ← T.no_eq xy]
    · rw [T.run_yes] at hQ'
      rw [T.eq_of_one hQ']
      show T.p _ y * T.run y [(y, true)] = _
      rw [T.run_yes, T.self, mul_one]

end ChainLaw.Table
