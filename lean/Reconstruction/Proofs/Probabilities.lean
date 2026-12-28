import Answers.Proofs.Sequences
import Reconstruction.Proofs.Ranking

/-!
# The probabilities

The numbers of the table are multiplied along a sequence of answers.  They are the probabilities of a `World`: the numbers of an
answer and of its no add up to one, for every answer and not only for those that ask for a state.  What is less probable is
less plausible, and the states are those of the ranking.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Plausibility

variable {A : Type*} {R : Plausibility A} [R.Ranked] {ans : R.State → A}

open Classical in
/-- the number of a sequence of answers in a state -/
def run (T : Table R.State) : R.State → List A → ℝ
  | _, [] => 1
  | x, Q :: w => if h : x.Possible [Q] then T.p x (x.after [Q] h) * run T (x.after [Q] h) w else 0

namespace Premise1

variable (H : R.Premise1 ans) {T : Table R.State} (zero : ∀ x y, T.p x y = 0 ↔ Excludes ans x y)

theorem run_step {x y : R.State} {Q : A} (h : Leads x [Q] y) (w : List A) : run T x (Q :: w) = T.p x y * run T y w := by
  unfold run; rw [dif_pos h.1, ← h.eq_after]; cases w <;> rfl

theorem run_none {x : R.State} {Q : A} (h : ¬ x.Possible [Q]) (w : List A) : run T x (Q :: w) = 0 := by
  unfold run; rw [dif_neg h]

theorem run_nonneg (x : R.State) (w : List A) : 0 ≤ run T x w := by
  induction w generalizing x with
  | nil => exact zero_le_one
  | cons Q w ih =>
    by_cases h : x.Possible [Q]
    · rw [run_step (x.leads_after _ h)]; exact mul_nonneg (T.nonneg _ _) (ih _)
    · rw [run_none h]

include H zero in
theorem p_pos {x y : R.State} {Q : A} (h : Leads x [Q] y) : 0 < T.p x y :=
  lt_of_le_of_ne (T.nonneg _ _) fun k => (zero x y).1 k.symm (H.step h).1.1

/-- the rest of a possible sequence -/
theorem tail_leads {x y z : R.State} {Q : A} {w : List A} (l : Leads x [Q] y) (h : Leads x (Q :: w) z) (H : R.Premise1 ans) :
    Leads y w z :=
  ⟨(H.after_possible l).2 h.1, fun u u' => (h.2 u u').trans (l.2 (w ++ u) (w ++ u')).symm⟩

include H zero in
theorem run_pos {x : R.State} {w : List A} : 0 < run T x w ↔ x.Possible w := by
  induction w generalizing x with
  | nil => exact iff_of_true one_pos x.possible_nil
  | cons Q w ih =>
    by_cases h : x.Possible [Q]
    · have l := x.leads_after _ h
      rw [run_step l, mul_pos_iff_of_pos_left (H.p_pos zero l), ih, H.after_possible l]; rfl
    · rw [run_none h]
      exact iff_of_false (lt_irrefl _) fun k => h (State.Possible.left (u := w) k)

include H zero in
theorem run_zero {x : R.State} {w : List A} (h : ¬ x.Possible w) : run T x w = 0 :=
  le_antisymm (not_lt.1 fun k => h ((H.run_pos zero).1 k)) (run_nonneg x w)

include H in
/-- one sequence after the other -/
theorem run_append {x y : R.State} {w : List A} (h : Leads x w y) (v : List A) : run T x (w ++ v) = run T x w * run T y v := by
  induction w generalizing x with
  | nil => rw [h.eq (.nil x)]; exact (one_mul _).symm
  | cons Q w ih =>
    have l := x.leads_after [Q] (State.Possible.left (u := w) h.1)
    rw [List.cons_append, run_step l, run_step l, ih (tail_leads l h H), mul_assoc]

include H zero in
/-- the number of the answer that asks for a state -/
theorem run_ans (x y : R.State) : run T x [ans y] = T.p x y := by
  by_cases h : x.Possible [ans y]
  · rw [run_step (H.leads_ans h)]; exact mul_one _
  · rw [run_none h, (zero x y).2 h]

theorem run_one {x y : R.State} {Q : A} (h : Leads x [Q] y) : run T x [Q] = T.p x y := (run_step h []).trans (mul_one _)

variable {o : R.State} (ad : R.AddsUp) (two : ∃ b c : R.State, b ≠ c)
  (gt : ∀ U V : H.excl.From o, V.2.val T.p < U.2.val T.p → (H.rank o).gt U V)

include ad two in
/-- a possible sequence of answers ties with a sequence of states with the same number -/
theorem exists_states {x : R.State} {w : List A} (h : Leads o w x) :
    ∃ U : H.excl.Seq o x, U.val T.p = run T o w ∧ o.1 w (H.word U) ∧ o.1 (H.word U) w := by
  induction w using List.reverseRecOn generalizing x with
  | nil => rw [h.eq (.nil o)]; exact ⟨.nil o, rfl, o.refl _, o.refl _⟩
  | append_singleton w Q ih =>
    have p : o.Possible w := h.1.left
    have l := o.leads_after w p
    set y := o.after w p
    obtain ⟨U, hU, t1, t2⟩ := ih l
    have lQ : Leads y [Q] x := ⟨(H.after_possible l).2 h.1, fun u u' => by
      rw [h.2, l.2, List.append_assoc, List.append_assoc]⟩
    obtain ⟨la, a1, a2⟩ := H.step lQ
    have yx : ¬ H.excl.perp y x := not_not.2 la.1
    have lU := H.leads_word U
    have hs := H.costly two
    refine ⟨U.app (Excl.Seq.step yx), ?_, ?_, ?_⟩
    · rw [Excl.Seq.val_app, Excl.Seq.val_step _ _ T.self, hU, H.run_append l, run_one lQ, mul_comm]
    · rw [H.word_app]
      exact o.trans ((l.2 _ _).1 a1) (o.trans ((H.continues ad lU l la hs).1 t1) ((lU.2 _ _).1 (H.word_step yx).2))
    · rw [H.word_app]
      exact o.trans ((lU.2 _ _).1 (H.word_step yx).1) (o.trans ((H.continues ad l lU la hs).1 t2) ((l.2 _ _).1 a2))

include ad two gt in
/-- **What is less probable is less plausible.** -/
theorem run_gt {w v : List A} (hw : o.Possible w) (hv : o.Possible v) (h : run T o v < run T o w) : ¬ o.1 v w := by
  obtain ⟨U, hU, u1, u2⟩ := H.exists_states (T := T) ad two (o.leads_after w hw)
  obtain ⟨V, hV, v1, v2⟩ := H.exists_states (T := T) ad two (o.leads_after v hv)
  have := (gt ⟨_, U⟩ ⟨_, V⟩ (by show V.val _ < U.val _; rw [hU, hV]; exact h)).2
  exact fun k => this (o.trans v2 (o.trans k u1))

include ad two gt zero in
/-- **the chain law, in numbers** -/
theorem run_chain {x y : R.State} {Q : A} (hy : y.Certain Q) : run T x [Q, ans y] = run T x [ans y] := by
  obtain ⟨w, hw⟩ := H.conn o x
  have c := H.chain_at hy o w
  have pw := (H.run_pos (T := T) zero).2 hw.1
  have e : ∀ v, run T o (w ++ v) = run T o w * run T x v := H.run_append hw
  have t : run T o (w ++ [Q, ans y]) = run T o (w ++ [ans y]) := by
    by_cases p : o.Possible (w ++ [ans y])
    · have p' := p.mono c.1
      refine le_antisymm (not_lt.1 fun k => H.run_gt ad two gt p' p k c.2) (not_lt.1 fun k => H.run_gt ad two gt p p' k c.1)
    · have p' : ¬ o.Possible (w ++ [Q, ans y]) := fun k => p (k.mono c.2)
      rw [H.run_zero zero p, H.run_zero zero p']
  rw [e, e] at t
  exact mul_left_cancel₀ pw.ne' t

include ad two gt zero in
/-- **An answer and its no**: their numbers add up to one. -/
theorem run_split (x : R.State) (Q : A) : run T x [Q] + run T x [R.no Q] = 1 := by
  have chain := fun {x y : R.State} {Q : A} (h : y.Certain Q) => H.run_chain zero ad two gt (x := x) h
  have rs : ∀ (x : R.State) {S : A}, x.Certain S → run T x [S] = 1 := fun x S h => by
    rw [run_one (H.leads_of_certain h), T.self]
  by_cases hQ : x.Possible [Q]
  swap
  · rw [run_none hQ, rs x (H.certain_no_iff.2 hQ), zero_add]
  by_cases hN : x.Possible [R.no Q]
  swap
  · rw [run_none hN, rs x (H.certain_iff.2 hN), add_zero]
  have ly := x.leads_after _ hQ
  have lz := x.leads_after _ hN
  set y := x.after _ hQ
  set z := x.after _ hN
  have cy := H.certain_after ly
  have cz := H.certain_after lz
  have xy : x ≠ y := fun e => H.no_of_certain (by rw [e]; exact cy) hN
  have n1 : 1 - T.p x y ≠ 0 := by have := T.lt_one xy; linarith
  -- what the no to `y` leaves of `x`
  set t := T.lv y x with ht
  have ty : T.p t y = 0 := T.lv_perp xy
  have tQ : ¬ t.Possible [Q] := by
    intro k
    have ls := t.leads_after _ k
    set s := t.after _ k
    have ts := H.p_pos zero ls
    have e1 := chain (x := t) cy
    rw [run_step ls, H.run_ans zero, H.run_ans zero, ty] at e1
    have sy : T.p s y = 0 := (mul_eq_zero.1 e1).resolve_left ts.ne'
    have e2 := chain (x := x) (H.certain_after ls)
    rw [run_step ly, H.run_ans zero, H.run_ans zero, T.symm0 sy, mul_zero, T.no_eq sy] at e2
    exact ts.ne' ((mul_eq_zero.1 e2.symm).resolve_left n1)
  have ct : t.Certain (R.no Q) := H.certain_no_iff.2 tQ
  have e3 := chain (x := x) ct
  rw [run_step lz, H.run_ans zero, H.run_ans zero, T.p_lv xy] at e3
  have zy : T.p z y = 0 := by
    have e4 := chain (x := z) cy
    rw [run_none (H.certain_no_iff.1 cz), H.run_ans zero] at e4; exact e4.symm
  rw [T.no_eq zy, mul_assoc] at e3
  have e5 : T.p t z * T.p z t = 1 := mul_left_cancel₀ n1 (e3.trans (mul_one _).symm)
  have e6 : T.p z t = 1 := le_antisymm (T.le_one _ _) (by
    have := mul_le_of_le_one_left (T.nonneg z t) (T.le_one t z)
    linarith)
  rw [run_one ly, run_one lz, T.eq_of_one e6, T.p_lv xy]; ring

variable (o) in
/-- **The probabilities of a ranking** -/
def world : World A where
  no := R.no
  no_no := R.no_no
  no_ne Q h := by
    have s := H.run_split zero ad two gt o Q
    have p : o.Possible [Q] := by
      by_contra k
      rw [h, run_none k] at s; norm_num at s
    have c := H.certain_after (o.leads_after _ p)
    have := H.no_of_certain c
    rw [h] at this
    exact this ((State.possible_nil _).mono c)
  P := run T o
  nonneg := run_nonneg o
  le_one w := by
    induction w using List.reverseRecOn with
    | nil => exact le_rfl
    | append_singleton w Q ih =>
      by_cases p : o.Possible w
      · rw [H.run_append (o.leads_after _ p)]
        have := H.run_split zero ad two gt (o.after w p) Q
        have := run_nonneg (T := T) (o.after w p) [R.no Q]
        exact mul_le_one₀ ih (run_nonneg _ _) (by linarith)
      · rw [H.run_zero zero fun k => p k.left]; exact zero_le_one
  nil := rfl
  split w Q := by
    by_cases p : o.Possible w
    · rw [H.run_append (o.leads_after _ p), H.run_append (o.leads_after _ p), ← mul_add, H.run_split zero ad two gt, mul_one]
    · rw [H.run_zero zero fun k => p k.left, H.run_zero zero fun k => p k.left, H.run_zero zero p, add_zero]
  again w Q := H.run_zero zero fun ⟨_, h⟩ => h (o.again _ _ _)

end Premise1

end ChainLaw.Plausibility
