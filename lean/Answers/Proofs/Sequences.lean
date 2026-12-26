import Mathlib.Analysis.SpecificLimits.Basic
import Answers.Premises
import Shared.Table.Table

/-!
# From sequences to a table

`Answers.table_of_states`, and the table with single exclusion that Premise (1) gives.
-/

set_option autoImplicit false

namespace ChainLaw.World

variable {A : Type*} {W : World A}

theorem mono (w v : List A) : W.P (w ++ v) ≤ W.P w := by
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v Q ih =>
    have h := W.split (w ++ v) Q
    have h2 := W.nonneg (w ++ v ++ [W.no Q])
    rw [← List.append_assoc]
    linarith

namespace State

theorem ext {x y : W.State} (h : ∀ v, x.prob v = y.prob v) : x = y := Subtype.ext (funext h)

theorem prob_nil (x : W.State) : x.prob [] = 1 := by
  obtain ⟨w, hw, h⟩ := x.2
  show x.1 [] = 1
  rw [h, List.append_nil, div_self hw.ne']

theorem prob_nonneg (x : W.State) (v : List A) : 0 ≤ x.prob v := by
  obtain ⟨w, hw, h⟩ := x.2
  show 0 ≤ x.1 v
  rw [h]; exact div_nonneg (W.nonneg _) hw.le

theorem prob_append_le (x : W.State) (v u : List A) : x.prob (v ++ u) ≤ x.prob v := by
  obtain ⟨w, hw, h⟩ := x.2
  show x.1 (v ++ u) ≤ x.1 v
  rw [h, h, ← List.append_assoc]
  exact div_le_div_of_nonneg_right (mono _ _) hw.le

theorem prob_le_one (x : W.State) (v : List A) : x.prob v ≤ 1 := by
  have := x.prob_append_le [] v
  rwa [List.nil_append, x.prob_nil] at this

theorem prob_split (x : W.State) (v : List A) (Q : A) :
    x.prob (v ++ [Q]) + x.prob (v ++ [W.no Q]) = x.prob v := by
  obtain ⟨w, hw, h⟩ := x.2
  show x.1 _ + x.1 _ = x.1 _
  rw [h, h, h, ← add_div, ← List.append_assoc, ← List.append_assoc, W.split]

theorem prob_one (x : W.State) (Q : A) : x.prob [Q] + x.prob [W.no Q] = 1 := by
  have := x.prob_split [] Q
  rwa [x.prob_nil] at this

theorem prob_again (x : W.State) (v : List A) (Q : A) : x.prob (v ++ [Q, W.no Q]) = 0 := by
  obtain ⟨w, hw, h⟩ := x.2
  show x.1 _ = 0
  rw [h, ← List.append_assoc, W.again, zero_div]

/-- The state to which a possible sequence leads. -/
noncomputable def run (x : W.State) (v : List A) (hv : 0 < x.prob v) : W.State :=
  ⟨fun u => x.prob (v ++ u) / x.prob v, by
    obtain ⟨w, hw, h⟩ := x.2
    have e : ∀ u, x.prob u = W.P (w ++ u) / W.P w := h
    have p : 0 < W.P (w ++ v) := by
      have := hv
      rw [e] at this
      exact (div_pos_iff_of_pos_right hw).1 this
    refine ⟨w ++ v, p, fun u => ?_⟩
    show x.prob (v ++ u) / x.prob v = _
    rw [e, e, List.append_assoc]
    field_simp⟩

theorem run_prob (x : W.State) (v u : List A) (hv : 0 < x.prob v) :
    (x.run v hv).prob u = x.prob (v ++ u) / x.prob v := rfl

end State

theorem leads_iff {x y : W.State} {v : List A} :
    Leads x v y ↔ ∃ h : 0 < x.prob v, y = x.run v h :=
  ⟨fun ⟨h, e⟩ => ⟨h, State.ext e⟩, fun ⟨h, e⟩ => ⟨h, fun u => by rw [e]; rfl⟩⟩

theorem leads_cons {x s : W.State} {Q : A} {v : List A} :
    Leads x (Q :: v) s ↔ ∃ h : 0 < x.prob [Q], Leads (x.run [Q] h) v s := by
  have e : Q :: v = [Q] ++ v := rfl
  constructor
  · rintro ⟨h, h2⟩
    have hQ : 0 < x.prob [Q] := lt_of_lt_of_le h (by rw [e]; exact x.prob_append_le _ _)
    refine ⟨hQ, ?_, fun u => ?_⟩
    · rw [State.run_prob]; exact div_pos h hQ
    · rw [h2, State.run_prob, State.run_prob]
      have h3 : x.prob ([Q] ++ v) ≠ 0 := h.ne'
      show x.prob ([Q] ++ v ++ u) / x.prob ([Q] ++ v) = _
      rw [List.append_assoc]; field_simp
  · rintro ⟨hQ, h1, h2⟩
    rw [State.run_prob] at h1
    have h : 0 < x.prob ([Q] ++ v) := (div_pos_iff_of_pos_right hQ).1 h1
    refine ⟨h, fun u => ?_⟩
    rw [h2, State.run_prob, State.run_prob]
    have h3 := h.ne'
    show _ = x.prob ([Q] ++ v ++ u) / x.prob ([Q] ++ v)
    rw [List.append_assoc]; field_simp

theorem leads_nil {x s : W.State} : Leads x [] s ↔ s = x := by
  constructor
  · rintro ⟨_, h⟩
    exact State.ext fun v => by rw [h, x.prob_nil, div_one]; rfl
  · rintro rfl
    exact ⟨by rw [s.prob_nil]; exact one_pos, fun u => by rw [s.prob_nil, div_one]; rfl⟩

namespace Premise1

variable {ans : W.State → A} (H : W.Premise1 ans)
include H

theorem self (x : W.State) : x.prob [ans x] = 1 := (H.certain x x).2 rfl

/-- The chain law for a state in the place of a sequence. -/
theorem chain' {y : W.State} {Q : A} (hy : y.prob [Q] = 1) (x : W.State) :
    x.prob [Q, ans y] = x.prob [ans y] := by
  obtain ⟨w, hw, h⟩ := x.2
  show x.1 _ = x.1 _
  rw [h, h, H.chain y Q hy]

omit H in
/-- After an answer it is certain. -/
theorem run_certain (x : W.State) {Q : A} (hx : 0 < x.prob [Q]) :
    (x.run [Q] hx).prob [Q] = 1 := by
  have h := (x.run [Q] hx).prob_one Q
  have h2 : (x.run [Q] hx).prob [W.no Q] = 0 := by
    rw [State.run_prob]
    have := x.prob_again [] Q
    rw [List.nil_append] at this
    show x.prob [Q, W.no Q] / _ = 0
    rw [this, zero_div]
  linarith

/-- **`Answers.table_of_states` (a).** -/
theorem prob_of_certain {y : W.State} {Q : A} (hy : y.prob [Q] = 1) (x : W.State)
    (hx : 0 < x.prob [Q]) : x.prob [ans y] = x.prob [Q] * (x.run [Q] hx).prob [ans y] := by
  rw [State.run_prob, mul_div_cancel₀ _ hx.ne', ← H.chain' hy]; rfl

theorem prob_of_certain_zero {y : W.State} {Q : A} (hy : y.prob [Q] = 1) (x : W.State)
    (hx : x.prob [Q] = 0) : x.prob [ans y] = 0 := by
  rw [← H.chain' hy]
  have := x.prob_append_le [Q] [ans y]
  rw [hx] at this
  exact le_antisymm this (x.prob_nonneg _)

/-- **`Answers.table_of_states` (b).** -/
theorem prob_run (x : W.State) {Q : A} (hx : 0 < x.prob [Q]) :
    x.prob [ans (x.run [Q] hx)] = x.prob [Q] := by
  rw [H.prob_of_certain (run_certain x hx) x hx, H.self, mul_one]

theorem run_of_certain (x : W.State) {Q : A} (hx : x.prob [Q] = 1) :
    x.run [Q] (by rw [hx]; exact one_pos) = x := by
  have h0 : 0 < x.prob [Q] := by rw [hx]; exact one_pos
  have h := H.prob_of_certain hx x h0
  rw [H.self, hx, one_mul] at h
  exact (H.certain x _).1 h.symm

/-- **`Answers.table_of_states` (c)**, one direction. -/
theorem excludes_symm {x y : W.State} (h : x.prob [ans y] = 0) : y.prob [ans x] = 0 := by
  have h1 : x.prob [W.no (ans y)] = 1 := by have := x.prob_one (ans y); linarith
  refine H.prob_of_certain_zero h1 y ?_
  have := y.prob_one (ans y)
  rw [H.self] at this; linarith

theorem no_pos {x b : W.State} (h : x ≠ b) : 0 < x.prob [W.no (ans b)] := by
  have h1 := x.prob_one (ans b)
  have h2 : x.prob [ans b] < 1 :=
    lt_of_le_of_ne (x.prob_le_one _) fun k => h ((H.certain b x).1 k)
  linarith

theorem no_self (b : W.State) : b.prob [W.no (ans b)] = 0 := by
  have h1 := b.prob_one (ans b)
  rw [H.self] at h1; linarith

end Premise1

open Classical in
/-- What the no to `b` leaves of `x`. -/
noncomputable def leave (ans : W.State → A) (b x : W.State) : W.State :=
  if h : 0 < x.prob [W.no (ans b)] then x.run _ h else x

theorem reach {ans : W.State → A} (H : W.Premise1 ans) (x : W.State) :
    Relation.ReflTransGen (fun x y : W.State => x.prob [ans y] ≠ 0) (own W) x := by
  obtain ⟨w, hw, h⟩ := x.2
  have key : ∀ (w : List A) (hw : 0 < (own W).prob w),
      Relation.ReflTransGen (fun x y : W.State => x.prob [ans y] ≠ 0) (own W)
        ((own W).run w hw) := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
      intro hw
      have : (own W).run [] hw = own W := (leads_nil.1 (leads_iff.2 ⟨hw, rfl⟩))
      rw [this]
    | append_singleton w Q ih =>
      intro hw
      have hw' : 0 < (own W).prob w := lt_of_lt_of_le hw ((own W).prob_append_le _ _)
      have hQ : 0 < ((own W).run w hw').prob [Q] := by
        rw [State.run_prob]; exact div_pos hw hw'
      have e : (own W).run (w ++ [Q]) hw = ((own W).run w hw').run [Q] hQ := by
        refine State.ext fun u => ?_
        rw [State.run_prob, State.run_prob, State.run_prob, State.run_prob, List.append_assoc]
        field_simp
      rw [e]
      refine (ih hw').tail ?_
      rw [H.prob_run]; exact hQ.ne'
  have hw' : 0 < (own W).prob w := hw
  have e : x = (own W).run w hw' := State.ext h
  rw [e]; exact key w hw'

/-- **The table of a world**, with single exclusion. -/
noncomputable def Premise1.table {ans : W.State → A} (H : W.Premise1 ans) : Table W.State where
  p x y := x.prob [ans y]
  nonneg x y := x.prob_nonneg _
  le_one x y := x.prob_le_one _
  self := H.self
  eq_of_one h := (H.certain _ _).1 h
  symm0 := H.excludes_symm
  lv := leave ans
  lv_self b := by unfold leave; rw [dif_neg]; rw [H.no_self]; exact lt_irrefl _
  lv_perp {b x} hx := by
    unfold leave
    rw [dif_pos (H.no_pos hx), State.run_prob]
    have := x.prob_again [] (W.no (ans b))
    rw [W.no_no, List.nil_append] at this
    show x.prob [W.no (ans b), ans b] / _ = 0
    rw [this, zero_div]
  p_lv {b x} hx := by
    unfold leave
    rw [dif_pos (H.no_pos hx), H.prob_run]
    have := x.prob_one (ans b); linarith
  single {b x y} hx hy := by
    unfold leave
    have h1 : y.prob [W.no (ans b)] = 1 := by have := y.prob_one (ans b); linarith
    rw [dif_pos (H.no_pos hx), H.prob_of_certain h1 x (H.no_pos hx)]
    have := x.prob_one (ans b)
    congr 1; linarith
  own := own W
  reach := reach H

theorem Premise1.leads_no {ans : W.State → A} (H : W.Premise1 ans) {x b s : W.State} {v : List A} :
    Leads x (W.no (ans b) :: v) s ↔ x ≠ b ∧ Leads (H.table.lv b x) v s := by
  rw [leads_cons]
  constructor
  · rintro ⟨h, h2⟩
    refine ⟨?_, ?_⟩
    · rintro rfl; rw [H.no_self] at h; exact lt_irrefl _ h
    · show Leads (leave ans b x) v s
      unfold leave; rwa [dif_pos h]
  · rintro ⟨hx, h2⟩
    refine ⟨H.no_pos hx, ?_⟩
    have : leave ans b x = x.run _ (H.no_pos hx) := by unfold leave; rw [dif_pos (H.no_pos hx)]
    rw [← this]; exact h2

end ChainLaw.World
