import Answers.Proofs.Answers
import Reconstruction.Proofs.Limits.Frame

/-!
# Rankings by numbers

A `Machine` says of every state what number each answer has and to which state it leads.  The number of a sequence is the product of
the numbers of its answers.  The probabilities of a `World` are of this kind: `World.machine`.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Plausibility

/-- answers with numbers: `p x Q` is the number of the answer `Q` in the state `x`, and `next x Q` is the state to which it leads -/
structure Machine (A X : Type*) where
  no : A → A
  no_no : ∀ Q, no (no Q) = Q
  next : X → A → Option X
  p : X → A → ℝ
  start : X
  nonneg : ∀ x Q, 0 ≤ p x Q
  split : ∀ x Q, p x Q + p x (no Q) = 1
  none_iff : ∀ x Q, next x Q = none ↔ p x Q = 0

namespace Machine

variable {A X : Type*} (M : Machine A X)

/-- the number of a sequence -/
def val : X → List A → ℝ
  | _, [] => 1
  | x, Q :: v => M.p x Q * (match M.next x Q with
    | none => 0
    | some y => val y v)

theorem val_nil (x : X) : M.val x [] = 1 := rfl

theorem val_cons {x y : X} {Q : A} (h : M.next x Q = some y) (v : List A) : M.val x (Q :: v) = M.p x Q * M.val y v := by
  show M.p x Q * _ = _; rw [h]

theorem val_cons_none {x : X} {Q : A} (h : M.next x Q = none) (v : List A) : M.val x (Q :: v) = 0 := by
  show M.p x Q * _ = _; rw [(M.none_iff x Q).1 h, zero_mul]

theorem p_pos {x y : X} {Q : A} (h : M.next x Q = some y) : 0 < M.p x Q :=
  lt_of_le_of_ne (M.nonneg x Q) fun k => by rw [(M.none_iff x Q).2 k.symm] at h; cases h

theorem val_one (x : X) (Q : A) : M.val x [Q] = M.p x Q := by
  cases h : M.next x Q with
  | none => rw [M.val_cons_none h, (M.none_iff x Q).1 h]
  | some y => rw [M.val_cons h, val_nil, mul_one]

theorem val_nonneg (x : X) (v : List A) : 0 ≤ M.val x v := by
  induction v generalizing x with
  | nil => exact zero_le_one
  | cons Q v ih =>
    cases h : M.next x Q with
    | none => rw [M.val_cons_none h]
    | some y => rw [M.val_cons h]; exact mul_nonneg (M.nonneg x Q) (ih y)

theorem val_append {x y : X} {v : List A} (h : Run M.next x v = some y) (u : List A) : M.val x (v ++ u) = M.val x v * M.val y u := by
  induction v generalizing x with
  | nil => cases h; rw [val_nil, one_mul]; rfl
  | cons Q v ih =>
    cases k : M.next x Q with
    | none => simp [Run, k] at h
    | some z =>
      have h' : Run M.next z v = some y := by simpa [Run, k] using h
      rw [List.cons_append, M.val_cons k, M.val_cons k, ih h', mul_assoc]

theorem val_none {x : X} {v : List A} (h : Run M.next x v = none) : M.val x v = 0 := by
  induction v generalizing x with
  | nil => cases h
  | cons Q v ih =>
    cases k : M.next x Q with
    | none => exact M.val_cons_none k v
    | some z =>
      have h' : Run M.next z v = none := by simpa [Run, k] using h
      rw [M.val_cons k, ih h', mul_zero]

theorem val_append_none {x : X} {v : List A} (h : Run M.next x v = none) (u : List A) : M.val x (v ++ u) = 0 :=
  M.val_none (run_append_none h u)

theorem val_pos {x y : X} {v : List A} (h : Run M.next x v = some y) : 0 < M.val x v := by
  induction v generalizing x with
  | nil => exact one_pos
  | cons Q v ih =>
    cases k : M.next x Q with
    | none => simp [Run, k] at h
    | some z =>
      have h' : Run M.next z v = some y := by simpa [Run, k] using h
      rw [M.val_cons k]; exact mul_pos (M.p_pos k) (ih h')

theorem val_pos_iff (x : X) (v : List A) : 0 < M.val x v ↔ ∃ y, Run M.next x v = some y := by
  constructor
  · intro h
    cases k : Run M.next x v with
    | none => rw [M.val_none k] at h; exact absurd h (lt_irrefl _)
    | some y => exact ⟨y, rfl⟩
  · rintro ⟨y, h⟩; exact M.val_pos h

theorem val_split (x : X) (v : List A) (Q : A) : M.val x (v ++ [Q]) + M.val x (v ++ [M.no Q]) = M.val x v := by
  cases h : Run M.next x v with
  | none => rw [M.val_append_none h, M.val_append_none h, M.val_none h, add_zero]
  | some y => rw [M.val_append h, M.val_append h, M.val_one, M.val_one, ← mul_add, M.split, mul_one]

theorem p_le_one (x : X) (Q : A) : M.p x Q ≤ 1 := by have := M.split x Q; have := M.nonneg x (M.no Q); linarith

theorem val_times {x : X} {u : List A} (h : Run M.next x u = some x) (n : ℕ) (t : List A) :
    M.val x (times n u ++ t) = M.val x u ^ n * M.val x t := by
  induction n with
  | zero => rw [pow_zero, one_mul]; rfl
  | succ n ih =>
    show M.val x ((u ++ times n u) ++ t) = _
    rw [List.append_assoc, M.val_append h, ih, pow_succ]; ring

/-- an answer is certain after it -/
def Again : Prop := ∀ {x Q y}, M.next x Q = some y → M.next y (M.no Q) = none

theorem val_again (ag : M.Again) (x : X) (v : List A) (Q : A) (u : List A) : M.val x (v ++ [Q, M.no Q] ++ u) = 0 := by
  refine M.val_append_none ?_ u
  rw [run_append]
  cases Run M.next x v with
  | none => rfl
  | some y =>
    show (M.next y Q).bind (fun z => (M.next z (M.no Q)).bind fun y => some y) = none
    cases h : M.next y Q with
    | none => rfl
    | some z => show (M.next z (M.no Q)).bind _ = none; rw [ag h]; rfl

/-- `ans x` asks for the state `x`, and the chain law holds -/
structure Good (ans : X → A) : Prop where
  asks : ∀ x y, M.p y (ans x) = 1 ↔ y = x
  chain : ∀ x Q, M.p x Q = 1 → ∀ z, M.val z [Q, ans x] = M.val z [ans x] ∧ Run M.next z [Q, ans x] = Run M.next z [ans x]

variable {M} in
theorem Good.chain_all {ans : X → A} (G : M.Good ans) {x : X} {Q : A} (h : M.p x Q = 1) (z : X) (w : List A) :
    M.val z (w ++ [Q, ans x]) = M.val z (w ++ [ans x]) ∧ Run M.next z (w ++ [Q, ans x]) = Run M.next z (w ++ [ans x]) := by
  cases k : Run M.next z w with
  | none => rw [M.val_append_none k, M.val_append_none k, run_append_none k, run_append_none k]; exact ⟨rfl, rfl⟩
  | some y =>
    rw [M.val_append k, M.val_append k, run_append_some k, run_append_some k, (G.chain x Q h y).1, (G.chain x Q h y).2]
    exact ⟨rfl, rfl⟩

/-! ### The ranking by numbers -/

/-- the sequence with the greater number is the more plausible -/
def rel (x : X) (v v' : List A) : Prop := M.val x v' ≤ M.val x v

/-- **The ranking by numbers** -/
def ranking : Plausibility A where
  no := M.no
  no_no := M.no_no
  ge w v := M.val M.start v ≤ M.val M.start w

theorem rel_hom {x y : X} {v : List A} (h : Run M.next x v = some y) (u u' : List A) : M.rel x (v ++ u) (v ++ u') ↔ M.rel y u u' := by
  unfold rel
  rw [M.val_append h, M.val_append h]
  exact mul_le_mul_iff_right₀ (M.val_pos h)

theorem rel_poss (zero : ∀ x, ∃ u, M.val x u = 0) (x : X) (v : List A) : (∃ u, ¬ M.rel x u v) ↔ ∃ y, Run M.next x v = some y := by
  rw [← M.val_pos_iff]
  constructor
  · rintro ⟨u, hu⟩; exact (M.val_nonneg x u).trans_lt (not_le.1 hu)
  · intro h; obtain ⟨u, hu⟩ := zero x; exact ⟨u, not_le.2 (by rw [hu]; exact h)⟩

theorem ranking_frame (zero : ∀ x, ∃ u, M.val x u = 0) (reach : ∀ y, ∃ w, Run M.next M.start w = some y)
    (inj : ∀ {x y}, (∀ v v', M.rel x v v' ↔ M.rel y v v') → x = y) : Frame M.ranking M.next M.start M.rel :=
  .of_rel (fun _ _ => Iff.rfl) (fun h => M.rel_hom h) (M.rel_poss zero) inj reach

theorem rel_iff {ans : X → A} (h : ∀ x y, M.p y (ans x) = 1 ↔ y = x) (x y : X) : M.rel y [ans x] [] ↔ y = x := by
  rw [← h]; unfold rel
  rw [M.val_nil, M.val_one]; exact ⟨fun h => le_antisymm (M.p_le_one _ _) h, fun h => h.ge⟩

theorem rel_inj {ans : X → A} (h : ∀ x y, M.p y (ans x) = 1 ↔ y = x) {x y : X} (k : ∀ v v', M.rel x v v' ↔ M.rel y v v') : x = y :=
  ((M.rel_iff h x y).1 ((k _ _).1 ((M.rel_iff h x x).2 rfl))).symm

variable {M} in
theorem Good.rel_iff {ans : X → A} (G : M.Good ans) (x y : X) : M.rel y [ans x] [] ↔ y = x := M.rel_iff G.asks x y

variable {M} in
theorem Good.rel_inj {ans : X → A} (G : M.Good ans) {x y : X} (h : ∀ v v', M.rel x v v' ↔ M.rel y v v') : x = y := M.rel_inj G.asks h

variable {M} in
theorem Good.zero {ans : X → A} (G : M.Good ans) (ag : M.Again) (x : X) : ∃ u, M.val x u = 0 :=
  ⟨_, M.val_again ag x [] (ans x) []⟩

theorem ranks (ag : M.Again) (Q : A) : M.ranking.Ranks where
  total w v := le_total _ _
  transitive w v u h k := le_trans k h
  start := ⟨[] ++ [Q, M.no Q] ++ [], fun h => by
    have h' : (1 : ℝ) ≤ M.val M.start ([] ++ [Q, M.no Q] ++ []) := h
    rw [M.val_again ag] at h'; exact not_le.2 one_pos h'⟩
  again v w Q u := by
    show M.val M.start (w ++ [Q, M.no Q] ++ u) ≤ _
    rw [M.val_again ag]; exact M.val_nonneg _ _
  reverse w Q S h := by
    show M.val M.start (w ++ [M.no Q]) ≤ M.val M.start (w ++ [M.no S])
    have h' : M.val M.start (w ++ [S]) ≤ M.val M.start (w ++ [Q]) := h
    have := M.val_split M.start w Q; have := M.val_split M.start w S; linarith

theorem ranking_chain {ans : X → A} (G : M.Good ans) (F : Frame M.ranking M.next M.start M.rel) : Chain (F.ask ans) := by
  refine F.chain ans fun x Q hQ w => ?_
  have h : M.p x Q = 1 := le_antisymm (M.p_le_one _ _) (by have h' : M.val x [] ≤ M.val x [Q] := hQ; rwa [M.val_one] at h')
  have := (G.chain_all h M.start w).1
  exact ⟨this.ge, this.le⟩

end Machine

/-- **An advantage adds up**, if the numbers decide. -/
theorem Frame.addsUp {A X : Type*} {R : Plausibility A} {M : Machine A X} {rel : X → List A → List A → Prop} (F : Frame R M.next M.start rel)
    (h1 : ∀ x v v', M.val x v' < M.val x v → rel x v v')
    (h2 : ∀ x u v, Run M.next x u = some x → Run M.next x v = some x → M.val x u ≤ M.val x v → rel x v u) : R.AddsUp := by
  intro s u v t hu hv k ht
  obtain ⟨x, rfl⟩ := F.states.surjective s
  rw [F.leads_iff] at hu hv
  have pt := (M.val_pos_iff x t).2 ((F.possible_iff x t).1 ht)
  have pu := M.val_pos hu
  have pv := M.val_pos hv
  have lt : M.val x v < M.val x u := not_le.1 fun j => k (h2 x u v hu hv j)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pt ((div_lt_one pu).2 lt)
  refine ⟨n, h1 x _ _ ?_⟩
  have e := M.val_times hv n []
  rw [List.append_nil, M.val_nil, mul_one] at e
  rw [M.val_times hu, e]
  rw [div_pow, div_lt_iff₀ (by positivity)] at hn
  linarith

/-! ### The probabilities of a world -/

open Classical in
/-- the machine of a world -/
def _root_.ChainLaw.World.machine {A : Type*} (W : World A) : Machine A W.State where
  no := W.no
  no_no := W.no_no
  next x Q := if h : 0 < x.prob [Q] then some (x.run [Q] h) else none
  p x Q := x.prob [Q]
  start := World.own W
  nonneg x Q := x.prob_nonneg _
  split x Q := x.prob_one Q
  none_iff x Q := by
    by_cases h : 0 < x.prob [Q]
    · rw [dif_pos h]; exact iff_of_false (by simp) h.ne'
    · rw [dif_neg h]; exact iff_of_true rfl (le_antisymm (not_lt.1 h) (x.prob_nonneg _))

namespace Base

variable {A : Type*} {W : World A}

theorem next_pos {x : W.State} {Q : A} (h : 0 < x.prob [Q]) : W.machine.next x Q = some (x.run [Q] h) := dif_pos h

theorem next_zero {x : W.State} {Q : A} (h : ¬ 0 < x.prob [Q]) : W.machine.next x Q = none := dif_neg h

theorem val (x : W.State) (v : List A) : W.machine.val x v = x.prob v := by
  induction v generalizing x with
  | nil => exact x.prob_nil.symm
  | cons Q v ih =>
    by_cases h : 0 < x.prob [Q]
    · rw [W.machine.val_cons (next_pos h), ih, x.prob_cons Q v h]; rfl
    · rw [W.machine.val_cons_none (next_zero h), x.prob_cons_zero Q v (le_antisymm (not_lt.1 h) (x.prob_nonneg _))]

theorem run (x y : W.State) (v : List A) : Run W.machine.next x v = some y ↔ World.Leads x v y := by
  induction v generalizing x with
  | nil => rw [World.leads_nil]; exact ⟨fun h => by cases h; rfl, fun h => by rw [h]; rfl⟩
  | cons Q v ih =>
    rw [World.leads_cons]
    by_cases h : 0 < x.prob [Q]
    · show (W.machine.next x Q).bind _ = _ ↔ _
      rw [next_pos h]
      exact ⟨fun k => ⟨h, (ih _).1 k⟩, fun ⟨_, k⟩ => (ih _).2 k⟩
    · show (W.machine.next x Q).bind _ = _ ↔ _
      rw [next_zero h]
      exact ⟨fun k => (by cases k), fun ⟨k, _⟩ => absurd k h⟩

theorem again : W.machine.Again := by
  intro x Q y h
  have l := (run x y [Q]).1 (by rw [run_one]; exact h)
  refine (W.machine.none_iff y _).2 ?_
  show y.prob [W.no Q] = 0
  have := x.prob_again [] Q
  rw [List.nil_append] at this
  rw [l.2]; show x.prob [Q, W.no Q] / _ = 0; rw [this, zero_div]

variable {ans : W.State → A} (H : W.Premise1 ans)
include H

theorem end_eq {x z s : W.State} {v : List A} (h : World.Leads z (v ++ [ans x]) s) : s = x := by
  refine (H.certain x s).1 ?_
  have h1 := s.prob_one (ans x)
  have h2 : s.prob [W.no (ans x)] = 0 := by
    rw [h.2, List.append_assoc]
    have := z.prob_again v (ans x)
    show z.prob (v ++ ([ans x] ++ [W.no (ans x)])) / _ = 0
    rw [show [ans x] ++ [W.no (ans x)] = [ans x, W.no (ans x)] from rfl, this, zero_div]
  linarith

theorem good : W.machine.Good ans where
  asks x y := H.certain x y
  chain x Q hQ z := by
    have e : z.prob [Q, ans x] = z.prob [ans x] := H.chain' hQ z
    refine ⟨by rw [val, val, e], ?_⟩
    by_cases p : 0 < z.prob [ans x]
    · have p' : 0 < z.prob [Q, ans x] := by rw [e]; exact p
      have l := World.leads_iff.2 ⟨p, rfl⟩
      have l' := World.leads_iff.2 ⟨p', rfl⟩
      have e1 := end_eq H (v := []) l
      have e2 := end_eq H (v := [Q]) l'
      rw [e1] at l; rw [e2] at l'
      rw [(run _ _ _).2 l, (run _ _ _).2 l']
    · have n : ∀ {v : List A}, ¬ 0 < z.prob v → Run W.machine.next z v = none := fun {v} h => by
        cases k : Run W.machine.next z v with
        | none => rfl
        | some y => exact absurd ((run _ _ _).1 k).1 h
      rw [n p, n (by rw [e]; exact p)]

omit H in
theorem reach (x : W.State) : ∃ w, Run W.machine.next W.machine.start w = some x := by
  obtain ⟨w, hw, h⟩ := x.2
  exact ⟨w, (run _ _ _).2 ⟨hw, h⟩⟩

theorem frame : Frame W.machine.ranking W.machine.next W.machine.start W.machine.rel :=
  W.machine.ranking_frame ((good H).zero again) reach (good H).rel_inj

end Base

end ChainLaw.Plausibility
