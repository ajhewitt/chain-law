import Reconstruction.Proofs.Cost

/-!
# States of a ranking

What the setting and the premises say of states: an answer is certain if its no is impossible, exclusion is symmetric, every
answer leads to the state that asks for it, and there is a way from every state to every other.
-/

set_option autoImplicit false

namespace ChainLaw.Plausibility

/-- the rules of a ranking in the form in which the proofs use them, together with `Premise1.cost` -/
class Ranked {A : Type*} (R : Plausibility A) : Prop where
  total : R.Total
  trans : R.Transitive
  cost : ∀ w Q, R.ge w (w ++ [Q])
  again : ∀ v w Q, R.ge v (w ++ [Q, R.no Q])
  reverse : R.Reverse

variable {A : Type*} {R : Plausibility A}

theorem Premise1.ranked {ans : R.State → A} (K : R.Ranks) (H : R.Premise1 ans) (T : R.Premise2 ans) : R.Ranked where
  total := K.total
  trans := K.transitive
  cost := H.cost K T
  again := K.again
  reverse := K.reverse

/-- the same if a no right after its yes is impossible whatever follows -/
theorem Premise1.ranked_of_after {ans : R.State → A} (K : R.Ranks) (H : R.Premise1 ans)
    (ag : ∀ v w Q u, R.ge v (w ++ [Q, R.no Q] ++ u)) : R.Ranked where
  total := K.total
  trans := K.transitive
  cost := (Rules.mk K H).cost_of ((Rules.mk K H).stays_of_after ag)
  again := K.again
  reverse := K.reverse

/-! ### What needs no rule -/

namespace State

theorem ext' {x y : R.State} (h : ∀ v v', x.1 v v' ↔ y.1 v v') : x = y :=
  Subtype.ext (funext fun v => funext fun v' => propext (h v v'))

/-- the state after a possible sequence -/
def after (x : R.State) (v : List A) (h : x.Possible v) : R.State :=
  ⟨fun u u' => x.1 (v ++ u) (v ++ u'), by
    obtain ⟨w, hw, e⟩ := x.2
    obtain ⟨t, ht⟩ := h
    refine ⟨w ++ v, ⟨w ++ t, fun k => ht ((e t v).2 k)⟩, fun u u' => ?_⟩
    rw [List.append_assoc, List.append_assoc]; exact e _ _⟩

theorem leads_after (x : R.State) (v : List A) (h : x.Possible v) : Leads x v (x.after v h) := ⟨h, fun _ _ => Iff.rfl⟩

end State

theorem Leads.eq {x y z : R.State} {v : List A} (h : Leads x v y) (h' : Leads x v z) : y = z :=
  State.ext' fun u u' => (h.2 u u').trans (h'.2 u u').symm

theorem Leads.eq_after {x y : R.State} {v : List A} (h : Leads x v y) : y = x.after v h.1 := h.eq (x.leads_after v h.1)

theorem Leads.app {x y z : R.State} {v u : List A} (h : Leads x v y) (k : Leads y u z) : Leads x (v ++ u) z := by
  refine ⟨?_, fun s s' => ?_⟩
  · obtain ⟨t, ht⟩ := k.1
    exact ⟨v ++ t, fun j => ht ((h.2 t u).2 j)⟩
  · rw [k.2, h.2, List.append_assoc, List.append_assoc]

variable (R) in
/-- the state in which no question has been put -/
def ownOf (h : R.Possible []) : R.State := ⟨R.ge, [], h, fun _ _ => Iff.rfl⟩

/-! ### With the rules -/

variable [k : R.Ranked]

theorem total (w v : List A) : R.ge w v ∨ R.ge v w := k.total w v
theorem trans {w v u : List A} (h : R.ge w v) (h' : R.ge v u) : R.ge w u := k.trans w v u h h'
theorem cost (w : List A) (Q : A) : R.ge w (w ++ [Q]) := k.cost w Q
theorem again (v w : List A) (Q : A) : R.ge v (w ++ [Q, R.no Q]) := k.again v w Q
theorem again_after (v w : List A) (Q : A) (u : List A) : R.ge v (w ++ [Q, R.no Q] ++ u) := by
  induction u using List.reverseRecOn with
  | nil => simpa using again v w Q
  | append_singleton u S ih => exact trans ih (by simpa using cost (w ++ [Q, R.no Q] ++ u) S)
theorem reverse (w : List A) (Q S : A) (h : R.ge (w ++ [Q]) (w ++ [S])) : R.ge (w ++ [R.no S]) (w ++ [R.no Q]) :=
  k.reverse w Q S h

theorem refl (w : List A) : R.ge w w := (total w w).elim id id

theorem cost' (w v : List A) : R.ge w (w ++ v) := by
  induction v using List.reverseRecOn with
  | nil => rw [List.append_nil]; exact refl w
  | append_singleton v Q ih => rw [← List.append_assoc]; exact trans ih (cost _ Q)

namespace State

variable (x : R.State)

theorem total (v v' : List A) : x.1 v v' ∨ x.1 v' v := by
  obtain ⟨w, -, h⟩ := x.2; rw [h, h]; exact Plausibility.total _ _

theorem refl (v : List A) : x.1 v v := (x.total v v).elim id id

theorem trans {u v t : List A} : x.1 u v → x.1 v t → x.1 u t := by
  obtain ⟨w, -, h⟩ := x.2; rw [h, h, h]; exact Plausibility.trans

theorem cost (v u : List A) : x.1 v (v ++ u) := by
  obtain ⟨w, -, h⟩ := x.2; rw [h, ← List.append_assoc]; exact cost' _ _

theorem top (v : List A) : x.1 [] v := x.cost [] v

theorem again (u v : List A) (Q : A) : x.1 u (v ++ [Q, R.no Q]) := by
  obtain ⟨w, -, h⟩ := x.2; rw [h, ← List.append_assoc]; exact Plausibility.again _ _ _

theorem reverse (v : List A) (Q S : A) : x.1 (v ++ [Q]) (v ++ [S]) → x.1 (v ++ [R.no S]) (v ++ [R.no Q]) := by
  obtain ⟨w, -, h⟩ := x.2; simp only [h, ← List.append_assoc]; exact Plausibility.reverse _ _ _

variable {x}

theorem Possible.left {v u : List A} (h : x.Possible (v ++ u)) : x.Possible v := by
  obtain ⟨t, ht⟩ := h; exact ⟨t, fun k => ht (x.trans k (x.cost v u))⟩

/-- what is more plausible than something possible is possible -/
theorem Possible.mono {v u : List A} (h : x.Possible v) (k : x.1 u v) : x.Possible u := by
  obtain ⟨t, ht⟩ := h; exact ⟨t, fun j => ht (x.trans j k)⟩

theorem least {v : List A} (h : ¬ x.Possible v) (u : List A) : x.1 u v := by
  by_contra k; exact h ⟨u, k⟩

theorem possible_nil (x : R.State) : x.Possible [] := by
  obtain ⟨w, ⟨v, hv⟩, h⟩ := x.2
  by_contra k
  have hw : ∀ u, R.ge (w ++ u) (w ++ []) := fun u => (h u []).1 (least k u)
  -- a sequence that is not possible is below everything
  have : Nonempty A := by
    by_contra no
    have e : ∀ l : List A, l = [] := fun l => by
      cases l with
      | nil => rfl
      | cons Q _ => exact absurd ⟨Q⟩ no
    exact hv (by rw [e v, e w]; exact Plausibility.refl [])
  obtain ⟨Q⟩ := this
  have := hw [Q, R.no Q]
  rw [List.append_nil] at this
  exact hv (Plausibility.trans (Plausibility.again v w Q) this)

end State

theorem Leads.nil (x : R.State) : Leads x [] x := ⟨x.possible_nil, fun _ _ => Iff.rfl⟩

/-- if a state exists, then the empty sequence is possible -/
theorem State.nil_possible (x : R.State) : R.Possible [] := by
  obtain ⟨w, ⟨v, hv⟩, -⟩ := x.2; exact ⟨v, fun j => hv (Plausibility.trans j (cost' [] w))⟩

/-- every state is reached from the own state -/
theorem State.reached (x : R.State) : ∃ w, Leads (ownOf R x.nil_possible) w x := by
  obtain ⟨w, hw, h⟩ := x.2; exact ⟨w, hw, h⟩

namespace Premise1

variable {ans : R.State → A} (H : R.Premise1 ans)
include H

theorem self (x : R.State) : x.Certain (ans x) := (H.certain x x).2 rfl

/-- the chain law in a state -/
theorem chain_at {y : R.State} {Q : A} (hy : y.Certain Q) (x : R.State) (v : List A) :
    x.1 (v ++ [Q, ans y]) (v ++ [ans y]) ∧ x.1 (v ++ [ans y]) (v ++ [Q, ans y]) := by
  obtain ⟨w, -, h⟩ := x.2
  rw [h, h, ← List.append_assoc, ← List.append_assoc]; exact H.chain y Q hy _

/-- what follows a sequence is possible after it -/
theorem after_possible {x y : R.State} {v u : List A} (h : Leads x v y) : y.Possible u ↔ x.Possible (v ++ u) := by
  constructor
  · rintro ⟨t, ht⟩; exact ⟨v ++ t, fun k => ht ((h.2 t u).2 k)⟩
  · rintro ⟨t, ht⟩
    refine ⟨[ans x, R.no (ans x)], fun k => ht ?_⟩
    exact x.trans (x.again t v (ans x)) ((h.2 _ _).1 k)

/-- if the no is impossible, the yes is certain -/
theorem certain_of {x : R.State} {Q : A} (h : ¬ x.Possible [R.no Q]) : x.Certain Q := by
  have := x.reverse [] (R.no (ans x)) (R.no Q) (x.least h _)
  rw [R.no_no, R.no_no] at this
  exact x.trans this (H.self x)

theorem certain_after {x y : R.State} {Q : A} (h : Leads x [Q] y) : y.Certain Q := by
  refine H.certain_of fun k => ?_
  obtain ⟨t, ht⟩ := (H.after_possible h).1 k
  exact ht (x.again t [] Q)

theorem leads_self (x : R.State) : Leads x [ans x] x := by
  have p : x.Possible [ans x] := x.possible_nil.mono (H.self x)
  have := x.leads_after _ p
  rwa [(H.certain x _).1 (H.certain_after this)] at this

/-- if the yes is certain, the no is impossible -/
theorem no_of_certain {x : R.State} {Q : A} (h : x.Certain Q) : ¬ x.Possible [R.no Q] := by
  have k : ¬ x.Possible [R.no (ans x)] := fun k => by
    obtain ⟨t, ht⟩ := (H.after_possible (H.leads_self x)).1 k
    exact ht (x.again t [] (ans x))
  intro j
  exact k (j.mono (x.reverse [] Q (ans x) (x.trans h (x.top _))))

theorem certain_iff {x : R.State} {Q : A} : x.Certain Q ↔ ¬ x.Possible [R.no Q] := ⟨H.no_of_certain, H.certain_of⟩

theorem certain_no_iff {x : R.State} {Q : A} : x.Certain (R.no Q) ↔ ¬ x.Possible [Q] := by
  rw [H.certain_iff, R.no_no]

/-- a certain answer changes nothing -/
theorem leads_of_certain {x : R.State} {Q : A} (h : x.Certain Q) : Leads x [Q] x := by
  have p : x.Possible [Q] := x.possible_nil.mono h
  have l := x.leads_after _ p
  have : (x.after [Q] p).Certain (ans x) := (l.2 _ _).2 (x.trans (x.trans (H.chain_at h x []).1 (H.self x)) (x.top _))
  rwa [(H.certain x _).1 this] at l

/-- **an answer is as plausible as the one that asks for the state to which it leads**, and both lead there -/
theorem step {x y : R.State} {Q : A} (h : Leads x [Q] y) : Leads x [ans y] y ∧ x.1 [Q] [ans y] ∧ x.1 [ans y] [Q] := by
  have c := H.chain_at (H.certain_after h) x []
  have s : x.1 [Q, ans y] [Q] := (h.2 [ans y] []).1 (H.self y)
  have t1 : x.1 [ans y] [Q] := x.trans c.2 s
  have t2 : x.1 [Q] [ans y] := x.trans (x.cost [Q] [ans y]) c.1
  have p : x.Possible [ans y] := h.1.mono t1
  have l := x.leads_after _ p
  rw [(H.certain y _).1 (H.certain_after l)] at l
  exact ⟨l, t2, t1⟩

theorem leads_ans {x y : R.State} (h : x.Possible [ans y]) : Leads x [ans y] y := by
  have l := x.leads_after _ h
  rwa [(H.certain y _).1 (H.certain_after l)] at l

/-- **exclusion is symmetric** -/
theorem symm {x y : R.State} (h : Excludes ans x y) : Excludes ans y x := by
  have c : x.Certain (R.no (ans y)) := H.certain_no_iff.2 h
  have n : ¬ y.Possible [R.no (ans y)] := H.no_of_certain (H.self y)
  intro k
  exact n (State.Possible.left (u := [ans x]) (k.mono (H.chain_at c y []).1))

/-- a sequence that costs nothing changes nothing -/
theorem eq_of_free {x y : R.State} {v : List A} (h : Leads x v y) (k : x.1 v []) : y = x := by
  induction v generalizing x with
  | nil => exact h.eq (.nil x)
  | cons Q v ih =>
    have c : x.Certain Q := x.trans (x.cost [Q] v) k
    have l := H.leads_of_certain c
    have h' : Leads x v y := ⟨(H.after_possible l).2 h.1, fun u u' => (h.2 u u').trans (l.2 (v ++ u) (v ++ u')).symm⟩
    exact ih h' ((l.2 v []).2 (x.trans k (x.top _)))

/-- **There is a way from every state to every other.** -/
theorem conn (x y : R.State) : ∃ v, Leads x v y := by
  have back : ∀ (w : List A) (x z : R.State), Leads x w z → ∃ v, Leads z v x := by
    intro w
    induction w with
    | nil => intro x z h; rw [h.eq (.nil x)]; exact ⟨[], .nil x⟩
    | cons Q w ih =>
      intro x z h
      have p : x.Possible [Q] := State.Possible.left (u := w) h.1
      have l := x.leads_after _ p
      have h' : Leads (x.after [Q] p) w z :=
        ⟨(H.after_possible l).2 h.1, fun u u' => (h.2 u u').trans (l.2 (w ++ u) (w ++ u')).symm⟩
      obtain ⟨v, hv⟩ := ih _ _ h'
      have s := (H.step l).1
      have : (x.after [Q] p).Possible [ans x] := by
        by_contra k; exact H.symm k s.1
      exact ⟨v ++ [ans x], hv.app (H.leads_ans this)⟩
  obtain ⟨w, hw⟩ := x.reached
  obtain ⟨w', hw'⟩ := y.reached
  obtain ⟨v, hv⟩ := back w _ x hw
  exact ⟨v ++ w', hv.app hw'⟩

end Premise1

end ChainLaw.Plausibility
