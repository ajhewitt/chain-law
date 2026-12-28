import Mathlib.Data.List.Induction
import Reconstruction.Premises

/-!
# A further answer makes no sequence more plausible

This is not among the premises.  It follows from the rules of a ranking and Premise (1): `Premise1.cost`.
-/

set_option autoImplicit false

namespace ChainLaw.Plausibility

variable {A : Type*} {R : Plausibility A}

namespace Premise1

variable {ans : R.State → A} (K : R.Ranks) (H : R.Premise1 ans)
include K H

private theorem poss_nil (x : R.State) : x.Possible [] := by
  obtain ⟨w, ⟨v, hv⟩, h⟩ := x.2
  by_contra k
  have := (h [ans x, R.no (ans x)] []).1 (by by_contra j; exact k ⟨_, j⟩)
  rw [List.append_nil] at this
  have a := K.again v w (ans x) []
  rw [List.append_nil] at a
  exact hv (K.transitive _ _ _ a this)

private theorem tr (x : R.State) {u v t : List A} : x.1 u v → x.1 v t → x.1 u t := by
  obtain ⟨w, -, h⟩ := x.2; rw [h, h, h]; exact K.transitive _ _ _

private theorem ag (x : R.State) (t v : List A) (Q : A) (u : List A) : x.1 t (v ++ [Q, R.no Q] ++ u) := by
  obtain ⟨w, -, h⟩ := x.2
  rw [h, show w ++ (v ++ [Q, R.no Q] ++ u) = (w ++ v) ++ [Q, R.no Q] ++ u by simp only [List.append_assoc]]
  exact K.again _ _ _ _

private theorem rv (x : R.State) (Q S : A) : x.1 [Q] [S] → x.1 [R.no S] [R.no Q] := by
  obtain ⟨w, -, h⟩ := x.2; rw [h, h]; exact K.reverse _ _ _

omit K in
private theorem ch {x : R.State} {Q : A} (hQ : x.Certain Q) (y : R.State) (v : List A) :
    y.1 (v ++ [Q, ans x]) (v ++ [ans x]) ∧ y.1 (v ++ [ans x]) (v ++ [Q, ans x]) := by
  obtain ⟨w, -, h⟩ := y.2
  rw [h, h, ← List.append_assoc, ← List.append_assoc]; exact H.chain x Q hQ _

private theorem mono' {x : R.State} {v u : List A} (h : x.Possible v) (k : x.1 u v) : x.Possible u := by
  obtain ⟨t, ht⟩ := h; exact ⟨t, fun j => ht (tr K H x j k)⟩

omit K H in
/-- what a sequence leaves, if it is possible in the state `x` -/
private theorem aft (x : R.State) (v : List A) (h : x.Possible v) : ∃ y : R.State, Leads x v y := by
  obtain ⟨w, hw, e⟩ := x.2
  obtain ⟨t, ht⟩ := h
  refine ⟨⟨fun u u' => x.1 (v ++ u) (v ++ u'), w ++ v, ⟨w ++ t, fun k => ht ((e t v).2 k)⟩, fun u u' => ?_⟩, ⟨t, ht⟩, fun _ _ => Iff.rfl⟩
  rw [List.append_assoc, List.append_assoc]; exact e _ _

/-- the question of a state leads to that state -/
private theorem slf (x : R.State) : Leads x [ans x] x := by
  have s : x.Certain (ans x) := (H.certain x x).2 rfl
  obtain ⟨y, hy⟩ := aft x [ans x] (mono' K H (poss_nil K H x) s)
  have : y.Certain (ans x) := (hy.2 _ _).2 (ch H s x []).1
  rwa [(H.certain x y).1 this] at hy

private theorem top' (x : R.State) : x.1 [] [ans x] :=
  ((slf K H x).2 [] [ans x]).2 (ch H ((H.certain x x).2 rfl) x []).2

private theorem low (x : R.State) (t : List A) : x.1 t [R.no (ans x)] := by
  have := ag K H x ([ans x] ++ t) [] (ans x) []
  exact ((slf K H x).2 t [R.no (ans x)]).2 (by simpa using this)

/-- in a state, no answer is more plausible than none -/
private theorem one (x : R.State) (Q : A) : x.1 [] [Q] := by
  refine tr K H x (top' K H x) ?_
  obtain ⟨w, -, h⟩ := x.2
  rcases K.total (w ++ [ans x]) (w ++ [Q]) with k | k
  · exact (h _ _).2 k
  · have := rv K H x (R.no (ans x)) (R.no Q)
    rw [R.no_no, R.no_no] at this
    by_contra j
    -- the no to `Q` is as low as the no to the question of the state
    have l : x.1 [R.no (ans x)] [R.no Q] := rv K H x Q (ans x) ((h _ _).2 k)
    have := rv K H x (R.no Q) (R.no (ans x)) (low K H x _)
    rw [R.no_no, R.no_no] at this
    exact j this

/-- if the answer `Q` is impossible, then so is all that begins with it -/
private theorem stays (x : R.State) (Q : A) (h : ¬ x.Possible [Q]) (u : List A) : ¬ x.Possible ([Q] ++ u) := by
  have lo : ∀ t, x.1 t [Q] := fun t => by by_contra k; exact h ⟨t, k⟩
  have c : x.Certain (R.no Q) := by
    have := rv K H x (R.no (ans x)) Q (lo _)
    rw [R.no_no] at this
    exact tr K H x this ((H.certain x x).2 rfl)
  obtain ⟨y, hy⟩ := aft x [R.no Q] (mono' K H (poss_nil K H x) c)
  have : y.Certain (ans x) := (hy.2 _ _).2
    (tr K H x (ch H c x []).1 (tr K H x ((H.certain x x).2 rfl) (one K H x (R.no Q))))
  rw [(H.certain x y).1 this] at hy
  rintro ⟨t, ht⟩
  refine ht ((hy.2 _ _).2 ?_)
  have := ag K H x ([R.no Q] ++ t) [] (R.no Q) u
  rw [R.no_no] at this
  exact this

/-- what is impossible stays impossible -/
theorem impossible_append {w : List A} (h : ¬ R.Possible w) : ∀ u, ¬ R.Possible (w ++ u) := by
  induction w using List.reverseRecOn with
  | nil => exact absurd K.start h
  | append_singleton w Q ih =>
    intro u
    by_cases p : R.Possible w
    · let x : R.State := ⟨fun v v' => R.ge (w ++ v) (w ++ v'), w, p, fun _ _ => Iff.rfl⟩
      have low : ∀ v, x.1 v [Q] := fun v => by
        by_contra k; exact h ⟨_, k⟩
      have := stays K H x Q (fun ⟨t, ht⟩ => ht (low t)) u
      rintro ⟨t, ht⟩
      refine ht (K.transitive _ _ _ (K.again t w (ans x) []) ?_)
      have e : x.1 ([ans x, R.no (ans x)] ++ []) ([Q] ++ u) := by by_contra k; exact this ⟨_, k⟩
      have e' : R.ge (w ++ ([ans x, R.no (ans x)] ++ [])) (w ++ ([Q] ++ u)) := e
      rwa [← List.append_assoc, ← List.append_assoc] at e'
    · rw [List.append_assoc]; exact ih p _

/-- **A further answer makes no sequence more plausible.** -/
theorem cost (w : List A) (Q : A) : R.ge w (w ++ [Q]) := by
  by_cases p : R.Possible w
  · let x : R.State := ⟨fun v v' => R.ge (w ++ v) (w ++ v'), w, p, fun _ _ => Iff.rfl⟩
    have h : R.ge (w ++ []) (w ++ [Q]) := one K H x Q
    rwa [List.append_nil] at h
  · by_contra k; exact H.impossible_append K p [Q] ⟨w, k⟩

end Premise1

end ChainLaw.Plausibility
