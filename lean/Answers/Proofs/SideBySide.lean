import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Extend
import Answers.Proofs.Answers
import Answers.Proofs.Pairs

/-!
# Two worlds side by side

Two worlds with the questions about the one and the questions about the other, and no question about both.  The
states are the pairs of states.  No state has a question of its own: nobody can ask at once whether the one is
in the state `x` and the other in the state `y`.  `Answers.needed_together` uses it for two qubits.
-/

set_option autoImplicit false

namespace ChainLaw.SideBySide

open World

variable {A B : Type*}

/-- The answers about the world on the left. -/
def left (w : List (A ⊕ B)) : List A := w.filterMap Sum.getLeft?
/-- The answers about the world on the right. -/
def right (w : List (A ⊕ B)) : List B := w.filterMap Sum.getRight?

theorem left_append (w v : List (A ⊕ B)) : left (w ++ v) = left w ++ left v :=
  List.filterMap_append
theorem right_append (w v : List (A ⊕ B)) : right (w ++ v) = right w ++ right v :=
  List.filterMap_append

theorem left_inl (w : List A) : left (B := B) (w.map Sum.inl) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => show a :: left (w.map Sum.inl) = _; rw [ih]
theorem left_inr (w : List B) : left (A := A) (w.map Sum.inr) = [] := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih
theorem right_inl (w : List A) : right (B := B) (w.map Sum.inl) = [] := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih
theorem right_inr (w : List B) : right (A := A) (w.map Sum.inr) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => show a :: right (w.map Sum.inr) = _; rw [ih]

/-- **Two worlds side by side.** -/
noncomputable def world (W₁ : World A) (W₂ : World B) : World (A ⊕ B) where
  no := Sum.map W₁.no W₂.no
  no_no Q := by cases Q <;> simp [W₁.no_no, W₂.no_no]
  no_ne Q h := by
    cases Q with
    | inl a => exact W₁.no_ne a (Sum.inl.inj h)
    | inr b => exact W₂.no_ne b (Sum.inr.inj h)
  P w := W₁.P (left w) * W₂.P (right w)
  nonneg w := mul_nonneg (W₁.nonneg _) (W₂.nonneg _)
  le_one w := mul_le_one₀ (W₁.le_one _) (W₂.nonneg _) (W₂.le_one _)
  nil := by show W₁.P [] * W₂.P [] = 1; rw [W₁.nil, W₂.nil, one_mul]
  split w Q := by
    cases Q with
    | inl a =>
      rw [left_append, right_append, left_append, right_append]
      show W₁.P (left w ++ [a]) * W₂.P (right w ++ []) +
        W₁.P (left w ++ [W₁.no a]) * W₂.P (right w ++ []) = _
      rw [List.append_nil, ← add_mul, W₁.split]
    | inr b =>
      rw [left_append, right_append, left_append, right_append]
      show W₁.P (left w ++ []) * W₂.P (right w ++ [b]) +
        W₁.P (left w ++ []) * W₂.P (right w ++ [W₂.no b]) = _
      rw [List.append_nil, ← mul_add, W₂.split]
  again w Q := by
    cases Q with
    | inl a =>
      rw [left_append, right_append]
      show W₁.P (left w ++ [a, W₁.no a]) * _ = 0
      rw [W₁.again, zero_mul]
    | inr b =>
      rw [left_append, right_append]
      show _ * W₂.P (right w ++ [b, W₂.no b]) = 0
      rw [W₂.again, mul_zero]

variable {W₁ : World A} {W₂ : World B}

/-- A pair of states. -/
noncomputable def st (x : W₁.State) (y : W₂.State) : (world W₁ W₂).State :=
  ⟨fun u => x.prob (left u) * y.prob (right u), by
    obtain ⟨w, hw, h⟩ := x.2
    obtain ⟨v, hv, k⟩ := y.2
    have e1 : ∀ u, left (w.map Sum.inl ++ v.map Sum.inr ++ u) = w ++ left u := fun u => by
      rw [left_append, left_append, left_inl, left_inr, List.append_nil]
    have e2 : ∀ u, right (w.map Sum.inl ++ v.map Sum.inr ++ u) = v ++ right u := fun u => by
      rw [right_append, right_append, right_inl, right_inr, List.nil_append]
    have p : (world W₁ W₂).P (w.map Sum.inl ++ v.map Sum.inr) = W₁.P w * W₂.P v := by
      have a := e1 []
      have b := e2 []
      rw [List.append_nil] at a b
      show W₁.P (left _) * W₂.P (right _) = _
      rw [a, b]
      show W₁.P (w ++ []) * W₂.P (v ++ []) = _
      rw [List.append_nil, List.append_nil]
    refine ⟨w.map Sum.inl ++ v.map Sum.inr, by rw [p]; exact mul_pos hw hv, fun u => ?_⟩
    rw [p]
    show x.1 (left u) * y.1 (right u) = W₁.P (left _) * W₂.P (right _) / _
    rw [e1, e2, h, k]
    field_simp⟩

theorem st_prob (x : W₁.State) (y : W₂.State) (u : List (A ⊕ B)) :
    (st x y).prob u = x.prob (left u) * y.prob (right u) := rfl

theorem st_inl (x : W₁.State) (y : W₂.State) (a : A) : (st x y).prob [Sum.inl a] = x.prob [a] := by
  rw [st_prob]; show x.prob [a] * y.prob [] = _; rw [y.prob_nil, mul_one]

theorem st_inr (x : W₁.State) (y : W₂.State) (b : B) : (st x y).prob [Sum.inr b] = y.prob [b] := by
  rw [st_prob]; show x.prob [] * y.prob [b] = _; rw [x.prob_nil, one_mul]

theorem st_surj (z : (world W₁ W₂).State) : ∃ x y, z = st x y := by
  obtain ⟨w, hw, h⟩ := z.2
  have hw' : 0 < W₁.P (left w) * W₂.P (right w) := hw
  have p1 : 0 < W₁.P (left w) :=
    lt_of_le_of_ne (W₁.nonneg _) fun k => by rw [← k, zero_mul] at hw'; exact lt_irrefl _ hw'
  have p2 : 0 < W₂.P (right w) :=
    lt_of_le_of_ne (W₂.nonneg _) fun k => by rw [← k, mul_zero] at hw'; exact lt_irrefl _ hw'
  refine ⟨(own W₁).run (left w) p1, (own W₂).run (right w) p2, State.ext fun u => ?_⟩
  show z.1 u = W₁.P (left w ++ left u) / W₁.P (left w) * (W₂.P (right w ++ right u) / W₂.P (right w))
  rw [h]
  show W₁.P (left (w ++ u)) * W₂.P (right (w ++ u)) / (W₁.P (left w) * W₂.P (right w)) = _
  rw [left_append, right_append, mul_div_mul_comm]

theorem st_inj {x x' : W₁.State} {y y' : W₂.State} (h : st x y = st x' y') : x = x' ∧ y = y' := by
  constructor
  · refine State.ext fun u => ?_
    have := congrArg (fun z => State.prob z (u.map Sum.inl)) h
    simp only [st_prob, left_inl, right_inl, State.prob_nil, mul_one] at this
    exact this
  · refine State.ext fun u => ?_
    have := congrArg (fun z => State.prob z (u.map Sum.inr)) h
    simp only [st_prob, left_inr, right_inr, State.prob_nil, one_mul] at this
    exact this

/-- No state has a question of its own. -/
theorem no_own (h1 : ∃ x y : W₁.State, x ≠ y) (h2 : ∃ x y : W₂.State, x ≠ y)
    (z : (world W₁ W₂).State) (Q : A ⊕ B) : ¬ (world W₁ W₂).IsOwn Q z := by
  intro h
  obtain ⟨x, y, rfl⟩ := st_surj z
  have other : ∀ {C : Type _} {W : World C}, (∃ x y : W.State, x ≠ y) → ∀ x : W.State, ∃ y, y ≠ x := by
    rintro C W ⟨a, b, hab⟩ x
    by_cases k : a = x
    · exact ⟨b, fun e => hab (k.trans e.symm)⟩
    · exact ⟨a, k⟩
  cases Q with
  | inl a =>
    obtain ⟨y', hy'⟩ : ∃ y', y' ≠ y := by
      obtain ⟨a, b, hab⟩ := h2
      by_cases k : a = y
      · exact ⟨b, fun e => hab (k.trans e.symm)⟩
      · exact ⟨a, k⟩
    have c := (h (st x y)).2 rfl
    rw [st_inl] at c
    exact hy' (st_inj ((h (st x y')).1 (by rw [st_inl]; exact c))).2
  | inr b =>
    obtain ⟨x', hx'⟩ := other h1 x
    have c := (h (st x y)).2 rfl
    rw [st_inr] at c
    exact hx' (st_inj ((h (st x' y)).1 (by rw [st_inr]; exact c))).1

/-- The chain law holds side by side if it holds for each. -/
theorem chain (h1 : W₁.ChainLaw) (h2 : W₂.ChainLaw) : (world W₁ W₂).ChainLaw := by
  intro Q R h w
  have P : ∀ v, (world W₁ W₂).P v = W₁.P (left v) * W₂.P (right v) := fun _ => rfl
  have h' : ∀ w, W₁.P (left w ++ left [Sum.map W₁.no W₂.no Q, R]) *
      W₂.P (right w ++ right [Sum.map W₁.no W₂.no Q, R]) = 0 := by
    intro w
    have := h w
    rw [P, left_append, right_append] at this; exact this
  -- a sequence for each of the two worlds
  have pair : ∀ (l : List A) (r : List B), ∃ w : List (A ⊕ B), left w = l ∧ right w = r := by
    intro l r
    refine ⟨l.map Sum.inl ++ r.map Sum.inr, ?_, ?_⟩
    · rw [left_append, left_inl, left_inr, List.append_nil]
    · rw [right_append, right_inl, right_inr, List.nil_append]
  rw [P, P, left_append, left_append, right_append, right_append]
  rcases Q with a | b <;> rcases R with a' | b'
  · have k := h1 a a' (fun l => by
      obtain ⟨w, w1, w2⟩ := pair l []
      have := h' w
      rw [w1, w2] at this
      have e : W₁.P (l ++ [W₁.no a, a']) * W₂.P ([] ++ []) = 0 := this
      rwa [List.append_nil, W₂.nil, mul_one] at e) (left w)
    show W₁.P (left w ++ [a, a']) * _ = W₁.P (left w ++ [a']) * _
    rw [k]; rfl
  · show W₁.P (left w ++ [a]) * W₂.P (right w ++ [b']) = W₁.P (left w ++ []) * W₂.P (right w ++ [b'])
    rw [List.append_nil]
    by_cases k : W₂.P (right w ++ [b']) = 0
    · rw [k, mul_zero, mul_zero]
    · obtain ⟨u, u1, u2⟩ := pair (left w) (right w)
      have := h' u
      rw [u1, u2] at this
      have e : W₁.P (left w ++ [W₁.no a]) * W₂.P (right w ++ [b']) = 0 := this
      have e2 := (mul_eq_zero.1 e).resolve_right k
      have s := W₁.split (left w) a
      rw [e2, add_zero] at s; rw [s]
  · show W₁.P (left w ++ [a']) * W₂.P (right w ++ [b]) = W₁.P (left w ++ [a']) * W₂.P (right w ++ [])
    rw [List.append_nil]
    by_cases k : W₁.P (left w ++ [a']) = 0
    · rw [k, zero_mul, zero_mul]
    · obtain ⟨u, u1, u2⟩ := pair (left w) (right w)
      have := h' u
      rw [u1, u2] at this
      have e : W₁.P (left w ++ [a']) * W₂.P (right w ++ [W₂.no b]) = 0 := this
      have e2 := (mul_eq_zero.1 e).resolve_left k
      have s := W₂.split (right w) b
      rw [e2, add_zero] at s; rw [s]
  · have k := h2 b b' (fun r => by
      obtain ⟨w, w1, w2⟩ := pair [] r
      have := h' w
      rw [w1, w2] at this
      have e : W₁.P ([] ++ []) * W₂.P (r ++ [W₂.no b, b']) = 0 := this
      rwa [List.append_nil, W₁.nil, one_mul] at e) (right w)
    show _ * W₂.P (right w ++ [b, b']) = _ * W₂.P (right w ++ [b'])
    rw [k]; rfl

/-- **Without *what is certain together can be asked at once* the qubit has no law.**  Two qubits side
    by side, each with the same arbitrary table of pairs: no certainty is free, the chain law holds,
    and the questions about the one have no order with those about the other.  But the numbers of the
    qubits are arbitrary. -/
theorem qubits {X : Type*} (D : Pairs X) {e z : X} (h1 : z ≠ e) (h2 : z ≠ D.star e) :
    let W := world (D.world e) (D.world e)
    (∀ x y : W.State, (∀ Q, x.prob [Q] = 1 → y.prob [Q] = 1) → x = y) ∧ W.ChainLaw ∧
    ¬ (∀ x : W.State, ∃ a, ∀ y : W.State, y.prob [a] = 1 ↔ ∀ Q, x.prob [Q] = 1 → y.prob [Q] = 1) ∧
    (∀ x y, W.NoOrder (Sum.inl x) (Sum.inr y)) ∧ (∀ x, ∃ s : W.State, OpenIn s (Sum.inr x)) ∧
    ∀ x y (s : W.State), s.prob [Sum.inl x] = 1 → s.prob [Sum.inl y] = D.p x y := by
  intro W
  obtain ⟨st, -, st2, H⟩ := D.exists_world h1 h2
  have free : ∀ x y : (D.world e).State, (∀ Q, x.prob [Q] = 1 → y.prob [Q] = 1) → x = y := fun x y h =>
    ((H.certain x y).1 (h _ ((H.certain x x).2 rfl))).symm
  have settled : (D.world e).ChainLaw := (World.premise1_iff H.certain).1 H
  have many : ∃ x y : (D.world e).State, x ≠ y := ⟨st z, st e, fun k => h1 (st.injective k)⟩
  have nf : ∀ x y : W.State, (∀ Q, x.prob [Q] = 1 → y.prob [Q] = 1) → x = y := by
    intro z z' h
    obtain ⟨x, y, rfl⟩ := st_surj z
    obtain ⟨x', y', rfl⟩ := st_surj z'
    rw [free x x' fun Q hQ => by
      have := h (Sum.inl Q); rw [st_inl, st_inl] at this; exact this hQ,
      free y y' fun Q hQ => by
        have := h (Sum.inr Q); rw [st_inr, st_inr] at this; exact this hQ]
  refine ⟨nf, chain settled settled, fun b => ?_, fun x y B₁ B₂ hb1 hb2 u v => ?_, fun x => ?_,
    fun x y s hs => ?_⟩
  · obtain ⟨a, ha⟩ := b (World.own _)
    refine no_own many many (World.own _) a fun y => (ha y).trans ?_
    exact ⟨fun h => (nf _ _ h).symm, fun h Q hQ => by rw [h]; exact hQ⟩
  · have s1 : ∃ a, B₁ = Sum.inl a := by
      rcases hb1 with rfl | rfl
      · exact ⟨x, rfl⟩
      · exact ⟨D.star x, rfl⟩
    have s2 : ∃ b, B₂ = Sum.inr b := by
      rcases hb2 with rfl | rfl
      · exact ⟨y, rfl⟩
      · exact ⟨D.star y, rfl⟩
    obtain ⟨a, rfl⟩ := s1
    obtain ⟨b, rfl⟩ := s2
    show (D.world e).P (left _) * (D.world e).P (right _) =
      (D.world e).P (left _) * (D.world e).P (right _)
    rw [left_append, left_append, right_append, right_append]; rfl
  · -- some state neither settles `x` nor its opposite
    have pos : ∀ {x y : X}, y ≠ D.star x → 0 < D.p x y := fun h =>
      lt_of_le_of_ne (D.nonneg _ _) fun k => h ((D.zero_iff _ _).1 k.symm)
    obtain ⟨y, y1, y2⟩ : ∃ y, y ≠ x ∧ y ≠ D.star x := by
      by_cases k1 : e = x
      · subst k1; exact ⟨z, h1, h2⟩
      by_cases k2 : e = D.star x
      · refine ⟨z, fun k => h2 ?_, fun k => h1 ?_⟩
        · rw [k, k2, D.star_star]
        · rw [k, k2]
      · exact ⟨e, k1, k2⟩
    refine ⟨SideBySide.st (st e) (st y), ?_, ?_⟩
    · rw [st_inr, st2]
      exact pos fun k => y2 (by rw [k, D.star_star])
    · show 0 < State.prob _ [Sum.inr (D.star x)]
      rw [st_inr, st2]
      exact pos fun k => y1 (by rw [← D.star_star x, k, D.star_star])
  · obtain ⟨x', y', rfl⟩ := st_surj s
    rw [st_inl] at hs ⊢
    obtain ⟨u, rfl⟩ := st.surjective x'
    rw [st2] at hs ⊢
    rw [(D.one_iff u x).1 hs]

end ChainLaw.SideBySide
