import Answers.Proofs.Sequences
import Answers.Words.Questions

/-!
# Answers that are certain together, and questions without an order

`Answers.table_of_states`, (d) and (e), `Answers.law_of_sequences` and `Answers.no_order`.  Only (1) is used.
-/

set_option autoImplicit false

namespace ChainLaw.World

variable {A : Type*} {W : World A} {ans : W.State → A}

theorem State.prob_cons (x : W.State) (Q : A) (v : List A) (h : 0 < x.prob [Q]) :
    x.prob (Q :: v) = x.prob [Q] * (x.run [Q] h).prob v := by
  rw [State.run_prob, mul_div_cancel₀ _ h.ne']; rfl

theorem State.prob_cons_zero (x : W.State) (Q : A) (v : List A) (h : x.prob [Q] = 0) :
    x.prob (Q :: v) = 0 := by
  have := x.prob_append_le [Q] v
  rw [h] at this
  exact le_antisymm this (x.prob_nonneg _)

theorem State.no_iff (x : W.State) (Q : A) : x.prob [W.no Q] = 0 ↔ x.prob [Q] = 1 := by
  have := x.prob_one Q; constructor <;> intro h <;> linarith

theorem State.iff_no (x : W.State) (Q : A) : x.prob [W.no Q] = 1 ↔ x.prob [Q] = 0 := by
  have := x.prob_one Q; constructor <;> intro h <;> linarith

/-- What holds of the probabilities in all states holds in all sequences. -/
theorem P_of_states {a b : List A} (h : ∀ x : W.State, x.prob a = x.prob b) (u : List A) :
    W.P (u ++ a) = W.P (u ++ b) := by
  by_cases hu : 0 < W.P u
  · have hu' : 0 < (own W).prob u := hu
    have := h ((own W).run u hu')
    rw [State.run_prob, State.run_prob] at this
    exact (div_left_inj' hu.ne').1 this
  · have z : W.P u = 0 := le_antisymm (not_lt.1 hu) (W.nonneg u)
    have : ∀ c, W.P (u ++ c) = 0 := fun c =>
      le_antisymm (by have := mono (W := W) u c; rwa [z] at this) (W.nonneg _)
    rw [this, this]

theorem states_of_P {a b : List A} (h : ∀ u, W.P (u ++ a) = W.P (u ++ b)) (x : W.State) :
    x.prob a = x.prob b := by
  obtain ⟨w, hw, e⟩ := x.2
  show x.1 a = x.1 b
  rw [e, e, h]

theorem Same.prob {Q R : A} (h : W.Same Q R) (x : W.State) : x.prob [Q] = x.prob [R] :=
  states_of_P (fun u => h u []) x

namespace Premise1

variable (H : W.Premise1 ans)
include H

/-- **`Answers.table_of_states` (d)**: `Q'` is certain in the states that exclude every state in which `Q` is
    certain. -/
theorem no_certain_iff (x : W.State) (Q : A) :
    x.prob [W.no Q] = 1 ↔ ∀ y : W.State, y.prob [Q] = 1 → x.prob [ans y] = 0 := by
  constructor
  · intro h y hy
    exact H.prob_of_certain_zero hy x ((x.iff_no Q).1 h)
  · intro h
    by_contra k
    have p : 0 < x.prob [Q] := by
      refine lt_of_le_of_ne (x.prob_nonneg _) fun e => k ((x.iff_no Q).2 e.symm)
    have := h _ (run_certain x p)
    rw [H.prob_run x p] at this
    exact p.ne' this

/-- **`Answers.table_of_states` (e)**: answers that are certain in the same states are the same. -/
theorem same_of_certain {Q R : A} (h : ∀ x : W.State, x.prob [Q] = 1 ↔ x.prob [R] = 1) : W.Same Q R := by
  have le : ∀ {Q R : A}, (∀ x : W.State, x.prob [Q] = 1 ↔ x.prob [R] = 1) → ∀ x : W.State,
      0 < x.prob [R] → x.prob [R] ≤ x.prob [Q] := by
    intro Q R h x hx
    have hy := (h _).2 (run_certain x hx)
    by_cases hQ : 0 < x.prob [Q]
    · have e := H.prob_of_certain hy x hQ
      rw [H.prob_run x hx] at e
      have := (x.run [Q] hQ).prob_le_one [ans (x.run [R] hx)]
      nlinarith
    · have z : x.prob [Q] = 0 := le_antisymm (not_lt.1 hQ) (x.prob_nonneg _)
      have := H.prob_of_certain_zero hy x z
      rw [H.prob_run x hx] at this; exact absurd this hx.ne'
  have eq : ∀ x : W.State, x.prob [Q] = x.prob [R] := by
    intro x
    rcases (x.prob_nonneg [Q]).lt_or_eq with p | p
    · refine le_antisymm (le (fun x => (h x).symm) x p) ?_
      rcases (x.prob_nonneg [R]).lt_or_eq with q | q
      · exact le h x q
      · rw [← q]; exact p.le
    · rcases (x.prob_nonneg [R]).lt_or_eq with q | q
      · exact absurd (le h x q) (by rw [← p]; exact not_le.2 q)
      · rw [← p, ← q]
  refine fun u v => P_of_states (fun x => ?_) u
  rcases (x.prob_nonneg [Q]).lt_or_eq with p | p
  · have q : 0 < x.prob [R] := by rw [← eq]; exact p
    have hy := (h _).2 (run_certain x q)
    have e := H.prob_of_certain hy x p
    rw [H.prob_run x q, ← eq x] at e
    have one : (x.run [Q] p).prob [ans (x.run [R] q)] = 1 := by
      have : x.prob [Q] * ((x.run [Q] p).prob [ans (x.run [R] q)] - 1) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left p.ne'; linarith
    have same := (H.certain _ _).1 one
    rw [x.prob_cons Q v p, x.prob_cons R v q, eq, same]
  · rw [x.prob_cons_zero Q v p.symm, x.prob_cons_zero R v (by rw [← eq, ← p])]

/-- Two answers of which neither spoils the other can be exchanged. -/
theorem exchange {B C : A} (h1 : ∀ x : W.State, x.prob [B, C, W.no B] = 0)
    (h2 : ∀ x : W.State, x.prob [C, B, W.no C] = 0) (x : W.State) (v : List A) :
    x.prob (B :: C :: v) = x.prob (C :: B :: v) := by
  have key : ∀ {B C : A}, (∀ x : W.State, x.prob [B, C, W.no B] = 0) →
      (∀ x : W.State, x.prob [C, B, W.no C] = 0) → ∀ x : W.State, ∀ h : 0 < x.prob [B, C],
      ∃ h' : 0 < x.prob [C, B], x.prob [B, C] = x.prob [C, B] ∧
        x.run [B, C] h = x.run [C, B] h' := by
    intro B C h1 h2 x h
    -- what `BC` leaves, and what it says of the states in which both are certain
    have cert : ∀ {B C : A}, (∀ x : W.State, x.prob [B, C, W.no B] = 0) → ∀ x : W.State,
        ∀ h : 0 < x.prob [B, C], (x.run [B, C] h).prob [B] = 1 ∧ (x.run [B, C] h).prob [C] = 1 := by
      intro B C h1 x h
      constructor
      · rw [← State.no_iff, State.run_prob]
        show x.prob [B, C, W.no B] / _ = 0
        rw [h1, zero_div]
      · rw [← State.no_iff, State.run_prob]
        have := x.prob_again [B] C
        show x.prob [B, C, W.no C] / _ = 0
        rw [show [B, C, W.no C] = [B] ++ [C, W.no C] from rfl, this, zero_div]
    have twice : ∀ {B C : A} (x : W.State) (h : 0 < x.prob [B, C]) (y : W.State),
        y.prob [B] = 1 → y.prob [C] = 1 →
        x.prob [ans y] = x.prob [B, C] * (x.run [B, C] h).prob [ans y] := by
      intro B C x h y hB hC
      have hx : 0 < x.prob [B] := lt_of_lt_of_le h (x.prob_append_le [B] [C])
      have hx' : 0 < (x.run [B] hx).prob [C] := by
        rw [State.run_prob]; exact div_pos h hx
      rw [H.prob_of_certain hB x hx, H.prob_of_certain hC _ hx', State.run_prob, State.run_prob, State.run_prob,
        State.run_prob]
      show x.prob [B] * (x.prob [B, C] / x.prob [B] *
        ((x.prob [B, C, ans y] / x.prob [B]) / (x.prob [B, C] / x.prob [B]))) =
          x.prob [B, C] * (x.prob [B, C, ans y] / x.prob [B, C])
      field_simp
    obtain ⟨rB, rC⟩ := cert h1 x h
    have e1 : x.prob [ans (x.run [B, C] h)] = x.prob [B, C] := by
      rw [twice x h _ rB rC, H.self, mul_one]
    have hC : 0 < x.prob [C] := by
      refine lt_of_le_of_ne (x.prob_nonneg _) fun k => ?_
      have := H.prob_of_certain_zero rC x k.symm
      rw [e1] at this; exact h.ne' this
    have e2 := H.prob_of_certain rC x hC
    have hB : 0 < (x.run [C] hC).prob [B] := by
      refine lt_of_le_of_ne (State.prob_nonneg _ _) fun k => ?_
      have := H.prob_of_certain_zero rB _ k.symm
      rw [this, mul_zero, e1] at e2; exact h.ne' e2
    have h' : 0 < x.prob [C, B] := by
      rw [x.prob_cons C [B] hC]; exact mul_pos hC hB
    obtain ⟨sC, sB⟩ := cert h2 x h'
    have f1 : x.prob [ans (x.run [C, B] h')] = x.prob [C, B] := by
      rw [twice x h' _ sC sB, H.self, mul_one]
    have g1 := twice x h' _ rC rB
    have g2 := twice x h _ sB sC
    rw [e1] at g1
    rw [f1] at g2
    have l1 := (x.run [C, B] h').prob_le_one [ans (x.run [B, C] h)]
    have l2 := (x.run [B, C] h).prob_le_one [ans (x.run [C, B] h')]
    have eq : x.prob [B, C] = x.prob [C, B] := by
      apply le_antisymm
      · rw [g1]; nlinarith
      · rw [g2]; nlinarith
    refine ⟨h', eq, ?_⟩
    have one : (x.run [C, B] h').prob [ans (x.run [B, C] h)] = 1 := by
      have : x.prob [C, B] * ((x.run [C, B] h').prob [ans (x.run [B, C] h)] - 1) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left h'.ne'; linarith
    exact ((H.certain _ _).1 one).symm
  have split : ∀ (B C : A), x.prob (B :: C :: v) = x.prob ([B, C] ++ v) := fun _ _ => rfl
  rcases (x.prob_nonneg [B, C]).lt_or_eq with p | p
  · obtain ⟨p', e, r⟩ := key h1 h2 x p
    have a : x.prob ([B, C] ++ v) = x.prob [B, C] * (x.run [B, C] p).prob v := by
      rw [State.run_prob, mul_div_cancel₀ _ p.ne']
    have b : x.prob ([C, B] ++ v) = x.prob [C, B] * (x.run [C, B] p').prob v := by
      rw [State.run_prob, mul_div_cancel₀ _ p'.ne']
    rw [split, split, a, b, e, r]
  · have q : x.prob [C, B] = 0 := by
      by_contra k
      obtain ⟨q, -, -⟩ := key h2 h1 x (lt_of_le_of_ne (x.prob_nonneg _) (Ne.symm k))
      rw [← p] at q; exact lt_irrefl _ q
    have z : ∀ B C : A, x.prob [B, C] = 0 → x.prob ([B, C] ++ v) = 0 := fun B C h =>
      le_antisymm (by have := x.prob_append_le [B, C] v; rwa [h] at this) (x.prob_nonneg _)
    rw [split, split, z _ _ p.symm, z _ _ q]

/-- **`Answers.no_order` (a)**: two questions have no order if and only if no answer to one of them spoils an
    answer to the other. -/
theorem noOrder_iff_unspoilt (Q R : A) : W.NoOrder Q R ↔
    ∀ B₁ B₂, (B₁ = Q ∨ B₁ = W.no Q) → (B₂ = R ∨ B₂ = W.no R) →
      ∀ x : W.State, x.prob [B₁, B₂, W.no B₁] = 0 ∧ x.prob [B₂, B₁, W.no B₂] = 0 := by
  constructor
  · intro h B₁ B₂ h1 h2 x
    have e1 := states_of_P (fun u => h B₁ B₂ h1 h2 u [W.no B₁]) x
    have e2 := states_of_P (fun u => h B₁ B₂ h1 h2 u [W.no B₂]) x
    constructor
    · rw [e1]; exact x.prob_again [B₂] B₁
    · rw [← e2]; exact x.prob_again [B₁] B₂
  · intro h B₁ B₂ h1 h2 u v
    exact P_of_states (fun x => H.exchange (fun x => (h B₁ B₂ h1 h2 x).1)
      (fun x => (h B₁ B₂ h1 h2 x).2) x v) u

/-- **`Answers.no_order` (b)**: if `Q` is certain wherever `R` is, their questions have no order. -/
theorem noOrder_of_certain {Q R : A} (h : ∀ x : W.State, x.prob [R] = 1 → x.prob [Q] = 1) :
    W.NoOrder Q R := by
  have h' : ∀ x : W.State, x.prob [W.no Q] = 1 → x.prob [W.no R] = 1 := by
    intro x hx
    rw [H.no_certain_iff] at hx ⊢
    exact fun y hy => hx y (h y hy)
  -- two answers, the one certain after the other
  have three : ∀ (x : W.State) (B C D : A), (∀ y : W.State, y.prob [B] = 1 → y.prob [C] = 1) →
      x.prob [B, C, D] = x.prob [B, D] := by
    intro x B C D k
    rcases (x.prob_nonneg [B]).lt_or_eq with p | p
    · have hC := k _ (run_certain x p)
      rw [x.prob_cons B [C, D] p, x.prob_cons B [D] p,
        State.prob_cons _ C [D] (by rw [hC]; exact one_pos), H.run_of_certain _ hC, hC, one_mul]
    · rw [x.prob_cons_zero _ _ p.symm, x.prob_cons_zero _ _ p.symm]
  have dead : ∀ (x : W.State) (B C : A), (∀ y : W.State, y.prob [B] = 1 → y.prob [C] = 0) →
      ∀ v, x.prob (B :: C :: v) = 0 := by
    intro x B C k v
    rcases (x.prob_nonneg [B]).lt_or_eq with p | p
    · rw [x.prob_cons B _ p, State.prob_cons_zero _ C v (k _ (run_certain x p)), mul_zero]
    · rw [x.prob_cons_zero _ _ p.symm]
  have ends : ∀ (x : W.State) (B C D : A), (∀ y : W.State, y.prob [C] = 1 → y.prob [D] = 0) →
      x.prob [B, C, D] = 0 := by
    intro x B C D k
    rcases (x.prob_nonneg [B]).lt_or_eq with p | p
    · rw [x.prob_cons B _ p, dead _ C D k [], mul_zero]
    · rw [x.prob_cons_zero _ _ p.symm]
  -- the two cases that are not clear
  have mixed : ∀ {Q R : A}, (∀ x : W.State, x.prob [W.no Q] = 1 → x.prob [W.no R] = 1) →
      ∀ x : W.State, x.prob [Q, W.no R, W.no Q] = 0 := by
    intro Q R h' x
    by_contra k
    have p3 : 0 < x.prob [Q, W.no R, W.no Q] := lt_of_le_of_ne (x.prob_nonneg _) (Ne.symm k)
    have p2 : 0 < x.prob [Q, W.no R] := lt_of_lt_of_le p3 (x.prob_append_le [Q, W.no R] [W.no Q])
    have p1 : 0 < x.prob [Q] := lt_of_lt_of_le p2 (x.prob_append_le [Q] [W.no R])
    have q : 0 < (x.run [Q] p1).prob [W.no R] := by
      rw [State.run_prob]; exact div_pos p2 p1
    set r := (x.run [Q] p1).run [W.no R] q with hr
    have cQ : r.prob [Q] = 1 := by
      have : r.prob [W.no (W.no Q)] = 1 := by
        rw [H.no_certain_iff]
        intro y hy
        have a := H.prob_of_certain (h' y hy) (x.run [Q] p1) q
        have b : (x.run [Q] p1).prob [ans y] = 0 := by
          refine H.prob_of_certain_zero hy _ ?_
          rw [State.no_iff]; exact run_certain x p1
        rw [b] at a
        exact (mul_eq_zero.1 a.symm).resolve_left q.ne'
      rwa [W.no_no] at this
    have : r.prob [W.no Q] = 0 := by rw [State.no_iff]; exact cQ
    rw [hr, State.run_prob, State.run_prob, State.run_prob] at this
    have z : x.prob ([Q] ++ ([W.no R] ++ [W.no Q])) = 0 := by
      have n1 := p1.ne'
      have n2 : x.prob ([Q] ++ [W.no R]) ≠ 0 := p2.ne'
      field_simp at this
      rw [this, mul_zero]
    exact k z
  rw [H.noOrder_iff_unspoilt]
  intro B₁ B₂ h1 h2 x
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · refine ⟨ends x _ _ _ fun y hy => ?_, ?_⟩
    · rw [State.no_iff]; exact h y hy
    · rw [three x _ _ _ h]; exact x.prob_again [] _
  · refine ⟨mixed h' x, ?_⟩
    have := mixed (Q := W.no R) (R := W.no B₁) (fun x hx => by
      rw [W.no_no] at hx ⊢; exact h x hx) x
    simp only [W.no_no] at this
    rw [W.no_no]; exact this
  · refine ⟨dead x _ _ (fun y hy => ?_) _, dead x _ _ (fun y hy => ?_) _⟩
    · exact (State.iff_no _ _).1 (h' y hy)
    · rw [State.no_iff]; exact h y hy
  · refine ⟨?_, ends x _ _ _ fun y hy => ?_⟩
    · rw [three x _ _ _ h']; exact x.prob_again [] _
    · rw [W.no_no]; exact (State.iff_no _ _).1 (h' y hy)

end Premise1

/-- **`Answers.law_of_sequences`**: if every state has an answer that is certain in it alone, the chain law of (1) and
    the chain law without states are equivalent. -/
theorem premise1_iff (hc : ∀ x y : W.State, y.prob [ans x] = 1 ↔ y = x) : W.Premise1 ans ↔ W.ChainLaw := by
  constructor
  · intro H Q R h
    have h0 : ∀ x : W.State, x.prob [W.no Q, R] = 0 := fun x => by
      obtain ⟨w, hw, e⟩ := x.2
      show x.1 _ = 0
      rw [e, h, zero_div]
    -- `Q` is certain wherever `R` is
    have sub : ∀ r : W.State, r.prob [R] = 1 → r.prob [Q] = 1 := by
      intro r hr
      by_contra k
      have p : 0 < r.prob [W.no Q] := by
        have := r.prob_one Q; have := r.prob_le_one [Q]
        rcases this.lt_or_eq with l | l
        · linarith
        · exact absurd l k
      have a : r.prob [ans (r.run [W.no Q] p)] = r.prob [W.no Q] := H.prob_run r p
      have b : (r.run [W.no Q] p).prob [R] = 0 := by
        rw [State.run_prob]; show r.prob [W.no Q, R] / _ = 0; rw [h0, zero_div]
      have c := H.excludes_symm (H.prob_of_certain_zero hr _ b)
      rw [a] at c; exact p.ne' c
    refine fun w => P_of_states (fun x => ?_) w
    apply le_antisymm
    · -- `QR` leads to a state in which `R` is certain
      rcases (x.prob_nonneg [Q, R]).lt_or_eq with p | p
      · have t1 : (x.run [Q, R] p).prob [R] = 1 := by
          rw [← State.no_iff, State.run_prob]
          show x.prob ([Q] ++ [R, W.no R]) / _ = 0
          rw [x.prob_again, zero_div]
        have hQ : 0 < x.prob [Q] := lt_of_lt_of_le p (x.prob_append_le [Q] [R])
        have hR : 0 < (x.run [Q] hQ).prob [R] := by rw [State.run_prob]; exact div_pos p hQ
        have e : x.run [Q, R] p = (x.run [Q] hQ).run [R] hR := by
          refine State.ext fun u => ?_
          rw [State.run_prob, State.run_prob, State.run_prob, State.run_prob]
          show x.prob (Q :: R :: u) / x.prob [Q, R] =
            x.prob (Q :: R :: u) / x.prob [Q] / (x.prob [Q, R] / x.prob [Q])
          field_simp
        have a := H.prob_of_certain (sub _ t1) x hQ
        rw [e, H.prob_run _ hR, ← x.prob_cons Q [R] hQ] at a
        rcases (x.prob_nonneg [R]).lt_or_eq with r | r
        · rw [← a, H.prob_of_certain (by rw [← e]; exact t1) x r]
          have := (x.run [R] r).prob_le_one [ans ((x.run [Q] hQ).run [R] hR)]
          nlinarith
        · have := H.prob_of_certain_zero (by rw [← e]; exact t1 : ((x.run [Q] hQ).run [R] hR).prob [R] = 1) x r.symm
          rw [← a, this, ← r]
      · rw [← p]; exact x.prob_nonneg _
    · rcases (x.prob_nonneg [R]).lt_or_eq with r | r
      · have hy := sub _ (Premise1.run_certain x r)
        rcases (x.prob_nonneg [Q]).lt_or_eq with q | q
        · have a := H.prob_of_certain hy x q
          rw [H.prob_run x r] at a
          rw [a, x.prob_cons Q [R] q]
          refine mul_le_mul_of_nonneg_left ?_ (x.prob_nonneg _)
          rcases ((x.run [Q] q).prob_nonneg [R]).lt_or_eq with s | s
          · rw [H.prob_of_certain (Premise1.run_certain x r) (x.run [Q] q) s]
            have := ((x.run [Q] q).run [R] s).prob_le_one [ans (x.run [R] r)]
            nlinarith
          · rw [H.prob_of_certain_zero (Premise1.run_certain x r) (x.run [Q] q) s.symm, ← s]
        · have a := H.prob_of_certain_zero hy x q.symm
          rw [H.prob_run x r] at a; exact absurd a r.ne'
      · rw [← r]; exact x.prob_nonneg _
  · intro h
    refine ⟨hc, fun x Q hQ => ?_⟩
    -- after the answer `x` the state is `x`
    have after : ∀ y : W.State, y.prob [ans x, W.no Q] = 0 := by
      intro y
      rcases (y.prob_nonneg [ans x]).lt_or_eq with p | p
      · have : y.run [ans x] p = x := (hc _ _).1 (Premise1.run_certain y p)
        rw [y.prob_cons _ _ p, this, (x.no_iff Q).2 hQ, mul_zero]
      · exact y.prob_cons_zero _ _ p.symm
    have a := h (W.no (ans x)) (W.no Q) (fun w => by
      rw [W.no_no]
      have := P_of_states (W := W) (a := [ans x, W.no Q]) (b := [ans x, W.no (ans x)])
        (fun y => by rw [after]; exact (y.prob_again [] _).symm) w
      rw [this, W.again])
    refine h Q (ans x) fun w => ?_
    have b := states_of_P a
    have : ∀ y : W.State, y.prob [W.no Q, ans x] = y.prob [ans x, W.no (ans x)] := by
      intro y
      rw [show y.prob [ans x, W.no (ans x)] = 0 from y.prob_again [] _]
      rcases (y.prob_nonneg [W.no Q]).lt_or_eq with p | p
      · have c := b (y.run [W.no Q] p)
        have d := Premise1.run_certain y p
        rw [d] at c
        have e : (y.run [W.no Q] p).prob [W.no (ans x)] = 1 := by
          have := (y.run [W.no Q] p).prob_append_le [W.no (ans x)] [W.no Q]
          have := (y.run [W.no Q] p).prob_le_one [W.no (ans x)]
          have f : (y.run [W.no Q] p).prob ([W.no (ans x)] ++ [W.no Q]) = 1 := c
          linarith
        rw [y.prob_cons _ _ p, (State.iff_no _ _).1 e, mul_zero]
      · exact y.prob_cons_zero _ _ p.symm
    rw [P_of_states this, W.again]

end ChainLaw.World
