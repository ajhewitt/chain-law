import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Extend
import Answers.Proofs.Sequences

/-!
# Tosses of a coin, and a noisy source

If a question need not get the same answer when it is put again, tosses of a coin can be added to every example
(`Answers.needed_again`).  If an answer leaves the same state whatever came before it, what follows it is a
world by itself (`Answers.noisy_source`).
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.World

variable {A : Type*} {W : World A} {ans : W.State → A}

/-- The answers without the tosses of the coin. -/
def strip (w : List (A ⊕ Bool)) : List A := w.filterMap Sum.getLeft?

/-- The number of tosses. -/
def tosses (w : List (A ⊕ Bool)) : ℕ := (w.filter Sum.isRight).length

/-- A coin beside the world: each toss gives heads or tails with probability `1/2`. -/
def withCoin (W : World A) (w : List (A ⊕ Bool)) : ℝ := W.P (strip w) * (1 / 2) ^ tosses w

theorem strip_append (u v : List (A ⊕ Bool)) : strip (u ++ v) = strip u ++ strip v :=
  List.filterMap_append

theorem tosses_append (u v : List (A ⊕ Bool)) : tosses (u ++ v) = tosses u + tosses v := by
  unfold tosses; rw [List.filter_append, List.length_append]

theorem coin_append (u v : List (A ⊕ Bool)) :
    W.withCoin (u ++ v) = W.P (strip u ++ strip v) * ((1 / 2) ^ tosses u * (1 / 2) ^ tosses v) := by
  unfold withCoin; rw [strip_append, tosses_append, pow_add]

/-- **Tosses of a coin can be added.** -/
theorem coin (H : W.Premise1 ans) :
    (∀ w, 0 ≤ W.withCoin w) ∧ W.withCoin [] = 1 ∧
    (∀ w Q, W.withCoin (w ++ [Q]) + W.withCoin (w ++ [Sum.map W.no not Q]) = W.withCoin w) ∧
    (∀ w, W.withCoin (w.map Sum.inl) = W.P w) ∧
    (∀ u, 0 < W.withCoin u → ∃ a, W.withCoin (u ++ [a]) = W.withCoin u ∧
      (∀ v, 0 < W.withCoin v → W.withCoin (v ++ [a]) = W.withCoin v →
        ∀ w, W.withCoin (v ++ w) / W.withCoin v = W.withCoin (u ++ w) / W.withCoin u) ∧
      ∀ Q, W.withCoin (u ++ [Q]) = W.withCoin u →
        ∀ w, W.withCoin (w ++ [Q, a]) = W.withCoin (w ++ [a])) ∧
    W.withCoin [Sum.inr true, Sum.inr false] ≠ 0 := by
  have half : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  have sl : ∀ Q : A, strip [Sum.inl Q] = [Q] := fun _ => rfl
  have sr : ∀ b : Bool, strip ([Sum.inr b] : List (A ⊕ Bool)) = [] := fun _ => rfl
  have tl : ∀ Q : A, tosses [Sum.inl Q] = 0 := fun _ => rfl
  have tr : ∀ b : Bool, tosses ([Sum.inr b] : List (A ⊕ Bool)) = 1 := fun _ => rfl
  have pos : ∀ {u}, 0 < W.withCoin u → 0 < W.P (strip u) := fun {u} h => by
    unfold withCoin at h; exact pos_of_mul_pos_left h (half _).le
  refine ⟨fun w => mul_nonneg (W.nonneg _) (half _).le, ?_, ?_, ?_, ?_, ?_⟩
  · show W.P [] * (1 / 2) ^ 0 = 1
    rw [W.nil]; norm_num
  · intro w Q
    rcases Q with Q | b
    · show W.withCoin (w ++ [Sum.inl Q]) + W.withCoin (w ++ [Sum.inl (W.no Q)]) = _
      rw [coin_append, coin_append, sl, sl, tl, tl, ← add_mul, W.split]; unfold withCoin; simp
    · show W.withCoin (w ++ [Sum.inr b]) + W.withCoin (w ++ [Sum.inr !b]) = _
      rw [coin_append, coin_append, sr, sr, tr, tr, List.append_nil]; unfold withCoin; ring
  · intro w
    have h1 : strip (w.map Sum.inl : List (A ⊕ Bool)) = w := by
      induction w with
      | nil => rfl
      | cons Q w ih => show Q :: strip (w.map Sum.inl) = _; rw [ih]
    have h2 : tosses (w.map Sum.inl : List (A ⊕ Bool)) = 0 := by
      clear h1
      induction w with
      | nil => rfl
      | cons Q w ih => exact ih
    unfold withCoin; rw [h1, h2]; simp
  · intro u hu
    have hu' : 0 < (own W).prob (strip u) := pos hu
    set x := (own W).run (strip u) hu'
    have h1 : W.P (strip u ++ [ans x]) = W.P (strip u) := by
      have := H.self x
      rw [State.run_prob, div_eq_one_iff_eq hu'.ne'] at this; exact this
    refine ⟨Sum.inl (ans x), ?_, ?_, ?_⟩
    · rw [coin_append, sl, tl, h1]; unfold withCoin; simp
    · intro v hv hv1 w
      have hv' : 0 < (own W).prob (strip v) := pos hv
      have e : (own W).run (strip v) hv' = x := by
        rw [← H.certain, State.run_prob, div_eq_one_iff_eq hv'.ne']
        rw [coin_append, sl, tl] at hv1
        unfold withCoin at hv1
        rw [pow_zero, mul_one] at hv1
        exact mul_right_cancel₀ (half _).ne' hv1
      have e2 := congrArg (fun s : W.State => s.prob (strip w)) e
      simp only [x, State.run_prob] at e2
      have e3 : W.P (strip v ++ strip w) / W.P (strip v) = W.P (strip u ++ strip w) / W.P (strip u) := e2
      have key : ∀ y, 0 < W.P (strip y) → W.withCoin (y ++ w) / W.withCoin y =
          W.P (strip y ++ strip w) / W.P (strip y) * (1 / 2) ^ tosses w := by
        intro y hy
        have := half (tosses y)
        rw [coin_append]; unfold withCoin; field_simp
      rw [key v (pos hv), key u (pos hu), e3]
    · intro Q hQ w
      rcases Q with Q | b
      · have hx : x.prob [Q] = 1 := by
          rw [State.run_prob, div_eq_one_iff_eq hu'.ne']
          rw [coin_append, sl, tl] at hQ
          unfold withCoin at hQ
          rw [pow_zero, mul_one] at hQ
          exact mul_right_cancel₀ (half _).ne' hQ
        have c := H.chain x Q hx (strip w)
        have e : strip ([Sum.inl Q, Sum.inl (ans x)] : List (A ⊕ Bool)) = [Q, ans x] := rfl
        have e' : tosses ([Sum.inl Q, Sum.inl (ans x)] : List (A ⊕ Bool)) = 0 := rfl
        rw [coin_append, coin_append, e, e', sl, tl]
        have c' : W.P (strip w ++ [Q, ans x]) = W.P (strip w ++ [ans x]) := by simpa using c
        rw [c']
      · exfalso
        rw [coin_append, sr, tr, List.append_nil] at hQ
        unfold withCoin at hQ hu
        rw [← mul_assoc, pow_one] at hQ
        linarith
  · show W.P [] * (1 / 2) ^ 2 ≠ 0
    rw [W.nil]; norm_num

/-- **A noisy source does no harm.**  If the answer `c` leaves the same state whatever came before it,
    what follows `c` is a world by itself (`Answers.noisy_source`). -/
theorem after (c : A) (h0 : 0 < W.P [c])
    (h : ∀ u w, W.P (u ++ c :: w) * W.P [c] = W.P (u ++ [c]) * W.P (c :: w)) :
    ∃ W' : World A, W'.no = W.no ∧ ∀ u w, W.P (u ++ c :: w) = W.P (u ++ [c]) * W'.P w := by
  refine ⟨{ no := W.no, no_no := W.no_no, no_ne := W.no_ne, P := fun w => W.P (c :: w) / W.P [c]
            nonneg := fun w => div_nonneg (W.nonneg _) h0.le
            le_one := fun w => ?_, nil := div_self h0.ne', split := fun w Q => ?_
            again := fun w Q => ?_ }, rfl, fun u w => ?_⟩
  · have h0' : 0 < (own W).prob [c] := h0
    have k := ((own W).run [c] h0').prob_le_one w
    rw [State.run_prob] at k; exact k
  · show W.P (c :: w ++ [Q]) / _ + W.P (c :: w ++ [W.no Q]) / _ = _
    rw [← add_div, W.split]
  · show W.P (c :: w ++ [Q, W.no Q]) / _ = 0
    rw [W.again, zero_div]
  · show _ = W.P (u ++ [c]) * (W.P (c :: w) / W.P [c])
    rw [← mul_div_assoc, ← h, mul_div_cancel_right₀ _ h0.ne']

end ChainLaw.World
