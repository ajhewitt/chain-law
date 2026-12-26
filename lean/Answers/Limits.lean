import Answers.Words.AllProjections
import Answers.Words.Notions
import Answers.Words.PairsWorld

/-!
# Answers: the limits

Why each premise is there: for every part of the premises an example without it.  And two states that exclude each
other, with no third, have no law: any numbers will do.  These are statements, and `Answers/Proofs.lean` has their
proofs.
-/

set_option autoImplicit false

universe u

open scoped InnerProductSpace

namespace Answers

open ChainLaw ChainLaw.World

/-! ### Premise (1) -/

/-- **(1) without the chain law**: some world has a question for every state and (2), but not the chain law. -/
def needed_chain : Prop := ∃ (A : Type) (W : World A) (ans : W.State → A),
  (∀ x y : W.State, y.prob [ans x] = 1 ↔ y = x) ∧ W.Premise2 ans ∧ ¬ W.ChainLaw

/-- **(1) without a question for every state**: with all projections as answers and a mixture of two states at
    the start, the chain law holds, but no choice of answers for the states has (1). -/
def needed_questions : Prop := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (e f : H) (he : ‖e‖ = 1) (hf : ‖f‖ = 1), ⟪e, f⟫_ℂ = 0 →
    (mix (allProj (𝕜 := ℂ) e he) (allProj f hf) rfl).ChainLaw ∧
      ¬ ∃ ans, (mix (allProj (𝕜 := ℂ) e he) (allProj f hf) rfl).Premise1 ans

/-- **The half of (1) on questions, taken apart**: every state has a question of its own if and only if (a) no
    certainty comes free, and (b) what is certain together can be asked at once. -/
def questions_taken_apart : Prop := ∀ (A : Type u) (W : World A),
  (∃ ans : W.State → A, ∀ x y : W.State, y.prob [ans x] = 1 ↔ y = x) ↔
    (∀ x y : W.State, (∀ Q, x.prob [Q] = 1 → y.prob [Q] = 1) → x = y) ∧
    ∀ x : W.State, ∃ a, ∀ y : W.State, y.prob [a] = 1 ↔ ∀ Q, x.prob [Q] = 1 → y.prob [Q] = 1

/-- **Without (a)**, that no certainty comes free: a qubit with an arbitrary table of pairs, and a register.
    (b) and the chain law hold, and the question about the register is open and has no order with those about
    the qubit.  But the numbers of the qubit are arbitrary. -/
def needed_free : Prop := ∀ (X : Type u) (D : Pairs X) (e z : X), z ≠ e → z ≠ D.star e →
  ∃ (A : Type u) (W : World A) (qubit : X → A) (register : A),
    (∀ x : W.State, ∃ a, ∀ y : W.State, y.prob [a] = 1 ↔ ∀ Q, x.prob [Q] = 1 → y.prob [Q] = 1) ∧
    W.ChainLaw ∧ ¬ (∀ x y : W.State, (∀ Q, x.prob [Q] = 1 → y.prob [Q] = 1) → x = y) ∧
    (∃ s : W.State, OpenIn s register) ∧ (∀ x, W.NoOrder register (qubit x)) ∧
    ∀ x y (s : W.State), s.prob [qubit x] = 1 → s.prob [qubit y] = D.p x y

/-- **Without (b)**, that what is certain together can be asked at once: two qubits side by side, each with the
    same arbitrary table of pairs, and no question about both.  (a) and the chain law hold, and the questions
    about the one have no order with those about the other.  But the numbers of the qubits are arbitrary. -/
def needed_together : Prop := ∀ (X : Type u) (D : Pairs X) (e z : X), z ≠ e → z ≠ D.star e →
  ∃ (A : Type u) (W : World A) (one other : X → A),
    (∀ x y : W.State, (∀ Q, x.prob [Q] = 1 → y.prob [Q] = 1) → x = y) ∧ W.ChainLaw ∧
    ¬ (∀ x : W.State, ∃ a, ∀ y : W.State, y.prob [a] = 1 ↔ ∀ Q, x.prob [Q] = 1 → y.prob [Q] = 1) ∧
    (∀ x, ∃ s : W.State, OpenIn s (other x)) ∧ (∀ x y, W.NoOrder (one x) (other y)) ∧
    ∀ x y (s : W.State), s.prob [one x] = 1 → s.prob [one y] = D.p x y

/-! ### Premise (2) -/

/-- **(2) without `OrderMatters` is not enough**: real spaces have (1), three states that exclude one another,
    and not (2). -/
def needed_order : Prop := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] (e : H) (he : ‖e‖ = 1), 3 ≤ Module.rank ℝ H →
    ∃ ans, (allProj (𝕜 := ℝ) e he).Premise1 ans ∧ (allProj (𝕜 := ℝ) e he).ThreeStates ans ∧
      ∀ ans', (allProj (𝕜 := ℝ) e he).Premise1 ans' → ¬ (allProj (𝕜 := ℝ) e he).Premise2 ans'

/-- **(2) without `RoundTripsExchange` is not enough**: some world has (1), three states that exclude one
    another, and `OrderMatters` for all such states, but not (2). -/
def needed_exchange : Prop := ∃ (A : Type) (W : World A) (ans : W.State → A), W.Premise1 ans ∧
  W.ThreeStates ans ∧
  (∀ a b c, Excludes ans a b → Excludes ans a c → Excludes ans b c →
    OrderMatters ans a b c ∧ ¬ RoundTripsExchange ans a b c) ∧
  ∀ ans', W.Premise1 ans' → ¬ W.Premise2 ans'

/-! ### The setting -/

/-- **Without the rule that a question put again at once gets the same answer**: tosses of a coin can be added
    to every world.  The new answers are the two sides of the coin.  All else that is given holds, the old
    probabilities are the old ones, and so does (1), read without the word *state*: for every possible sequence
    `u` there is an answer `a` that is certain after it, and certain only after sequences that leave the same
    state, and asking beforehand what is certain after `u` makes no difference to `a`.  But after heads the next
    toss can be tails. -/
def needed_again : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans →
  ∃ P : List (A ⊕ Bool) → ℝ, (∀ w, 0 ≤ P w) ∧ P [] = 1 ∧
    (∀ w Q, P (w ++ [Q]) + P (w ++ [Sum.map W.no not Q]) = P w) ∧
    (∀ w, P (w.map Sum.inl) = W.P w) ∧
    (∀ u, 0 < P u → ∃ a, P (u ++ [a]) = P u ∧
      (∀ v, 0 < P v → P (v ++ [a]) = P v → ∀ w, P (v ++ w) / P v = P (u ++ w) / P u) ∧
      ∀ Q, P (u ++ [Q]) = P u → ∀ w : List (A ⊕ Bool), P (w ++ [Q, a]) = P (w ++ [a])) ∧
    P [Sum.inr true, Sum.inr false] ≠ 0

/-! ### Two states that exclude each other, and no third -/

/-- **A qubit by itself has no law**: some world has (1) and transition probabilities that are not even
    symmetric. -/
def no_law_alone : Prop := ∃ (A : Type) (W : World A) (ans : W.State → A), W.Premise1 ans ∧
  ¬ W.Premise2 ans ∧ ∃ x y : W.State, x.prob [ans y] ≠ y.prob [ans x]

/-- **Pairs of states can have any numbers**: every table of pairs with more than two elements is the table of a
    world with (1). -/
def pairs_are_arbitrary : Prop := ∀ (X : Type u) (D : Pairs X) (e z : X), z ≠ e → z ≠ D.star e →
  ∃ st : X ≃ (D.world e).State, st e = own (D.world e) ∧
    (∀ x y, (st x).prob [y] = D.p x y) ∧ (D.world e).Premise1 st.symm

end Answers
