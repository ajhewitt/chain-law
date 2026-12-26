import Answers.Proofs.Answers
import Answers.Words.Notions

/-!
# The source of the chain law

Here (1) and (2) are set aside.  It is supposed only that a question makes no difference if its
answer is settled by what came before.  If every question here has a partner elsewhere that agrees
with it in the own state, the chain law holds here.
-/

set_option autoImplicit false

namespace ChainLaw.World

variable {A : Type*} {W : World A}

theorem trivial_no {Q : A} (h : W.Trivial Q) : W.Trivial (W.no Q) :=
  h.elim (fun k => Or.inr fun x => (x.no_iff Q).2 (k x)) fun k => Or.inl fun x => (x.iff_no Q).2 (k x)

/-- A trivial answer can be moved past any other. -/
theorem trivial_move (S : W.Settled) {Q : A} (h : W.Trivial Q) (B : A) (u v : List A) :
    W.P (u ++ Q :: B :: v) = W.P (u ++ B :: Q :: v) := by
  rcases h with h | h
  · -- certain in every state
    have z : ∀ u, W.P (u ++ [W.no Q]) = 0 := by
      intro u
      have := P_of_states (W := W) (a := [W.no Q]) (b := [Q, W.no Q])
        (fun x => by rw [(x.no_iff Q).2 (h x)]; exact (x.prob_again [] Q).symm) u
      rw [this, W.again]
    have a := S u Q (z u) (B :: v)
    have b := S (u ++ [B]) Q (z _) v
    simp only [List.append_assoc, List.singleton_append] at b
    rw [a, b]
  · -- certain in none
    have z : ∀ u v, W.P (u ++ Q :: v) = 0 := by
      intro u v
      have h1 : W.P (u ++ [Q]) = 0 := by
        have := P_of_states (W := W) (a := [Q]) (b := [Q, W.no Q])
          (fun x => by rw [h x]; exact (x.prob_again [] Q).symm) u
        rw [this, W.again]
      have := mono (W := W) (u ++ [Q]) v
      rw [h1] at this
      have e : u ++ [Q] ++ v = u ++ Q :: v := by simp
      rw [e] at this
      exact le_antisymm this (W.nonneg _)
    have := z (u ++ [B]) v
    simp only [List.append_assoc, List.singleton_append] at this
    rw [z, this]

/-- **The source of the chain law.**  `here` and `elsewhere` are sets of questions that have no order
    with one another, and every question here is trivial or has a twin elsewhere.  Then the chain law
    holds here: if `Q'` is never followed by `R`, asking for `Q` makes no difference to finding `R`.
    It is even enough that `Q'` is not followed by `R` at the start. -/
theorem source (S : W.Settled) (here elsewhere : Set A) (closed : ∀ Q ∈ here, W.no Q ∈ here)
    (free : ∀ Q ∈ here, ∀ R ∈ elsewhere, W.NoOrder Q R)
    (twin : ∀ Q ∈ here, W.Trivial Q ∨ ∃ R ∈ elsewhere, W.Twin Q R) :
    ∀ Q ∈ here, ∀ R ∈ here, W.P [W.no Q, R] = 0 → ∀ w : List A, (∀ B ∈ w, B ∈ here) →
      W.P (w ++ [Q, R]) = W.P (w ++ [R]) := by
  classical
  -- the twin, and the trivial answer itself if there is none
  have ex : ∀ Q ∈ here, ∃ R, W.P [Q, W.no R] = 0 ∧ W.P [W.no Q, R] = 0 ∧
      (∀ B ∈ here, ∀ u v, W.P (u ++ R :: B :: v) = W.P (u ++ B :: R :: v)) ∧
      ∀ B ∈ here, ∀ u v, W.P (u ++ W.no R :: B :: v) = W.P (u ++ B :: W.no R :: v) := by
    intro Q hQ
    rcases twin Q hQ with h | ⟨R, hR, h1, h2⟩
    · refine ⟨Q, W.again [] Q, ?_, fun B _ u v => trivial_move S h B u v,
        fun B _ u v => trivial_move S (trivial_no h) B u v⟩
      have := W.again [] (W.no Q)
      rwa [W.no_no] at this
    · exact ⟨R, h1, h2, fun B hB u v => (free B hB R hR B R (Or.inl rfl) (Or.inl rfl) u v).symm,
        fun B hB u v => (free B hB R hR B _ (Or.inl rfl) (Or.inr rfl) u v).symm⟩
  choose! t t1 t2 t3 t4 using ex
  -- put at the start, a question and its twin come to the same
  have start : ∀ (Q R : A), Q ∈ here → W.P [Q, W.no R] = 0 → W.P [W.no Q, R] = 0 →
      (∀ B ∈ here, ∀ u v, W.P (u ++ R :: B :: v) = W.P (u ++ B :: R :: v)) →
      ∀ v, W.P (Q :: v) = W.P (R :: v) := by
    intro Q R hQ h1 h2 h3 v
    have a := S [Q] R h1 v
    have b := S [R] Q (by
      have := h3 (W.no Q) (closed Q hQ) [] []
      show W.P ([] ++ R :: W.no Q :: []) = 0
      rw [this]; exact h2) v
    have c := h3 Q hQ [] v
    show W.P ([Q] ++ v) = W.P ([R] ++ v)
    rw [← a, ← b]
    exact c.symm
  have startT : ∀ Q ∈ here, ∀ v, W.P (Q :: v) = W.P (t Q :: v) := fun Q hQ =>
    start Q (t Q) hQ (t1 Q hQ) (t2 Q hQ) (t3 Q hQ)
  have startN : ∀ Q ∈ here, ∀ v, W.P (W.no Q :: v) = W.P (W.no (t Q) :: v) := fun Q hQ =>
    start (W.no Q) (W.no (t Q)) (closed Q hQ) (by rw [W.no_no]; exact t2 Q hQ)
      (by rw [W.no_no]; exact t1 Q hQ) (t4 Q hQ)
  -- a twin can be moved behind what is asked here
  have move : ∀ Q ∈ here, ∀ (l : List A), (∀ B ∈ l, B ∈ here) → ∀ u y,
      W.P (u ++ t Q :: (l ++ y)) = W.P (u ++ (l ++ t Q :: y)) := by
    intro Q hQ l
    induction l with
    | nil => intro _ u y; rfl
    | cons B l ih =>
      intro h u y
      have h1 := t3 Q hQ B (h B (by simp)) u (l ++ y)
      have h2 := ih (fun B hB => h B (by simp [hB])) (u ++ [B]) y
      simp only [List.append_assoc, List.singleton_append] at h2
      show W.P (u ++ t Q :: B :: (l ++ y)) = W.P (u ++ B :: (l ++ t Q :: y))
      rw [h1, h2]
  -- what comes after here comes before there
  have turn : ∀ (w : List A), (∀ B ∈ w, B ∈ here) → ∀ y, W.P (w ++ y) = W.P ((w.map t).reverse ++ y) := by
    intro w
    have key : ∀ (w : List A), (∀ B ∈ w, B ∈ here) → ∀ (x : List A), (∀ B ∈ x, B ∈ here) → ∀ y,
        W.P (w ++ (x ++ y)) = W.P (x ++ ((w.map t).reverse ++ y)) := by
      intro w
      induction w with
      | nil => intro _ x _ y; rfl
      | cons Q w ih =>
        intro h x hx y
        have hQ := h Q (by simp)
        have hw : ∀ B ∈ w, B ∈ here := fun B hB => h B (by simp [hB])
        have h1 := move Q hQ (w ++ x) (by
          intro B hB
          rcases List.mem_append.1 hB with k | k
          · exact hw B k
          · exact hx B k) [] y
        simp only [List.nil_append, List.append_assoc] at h1
        show W.P (Q :: (w ++ (x ++ y))) = _
        rw [startT Q hQ, h1, ih hw x hx]
        simp
    intro h y
    exact key w h [] (by simp) y
  intro Q hQ R hR h w hw
  have hmem : ∀ l : List A, (∀ B ∈ l, B ∈ here) → ∀ B ∈ w ++ l, B ∈ here := by
    intro l hl B hB
    rcases List.mem_append.1 hB with k | k
    · exact hw B k
    · exact hl B k
  have e1 := turn (w ++ [Q, R]) (hmem _ (by simp [hQ, hR])) []
  have e2 := turn (w ++ [R]) (hmem _ (by simp [hR])) []
  simp only [List.append_nil, List.map_append, List.reverse_append, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.cons_append] at e1 e2
  rw [e1, e2]
  -- the twin of `Q` is settled by the twin of `R`
  have z : W.P ([t R] ++ [W.no (t Q)]) = 0 := by
    show W.P (t R :: [W.no (t Q)]) = 0
    rw [← startT R hR]
    have h1 := t4 Q hQ R hR [] []
    simp only [List.nil_append] at h1
    rw [← h1, ← startN Q hQ]; exact h
  exact S [t R] (t Q) z _

/-- The same for the questions here by themselves: the chain law, in the form of `Answers.law_of_sequences`. -/
theorem source_chainLaw (S : W.Settled) (here elsewhere : Set A)
    (closed : ∀ Q ∈ here, W.no Q ∈ here) (free : ∀ Q ∈ here, ∀ R ∈ elsewhere, W.NoOrder Q R)
    (twin : ∀ Q ∈ here, W.Trivial Q ∨ ∃ R ∈ elsewhere, W.Twin Q R) :
    (W.restrict here closed).ChainLaw := by
  intro Q R h w
  have := source S here elsewhere closed free twin Q Q.2 R R.2 (h []) (w.map Subtype.val) (by
    intro B hB
    obtain ⟨C, _, rfl⟩ := List.mem_map.1 hB
    exact C.2)
  show W.P ((w ++ [Q, R]).map Subtype.val) = W.P ((w ++ [R]).map Subtype.val)
  simpa using this

end ChainLaw.World
