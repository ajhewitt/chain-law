import Answers.Proofs.Answers
import Answers.Words.Notions

/-!
# It does not matter which answers are taken for the states

If several answers can serve for a state, (2) holds for all choices or for none.
-/

set_option autoImplicit false

namespace ChainLaw.World

variable {A : Type*} {W : World A} {ans ans' : W.State → A}

theorem Same.head {Q R : A} (h : W.Same Q R) (x : W.State) (v : List A) :
    x.prob (Q :: v) = x.prob (R :: v) := states_of_P (fun u => h u v) x

theorem Premise1.same (H : W.Premise1 ans) (H' : W.Premise1 ans') (x : W.State) :
    W.Same (ans x) (ans' x) ∧ W.Same (W.no (ans x)) (W.no (ans' x)) := by
  have h : ∀ z : W.State, z.prob [ans x] = 1 ↔ z.prob [ans' x] = 1 := fun z => by
    rw [H.certain, H'.certain]
  have h1 := H.same_of_certain h
  refine ⟨h1, H.same_of_certain fun z => ?_⟩
  rw [State.iff_no, State.iff_no, h1.prob]

theorem noes_same (H : W.Premise1 ans) (H' : W.Premise1 ans') (ys : List W.State) (b : W.State) :
    ∀ u v, W.P (u ++ (noes ans ys b ++ v)) = W.P (u ++ (noes ans' ys b ++ v)) := by
  induction ys with
  | nil => intro u v; exact (H.same H' b).2 u v
  | cons y ys ih =>
    intro u v
    show W.P (u ++ W.no (ans y) :: (noes ans ys b ++ v)) =
      W.P (u ++ W.no (ans' y) :: (noes ans' ys b ++ v))
    rw [(H.same H' y).2 u]
    have := ih (u ++ [W.no (ans' y)]) v
    simpa using this

theorem noes_prob (H : W.Premise1 ans) (H' : W.Premise1 ans') (ys : List W.State) (b x : W.State)
    (v : List A) : x.prob (noes ans ys b ++ v) = x.prob (noes ans' ys b ++ v) :=
  states_of_P (fun u => noes_same H H' ys b u v) x

theorem leads_congr {x s : W.State} {L L' : List A} (h : ∀ v, x.prob (L ++ v) = x.prob (L' ++ v)) :
    Leads x L s → Leads x L' s := by
  rintro ⟨p, hs⟩
  have h0 : x.prob L = x.prob L' := by simpa using h []
  exact ⟨h0 ▸ p, fun u => by rw [hs, h, h0]⟩

section

variable (H : W.Premise1 ans) (H' : W.Premise1 ans')
include H H'

theorem excludes_choice {x y : W.State} : Excludes ans x y ↔ Excludes ans' x y := by
  unfold Excludes; rw [(H.same H' y).1.prob]

theorem between_choice {a b y : W.State} : Between ans a b y ↔ Between ans' a b y := by
  unfold Between; simp only [excludes_choice H H']

/-- Whether the order of two noes matters does not depend on the choice of the answers. -/
theorem order_choice {b x y z : W.State} (h : OrderMatters ans b x y z) : OrderMatters ans' b x y z := by
  obtain ⟨s, t, hs, ht, hne⟩ := h
  exact ⟨s, t, leads_congr (noes_prob H H' _ b x) hs, leads_congr (noes_prob H H' _ b x) ht, hne⟩

theorem can_choice {a b c : W.State} (h : OrderCanMatter ans a b c) : OrderCanMatter ans' a b c := by
  have be := fun {a b y : W.State} => between_choice (a := a) (b := b) (y := y) H H'
  obtain ⟨x, y, z, hx, hy, hz, om⟩ := h
  exact ⟨x, y, z, be.1 hx, be.1 hy, be.1 hz, order_choice H H' om⟩

/-- Whether two sequences of noes can be exchanged does not depend on the choice of the answers. -/
theorem noes_choice {b x : W.State} {ys zs : List W.State} (h : Exchange x (noes ans ys b) (noes ans zs b)) :
    Exchange x (noes ans' ys b) (noes ans' zs b) := by
  obtain ⟨s, l1, l2⟩ := h
  have two : ∀ (ys zs : List W.State) (v : List A),
      x.prob (noes ans ys b ++ noes ans zs b ++ v) = x.prob (noes ans' ys b ++ noes ans' zs b ++ v) := by
    intro ys zs v
    refine states_of_P (fun u => ?_) x
    rw [List.append_assoc, List.append_assoc, noes_same H H' ys b u]
    have := noes_same H H' zs b (u ++ noes ans' ys b) v
    simpa using this
  exact ⟨s, leads_congr (two ys zs) l1, leads_congr (two zs ys) l2⟩

theorem exchange_choice {a b c : W.State} (h : RoundTripsExchange ans a b c) : RoundTripsExchange ans' a b c := by
  have be := fun {a b y : W.State} => between_choice (a := a) (b := b) (y := y) H H'
  have back : ∀ {ys : List W.State}, 0 < a.prob (noes ans' ys b) → 0 < a.prob (noes ans ys b) := by
    intro ys p
    have := noes_prob H H' ys b a []
    simp only [List.append_nil] at this
    rw [this]; exact p
  rintro _ _ ⟨ys, h1, rfl, p1⟩ ⟨zs, h2, rfl, p2⟩ x hx
  exact noes_choice H H' (h _ _ ⟨ys, fun y hy => be.2 (h1 y hy), rfl, back p1⟩
    ⟨zs, fun y hy => be.2 (h2 y hy), rfl, back p2⟩ x (be.2 hx))

/-- **(2) does not depend on the choice of the answers.** -/
theorem Premise2.choice (h : W.Premise2 ans) : W.Premise2 ans' := by
  have be := fun {a b y : W.State} => between_choice (a := a) (b := b) (y := y) H H'
  have ex := fun {x y : W.State} => excludes_choice (x := x) (y := y) H H'
  obtain ⟨a, b, c, x, y, z, ⟨ab, ac, bc⟩, hx, hy, hz, om, r⟩ := h
  exact ⟨a, b, c, x, y, z, ⟨ex.1 ab, ex.1 ac, ex.1 bc⟩, be.1 hx, be.1 hy, be.1 hz, order_choice H H' om,
    fun s hs => noes_choice H H' (r s (be.2 hs))⟩

end

end ChainLaw.World
