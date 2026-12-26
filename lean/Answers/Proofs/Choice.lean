import Answers.Proofs.Answers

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

theorem excursion_choice {a b : W.State} {ys : List W.State} (h : Excursion ans a b (noes ans ys b))
    (hb : ∀ y ∈ ys, Between ans a b y) : Excursion ans' a b (noes ans' ys b) := by
  obtain ⟨-, -, -, p⟩ := h
  refine ⟨ys, fun y hy => (between_choice H H').1 (hb y hy), rfl, ?_⟩
  have := noes_prob H H' ys b a []
  simp only [List.append_nil] at this
  rw [← this]; exact p

/-- Whether the order of two noes can matter does not depend on the choice of the answers. -/
theorem order_choice {a b c : W.State} (h : OrderMatters ans a b c) : OrderMatters ans' a b c := by
  have mem : ∀ {y z : W.State}, Between ans a b y → Between ans a b z →
      ∀ s ∈ [y, z], Between ans a b s := by
    intro y z hy hz s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact hy
    · rwa [List.mem_singleton.1 hs]
  obtain ⟨y, z, hy, hz, e1, e2, x, s, t, hx, hs, ht, hne⟩ := h
  have be := fun {a b y : W.State} => between_choice (a := a) (b := b) (y := y) H H'
  exact ⟨y, z, be.1 hy, be.1 hz, excursion_choice H H' e1 (mem hy hz),
    excursion_choice H H' e2 (mem hz hy), x, s, t, be.1 hx,
    leads_congr (noes_prob H H' _ b x) hs, leads_congr (noes_prob H H' _ b x) ht, hne⟩

/-- Whether round trips can be exchanged does not depend on the choice of the answers. -/
theorem exchange_choice {a b c : W.State} (h : RoundTripsExchange ans a b c) :
    RoundTripsExchange ans' a b c := by
  have be := fun {a b y : W.State} => between_choice (a := a) (b := b) (y := y) H H'
  rintro _ _ ⟨ys, h1, rfl, p1⟩ ⟨zs, h2, rfl, p2⟩ x hx
  have back : ∀ {ys : List W.State}, 0 < a.prob (noes ans' ys b) → 0 < a.prob (noes ans ys b) := by
    intro ys p
    have := noes_prob H H' ys b a []
    simp only [List.append_nil] at this
    rw [this]; exact p
  obtain ⟨s, l1, l2⟩ := h _ _ ⟨ys, fun y hy => be.2 (h1 y hy), rfl, back p1⟩
    ⟨zs, fun y hy => be.2 (h2 y hy), rfl, back p2⟩ x (be.2 hx)
  have two : ∀ (ys zs : List W.State) (v : List A),
      x.prob (noes ans ys b ++ noes ans zs b ++ v) = x.prob (noes ans' ys b ++ noes ans' zs b ++ v) := by
    intro ys zs v
    refine states_of_P (fun u => ?_) x
    rw [List.append_assoc, List.append_assoc, noes_same H H' ys b u]
    have := noes_same H H' zs b (u ++ noes ans' ys b) v
    simpa using this
  exact ⟨s, leads_congr (two ys zs) l1, leads_congr (two zs ys) l2⟩

/-- **(2) does not depend on the choice of the answers.** -/
theorem Premise2.choice (h : W.Premise2 ans) : W.Premise2 ans' := by
  obtain ⟨a, b, c, ab, ac, bc, m, r⟩ := h
  have ex := fun {x y : W.State} => excludes_choice (x := x) (y := y) H H'
  exact ⟨a, b, c, ex.1 ab, ex.1 ac, ex.1 bc, order_choice H H' m, exchange_choice H H' r⟩

end

end ChainLaw.World
