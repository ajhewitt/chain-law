import Reconstruction.Proofs.Probabilities

/-!
# The premises with and without numbers

A ranking `R` and probabilities `W` for the same sequences *fit* if they agree on what is possible, on what is certain, and on which
sequences leave the same state.  Then the states are the same, and so are the two premises.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Plausibility

variable {A : Type*} {R : Plausibility A} {W : World A}

/-- the ranking and the probabilities agree on what is possible, what is certain, and which sequences leave the same state -/
structure Fit (R : Plausibility A) (W : World A) : Prop where
  ranked : R.Ranked
  no : W.no = R.no
  pos : ∀ w, R.Possible w ↔ 0 < W.P w
  same : ∀ w w', R.Possible w → R.Possible w' →
    ((∀ v v', R.ge (w ++ v) (w ++ v') ↔ R.ge (w' ++ v) (w' ++ v')) ↔ ∀ v, W.P (w ++ v) / W.P w = W.P (w' ++ v) / W.P w')
  certain : ∀ w Q, R.Possible w → (R.ge (w ++ [Q]) w ↔ W.P (w ++ [Q]) = W.P w)

namespace Fit

/-- one sequence leaves both states -/
def Rel (x : R.State) (s : W.State) : Prop :=
  ∃ w, R.Possible w ∧ (∀ v v', x.1 v v' ↔ R.ge (w ++ v) (w ++ v')) ∧ ∀ v, s.prob v = W.P (w ++ v) / W.P w

variable (F : Fit R W)
include F

theorem rel_iff {x y : R.State} {s t : W.State} (h : Rel x s) (k : Rel y t) : x = y ↔ s = t := by
  obtain ⟨w, pw, h1, h2⟩ := h
  obtain ⟨w', pw', k1, k2⟩ := k
  have := F.same w w' pw pw'
  constructor
  · rintro rfl
    exact World.State.ext fun v => by rw [h2, k2]; exact this.1 (fun v v' => (h1 v v').symm.trans (k1 v v')) v
  · rintro rfl
    exact State.ext' fun v v' => (h1 v v').trans ((this.2 fun v => (h2 v).symm.trans (k2 v)) v v' |>.trans (k1 v v').symm)

theorem exists_right (x : R.State) : ∃ s : W.State, Rel x s := by
  obtain ⟨w, hw, h⟩ := x.2
  exact ⟨⟨fun v => W.P (w ++ v) / W.P w, w, (F.pos w).1 hw, fun _ => rfl⟩, w, hw, h, fun _ => rfl⟩

theorem exists_left (s : W.State) : ∃ x : R.State, Rel x s := by
  obtain ⟨w, hw, h⟩ := s.2
  have p := (F.pos w).2 hw
  exact ⟨⟨fun v v' => R.ge (w ++ v) (w ++ v'), w, p, fun _ _ => Iff.rfl⟩, w, p, fun _ _ => Iff.rfl, h⟩

/-- **the states are the same** -/
def states : R.State ≃ W.State :=
  Equiv.ofBijective (fun x => (F.exists_right x).choose)
    ⟨fun x y h => (F.rel_iff (F.exists_right x).choose_spec (F.exists_right y).choose_spec).2 h, fun s => by
      obtain ⟨x, hx⟩ := F.exists_left s
      exact ⟨x, (F.rel_iff (F.exists_right x).choose_spec hx).1 rfl⟩⟩

theorem rel (x : R.State) : Rel x (F.states x) := (F.exists_right x).choose_spec

theorem possible (x : R.State) (v : List A) : x.Possible v ↔ 0 < (F.states x).prob v := by
  have := F.ranked
  obtain ⟨w, hw, h1, h2⟩ := F.rel x
  have p := (F.pos w).1 hw
  rw [h2, div_pos_iff_of_pos_right p, ← F.pos]
  have l : Leads (ownOf R x.nil_possible) w x := ⟨hw, h1⟩
  constructor
  · rintro ⟨u, hu⟩; exact ⟨w ++ u, fun k => hu ((h1 u v).2 k)⟩
  · intro k
    by_contra no
    have low : ∀ u, R.ge (w ++ u) (w ++ v) := fun u => (h1 u v).1 (x.least no u)
    obtain ⟨t, ht⟩ := hw
    have : Nonempty A := by
      by_contra no'
      have e : ∀ l : List A, l = [] := fun l => by
        cases l with
        | nil => rfl
        | cons Q _ => exact absurd ⟨Q⟩ no'
      exact ht (by rw [e t, e w]; exact Plausibility.refl [])
    obtain ⟨Q⟩ := this
    obtain ⟨s, hs⟩ := k
    exact hs (Plausibility.trans (Plausibility.again s w Q) (low _))

theorem certain_iff (x : R.State) (Q : A) : x.Certain Q ↔ (F.states x).prob [Q] = 1 := by
  obtain ⟨w, hw, h1, h2⟩ := F.rel x
  have p := (F.pos w).1 hw
  have e : x.Certain Q ↔ R.ge (w ++ [Q]) w := by
    have := h1 [Q] []; rwa [List.append_nil] at this
  rw [e, F.certain w Q hw, h2, div_eq_one_iff_eq p.ne']

theorem leads_iff (x y : R.State) (v : List A) : Leads x v y ↔ World.Leads (F.states x) v (F.states y) := by
  obtain ⟨w, hw, h1, h2⟩ := F.rel x
  have p := (F.pos w).1 hw
  have pv := F.possible x v
  constructor
  · intro l
    have q := pv.1 l.1
    refine ⟨q, ?_⟩
    have q' : 0 < W.P (w ++ v) := by rw [h2] at q; exact (div_pos_iff_of_pos_right p).1 q
    have r : Rel y ((F.states x).run v q) := ⟨w ++ v, (F.pos _).2 q', fun u u' => by
      rw [l.2, h1, List.append_assoc, List.append_assoc], fun u => by
      rw [World.State.run_prob, h2, h2, List.append_assoc]; field_simp⟩
    intro u
    rw [(F.rel_iff (F.rel y) r).1 rfl]; rfl
  · intro l
    have q := pv.2 l.1
    have q' : 0 < W.P (w ++ v) := by have := l.1; rw [h2] at this; exact (div_pos_iff_of_pos_right p).1 this
    have r : Rel (x.after v q) (F.states y) := ⟨w ++ v, (F.pos _).2 q', fun u u' => by
      rw [List.append_assoc, List.append_assoc]; exact h1 _ _, fun u => by
      rw [l.2, h2, h2, List.append_assoc]; field_simp⟩
    have := x.leads_after v q
    rwa [(F.rel_iff r (F.rel y)).2 rfl] at this

variable (ans : R.State → A)

/-- the answers that ask for the states, on the other side -/
def ask (s : W.State) : A := ans (F.states.symm s)

theorem ask_states (x : R.State) : F.ask ans (F.states x) = ans x := by unfold ask; rw [Equiv.symm_apply_apply]

theorem excludes_iff (x y : R.State) : Excludes ans x y ↔ World.Excludes (F.ask ans) (F.states x) (F.states y) := by
  unfold Excludes World.Excludes
  rw [F.possible, F.ask_states, not_lt]
  exact ⟨fun h => le_antisymm h (World.State.prob_nonneg _ _), fun h => h.le⟩

theorem between_iff (a b y : R.State) :
    Between ans a b y ↔ World.Between (F.ask ans) (F.states a) (F.states b) (F.states y) := by
  constructor
  · intro h s h1 h2
    obtain ⟨z, rfl⟩ := F.states.surjective s
    exact (F.excludes_iff ans _ _).1 (h z ((F.excludes_iff ans _ _).2 h1) ((F.excludes_iff ans _ _).2 h2))
  · intro h z h1 h2
    exact (F.excludes_iff ans _ _).2 (h _ ((F.excludes_iff ans _ _).1 h1) ((F.excludes_iff ans _ _).1 h2))

theorem noes_eq (ys : List R.State) (b : R.State) :
    noes ans ys b = World.noes (F.ask ans) (ys.map F.states) (F.states b) := by
  unfold noes World.noes
  rw [List.map_map, F.no, F.ask_states]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  show _ = R.no (F.ask ans (F.states y)); rw [F.ask_states]

theorem excursion_iff (a b : R.State) (L : List A) :
    Excursion ans a b L ↔ World.Excursion (F.ask ans) (F.states a) (F.states b) L := by
  constructor
  · rintro ⟨ys, h1, h2, h3⟩
    refine ⟨ys.map F.states, fun s hs => ?_, by rw [h2, F.noes_eq], (F.possible a L).1 h3⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
    exact (F.between_iff ans _ _ _).1 (h1 y hy)
  · rintro ⟨ss, h1, h2, h3⟩
    have e : (ss.map F.states.symm).map F.states = ss := by rw [List.map_map]; simp
    refine ⟨ss.map F.states.symm, fun y hy => ?_, by rw [h2, F.noes_eq, e], (F.possible a L).2 h3⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    exact (F.between_iff ans _ _ _).2 (by rw [Equiv.apply_symm_apply]; exact h1 s hs)

/-- **`OrderMatters` is the same with and without numbers.** -/
theorem order_iff (a b c : R.State) :
    OrderMatters ans a b c ↔ World.OrderMatters (F.ask ans) (F.states a) (F.states b) (F.states c) := by
  have e2 : ∀ y z b : R.State, noes ans [y, z] b = World.noes (F.ask ans) [F.states y, F.states z] (F.states b) :=
    fun y z b => F.noes_eq ans [y, z] b
  constructor
  · rintro ⟨y, z, hy, hz, E1, E2, x, s, t, hx, h1, h2, ne⟩
    exact ⟨F.states y, F.states z, (F.between_iff ans _ _ _).1 hy, (F.between_iff ans _ _ _).1 hz,
      by rw [← e2]; exact (F.excursion_iff ans _ _ _).1 E1, by rw [← e2]; exact (F.excursion_iff ans _ _ _).1 E2,
      F.states x, F.states s, F.states t, (F.between_iff ans _ _ _).1 hx, by rw [← e2]; exact (F.leads_iff _ _ _).1 h1,
      by rw [← e2]; exact (F.leads_iff _ _ _).1 h2, fun k => ne (F.states.injective k)⟩
  · rintro ⟨y, z, hy, hz, E1, E2, x, s, t, hx, h1, h2, ne⟩
    obtain ⟨y, rfl⟩ := F.states.surjective y
    obtain ⟨z, rfl⟩ := F.states.surjective z
    obtain ⟨x, rfl⟩ := F.states.surjective x
    obtain ⟨s, rfl⟩ := F.states.surjective s
    obtain ⟨t, rfl⟩ := F.states.surjective t
    rw [← e2] at E1 E2 h1 h2
    exact ⟨y, z, (F.between_iff ans _ _ _).2 hy, (F.between_iff ans _ _ _).2 hz, (F.excursion_iff ans _ _ _).2 E1,
      (F.excursion_iff ans _ _ _).2 E2, x, s, t, (F.between_iff ans _ _ _).2 hx, (F.leads_iff _ _ _).2 h1,
      (F.leads_iff _ _ _).2 h2, fun k => ne (by rw [k])⟩

/-- **`RoundTripsExchange` is the same with and without numbers.** -/
theorem exchange_iff (a b c : R.State) :
    RoundTripsExchange ans a b c ↔ World.RoundTripsExchange (F.ask ans) (F.states a) (F.states b) (F.states c) := by
  constructor
  · intro ex L₁ L₂ h1 h2 x hx
    obtain ⟨x, rfl⟩ := F.states.surjective x
    obtain ⟨s, k1, k2⟩ := ex L₁ L₂ ((F.excursion_iff ans _ _ _).2 h1) ((F.excursion_iff ans _ _ _).2 h2) x
      ((F.between_iff ans _ _ _).2 hx)
    exact ⟨F.states s, (F.leads_iff _ _ _).1 k1, (F.leads_iff _ _ _).1 k2⟩
  · intro ex L₁ L₂ h1 h2 x hx
    obtain ⟨s, k1, k2⟩ := ex L₁ L₂ ((F.excursion_iff ans _ _ _).1 h1) ((F.excursion_iff ans _ _ _).1 h2) (F.states x)
      ((F.between_iff ans _ _ _).1 hx)
    obtain ⟨s, rfl⟩ := F.states.surjective s
    exact ⟨s, (F.leads_iff _ _ _).2 k1, (F.leads_iff _ _ _).2 k2⟩

/-- **Premise (2) is the same with and without numbers**, for states that exclude one another. -/
theorem two_iff : (∃ a b c : R.State, Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
    OrderMatters ans a b c ∧ RoundTripsExchange ans a b c) ↔ W.Premise2 (F.ask ans) := by
  constructor
  · rintro ⟨a, b, c, ab, ac, bc, om, ex⟩
    exact ⟨F.states a, F.states b, F.states c, (F.excludes_iff ans _ _).1 ab, (F.excludes_iff ans _ _).1 ac,
      (F.excludes_iff ans _ _).1 bc, (F.order_iff ans _ _ _).1 om, (F.exchange_iff ans _ _ _).1 ex⟩
  · rintro ⟨a, b, c, ab, ac, bc, om, ex⟩
    obtain ⟨a, rfl⟩ := F.states.surjective a
    obtain ⟨b, rfl⟩ := F.states.surjective b
    obtain ⟨c, rfl⟩ := F.states.surjective c
    exact ⟨a, b, c, (F.excludes_iff ans _ _).2 ab, (F.excludes_iff ans _ _).2 ac, (F.excludes_iff ans _ _).2 bc,
      (F.order_iff ans _ _ _).2 om, (F.exchange_iff ans _ _ _).2 ex⟩

/-- **Premise (1) with numbers**, if ties have equal numbers -/
theorem one_of (tie : ∀ w v, R.ge w v → R.ge v w → W.P w = W.P v) (H : R.Premise1 ans) : W.Premise1 (F.ask ans) where
  certain s t := by
    obtain ⟨x, rfl⟩ := F.states.surjective s
    obtain ⟨y, rfl⟩ := F.states.surjective t
    rw [F.ask_states, ← F.certain_iff, H.certain]
    exact ⟨fun h => by rw [h], fun h => F.states.injective h⟩
  chain s Q hQ w := by
    obtain ⟨x, rfl⟩ := F.states.surjective s
    rw [F.ask_states]
    have := H.chain x Q ((F.certain_iff x Q).2 hQ) w
    exact tie _ _ this.1 this.2

omit ans in
/-- **Premise (1) without numbers**, if equal numbers tie -/
theorem of_one (tie : ∀ w v, W.P w = W.P v → R.ge w v) {ask' : W.State → A} (H : W.Premise1 ask') :
    R.Premise1 fun x => ask' (F.states x) where
  certain x y := by
    rw [F.certain_iff, H.certain]
    exact ⟨fun h => F.states.injective h, fun h => by rw [h]⟩
  chain x Q hQ w := by
    have := H.chain (F.states x) Q ((F.certain_iff x Q).1 hQ) w
    exact ⟨tie _ _ this, tie _ _ this.symm⟩

end Fit

end ChainLaw.Plausibility
