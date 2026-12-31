import Mathlib.Analysis.SpecificLimits.Basic
import Reconstruction.Proofs.States

/-!
# How the rankings are made that show the limits

The states of a ranking are relations between sequences.  To see what they are, it is enough to say to which state each answer
leads (`next`), and how the sequences are ranked in each state (`rel`).  A `Frame` is a ranking given in this way.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Plausibility

/-- the state after a sequence of answers, if there is one -/
def Run {A X : Type*} (next : X → A → Option X) : X → List A → Option X
  | x, [] => some x
  | x, Q :: v => (next x Q).bind fun y => Run next y v

section Run

variable {A X : Type*} {next : X → A → Option X}

theorem run_append (x : X) (v u : List A) : Run next x (v ++ u) = (Run next x v).bind fun y => Run next y u := by
  induction v generalizing x with
  | nil => rfl
  | cons Q v ih =>
    show (next x Q).bind (fun y => Run next y (v ++ u)) = ((next x Q).bind fun y => Run next y v).bind _
    cases h : next x Q with
    | none => rfl
    | some y => exact ih y

theorem run_append_some {x y : X} {v : List A} (h : Run next x v = some y) (u : List A) : Run next x (v ++ u) = Run next y u := by
  rw [run_append, h]; rfl

theorem run_append_none {x : X} {v : List A} (h : Run next x v = none) (u : List A) : Run next x (v ++ u) = none := by
  rw [run_append, h]; rfl

theorem run_one (x : X) (Q : A) : Run next x [Q] = next x Q := by
  show (next x Q).bind (fun y => some y) = _
  cases next x Q <;> rfl

theorem run_times {x : X} {u : List A} (h : Run next x u = some x) (n : ℕ) : Run next x (times n u) = some x := by
  induction n with
  | zero => rfl
  | succ n ih => show Run next x (u ++ times n u) = _; rw [run_append_some h, ih]

end Run

/-- **A ranking given by its states** -/
structure Frame {A X : Type*} (R : Plausibility A) (next : X → A → Option X) (start : X) (rel : X → List A → List A → Prop) : Prop where
  after : ∀ {w y}, R.Possible w → Run next start w = some y → ∀ v v', R.ge (w ++ v) (w ++ v') ↔ rel y v v'
  runs : ∀ {w}, R.Possible w → ∃ y, Run next start w = some y
  reach : ∀ y, ∃ w, R.Possible w ∧ Run next start w = some y
  hom : ∀ {x v y}, Run next x v = some y → ∀ u u', rel x (v ++ u) (v ++ u') ↔ rel y u u'
  poss : ∀ x v, (∃ u, ¬ rel x u v) ↔ ∃ y, Run next x v = some y
  inj : ∀ {x y}, (∀ v v', rel x v v' ↔ rel y v v') → x = y

/-! ### Premise (2), said of the states alone -/

section Tests

variable {X : Type*} (yes : X → X → Prop) (nay : X → X → Option X)

/-- `Between` -/
def Bt (a b y : X) : Prop := ∀ z, ¬ yes z a → ¬ yes z b → ¬ yes y z

/-- `RoundTrip` -/
def Rt (a b y z : X) : Prop := Bt yes a b y ∧ Bt yes a b z ∧ Run nay a [y, z, b] = some a

/-- `OrderMatters` -/
def OrderM (a b x y z : X) : Prop := Rt yes nay a b y z ∧ Rt yes nay a b z y ∧
  ∃ s t, Run nay x [y, z, b] = some s ∧ Run nay x [z, y, b] = some t ∧ s ≠ t

/-- `Exchanges` -/
def ExchangeM (a b x y z : X) : Prop := ∀ u v, Rt yes nay a b u v →
  ∃ s, Run nay x [y, z, b, u, v, b] = some s ∧ Run nay x [u, v, b, y, z, b] = some s

end Tests

namespace Frame

variable {A X : Type*} {R : Plausibility A} {next : X → A → Option X} {start : X} {rel : X → List A → List A → Prop}

/-- if the ranking is that of the state at the start, much is immediate -/
theorem of_rel (h : ∀ w v, R.ge w v ↔ rel start w v) (hom : ∀ {x v y}, Run next x v = some y → ∀ u u', rel x (v ++ u) (v ++ u') ↔ rel y u u')
    (poss : ∀ x v, (∃ u, ¬ rel x u v) ↔ ∃ y, Run next x v = some y) (inj : ∀ {x y}, (∀ v v', rel x v v' ↔ rel y v v') → x = y)
    (reach : ∀ y, ∃ w, Run next start w = some y) : Frame R next start rel where
  after _ r v v' := by rw [h]; exact hom r v v'
  runs := fun {w} ⟨v, hv⟩ => (poss start w).1 ⟨v, by rwa [h] at hv⟩
  reach y := by
    obtain ⟨w, hw⟩ := reach y
    obtain ⟨u, hu⟩ := (poss start w).2 ⟨y, hw⟩
    exact ⟨w, ⟨u, by rwa [h]⟩, hw⟩
  hom := hom
  poss := poss
  inj := inj

variable (F : Frame R next start rel)
include F

/-- **the states** -/
def states : X ≃ R.State :=
  Equiv.ofBijective (fun x => ⟨rel x, by obtain ⟨w, h1, h2⟩ := F.reach x; exact ⟨w, h1, fun v v' => (F.after h1 h2 v v').symm⟩⟩)
    ⟨fun x y h => F.inj fun v v' => by have := congrArg (fun s : R.State => s.1 v v') h; exact iff_of_eq this, fun s => by
      obtain ⟨w, h1, h2⟩ := s.2
      obtain ⟨y, hy⟩ := F.runs h1
      exact ⟨y, State.ext' fun v v' => ((F.after h1 hy v v').symm.trans (h2 v v').symm)⟩⟩

theorem states_rel (x : X) (v v' : List A) : (F.states x).1 v v' ↔ rel x v v' := Iff.rfl

theorem possible_iff (x : X) (v : List A) : (F.states x).Possible v ↔ ∃ y, Run next x v = some y := F.poss x v

theorem leads_iff (x y : X) (v : List A) : Leads (F.states x) v (F.states y) ↔ Run next x v = some y := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (F.possible_iff x v).1 h.1
    have : y = z := F.inj fun u u' => (h.2 u u').trans (F.hom hz u u')
    rw [hz, this]
  · intro h
    exact ⟨(F.possible_iff x v).2 ⟨y, h⟩, fun u u' => (F.hom h u u').symm⟩

variable (ans : X → A)

/-- the answers that ask for the states -/
def ask (s : R.State) : A := ans (F.states.symm s)

theorem ask_states (x : X) : F.ask ans (F.states x) = ans x := by unfold ask; rw [Equiv.symm_apply_apply]

theorem asks (h : ∀ x y, rel y [ans x] [] ↔ y = x) : Asks (F.ask ans) := by
  intro s t
  obtain ⟨x, rfl⟩ := F.states.surjective s
  obtain ⟨y, rfl⟩ := F.states.surjective t
  rw [F.ask_states]
  exact (h x y).trans ⟨fun k => by rw [k], fun k => F.states.injective k⟩

theorem chain (h : ∀ (x : X) (Q : A), rel x [Q] [] → ∀ w, R.ge (w ++ [Q, ans x]) (w ++ [ans x]) ∧ R.ge (w ++ [ans x]) (w ++ [Q, ans x])) :
    Chain (F.ask ans) := by
  intro s Q hQ
  obtain ⟨x, rfl⟩ := F.states.surjective s
  rw [F.ask_states]
  exact h x Q hQ

/-- the answer that asks for `y` is possible in `x` -/
def Yes (_ : Frame R next start rel) (ans : X → A) (x y : X) : Prop := ∃ s, next x (ans y) = some s

/-- the state after the no to `y` -/
def Nay (_ : Frame R next start rel) (ans : X → A) (x y : X) : Option X := next x (R.no (ans y))

theorem excludes_iff (x y : X) : Excludes (F.ask ans) (F.states x) (F.states y) ↔ ¬ F.Yes ans x y := by
  unfold Excludes Yes
  rw [F.possible_iff, F.ask_states]
  simp only [run_one]

theorem between_iff (a b y : X) : Between (F.ask ans) (F.states a) (F.states b) (F.states y) ↔ Bt (F.Yes ans) a b y := by
  constructor
  · intro h z h1 h2
    exact (F.excludes_iff ans _ _).1 (h _ ((F.excludes_iff ans _ _).2 h1) ((F.excludes_iff ans _ _).2 h2))
  · intro h s h1 h2
    obtain ⟨z, rfl⟩ := F.states.surjective s
    exact (F.excludes_iff ans _ _).2 (h z ((F.excludes_iff ans _ _).1 h1) ((F.excludes_iff ans _ _).1 h2))

omit F in
theorem run_noes (F : Frame R next start rel) (x : X) (ys : List X) :
    Run next x (ys.map fun y => R.no (ans y)) = Run (F.Nay ans) x ys := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    show (next x (R.no (ans y))).bind _ = (next x (R.no (ans y))).bind _
    cases next x (R.no (ans y)) with
    | none => rfl
    | some z => exact ih z

theorem trip_eq (y z b : X) :
    trip (F.ask ans) (F.states y) (F.states z) (F.states b) = [y, z, b].map fun y => R.no (ans y) := by
  unfold trip; rw [F.ask_states, F.ask_states, F.ask_states]; rfl

theorem leads_noes (x s : X) (l : List X) :
    Leads (F.states x) (l.map fun y => R.no (ans y)) (F.states s) ↔ Run (F.Nay ans) x l = some s := by
  rw [F.leads_iff, F.run_noes]

theorem roundTrip_iff (a b y z : X) :
    RoundTrip (F.ask ans) (F.states a) (F.states b) (F.states y) (F.states z) ↔ Rt (F.Yes ans) (F.Nay ans) a b y z := by
  unfold RoundTrip Rt
  rw [F.between_iff ans, F.between_iff ans, F.trip_eq ans, F.leads_noes ans]

theorem order_iff (a b x y z : X) : OrderMatters (F.ask ans) (F.states a) (F.states b) (F.states x) (F.states y) (F.states z) ↔
    OrderM (F.Yes ans) (F.Nay ans) a b x y z := by
  unfold OrderMatters OrderM
  rw [F.roundTrip_iff ans, F.roundTrip_iff ans, F.trip_eq ans, F.trip_eq ans]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · rintro ⟨s, t, h1, h2, ne⟩
    obtain ⟨s, rfl⟩ := F.states.surjective s
    obtain ⟨t, rfl⟩ := F.states.surjective t
    exact ⟨s, t, (F.leads_noes ans _ _ _).1 h1, (F.leads_noes ans _ _ _).1 h2, fun k => ne (by rw [k])⟩
  · rintro ⟨s, t, h1, h2, ne⟩
    exact ⟨F.states s, F.states t, (F.leads_noes ans _ _ _).2 h1, (F.leads_noes ans _ _ _).2 h2, fun k => ne (F.states.injective k)⟩

theorem exchange_iff (a b x y z : X) : Exchanges (F.ask ans) (F.states a) (F.states b) (F.states x) (F.states y) (F.states z) ↔
    ExchangeM (F.Yes ans) (F.Nay ans) a b x y z := by
  have row : ∀ u v u' v' s, Leads (F.states x) (trip (F.ask ans) (F.states u) (F.states v) (F.states b) ++
      trip (F.ask ans) (F.states u') (F.states v') (F.states b)) (F.states s) ↔ Run (F.Nay ans) x [u, v, b, u', v', b] = some s := by
    intro u v u' v' s
    rw [F.trip_eq ans, F.trip_eq ans, ← List.map_append]; exact F.leads_noes ans _ _ _
  constructor
  · intro h u v T
    obtain ⟨s, r1, r2⟩ := h _ _ ((F.roundTrip_iff ans _ _ _ _).2 T)
    obtain ⟨s, rfl⟩ := F.states.surjective s
    exact ⟨s, (row _ _ _ _ _).1 r1, (row _ _ _ _ _).1 r2⟩
  · intro h u v T
    obtain ⟨u, rfl⟩ := F.states.surjective u
    obtain ⟨v, rfl⟩ := F.states.surjective v
    obtain ⟨s, r1, r2⟩ := h u v ((F.roundTrip_iff ans _ _ _ _).1 T)
    exact ⟨F.states s, (row _ _ _ _ _).2 r1, (row _ _ _ _ _).2 r2⟩

end Frame

end ChainLaw.Plausibility
