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

/-- `Excursion` -/
def Exc (a b : X) (ys : List X) : Prop := (∀ y ∈ ys, Bt yes a b y) ∧ ∃ s, Run nay a (ys ++ [b]) = some s

/-- `OrderMatters` -/
def OrderM (a b c : X) : Prop := ∃ y z, Bt yes a b y ∧ Bt yes a b z ∧ Exc yes nay a b [y, z] ∧ Exc yes nay a b [z, y] ∧
  ∃ x s t, Bt yes a c x ∧ Run nay x [y, z, b] = some s ∧ Run nay x [z, y, b] = some t ∧ s ≠ t

/-- `RoundTripsExchange` -/
def ExchangeM (a b c : X) : Prop := ∀ ys zs, Exc yes nay a b ys → Exc yes nay a b zs → ∀ x, Bt yes a c x →
  ∃ s, Run nay x ((ys ++ [b]) ++ (zs ++ [b])) = some s ∧ Run nay x ((zs ++ [b]) ++ (ys ++ [b])) = some s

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

theorem noes_eq (ys : List X) (b : X) : noes (F.ask ans) (ys.map F.states) (F.states b) = (ys ++ [b]).map fun y => R.no (ans y) := by
  unfold noes
  rw [List.map_map, List.map_append, F.ask_states]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  show R.no (F.ask ans (F.states y)) = _
  rw [F.ask_states]

theorem leads_noes (x s : X) (ys : List X) (b : X) :
    Leads (F.states x) (noes (F.ask ans) (ys.map F.states) (F.states b)) (F.states s) ↔ Run (F.Nay ans) x (ys ++ [b]) = some s := by
  rw [F.leads_iff, F.noes_eq, F.run_noes]

theorem excursion_iff (a b : X) (ys : List X) :
    Excursion (F.ask ans) (F.states a) (F.states b) (noes (F.ask ans) (ys.map F.states) (F.states b)) → ∃ zs, Exc (F.Yes ans) (F.Nay ans) a b zs ∧
      noes (F.ask ans) (ys.map F.states) (F.states b) = noes (F.ask ans) (zs.map F.states) (F.states b) := by
  rintro ⟨ts, h1, h2, h3⟩
  have e : (ts.map F.states.symm).map F.states = ts := by rw [List.map_map]; simp
  refine ⟨ts.map F.states.symm, ⟨fun y hy => ?_, ?_⟩, by rw [e, h2]⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
    exact (F.between_iff ans _ _ _).1 (by rw [Equiv.apply_symm_apply]; exact h1 t ht)
  · rw [h2, ← e, F.possible_iff, F.noes_eq, F.run_noes] at h3
    exact h3

theorem excursion_of {a b : X} {ys : List X} (h : Exc (F.Yes ans) (F.Nay ans) a b ys) :
    Excursion (F.ask ans) (F.states a) (F.states b) (noes (F.ask ans) (ys.map F.states) (F.states b)) := by
  refine ⟨ys.map F.states, fun s hs => ?_, rfl, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs
    exact (F.between_iff ans _ _ _).2 (h.1 y hy)
  · rw [F.possible_iff, F.noes_eq, F.run_noes]; exact h.2

theorem order_of {a b c : X} (h : OrderM (F.Yes ans) (F.Nay ans) a b c) :
    OrderMatters (F.ask ans) (F.states a) (F.states b) (F.states c) := by
  obtain ⟨y, z, hy, hz, E1, E2, x, s, t, hx, r1, r2, ne⟩ := h
  exact ⟨F.states y, F.states z, (F.between_iff ans _ _ _).2 hy, (F.between_iff ans _ _ _).2 hz, F.excursion_of ans E1, F.excursion_of ans E2,
    F.states x, F.states s, F.states t, (F.between_iff ans _ _ _).2 hx, (F.leads_noes ans x s [y, z] b).2 r1,
    (F.leads_noes ans x t [z, y] b).2 r2, fun k => ne (F.states.injective k)⟩

theorem exchange_of {a b c : X} (h : ExchangeM (F.Yes ans) (F.Nay ans) a b c) :
    RoundTripsExchange (F.ask ans) (F.states a) (F.states b) (F.states c) := by
  rintro L₁ L₂ ⟨ss, h1, rfl, h3⟩ ⟨ts, k1, rfl, k3⟩ x hx
  obtain ⟨x, rfl⟩ := F.states.surjective x
  have e : ∀ ts : List R.State, (ts.map F.states.symm).map F.states = ts := fun ts => by rw [List.map_map]; simp
  rw [← e ss, ← e ts] at *
  obtain ⟨ys, E1, e1⟩ := F.excursion_iff ans a b _ ⟨_, h1, rfl, h3⟩
  obtain ⟨zs, E2, e2⟩ := F.excursion_iff ans a b _ ⟨_, k1, rfl, k3⟩
  obtain ⟨s, r1, r2⟩ := h ys zs E1 E2 x ((F.between_iff ans _ _ _).1 hx)
  refine ⟨F.states s, ?_, ?_⟩
  · rw [e1, e2, F.leads_iff, F.noes_eq, F.noes_eq, ← List.map_append, F.run_noes]; exact r1
  · rw [e1, e2, F.leads_iff, F.noes_eq, F.noes_eq, ← List.map_append, F.run_noes]; exact r2

theorem order_iff {a b c : X} (h : OrderMatters (F.ask ans) (F.states a) (F.states b) (F.states c)) :
    OrderM (F.Yes ans) (F.Nay ans) a b c := by
  obtain ⟨y, z, hy, hz, ⟨-, -, -, p1⟩, ⟨-, -, -, p2⟩, x, s, t, hx, r1, r2, ne⟩ := h
  obtain ⟨y, rfl⟩ := F.states.surjective y
  obtain ⟨z, rfl⟩ := F.states.surjective z
  obtain ⟨x, rfl⟩ := F.states.surjective x
  obtain ⟨s, rfl⟩ := F.states.surjective s
  obtain ⟨t, rfl⟩ := F.states.surjective t
  have hy' := (F.between_iff ans _ _ _).1 hy
  have hz' := (F.between_iff ans _ _ _).1 hz
  have q1 : ∃ s, Run (F.Nay ans) a ([y, z] ++ [b]) = some s := by
    rw [← F.run_noes, ← F.noes_eq]; exact (F.possible_iff a _).1 p1
  have q2 : ∃ s, Run (F.Nay ans) a ([z, y] ++ [b]) = some s := by
    rw [← F.run_noes, ← F.noes_eq]; exact (F.possible_iff a _).1 p2
  exact ⟨y, z, hy', hz', ⟨by simp [hy', hz'], q1⟩, ⟨by simp [hy', hz'], q2⟩, x, s, t, (F.between_iff ans _ _ _).1 hx,
    (F.leads_noes ans x s [y, z] b).1 r1, (F.leads_noes ans x t [z, y] b).1 r2, fun k => ne (by rw [k])⟩

theorem exchange_iff {a b c : X} (h : RoundTripsExchange (F.ask ans) (F.states a) (F.states b) (F.states c)) :
    ExchangeM (F.Yes ans) (F.Nay ans) a b c := by
  intro ys zs E1 E2 x hx
  obtain ⟨s, r1, r2⟩ := h _ _ (F.excursion_of ans E1) (F.excursion_of ans E2) (F.states x) ((F.between_iff ans _ _ _).2 hx)
  obtain ⟨s, rfl⟩ := F.states.surjective s
  rw [F.leads_iff, F.noes_eq, F.noes_eq, ← List.map_append, F.run_noes] at r1 r2
  exact ⟨s, r1, r2⟩

end Frame

end ChainLaw.Plausibility
