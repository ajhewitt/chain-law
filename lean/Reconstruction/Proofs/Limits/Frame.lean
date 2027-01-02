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

end Run

/-- **A ranking given by its states** -/
structure Frame {A X : Type*} (R : Plausibility A) (next : X → A → Option X) (start : X) (rel : X → List A → List A → Prop) : Prop where
  after : ∀ {w y}, R.Possible w → Run next start w = some y → ∀ v v', R.ge (w ++ v) (w ++ v') ↔ rel y v v'
  runs : ∀ {w}, R.Possible w → ∃ y, Run next start w = some y
  reach : ∀ y, ∃ w, R.Possible w ∧ Run next start w = some y
  hom : ∀ {x v y}, Run next x v = some y → ∀ u u', rel x (v ++ u) (v ++ u') ↔ rel y u u'
  poss : ∀ x v, (∃ u, ¬ rel x u v) ↔ ∃ y, Run next x v = some y
  inj : ∀ {x y}, (∀ v v', rel x v v' ↔ rel y v v') → x = y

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
    Plausibility.Premise1 (F.ask ans) := by
  intro s Q hQ
  obtain ⟨x, rfl⟩ := F.states.surjective s
  rw [F.ask_states]
  exact h x Q hQ

/-- the answer that asks for `y` is possible in `x` -/
def Yes (_ : Frame R next start rel) (ans : X → A) (x y : X) : Prop := ∃ s, next x (ans y) = some s

theorem excludes_iff (x y : X) : Excludes (F.ask ans) (F.states x) (F.states y) ↔ ¬ F.Yes ans x y := by
  unfold Excludes Yes
  rw [F.possible_iff, F.ask_states]
  simp only [run_one]

theorem between_iff (a b y : X) : Between (F.ask ans) (F.states a) (F.states b) (F.states y) ↔
    y ≠ a ∧ y ≠ b ∧ ∀ z, ¬ F.Yes ans z a → ¬ F.Yes ans z b → ¬ F.Yes ans y z := by
  unfold Between
  rw [F.states.injective.ne_iff, F.states.injective.ne_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h z h1 h2 => ?_, fun h s h1 h2 => ?_⟩
  · exact (F.excludes_iff ans _ _).1 (h _ ((F.excludes_iff ans _ _).2 h1) ((F.excludes_iff ans _ _).2 h2))
  · obtain ⟨z, rfl⟩ := F.states.surjective s
    exact (F.excludes_iff ans _ _).2 (h z ((F.excludes_iff ans _ _).1 h1) ((F.excludes_iff ans _ _).1 h2))

/-- a sequence of Premise (2), in the answers that ask for the states -/
theorem row_eq (y z b s t x : X) : row (F.ask ans) (F.states y) (F.states z) (F.states b) (F.states s) (F.states t) (F.states x) =
    [R.no (ans y), R.no (ans z), R.no (ans b), R.no (ans s), R.no (ans t), ans x] := by
  unfold row; simp only [F.ask_states]

end Frame

end ChainLaw.Plausibility
