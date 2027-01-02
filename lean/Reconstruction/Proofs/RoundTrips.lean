import Reconstruction.Proofs.States
import Reconstruction.Proofs.OneMore

/-!
# What follows makes no difference to a comparison

The rule `AddsUp` speaks of round trips only.  By `OneMore.lean` the advantage of the more plausible one makes up for anything
(`makes_up`).  From this follows `continues`: if two sequences lead to the same state, then the more plausible one stays so whatever follows.
An advantage that adds up at one end of a way adds up at the other.
-/

set_option autoImplicit false

namespace ChainLaw.Plausibility

variable {A : Type*} {R : Plausibility A} [R.Ranked]

theorem times_append (l t : List A) (n : ℕ) : times n l ++ (l ++ t) = l ++ (times n l ++ t) := by
  induction n with
  | zero => rfl
  | succ n ih => show (l ++ times n l) ++ (l ++ t) = l ++ ((l ++ times n l) ++ t); rw [List.append_assoc, ih, List.append_assoc]

theorem times_succ' (l : List A) (n : ℕ) : times (n + 1) l = times n l ++ l := by
  have := times_append l [] n
  rw [List.append_nil, List.append_nil] at this; exact this.symm

/-- `(p q)ⁿ p = p (q p)ⁿ` -/
theorem times_rotate (p q : List A) (n : ℕ) : times n (p ++ q) ++ p = p ++ times n (q ++ p) := by
  induction n with
  | zero => show [] ++ p = p ++ []; rw [List.nil_append, List.append_nil]
  | succ n ih =>
    show (p ++ q) ++ times n (p ++ q) ++ p = p ++ ((q ++ p) ++ times n (q ++ p))
    rw [List.append_assoc, ih]; simp only [List.append_assoc]

theorem Leads.times {x : R.State} {l : List A} (h : Leads x l x) (n : ℕ) : Leads x (times n l) x := by
  induction n with
  | zero => exact .nil x
  | succ n ih => exact h.app ih

/-! ### Round trips and what they cost -/

/-- the round trips from `x`, one after the other -/
def Trip (x : R.State) : Type _ := {v : List A // Leads x v x}

instance (x : R.State) : Monoid (Trip x) where
  mul a b := ⟨a.1 ++ b.1, a.2.app b.2⟩
  one := ⟨[], .nil x⟩
  mul_assoc _ _ _ := Subtype.ext (List.append_assoc _ _ _)
  one_mul _ := Subtype.ext (List.nil_append _)
  mul_one _ := Subtype.ext (List.append_nil _)

theorem Trip.val_pow {x : R.State} (a : Trip x) (n : ℕ) : (a ^ n).1 = Plausibility.times n a.1 := by
  induction n with
  | zero => rw [pow_zero]; rfl
  | succ n ih => rw [pow_succ']; show a.1 ++ (a ^ n).1 = _; rw [ih]; rfl

/-- the more plausible one costs less -/
def State.costs (x : R.State) : Costs (Trip x) where
  le a b := x.1 a.1 b.1
  total _ _ := x.total _ _
  trans h k := x.trans h k
  one_le _ := x.top _
  left {a _ _} := (a.2.2 _ _).symm

theorem AddsUp.onceMore (ad : R.AddsUp) (x : R.State) : x.costs.OnceMore := fun a b h => by
  obtain ⟨n, hn⟩ := ad x a.1 b.1 a.2 b.2 ((x.total _ _).resolve_right h) h
  refine ⟨n, ?_⟩
  show x.1 (a ^ (n + 1)).1 (b ^ n).1
  rwa [Trip.val_pow, Trip.val_pow]

namespace Own

variable {ans : R.State → A} (H : R.Own ans) (ad : R.AddsUp)
include H ad

/-- **An advantage makes up for anything that is possible**, if it is repeated often enough. -/
theorem makes_up {x : R.State} {u v t : List A} (hu : Leads x u x) (hv : Leads x v x) (k : ¬ x.1 v u) (ht : x.Possible t) :
    ∃ n, x.1 (Plausibility.times n u ++ t) (Plausibility.times n v) := by
  obtain ⟨g, hg⟩ := H.conn (x.after t ht) x
  let a : Trip x := ⟨u, hu⟩
  let b : Trip x := ⟨v, hv⟩
  obtain ⟨n, hn⟩ := Costs.full (ad.onceMore x) (a := a) (b := b) k ⟨t ++ g, (x.leads_after t ht).app hg⟩
  change x.1 ((a ^ n).1 ++ (t ++ g)) (b ^ n).1 at hn
  rw [Trip.val_pow, Trip.val_pow, ← List.append_assoc] at hn
  exact ⟨n, x.trans (x.cost _ g) hn⟩

/-- an advantage that makes up for everything is an advantage -/
theorem gt_of_adds {x : R.State} {c d s : List A} (hc : Leads x c x) (hd : Leads x d x) (hs : x.Possible s) (ks : ¬ x.1 s [])
    (h : ∀ t, x.Possible t → ∃ n, x.1 (Plausibility.times n c ++ t) (Plausibility.times n d)) : ¬ x.1 d c := by
  intro j
  obtain ⟨n, hn⟩ := h s hs
  let a : Trip x := ⟨d, hd⟩
  let b : Trip x := ⟨c, hc⟩
  have le := Costs.pow_mono (ad.onceMore x) (a := a) (b := b) j n
  change x.1 (a ^ n).1 (b ^ n).1 at le
  rw [Trip.val_pow, Trip.val_pow] at le
  exact ks (((hc.times n).2 s []).2 (by rw [List.append_nil]; exact x.trans hn le))

/-- **a way back at the end makes no difference** -/
theorem continues_back {x y : R.State} {u v w : List A} (hu : Leads x u y) (hv : Leads x v y) (hw : Leads y w x)
    (hs : ∀ z : R.State, ∃ s, z.Possible s ∧ ¬ z.1 s []) : x.1 v u ↔ x.1 (v ++ w) (u ++ w) := by
  obtain ⟨sx, px, kx⟩ := hs x
  obtain ⟨sy, py, ky⟩ := hs y
  rw [← not_iff_not]
  constructor
  · intro k
    have k' : ¬ y.1 (w ++ v) (w ++ u) := fun j => k ((hw.2 v u).2 j)
    refine H.gt_of_adds ad (hu.app hw) (hv.app hw) px kx fun t ht => ?_
    obtain ⟨n, hn⟩ := H.makes_up ad (hw.app hu) (hw.app hv) k' ((H.after_possible hw).1 ht)
    rw [← List.append_assoc, times_rotate, List.append_assoc] at hn
    have := y.trans hn (y.cost _ w)
    rw [times_rotate] at this
    exact ⟨n, (hw.2 _ _).2 this⟩
  · intro k j
    have k' : ¬ y.1 (w ++ v) (w ++ u) := by
      refine H.gt_of_adds ad (hw.app hu) (hw.app hv) py ky fun t ht => ?_
      obtain ⟨n, hn⟩ := H.makes_up ad (hu.app hw) (hv.app hw) k ((H.after_possible hu).1 ht)
      refine ⟨n + 1, ?_⟩
      have e1 : Plausibility.times (n + 1) (w ++ u) ++ t = w ++ (Plausibility.times n (u ++ w) ++ (u ++ t)) := by
        rw [times_succ', List.append_assoc, List.append_assoc, ← List.append_assoc, times_rotate, List.append_assoc]
      have e2 : Plausibility.times (n + 1) (w ++ v) = w ++ Plausibility.times n (v ++ w) ++ v := by
        rw [times_succ', ← List.append_assoc, times_rotate]
      rw [e1, e2]
      exact y.trans ((hw.2 _ _).1 hn) (y.cost _ v)
    exact k' ((hw.2 v u).1 j)

/-- **What follows makes no difference**: if `u` and `v` lead to the same state, then `u` is at least as plausible as `v` exactly if
    this is so when `w` follows. -/
theorem continues {x y z : R.State} {u v w : List A} (hu : Leads x u y) (hv : Leads x v y) (hw : Leads y w z)
    (hs : ∀ z : R.State, ∃ s, z.Possible s ∧ ¬ z.1 s []) : x.1 v u ↔ x.1 (v ++ w) (u ++ w) := by
  obtain ⟨g, hg⟩ := H.conn z x
  have h1 := H.continues_back ad hu hv (hw.app hg) hs
  have h2 := H.continues_back ad (hu.app hw) (hv.app hw) hg hs
  rw [List.append_assoc, List.append_assoc] at h2
  exact h1.trans h2.symm

end Own

end ChainLaw.Plausibility
