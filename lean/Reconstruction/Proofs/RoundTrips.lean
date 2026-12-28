import Reconstruction.Proofs.States

/-!
# What follows makes no difference to a comparison

The rule `AddsUp` speaks of round trips only.  From it follows `continues`: if two sequences lead to the same state, then the more
plausible one stays so whatever follows.  The proof is that of Hölder's theorem for orders that are invariant on one side: round
trips commute, up to ties, and an advantage that adds up at one end of a way adds up at the other.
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

theorem times_nil (n : ℕ) : times n ([] : List A) = [] := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem Leads.times {x : R.State} {l : List A} (h : Leads x l x) (n : ℕ) : Leads x (times n l) x := by
  induction n with
  | zero => exact .nil x
  | succ n ih => exact h.app ih

namespace Premise1

variable {ans : R.State → A} (H : R.Premise1 ans) (ad : R.AddsUp)
include H ad

/-- detours add up -/
theorem many {x : R.State} {l t : List A} (h : Leads x l x) (k : ¬ x.1 l []) (ht : x.Possible t) : ∃ n, x.1 t (Plausibility.times n l) := by
  obtain ⟨n, hn⟩ := ad x [] l t (.nil x) h k ht
  rw [times_nil, List.nil_append] at hn; exact ⟨n, hn⟩

omit H ad in
theorem times_gt {x : R.State} {l : List A} (h : Leads x l x) (k : ¬ x.1 l []) (n : ℕ) :
    ¬ x.1 (Plausibility.times (n + 1) l) (Plausibility.times n l) := by
  intro j
  rw [times_succ'] at j
  exact k (((h.times n).2 l []).2 (by rwa [List.append_nil]))

/-- a detour beforehand costs something -/
theorem detour_gt {x : R.State} {l m : List A} (h : Leads x l x) (k : ¬ x.1 l []) (hm : x.Possible m) : ¬ x.1 (l ++ m) m := by
  intro j
  have up : ∀ n, x.1 (Plausibility.times n l ++ m) m := by
    intro n
    induction n with
    | zero => exact x.refl m
    | succ n ih =>
      show x.1 ((l ++ Plausibility.times n l) ++ m) m
      rw [List.append_assoc]
      exact x.trans ((h.2 _ _).1 ih) j
  obtain ⟨n, hn⟩ := H.many ad h k hm
  exact times_gt h k n (x.trans (x.cost _ m) (x.trans (up (n + 1)) hn))

/-- round trips commute, if they cost something -/
theorem comm {x : R.State} {u v : List A} (hu : Leads x u x) (hv : Leads x v x) (k : ¬ x.1 u []) : x.1 (v ++ u) (u ++ v) := by
  by_contra j
  obtain ⟨n, hn⟩ := ad x (u ++ v) (v ++ u) u (hu.app hv) (hv.app hu) j hu.1
  rw [times_rotate] at hn
  exact H.detour_gt ad hu k ((hv.app hu).times n).1 hn

/-- an advantage that adds up is an advantage -/
theorem gt_of_adds {x : R.State} {c d s : List A} (hc : Leads x c x) (hd : Leads x d x) (hs : x.Possible s) (ks : ¬ x.1 s [])
    (h : ∀ t, x.Possible t → ∃ n, x.1 (Plausibility.times n c ++ t) (Plausibility.times n d)) : ¬ x.1 d c := by
  intro j
  have le : ∀ n, x.1 (Plausibility.times n d) (Plausibility.times n c) := by
    intro n
    by_cases k : x.1 c []
    · -- both cost nothing
      have kd := x.trans j k
      have : x.1 (Plausibility.times n d) [] := by
        induction n with
        | zero => exact x.refl []
        | succ n ih =>
          refine x.trans ((hd.2 (Plausibility.times n d) []).1 ih) ?_
          rwa [List.append_nil]
      exact x.trans this (x.top _)
    · induction n with
      | zero => exact x.refl []
      | succ n ih =>
        have s1 : x.1 (d ++ Plausibility.times n d) (d ++ Plausibility.times n c) := (hd.2 _ _).1 ih
        have s2 : x.1 (d ++ Plausibility.times n c) (Plausibility.times n c ++ d) := by
          cases n with
          | zero => show x.1 (d ++ []) ([] ++ d); rw [List.append_nil, List.nil_append]; exact x.refl d
          | succ m => exact H.comm ad (hc.times (m + 1)) hd fun q => k (x.trans (x.cost c _) q)
        have s3 : x.1 (Plausibility.times n c ++ d) (Plausibility.times n c ++ c) := ((hc.times n).2 _ _).1 j
        rw [← times_succ'] at s3
        exact x.trans s1 (x.trans s2 s3)
  obtain ⟨n, hn⟩ := h s hs
  have := x.trans hn (le n)
  exact ks (((hc.times n).2 s []).2 (by rwa [List.append_nil]))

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
    obtain ⟨n, hn⟩ := ad y (w ++ u) (w ++ v) (w ++ t) (hw.app hu) (hw.app hv) k' ((H.after_possible hw).1 ht)
    rw [← List.append_assoc, times_rotate, List.append_assoc] at hn
    have := y.trans hn (y.cost _ w)
    rw [times_rotate] at this
    exact ⟨n, (hw.2 _ _).2 this⟩
  · intro k j
    have k' : ¬ y.1 (w ++ v) (w ++ u) := by
      refine H.gt_of_adds ad (hw.app hu) (hw.app hv) py ky fun t ht => ?_
      obtain ⟨n, hn⟩ := ad x (u ++ w) (v ++ w) (u ++ t) (hu.app hw) (hv.app hw) k ((H.after_possible hu).1 ht)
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

end Premise1

end ChainLaw.Plausibility
