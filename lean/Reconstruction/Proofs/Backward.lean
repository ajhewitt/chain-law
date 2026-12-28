import Mathlib.Analysis.SpecificLimits.Basic
import Reconstruction.Proofs.SameStates

/-!
# From numbers to the premises

If a ranking is the order of the probabilities of a `World` with Premise (1), then the two have the same states and the same premises,
and an advantage adds up.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw.Plausibility

variable {A : Type*} {R : Plausibility A} {W : World A}

/-- **The ranking of the probabilities** -/
def _root_.ChainLaw.World.ranking (W : World A) : Plausibility A where
  no := W.no
  no_no := W.no_no
  ge w v := W.P v ≤ W.P w

/-- the order of probabilities is a ranking -/
theorem ranks_of_order (no : W.no = R.no) (ord : ∀ w v, R.ge w v ↔ W.P v ≤ W.P w) (Q : A) : R.Ranks where
  total w v := by rw [ord, ord]; exact le_total _ _
  transitive w v u h k := by rw [ord] at *; exact k.trans h
  start := ⟨[Q, W.no Q], by
    have := W.again [] Q
    rw [List.nil_append] at this
    rw [ord, W.nil, this]; exact not_le.2 one_pos⟩
  again v w Q u := by
    rw [ord, ← no, le_antisymm ((World.mono (w ++ [Q, W.no Q]) u).trans (W.again w Q).le) (W.nonneg _)]
    exact W.nonneg v
  reverse w Q S h := by
    rw [ord] at *; rw [← no]; have := W.split w Q; have := W.split w S; linarith

theorem ranked_of_order (no : W.no = R.no) (ord : ∀ w v, R.ge w v ↔ W.P v ≤ W.P w) (Q : A) : R.Ranked where
  total := (ranks_of_order no ord Q).total
  trans := (ranks_of_order no ord Q).transitive
  cost w Q := by rw [ord]; exact World.mono w [Q]
  again v w Q := by have := (ranks_of_order no ord Q).again v w Q []; rwa [List.append_nil] at this
  reverse := (ranks_of_order no ord Q).reverse

/-- a ranking by numbers has the states of the numbers -/
theorem fit_of_order (no : W.no = R.no) (ord : ∀ w v, R.ge w v ↔ W.P v ≤ W.P w) {ask : W.State → A} (H : W.Premise1 ask) :
    Fit R W where
  ranked := ranked_of_order no ord (ask (World.own W))
  no := no
  pos w := by
    constructor
    · rintro ⟨v, hv⟩; rw [ord, not_le] at hv; exact (W.nonneg v).trans_lt hv
    · intro h
      refine ⟨w ++ [ask (World.own W), W.no (ask (World.own W))], fun k => ?_⟩
      rw [ord, W.again] at k; exact absurd h (not_lt.2 k)
  same w w' pw pw' := by
    have pos : ∀ {w}, R.Possible w → 0 < W.P w := fun {w} ⟨v, hv⟩ => by
      rw [ord, not_le] at hv; exact (W.nonneg v).trans_lt hv
    have p := pos pw
    have p' := pos pw'
    constructor
    · intro h
      let s : W.State := ⟨fun v => W.P (w ++ v) / W.P w, w, p, fun _ => rfl⟩
      let s' : W.State := ⟨fun v => W.P (w' ++ v) / W.P w', w', p', fun _ => rfl⟩
      have h1 : W.P (w ++ [ask s]) / W.P w = 1 := H.self s
      rw [div_eq_one_iff_eq p.ne'] at h1
      have h2 := (h [ask s] []).1 (by rw [ord, List.append_nil, h1])
      rw [ord, List.append_nil] at h2
      have h3 : s'.prob [ask s] = 1 := by
        show W.P (w' ++ [ask s]) / W.P w' = 1
        rw [div_eq_one_iff_eq p'.ne']; exact le_antisymm (World.mono _ _) h2
      have e := (H.certain s s').1 h3
      intro v
      exact (congrArg (fun t : W.State => t.prob v) e).symm
    · intro h v v'
      have e1 : W.P (w ++ v') ≤ W.P (w ++ v) ↔ W.P (w ++ v') / W.P w ≤ W.P (w ++ v) / W.P w := (div_le_div_iff_of_pos_right p).symm
      have e2 : W.P (w' ++ v') ≤ W.P (w' ++ v) ↔ W.P (w' ++ v') / W.P w' ≤ W.P (w' ++ v) / W.P w' :=
        (div_le_div_iff_of_pos_right p').symm
      rw [ord, ord, e1, e2, h, h]
  certain w Q pw := by
    rw [ord]; exact ⟨fun h => le_antisymm (World.mono _ _) h, fun h => h.ge⟩

/-- in a state, too, the ranking is the order of the numbers -/
theorem Fit.order (F : Fit R W) (ord : ∀ w v, R.ge w v ↔ W.P v ≤ W.P w) (x : R.State) (v v' : List A) :
    x.1 v v' ↔ (F.states x).prob v' ≤ (F.states x).prob v := by
  obtain ⟨w, hw, h1, h2⟩ := F.rel x
  rw [h1, ord, h2, h2, div_le_div_iff_of_pos_right ((F.pos w).1 hw)]

/-- the numbers of round trips are multiplied -/
theorem _root_.ChainLaw.World.State.prob_times {s : W.State} {u : List A} (h : World.Leads s u s) (n : ℕ) (t : List A) :
    s.prob (times n u ++ t) = s.prob u ^ n * s.prob t := by
  have key : ∀ v, s.prob (u ++ v) = s.prob u * s.prob v := fun v => by rw [h.2 v, mul_div_cancel₀ _ h.1.ne']
  induction n with
  | zero => show s.prob t = _; rw [pow_zero, one_mul]
  | succ n ih => show s.prob ((u ++ times n u) ++ t) = _; rw [List.append_assoc, key, ih, pow_succ]; ring

/-- **An advantage adds up** in a ranking by numbers. -/
theorem addsUp_of_order (F : Fit R W) (ord : ∀ w v, R.ge w v ↔ W.P v ≤ W.P w) : R.AddsUp := by
  intro x u v t hu hv k ht
  set s := F.states x
  have lu := (F.leads_iff x x u).1 hu
  have lv := (F.leads_iff x x v).1 hv
  rw [F.order ord, not_le] at k
  have pt := (F.possible x t).1 ht
  have pu := lu.1
  have pv := lv.1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pt ((div_lt_one pu).2 k)
  refine ⟨n, (F.order ord x _ _).2 ?_⟩
  have e := World.State.prob_times lv n []
  rw [List.append_nil, World.State.prob_nil, mul_one] at e
  rw [World.State.prob_times lu, e]
  rw [div_pow, div_lt_iff₀ (by positivity)] at hn
  linarith

end ChainLaw.Plausibility
