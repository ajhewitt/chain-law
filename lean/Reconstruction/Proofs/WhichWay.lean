import Answers.Proofs.WhichWay
import Reconstruction.Proofs.Backward
import Reconstruction.Proofs.RoundTrips

/-!
# Premise (2) with and without numbers

The two sequences in Premise (2) end with the state in which they begin, and an advantage of one such sequence over another adds up.  So it
is an advantage in numbers, too (`Fit.strict`), and Premise (2) gives the one of `Answers/Premises.lean` (`Fit.two_of_agree`).  If the ranking
is the order of the numbers, the converse holds as well (`Fit.agree_of_two`).
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

/-- a sequence that ends with the answer that asks for `s` leads to `s`, if it is possible -/
theorem World.Premise1.leads_found {A : Type*} {W : World A} {ans : W.State → A} (H : W.Premise1 ans) {x s : W.State} {w : List A}
    (p : 0 < x.prob (w ++ [ans s])) : World.Leads x (w ++ [ans s]) s := by
  refine World.leads_iff.2 ⟨p, ((H.certain _ _).1 ?_).symm⟩
  have h := (x.run _ p).prob_one (ans s)
  have h2 : (x.run _ p).prob [W.no (ans s)] = 0 := by
    rw [World.State.run_prob, List.append_assoc]
    show x.prob (w ++ [ans s, W.no (ans s)]) / _ = 0
    rw [x.prob_again, zero_div]
  linarith

namespace Plausibility

variable {A : Type u} {R : Plausibility A} {ans : R.State → A} {W : World A} (F : Fit R W)
include F

theorem Fit.mono (m : ∀ w v, R.ge w v → W.P v ≤ W.P w) {x : R.State} {v v' : List A} (h : x.1 v v') :
    (F.states x).prob v' ≤ (F.states x).prob v := by
  obtain ⟨w, hw, h1, h2⟩ := F.rel x
  rw [h2, h2]
  exact div_le_div_of_nonneg_right (m _ _ ((h1 _ _).1 h)) (W.nonneg _)

/-- **Of two sequences that lead `x` back to `x` the more plausible one is the more likely one.** -/
theorem Fit.strict [R.Ranked] (H : R.Own ans) (m : ∀ w v, R.ge w v → W.P v ≤ W.P w) (ad : R.AddsUp) {x : R.State} {u v t : List A}
    (lu : Leads x u x) (lv : Leads x v x) (h : ¬ x.1 v u) (t0 : 0 < (F.states x).prob t) (t1 : (F.states x).prob t < 1) : (F.states x).prob v < (F.states x).prob u := by
  by_contra k
  push Not at k
  obtain ⟨n, hn⟩ := H.makes_up ad lu lv h ((F.possible _ _).2 t0)
  have h1 := F.mono m hn
  have e := World.State.prob_times ((F.leads_iff _ _ _).1 lv) n []
  rw [List.append_nil, World.State.prob_nil, mul_one] at e
  rw [World.State.prob_times ((F.leads_iff _ _ _).1 lu), e] at h1
  have h2 := pow_le_pow_left₀ ((F.states x).prob_nonneg u) k n
  have h3 := pow_pos ((F.leads_iff _ _ _).1 lv).1 n
  nlinarith

/-- a state between `a` and `c`, if there are states as in Premise (2) -/
theorem Fit.exists_third (H1 : W.Premise1 (F.ask ans)) {a b c y z s t : R.State} (S : Seven ans a b c y z s t) : ∃ x, Between ans a c x := by
  obtain ⟨x, hx⟩ := H1.exists_third ((F.seven_iff ans _ _ _ _ _ _ _).1 S)
  obtain ⟨x, rfl⟩ := F.states.surjective x
  exact ⟨x, (F.between_iff ans _ _ _).2 hx⟩

/-- **From states that agree to Premise (2) with numbers**: some state favors the one order, and none the other. -/
theorem Fit.two_of_agree [R.Ranked] (H : R.Own ans) (m : ∀ w v, R.ge w v → W.P v ≤ W.P w) (ad : R.AddsUp) (H1 : W.Premise1 (F.ask ans))
    {a b c y z s t x : R.State} (S : Seven ans a b c y z s t) (hx : Between ans a c x) (lt : ¬ x.1 (row ans z y b s t x) (row ans y z b s t x))
    (le : ∀ x, Between ans a c x → x.1 (row ans y z b s t x) (row ans z y b s t x)) : W.Premise2 (F.ask ans) := by
  have be := fun (a b y : R.State) => F.between_iff ans a b y
  have hx' := (be _ _ _).1 hx
  refine H1.two_of_agree ((F.seven_iff ans _ _ _ _ _ _ _).1 S) hx' ?_ fun s h => ?_
  · -- both sequences lead `x` back to `x`
    have found : ∀ {y z : R.State}, 0 < (F.states x).prob (row ans y z b s t x) → Leads x (row ans y z b s t x) x := fun p => by
      refine (F.leads_iff _ _ _).2 ?_
      rw [F.row_eq ans] at p ⊢
      exact H1.leads_found p
    have p1 : 0 < (F.states x).prob (row ans y z b s t x) := (F.possible _ _).1 ⟨_, lt⟩
    have on := (H1.between ((F.excludes_iff ans _ _).1 S.1.2.1)).1 hx'.1
    have t1 := H1.table.lt_one hx'.2.1
    have t2 := H1.table.lt_one hx'.2.2
    rw [← F.prob_row ans, ← F.prob_row ans]
    rcases ((F.states x).prob_nonneg (row ans z y b s t x)).eq_or_lt with h0 | h0
    · rw [← h0]; exact p1
    · exact F.strict H m ad (found p1) (found h0) lt (t := [F.ask ans (F.states a)])
        (show 0 < H1.table.p (F.states x) (F.states a) by linarith) t1
  · obtain ⟨x, rfl⟩ := F.states.surjective s
    rw [← F.prob_row ans, ← F.prob_row ans]
    exact F.mono m (le x ((be _ _ _).2 h))

/-- **Premise (2) is enough for the one with numbers.** -/
theorem Fit.two_of [R.Ranked] (H : R.Own ans) (m : ∀ w v, R.ge w v → W.P v ≤ W.P w) (ad : R.AddsUp) (H1 : W.Premise1 (F.ask ans))
    (H2 : R.Premise2 ans) : W.Premise2 (F.ask ans) := by
  obtain ⟨a, b, c, y, z, s, t, S, h⟩ := H2
  obtain ⟨x, hx⟩ := F.exists_third H1 S
  exact F.two_of_agree H m ad H1 S hx (h x hx) fun x hx => (x.total _ _).resolve_right (h x hx)

/-- **The converse**, if the ranking is the order of the numbers -/
theorem Fit.agree_of_two (ord : ∀ w v, R.ge w v ↔ W.P v ≤ W.P w) (H1 : W.Premise1 (F.ask ans)) (H2 : W.Premise2 (F.ask ans)) :
    R.Premise2 ans := by
  obtain ⟨a, b, c, y, z, s, t, S, h⟩ := H1.exists_agree H2
  obtain ⟨a, rfl⟩ := F.states.surjective a
  obtain ⟨b, rfl⟩ := F.states.surjective b
  obtain ⟨c, rfl⟩ := F.states.surjective c
  obtain ⟨y, rfl⟩ := F.states.surjective y
  obtain ⟨z, rfl⟩ := F.states.surjective z
  obtain ⟨s, rfl⟩ := F.states.surjective s
  obtain ⟨t, rfl⟩ := F.states.surjective t
  refine ⟨a, b, c, y, z, s, t, (F.seven_iff ans _ _ _ _ _ _ _).2 S, fun x hx => ?_⟩
  rw [F.order ord, F.prob_row ans, F.prob_row ans]
  exact not_le.2 (h _ ((F.between_iff ans _ _ _).1 hx))

end Plausibility

end ChainLaw
