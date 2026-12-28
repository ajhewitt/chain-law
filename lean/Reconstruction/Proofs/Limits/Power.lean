import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Ultrafilter.Defs
import Reconstruction.Limits
import Reconstruction.Proofs.States

/-!
# A ranking with infinitely small differences: `addsUp`

From a ranking a second one is made, whose answers depend on a number `n`: one sequence of them comes before another if it does so for
almost all `n`, in the sense of an ultrafilter.  What holds for all `n` still holds.  But a difference that becomes smaller and smaller
with `n` is now a difference that no number of round trips makes up for.
-/

set_option autoImplicit false

noncomputable section

open Filter

namespace ChainLaw.Plausibility.Power

/-- almost all numbers -/
abbrev U : Filter ℕ := (hyperfilter ℕ : Ultrafilter ℕ)

variable {A : Type*}

/-- the sequence at the number `n` -/
def at' (w : List (ℕ → A)) (n : ℕ) : List A := w.map fun Q => Q n

theorem at_append (w v : List (ℕ → A)) (n : ℕ) : at' (w ++ v) n = at' w n ++ at' v n := List.map_append

/-- **The ranking for almost all `n`** -/
def power (R : Plausibility A) : Plausibility (ℕ → A) where
  no Q n := R.no (Q n)
  no_no Q := funext fun n => R.no_no (Q n)
  ge w v := ∀ᶠ n in U, R.ge (at' w n) (at' v n)

theorem not_ev {p : ℕ → Prop} : (¬ ∀ᶠ n in U, p n) ↔ ∀ᶠ n in U, ¬ p n := Ultrafilter.eventually_not.symm

theorem ev_iff {p q : ℕ → Prop} (h : ∀ᶠ n in U, (p n ↔ q n)) : (∀ᶠ n in U, p n) ↔ ∀ᶠ n in U, q n := eventually_congr h

theorem ev_all {X : Type*} (l : List X) {p : X → ℕ → Prop} (h : ∀ x ∈ l, ∀ᶠ n in U, p x n) : ∀ᶠ n in U, ∀ x ∈ l, p x n := by
  induction l with
  | nil => exact Eventually.of_forall fun n x hx => by cases hx
  | cons a l ih =>
    filter_upwards [h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)] with n h1 h2 x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · exact h2 x hx

variable {R : Plausibility A} {ans : R.State → A} (K : R.Ranks) (H : R.Premise1 ans)
include K H

theorem ranks : (power R).Ranks where
  total w v := Ultrafilter.eventually_or.1 (Eventually.of_forall fun n => K.total _ _)
  transitive w v u h k := by filter_upwards [h, k] with n h k using K.transitive _ _ _ h k
  start := by
    obtain ⟨v, hv⟩ := K.start
    refine ⟨v.map fun Q _ => Q, fun h => ?_⟩
    obtain ⟨n, hn⟩ := h.exists
    have : at' (v.map fun Q (_ : ℕ) => Q) n = v := by unfold at'; rw [List.map_map]; exact List.map_id v
    rw [this] at hn; exact hv hn
  again v w Q u := Eventually.of_forall fun n => by
    rw [at_append, at_append]; exact K.again _ _ (Q n) _
  reverse w Q S h := by
    have h' : ∀ᶠ n in U, R.ge (at' w n ++ [Q n]) (at' w n ++ [S n]) := by
      filter_upwards [show ∀ᶠ n in U, R.ge (at' (w ++ [Q]) n) (at' (w ++ [S]) n) from h] with n hn
      rwa [at_append, at_append] at hn
    show ∀ᶠ n in U, _
    filter_upwards [h'] with n hn
    rw [at_append, at_append]; exact K.reverse _ _ _ hn

/-! ### The states -/

omit K H in
/-- the state `s` is given by the states `x n` -/
def Rel (s : (power R).State) (x : ℕ → R.State) : Prop := ∀ v v', s.1 v v' ↔ ∀ᶠ n in U, (x n).1 (at' v n) (at' v' n)

omit K H in
theorem poss_of {w : List (ℕ → A)} (h : (power R).Possible w) : ∀ᶠ n in U, R.Possible (at' w n) := by
  obtain ⟨v, hv⟩ := h
  filter_upwards [not_ev.1 hv] with n hn using ⟨_, hn⟩

omit K H in
theorem exists_rel (s : (power R).State) : ∃ x : ℕ → R.State, Rel s x := by
  classical
  obtain ⟨w, hw, h⟩ := s.2
  have p := poss_of hw
  obtain ⟨n₀, h₀⟩ := p.exists
  let st : ∀ w : List A, R.Possible w → R.State := fun w hw => ⟨fun u u' => R.ge (w ++ u) (w ++ u'), w, hw, fun _ _ => Iff.rfl⟩
  refine ⟨fun n => if k : R.Possible (at' w n) then st _ k else st _ h₀, fun v v' => ?_⟩
  rw [h]
  show (∀ᶠ n in U, R.ge (at' (w ++ v) n) (at' (w ++ v') n)) ↔ _
  refine ev_iff ?_
  filter_upwards [p] with n hn
  rw [dif_pos hn, at_append, at_append]

/-- the states at the numbers `n` -/
def rep (s : (power R).State) : ℕ → R.State := Classical.choose (exists_rel s)

omit K H in
theorem rep_rel (s : (power R).State) : Rel s (rep s) := Classical.choose_spec (exists_rel s)

/-- a sequence is possible in a state if a contradiction is less plausible -/
theorem poss_iff (x : R.State) (v : List A) (Q : A) : x.Possible v ↔ ¬ x.1 [Q, R.no Q] v := by
  have := H.ranked K
  constructor
  · rintro ⟨u, hu⟩ k; exact hu (x.trans (x.again u [] Q) k)
  · intro h; exact ⟨_, h⟩

theorem possible_iff {s : (power R).State} {x : ℕ → R.State} (h : Rel s x) (v : List (ℕ → A)) :
    s.Possible v ↔ ∀ᶠ n in U, (x n).Possible (at' v n) := by
  constructor
  · rintro ⟨u, hu⟩
    rw [h, not_ev] at hu
    filter_upwards [hu] with n hn using ⟨_, hn⟩
  · intro k
    refine ⟨[fun n => ans (x n), fun n => R.no (ans (x n))], ?_⟩
    rw [h, not_ev]
    filter_upwards [k] with n hn using (poss_iff K H (x n) _ (ans (x n))).1 hn

omit K in
theorem eq_iff {s t : (power R).State} {x y : ℕ → R.State} (h : Rel s x) (k : Rel t y) : s = t ↔ ∀ᶠ n in U, x n = y n := by
  constructor
  · rintro rfl
    have h1 : s.1 [fun n => ans (x n)] [] := (h _ _).2 (Eventually.of_forall fun n => (H.certain (x n) (x n)).2 rfl)
    filter_upwards [(k _ _).1 h1] with n hn
    exact ((H.certain (x n) (y n)).1 hn).symm
  · intro e
    refine State.ext' fun v v' => ?_
    rw [h, k]
    refine ev_iff ?_
    filter_upwards [e] with n hn
    rw [hn]

variable (two : ∀ x : R.State, ∃ Q S, Leads (ownOf R K.start) [Q, S] x)
include two

theorem exists_state (x : ℕ → R.State) : ∃ s, Rel s x := by
  choose Q S h using fun n => two (x n)
  have p : (power R).Possible [Q, S] := by
    refine ⟨[fun n => ans (x n), fun n => R.no (ans (x n))], ?_⟩
    show ¬ ∀ᶠ n in U, _
    rw [not_ev]
    exact Eventually.of_forall fun n => (poss_iff K H (ownOf R K.start) _ (ans (x n))).1 (h n).1
  refine ⟨⟨fun v v' => (power R).ge ([Q, S] ++ v) ([Q, S] ++ v'), [Q, S], p, fun _ _ => Iff.rfl⟩, fun v v' => ?_⟩
  exact ev_iff (Eventually.of_forall fun n => ((h n).2 (at' v n) (at' v' n)).symm)

theorem leads_iff {s t : (power R).State} {x y : ℕ → R.State} (h : Rel s x) (k : Rel t y) (v : List (ℕ → A)) :
    Leads s v t ↔ ∀ᶠ n in U, Leads (x n) (at' v n) (y n) := by
  have back : ∀ {t : (power R).State} {y : ℕ → R.State}, Rel t y → (∀ᶠ n in U, Leads (x n) (at' v n) (y n)) → Leads s v t := by
    intro t y k l
    refine ⟨(possible_iff K H h v).2 ?_, fun u u' => ?_⟩
    · filter_upwards [l] with n hn using hn.1
    · rw [k, h]
      refine ev_iff ?_
      filter_upwards [l] with n hn
      rw [at_append, at_append]; exact hn.2 _ _
  refine ⟨fun l => ?_, back k⟩
  classical
  have p := (possible_iff K H h v).1 l.1
  let z : ℕ → R.State := fun n => if q : (x n).Possible (at' v n) then (x n).after _ q else x n
  have hz : ∀ᶠ n in U, Leads (x n) (at' v n) (z n) := by
    filter_upwards [p] with n hn
    show Leads (x n) (at' v n) (if q : (x n).Possible (at' v n) then (x n).after _ q else x n)
    rw [dif_pos hn]; exact (x n).leads_after _ hn
  obtain ⟨t', ht'⟩ := exists_state K H two z
  have e := (eq_iff H k ht').1 (l.eq (back ht' hz))
  filter_upwards [e, hz] with n h1 h2
  rw [h1]; exact h2

/-! ### The premises -/

omit K H two in
/-- the answers that ask for the states -/
def ansP (ans : R.State → A) (s : (power R).State) : ℕ → A := fun n => ans (rep s n)

omit two K in
theorem asksP : Asks (ansP ans) := by
  intro s t
  rw [eq_iff H (rep_rel t) (rep_rel s)]
  show t.1 [ansP ans s] [] ↔ _
  rw [rep_rel t]
  exact ev_iff (Eventually.of_forall fun n => H.certain _ _)

omit two K in
theorem chainP : Chain (ansP ans) := by
  intro s Q hQ w
  have h : ∀ᶠ n in U, (rep s n).Certain (Q n) := (rep_rel s _ _).1 hQ
  constructor
  · show ∀ᶠ n in U, _
    filter_upwards [h] with n hn
    rw [at_append, at_append]; exact (H.chain _ _ hn _).1
  · show ∀ᶠ n in U, _
    filter_upwards [h] with n hn
    rw [at_append, at_append]; exact (H.chain _ _ hn _).2

omit two in
theorem excludes_iff (s t : (power R).State) : Excludes (ansP ans) s t ↔ ∀ᶠ n in U, Excludes ans (rep s n) (rep t n) := by
  unfold Excludes
  rw [possible_iff K H (rep_rel s), not_ev]; exact Iff.rfl

theorem between_iff (a b s : (power R).State) :
    Between (ansP ans) a b s ↔ ∀ᶠ n in U, Between ans (rep a n) (rep b n) (rep s n) := by
  constructor
  · intro h
    by_contra k
    rw [not_ev] at k
    have : ∀ n, ∃ z, ¬ Between ans (rep a n) (rep b n) (rep s n) → Excludes ans z (rep a n) ∧ Excludes ans z (rep b n) ∧ ¬ Excludes ans (rep s n) z := by
      intro n
      by_cases j : Between ans (rep a n) (rep b n) (rep s n)
      · exact ⟨rep a n, fun i => absurd j i⟩
      · unfold Between at j
        push Not at j
        obtain ⟨z, h1, h2, h3⟩ := j
        exact ⟨z, fun _ => ⟨h1, h2, h3⟩⟩
    choose z hz using this
    obtain ⟨t, ht⟩ := exists_state K H two z
    have e := (eq_iff H (rep_rel t) ht).1 rfl
    have h1 : Excludes (ansP ans) t a := (excludes_iff K H _ _).2 (by filter_upwards [k, e] with n h1 h2; rw [h2]; exact (hz n h1).1)
    have h2 : Excludes (ansP ans) t b := (excludes_iff K H _ _).2 (by filter_upwards [k, e] with n h1 h2; rw [h2]; exact (hz n h1).2.1)
    have h3 := (excludes_iff K H _ _).1 (h t h1 h2)
    obtain ⟨n, h3, h4, h5⟩ := (h3.and (k.and e)).exists
    rw [h5] at h3; exact (hz n h4).2.2 h3
  · intro h t h1 h2
    rw [excludes_iff K H] at *
    filter_upwards [h, h1, h2] with n h h1 h2 using h _ h1 h2

omit K H two in
theorem noes_at (ys : List (power R).State) (b : (power R).State) (n : ℕ) :
    at' (noes (ansP ans) ys b) n = noes ans (ys.map fun y => rep y n) (rep b n) := by
  unfold noes at'
  rw [List.map_append, List.map_map, List.map_map]; rfl

theorem excursion_iff (a b : (power R).State) (ys : List (power R).State)
    (h : Excursion (ansP ans) a b (noes (ansP ans) ys b)) :
    ∀ᶠ n in U, Excursion ans (rep a n) (rep b n) (at' (noes (ansP ans) ys b) n) := by
  obtain ⟨zs, h1, h2, h3⟩ := h
  rw [h2]
  have p := (possible_iff K H (rep_rel a) _).1 h3
  rw [h2] at p
  have q := ev_all zs fun y hy => (between_iff K H two a b y).1 (h1 y hy)
  filter_upwards [p, q] with n p q
  refine ⟨zs.map fun y => rep y n, fun y hy => ?_, noes_at zs b n, p⟩
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
  exact q z hz

/-- a state that does not depend on `n` -/
theorem const (x : R.State) : ∃ s : (power R).State, ∀ᶠ n in U, rep s n = x := by
  obtain ⟨s, hs⟩ := exists_state K H two fun _ => x
  exact ⟨s, (eq_iff H (rep_rel s) hs).1 rfl⟩

variable {a b c : R.State} {a' b' c' : (power R).State} (ha : ∀ᶠ n in U, rep a' n = a) (hb : ∀ᶠ n in U, rep b' n = b)
  (hc : ∀ᶠ n in U, rep c' n = c)

omit two in
include ha hb in
theorem excludesP (h : Excludes ans a b) : Excludes (ansP ans) a' b' :=
  (excludes_iff K H _ _).2 (by filter_upwards [ha, hb] with n h1 h2; rw [h1, h2]; exact h)

include ha hb hc in
theorem orderP (h : OrderMatters ans a b c) : OrderMatters (ansP ans) a' b' c' := by
  obtain ⟨y, z, hy, hz, E1, E2, x, s, t, hx, l1, l2, ne⟩ := h
  obtain ⟨y', ey⟩ := const K H two y
  obtain ⟨z', ez⟩ := const K H two z
  obtain ⟨x', ex⟩ := const K H two x
  obtain ⟨s', es⟩ := const K H two s
  obtain ⟨t', et⟩ := const K H two t
  have by' : Between (ansP ans) a' b' y' := (between_iff K H two _ _ _).2 (by
    filter_upwards [ha, hb, ey] with n h1 h2 h3; rw [h1, h2, h3]; exact hy)
  have bz' : Between (ansP ans) a' b' z' := (between_iff K H two _ _ _).2 (by
    filter_upwards [ha, hb, ez] with n h1 h2 h3; rw [h1, h2, h3]; exact hz)
  refine ⟨y', z', by', bz', ⟨[y', z'], by simp [by', bz'], rfl, ?_⟩, ⟨[z', y'], by simp [by', bz'], rfl, ?_⟩, x', s', t', ?_, ?_, ?_, ?_⟩
  · obtain ⟨-, -, -, p⟩ := E1
    refine (possible_iff K H (rep_rel a') _).2 ?_
    filter_upwards [ha, hb, ey, ez] with n h1 h2 h3 h4
    rw [noes_at, List.map_cons, List.map_cons, List.map_nil, h1, h2, h3, h4]; exact p
  · obtain ⟨-, -, -, p⟩ := E2
    refine (possible_iff K H (rep_rel a') _).2 ?_
    filter_upwards [ha, hb, ey, ez] with n h1 h2 h3 h4
    rw [noes_at, List.map_cons, List.map_cons, List.map_nil, h1, h2, h3, h4]; exact p
  · exact (between_iff K H two _ _ _).2 (by filter_upwards [ha, hc, ex] with n h1 h2 h3; rw [h1, h2, h3]; exact hx)
  · refine (leads_iff K H two (rep_rel x') (rep_rel s') _).2 ?_
    filter_upwards [ex, hb, ey, ez, es] with n h1 h2 h3 h4 h5
    rw [noes_at, List.map_cons, List.map_cons, List.map_nil, h1, h2, h3, h4, h5]; exact l1
  · refine (leads_iff K H two (rep_rel x') (rep_rel t') _).2 ?_
    filter_upwards [ex, hb, ey, ez, et] with n h1 h2 h3 h4 h5
    rw [noes_at, List.map_cons, List.map_cons, List.map_nil, h1, h2, h3, h4, h5]; exact l2
  · intro e
    have := (eq_iff H (rep_rel s') (rep_rel t')).1 e
    obtain ⟨n, h1, h2, h3⟩ := (this.and (es.and et)).exists
    exact ne (by rw [← h2, h1, h3])

include ha hb hc in
theorem exchangeP (h : RoundTripsExchange ans a b c) : RoundTripsExchange (ansP ans) a' b' c' := by
  classical
  rintro L₁ L₂ ⟨ys, h1, rfl, p1⟩ ⟨zs, k1, rfl, p2⟩ x hx
  have E1 := excursion_iff K H two a' b' ys ⟨ys, h1, rfl, p1⟩
  have E2 := excursion_iff K H two a' b' zs ⟨zs, k1, rfl, p2⟩
  have X := (between_iff K H two _ _ _).1 hx
  have : ∀ᶠ n in U, ∃ s, Leads (rep x n) (at' (noes (ansP ans) ys b') n ++ at' (noes (ansP ans) zs b') n) s ∧
      Leads (rep x n) (at' (noes (ansP ans) zs b') n ++ at' (noes (ansP ans) ys b') n) s := by
    filter_upwards [E1, E2, X, ha, hb, hc] with n E1 E2 X e1 e2 e3
    rw [e1, e2] at E1 E2; rw [e1, e3] at X
    exact h _ _ E1 E2 _ X
  let s : ℕ → R.State := fun n => if q : ∃ s, Leads (rep x n) (at' (noes (ansP ans) ys b') n ++ at' (noes (ansP ans) zs b') n) s ∧
      Leads (rep x n) (at' (noes (ansP ans) zs b') n ++ at' (noes (ansP ans) ys b') n) s then q.choose else rep x n
  obtain ⟨s', hs'⟩ := exists_state K H two s
  refine ⟨s', (leads_iff K H two (rep_rel x) hs' _).2 ?_, (leads_iff K H two (rep_rel x) hs' _).2 ?_⟩
  · filter_upwards [this] with n q
    rw [at_append]
    show Leads _ _ (dite _ _ _)
    rw [dif_pos q]; exact q.choose_spec.1
  · filter_upwards [this] with n q
    rw [at_append]
    show Leads _ _ (dite _ _ _)
    rw [dif_pos q]; exact q.choose_spec.2

/-- **Advantages need not add up**: some states `y n` come nearer and nearer to the state `x`. -/
theorem not_addsUp (x : R.State) (y : ℕ → R.State) (t : List A) (ht : x.Possible t)
    (h1 : ∀ n, Leads x [ans (y n), ans x] x ∧ ¬ x.1 [ans (y n), ans x] [])
    (h2 : ∀ N, ∃ n₀, ∀ n, n₀ ≤ n → ¬ x.1 t (times N [ans (y n), ans x])) : ¬ (power R).AddsUp := by
  intro ad
  obtain ⟨s, hs⟩ := exists_state K H two fun _ => x
  have l : Leads s [fun n => ans (y n), fun _ => ans x] s := (leads_iff K H two hs hs _).2 (Eventually.of_forall fun n => (h1 n).1)
  have l0 : Leads s [] s := (leads_iff K H two hs hs _).2 (Eventually.of_forall fun n => ⟨by
    have := H.ranked K; exact x.possible_nil, fun _ _ => Iff.rfl⟩)
  have c : ∀ (v : List A) (n : ℕ), at' (v.map fun Q (_ : ℕ) => Q) n = v := fun v n => by
    unfold at'; rw [List.map_map]; exact List.map_id v
  obtain ⟨N, hN⟩ := ad s [] _ (t.map fun Q _ => Q) l0 l (by
    rw [hs, not_ev]; exact Eventually.of_forall fun n => (h1 n).2) ((possible_iff K H hs _).2 (Eventually.of_forall fun n => by rw [c]; exact ht))
  rw [hs] at hN
  obtain ⟨n₀, h0⟩ := h2 N
  have far : ∀ᶠ n in U, n₀ ≤ n := (Nat.hyperfilter_le_atTop) (eventually_ge_atTop n₀)
  obtain ⟨n, h3, h4⟩ := (hN.and far).exists
  refine h0 n h4 ?_
  have e1 : ∀ N, at' (times N ([] : List (ℕ → A)) ++ t.map fun Q _ => Q) n = t := fun N => by
    have : times N ([] : List (ℕ → A)) = [] := by
      induction N with
      | zero => rfl
      | succ N ih => exact ih
    rw [this, List.nil_append, c]
  have e2 : ∀ N, at' (times N [fun n => ans (y n), fun _ => ans x]) n = times N [ans (y n), ans x] := fun N => by
    induction N with
    | zero => rfl
    | succ N ih =>
      show at' ([fun n => ans (y n), fun _ => ans x] ++ times N _) n = [ans (y n), ans x] ++ times N _
      rw [at_append, ih]; rfl
  rwa [e1, e2] at h3

end ChainLaw.Plausibility.Power
