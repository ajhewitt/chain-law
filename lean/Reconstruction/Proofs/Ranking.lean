import Rankings.Proofs.Order
import Reconstruction.Proofs.RoundTrips

/-!
# From a ranking of answers to a table of numbers

A sequence of states stands for the answers that ask for them.  So a ranking of the sequences of answers ranks the sequences of
states.  With Premise (1) and the rule that an advantage adds up, this ranking has the rules (R1), (R2) and (R4) of `Rankings`, and
from `reverse` it follows that readings do not vanish.  So there is a table with single exclusion and the sum rule.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

namespace Excl

variable {X : Type*} {E : Excl X} (ex : ∀ {x z : X}, x ≠ z → ∃ w, E.Leaves x z w)
include ex

/-- only one state is left -/
theorem Leaves.unique {x b z t : X} (h : E.Leaves x b z) (k : E.Leaves x b t) : t = z := by
  by_contra ne
  obtain ⟨s, s1, s2, s3⟩ := ex ne
  have sb : E.perp s b := (s3 b (E.symm h.1)).2 k.1
  have : E.perp x s := (h.2.2 s sb).1 (E.symm s1)
  exact s2 ((k.2.2 s sb).2 this)

/-- on a line, a second point is as good as the one that spans it -/
theorem line_exchange {a b z t : X} (hz : z ∈ E.Line a b) (za : z ≠ a) (ab : b ≠ a) (ta : E.perp t a) (tz : E.perp t z) :
    E.perp t b := by
  obtain ⟨c, c1, c2, c3⟩ := ex ab
  obtain ⟨d, d1, d2, d3⟩ := ex za
  have e : c = d := by
    by_contra ne
    obtain ⟨s, s1, s2, s3⟩ := ex (Ne.symm ne)
    have sa : E.perp s a := (s3 a (E.symm c1)).2 d1
    have sb : E.perp s b := E.symm ((c3 s sa).1 (E.symm s1))
    exact s2 ((d3 s sa).2 (E.symm (hz s sa sb)))
  subst e
  exact E.symm ((c3 t ta).1 ((d3 t ta).2 (E.symm tz)))

/-- two points of a line through `a` that exclude each other: the no to one leaves the other -/
theorem line_leaves {a b z z' : X} (ab : b ≠ a) (hz : z ∈ E.Line a b) (hz' : z' ∈ E.Line a b) (zz : E.perp z z') (za : z ≠ a) :
    E.Leaves a z z' := by
  obtain ⟨c, hc⟩ := ex (Ne.symm za)
  have e : z' = c := by
    by_contra ne
    obtain ⟨s, s1, s2, s3⟩ := ex ne
    have sz : E.perp s z := (s3 z (E.symm hc.1)).2 (E.symm zz)
    have sa : E.perp s a := E.symm ((hc.2.2 s sz).1 (E.symm s1))
    exact s2 (E.symm (hz' s sa (line_exchange ex hz za ab sa sz)))
  rw [e]; exact hc

end Excl

namespace Plausibility

variable {A : Type*} {R : Plausibility A} [R.Ranked] {ans : R.State → A}

namespace Premise1

variable (H : R.Premise1 ans)

/-- the states with the relation of exclusion -/
def excl : Excl R.State where
  perp x y := Excludes ans x y
  symm := H.symm
  irrefl x h := h (H.leads_self x).1

/-- the answers that ask for the states of a sequence -/
def word : ∀ {x y : R.State}, H.excl.Seq x y → List A
  | _, _, .nil _ => []
  | _, _, .cons (y := y) _ _ _ S => ans y :: word S

theorem leads_step {x y : R.State} (h : ¬ H.excl.perp x y) : Leads x [ans y] y := H.leads_ans (not_not.1 h)

theorem leads_word {x y : R.State} (U : H.excl.Seq x y) : Leads x (H.word U) y := by
  induction U with
  | nil x => exact .nil x
  | cons x ne h S ih => exact (H.leads_step h).app ih

theorem word_app {x y z : R.State} (U : H.excl.Seq x y) (V : H.excl.Seq y z) : H.word (U.app V) = H.word U ++ H.word V := by
  induction U with
  | nil x => rfl
  | cons x ne h S ih => show ans _ :: H.word (S.app V) = ans _ :: (H.word S ++ H.word V); rw [ih]

theorem word_pow {x : R.State} (U : H.excl.Seq x x) (n : ℕ) : H.word (U.pow n) = times n (H.word U) := by
  induction n with
  | zero => rfl
  | succ n ih => show H.word (U.app (U.pow n)) = _; rw [word_app, ih]; rfl

/-- a step is as plausible as the answer that asks for its end -/
theorem word_step {x y : R.State} (h : ¬ H.excl.perp x y) :
    x.1 (H.word (Excl.Seq.step h)) [ans y] ∧ x.1 [ans y] (H.word (Excl.Seq.step h)) := by
  by_cases e : x = y
  · subst e; rw [Excl.Seq.step_self]; exact ⟨x.top _, H.self x⟩
  · rw [Excl.Seq.step_ne h e]; exact ⟨x.refl _, x.refl _⟩

/-- the no to `b` leaves what `Excl.Leaves` says -/
theorem leaves_of {x b w : R.State} (h : Leads x [R.no (ans b)] w) : H.excl.Leaves x b w := by
  refine ⟨?_, ?_, fun y hy => ?_⟩
  · have := H.certain_after h
    rwa [H.certain_no_iff] at this
  · exact not_not.2 (H.step h).1.1
  · have c := H.chain_at (H.certain_no_iff.2 hy) x []
    have : w.Possible [ans y] ↔ x.Possible [ans y] := by
      rw [H.after_possible h]
      exact ⟨fun k => k.mono c.2, fun k => k.mono c.1⟩
    exact not_congr this

include H in
theorem no_possible {x b : R.State} (ne : x ≠ b) : x.Possible [R.no (ans b)] := by
  by_contra k
  exact ne ((H.certain b x).1 (H.certain_iff.2 k))

theorem ex {x z : R.State} (ne : x ≠ z) : ∃ w, H.excl.Leaves x z w :=
  ⟨_, H.leaves_of (x.leads_after _ (H.no_possible ne))⟩

/-- the no to `b` leads to the state that is left -/
theorem leads_of_leaves {x b w : R.State} (ne : x ≠ b) (h : H.excl.Leaves x b w) : Leads x [R.no (ans b)] w := by
  have l := x.leads_after _ (H.no_possible ne)
  rwa [Excl.Leaves.unique H.ex h (H.leaves_of l)] at l

/-- a sequence of states from every state to every other -/
theorem exists_seq (x y : R.State) : Nonempty (H.excl.Seq x y) := by
  obtain ⟨v, hv⟩ := H.conn x y
  induction v generalizing x with
  | nil => rw [hv.eq (.nil x)]; exact ⟨.nil x⟩
  | cons Q v ih =>
    have l := x.leads_after [Q] (State.Possible.left (u := v) hv.1)
    obtain ⟨S⟩ := ih _ ⟨(H.after_possible l).2 hv.1, fun u u' => (hv.2 u u').trans (l.2 (v ++ u) (v ++ u')).symm⟩
    exact ⟨(Excl.Seq.step (E := H.excl) (not_not.2 (H.step l).1.1)).app S⟩

include H in
/-- every state has a sequence that costs something, if there are two states -/
theorem costly (two : ∃ b c : R.State, b ≠ c) (z : R.State) : ∃ s, z.Possible s ∧ ¬ z.1 s [] := by
  obtain ⟨b, ne⟩ : ∃ b, b ≠ z := by
    obtain ⟨b, c, bc⟩ := two
    by_cases e : b = z
    · exact ⟨c, fun k => bc (e.trans k.symm)⟩
    · exact ⟨b, e⟩
  obtain ⟨v, hv⟩ := H.conn z b
  exact ⟨v, hv.1, fun k => ne (H.eq_of_free hv k)⟩

variable (o : R.State)

/-- **the ranking of the sequences of states** that begin in `o` -/
def rank : H.excl.Ranking o where
  ge U V := o.1 (H.word U.2) (H.word V.2)
  refl _ := o.refl _
  trans := o.trans

theorem rank_total : (H.rank o).Total := fun _ _ => o.total _ _

theorem rank_R2 : (H.rank o).R2 := fun {x y} P h ne => by
  refine ⟨?_, fun k => ?_⟩
  · show o.1 (H.word P) (H.word (P.app _)); rw [H.word_app]; exact o.cost _ _
  · have k : o.1 (H.word (P.app (Excl.Seq.step h))) (H.word P) := k
    rw [H.word_app, Excl.Seq.step_ne h ne] at k
    have : x.1 [ans y] [] := ((H.leads_word P).2 _ _).2 (by rwa [List.append_nil])
    exact ne ((H.certain y x).1 this)

variable (ad : R.AddsUp) (two : ∃ b c : R.State, b ≠ c)

include ad two in
theorem rank_R4 : (H.rank o).R4 := by
  refine ⟨fun U V W => ?_, fun W U V => ?_⟩
  · show o.1 (H.word U) (H.word V) ↔ o.1 (H.word (U.app W)) (H.word (V.app W))
    rw [H.word_app, H.word_app]
    exact H.continues ad (H.leads_word V) (H.leads_word U) (H.leads_word W) (H.costly two)
  · show o.1 (H.word U.2) (H.word V.2) ↔ o.1 (H.word (W.app U.2)) (H.word (W.app V.2))
    rw [H.word_app, H.word_app]
    exact (H.leads_word W).2 _ _

include ad in
theorem rank_adds : (H.rank o).Adds := fun U V g T => by
  obtain ⟨n, hn⟩ := ad o _ _ _ (H.leads_word U) (H.leads_word V) g.2 (H.leads_word T).1
  refine ⟨n, ?_⟩
  show o.1 (H.word ((U.pow n).app T)) (H.word (V.pow n))
  rw [H.word_app, H.word_pow, H.word_pow]; exact hn

include ad two in
theorem rank_R1 : (H.rank o).R1 := by
  intro x y z b P S xy xz zy i
  have hs := H.costly two
  -- the two ways from `x` to `y`
  have key : x.1 (H.word (Excl.Seq.step xy)) (H.word ((Excl.Seq.step xz).app (Excl.Seq.step zy))) ∧
      x.1 (H.word ((Excl.Seq.step xz).app (Excl.Seq.step zy))) (H.word (Excl.Seq.step xy)) := by
    rcases i with rfl | ⟨zx, w, L, yw⟩
    · rw [Excl.Seq.step_self]; exact ⟨State.refl _ _, State.refl _ _⟩
    have xw : x ≠ w := fun e => xz (by rw [e]; exact L.1)
    have l : Leads x [R.no (ans w)] z := H.leads_of_leaves xw (L.back xz H.ex xw)
    obtain ⟨l', t1, t2⟩ := H.step l
    have c := H.chain_at (H.certain_no_iff.2 yw) x []
    have ly := H.leads_step zy
    have c1 := (H.continues ad l' l ly hs).1 t1
    have c2 := (H.continues ad l l' ly hs).1 t2
    have s1 := H.word_step xy
    have s2 := H.word_step zy
    have w1 : H.word ((Excl.Seq.step xz).app (Excl.Seq.step zy)) = [ans z] ++ H.word (Excl.Seq.step zy) := by
      rw [H.word_app, Excl.Seq.step_ne xz (Ne.symm zx)]; rfl
    rw [w1]
    exact ⟨x.trans s1.1 (x.trans c.2 (x.trans c1 ((l'.2 _ _).1 s2.2))), x.trans ((l'.2 _ _).1 s2.1) (x.trans c2 (x.trans c.1 s1.2))⟩
  have l1 := H.leads_word (Excl.Seq.step xy)
  have l2 := H.leads_word ((Excl.Seq.step xz).app (Excl.Seq.step zy))
  have lS := H.leads_word S
  have k1 := (H.continues ad l2 l1 lS hs).1 key.1
  have k2 := (H.continues ad l1 l2 lS hs).1 key.2
  have e1 : H.word (P.app ((Excl.Seq.step xy).app S)) = H.word P ++ (H.word (Excl.Seq.step xy) ++ H.word S) := by
    rw [H.word_app, H.word_app]
  have e2 : H.word (P.app ((Excl.Seq.step xz).app ((Excl.Seq.step zy).app S))) =
      H.word P ++ (H.word ((Excl.Seq.step xz).app (Excl.Seq.step zy)) ++ H.word S) := by
    rw [H.word_app, H.word_app, H.word_app, H.word_app, List.append_assoc]
  constructor
  · show o.1 _ _; rw [e1, e2]; exact ((H.leads_word P).2 _ _).1 k1
  · show o.1 _ _; rw [e1, e2]; exact ((H.leads_word P).2 _ _).1 k2

/-- **`reverse`, for states**: if after `P` the state `y` is the more plausible, then what the no to `y` leaves is the less
    plausible. -/
theorem rank_reverse {x y s y' s' : R.State} (P : H.excl.Seq o x) (ny : x ≠ y) (ns : x ≠ s) (hy : H.excl.Leaves x y y')
    (hs : H.excl.Leaves x s s') (xy : ¬ H.excl.perp x y) (xs : ¬ H.excl.perp x s)
    (h : (H.rank o).ge (P.app (Excl.Seq.step xy)).fr (P.app (Excl.Seq.step xs)).fr) :
    (H.rank o).ge (P.app (Excl.Seq.step hs.2.1)).fr (P.app (Excl.Seq.step hy.2.1)).fr := by
  have h : o.1 (H.word (P.app (Excl.Seq.step xy))) (H.word (P.app (Excl.Seq.step xs))) := h
  show o.1 (H.word (P.app (Excl.Seq.step hs.2.1))) (H.word (P.app (Excl.Seq.step hy.2.1)))
  rw [H.word_app, H.word_app] at h ⊢
  have l := H.leads_word P
  have h1 := (l.2 _ _).2 h
  refine (l.2 _ _).1 ?_
  have h2 := x.reverse [] (ans y) (ans s) (x.trans (H.word_step xy).2 (x.trans h1 (H.word_step xs).1))
  have a := H.step (H.leads_of_leaves ny hy)
  have b := H.step (H.leads_of_leaves ns hs)
  exact x.trans (H.word_step hs.2.1).1 (x.trans b.2.2 (x.trans h2 (x.trans a.2.1 (H.word_step hy.2.1).2)))

variable (three : ∃ a b c : R.State, Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c)

include three in
theorem rich : H.excl.Rich3 := ⟨H.exists_seq, H.ex, three⟩

include H three in
theorem two_of_three : ∃ b c : R.State, b ≠ c := by
  obtain ⟨a, b, -, ab, -⟩ := three
  exact ⟨a, b, fun e => H.excl.irrefl a (by rw [← e] at ab; exact ab)⟩

include ad three in
/-- **Readings do not vanish**: one of the two alternatives of a test is at least as plausible as one of two given states. -/
theorem readings {w : R.State → R.State → ℝ} (W : H.excl.Costs o w) (pos : ∀ U : H.excl.Seq o o, 0 ≤ U.cost w)
    (ord : ∀ U V : H.excl.Seq o o, (H.rank o).ge U.fr V.fr ↔ U.cost w ≤ V.cost w) : Excl.Readings H.excl o w := by
  have two := H.two_of_three three
  have rich := H.rich three
  have h4 := H.rank_R4 o ad two
  -- a state `c` in the line, and what the no to it leaves
  obtain ⟨c, oc, hc⟩ : ∃ c, o ≠ c ∧ ¬ H.excl.perp o c := by
    obtain ⟨L, hL⟩ := rich.detour o
    cases L with
    | nil => exact absurd rfl hL
    | cons _ ne h S => exact ⟨_, ne, h⟩
  obtain ⟨c', hc'⟩ := H.ex oc
  -- what a comparison with a state says of the reading
  have bound : ∀ (c : R.State) (hc : ¬ H.excl.perp o c), ∃ ε : ℝ, 0 < ε ∧ ∀ (z : R.State) (hz : ¬ H.excl.perp o z),
      (H.rank o).ge (Excl.Seq.step hz).fr (Excl.Seq.step hc).fr → ε ≤ H.excl.tab o w o z := by
    intro c hc
    obtain ⟨B⟩ := rich.conn c o
    refine ⟨Real.exp (-(w o c + B.cost w)), Real.exp_pos _, fun z hz h => ?_⟩
    rw [Excl.tab_step hz, Excl.dist_self W pos rich.conn, Real.exp_le_exp]
    have : w o z ≤ w o c + B.cost w + H.excl.dist o w z := by
      refine le_of_forall_pos_le_add fun η hη => ?_
      obtain ⟨S, hS⟩ := Excl.exists_near (w := w) (a := o) rich.conn z hη
      obtain ⟨G⟩ := rich.conn z o
      have k1 : (H.rank o).ge (Excl.Seq.step hc).fr ((Excl.Seq.step hc).app (B.app S)).fr := by
        show o.1 (H.word _) (H.word _); rw [H.word_app (Excl.Seq.step hc)]; exact o.cost _ _
      have k2 := (h4.1 (Excl.Seq.step hz) ((Excl.Seq.step hc).app (B.app S)) G).1 ((H.rank o).trans h k1)
      rw [ord, Excl.Seq.cost_app, Excl.Seq.cost_app, Excl.Seq.cost_app, Excl.Seq.cost_app, Excl.Seq.cost_step W.self,
        Excl.Seq.cost_step W.self] at k2
      linarith
    linarith
  obtain ⟨ε, ε0, h⟩ := bound c hc
  obtain ⟨δ, δ0, h'⟩ := bound c' hc'.2.1
  refine ⟨c, Ne.symm oc, min ε δ, lt_min ε0 δ0, fun z z' hz hz' zz za az az' => ?_⟩
  have L := Excl.line_leaves H.ex (Ne.symm oc) hz hz' zz za
  rcases H.rank_total o (Excl.Seq.step az).fr (Excl.Seq.step hc).fr with k | k
  · exact Or.inl ((min_le_left _ _).trans (h z az k))
  · have := H.rank_reverse o (.nil o) oc (Ne.symm za) hc' L hc az k
    exact Or.inr ((min_le_right _ _).trans (h' z' az' this))

include ad three in
/-- **The table of a ranking.**  Its numbers rank the round trips, and of two sequences with different products the one with the
    greater product is the more plausible. -/
theorem exists_table : ∃ T : Table R.State, (∀ x y, T.p x y = 0 ↔ Excludes ans x y) ∧ T.own = o ∧ (∀ x y, T.p x y = T.p y x) ∧
    (∀ U V : H.excl.Seq o o, (H.rank o).ge U.fr V.fr ↔ V.val T.p ≤ U.val T.p) ∧
    ∀ U V : H.excl.From o, V.2.val T.p < U.2.val T.p → (H.rank o).gt U V := by
  have two := H.two_of_three three
  have rich := H.rich three
  obtain ⟨ν, add, ord, ν0⟩ := Excl.Ranking.exists_numbers_of_adds (H.rank_total o) (H.rank_R2 o) (H.rank_R4 o ad two)
    (H.rank_adds o ad) rich.conn (rich.detour o)
  obtain ⟨w, W, pos, ord'⟩ := Excl.Ranking.exists_costs_of (H.rank_R1 o ad two) (H.rank_R4 o ad two) rich.conn add ord ν0
  exact Excl.exists_table_of rich (H.rank_total o) (H.rank_R2 o) (H.rank_R4 o ad two) W pos ord' (H.readings o ad three W pos ord')

end Premise1

end Plausibility

end ChainLaw
