import Reconstruction.Proofs.Forward
import Reconstruction.Proofs.Limits.Orders

/-!
# Other answers: `again`, `chain` and `asks`

The states are those of three dimensions, and of two sequences the one with the greater number is the more plausible.  But there are more
answers, or fewer.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Plausibility.Three

open Reconstruction

/-! ### `again`: a coin -/

/-- a coin can be tossed at any time; `inr true` is heads, `inr false` is tails -/
def coin : Machine (Proj ℂ V ⊕ Bool) W.State where
  no := Sum.map W.no not
  no_no := by rintro (Q | b); exacts [congrArg Sum.inl (W.no_no Q), congrArg Sum.inr (Bool.not_not b)]
  next x := Sum.elim (M.next x) fun _ => some x
  p x := Sum.elim (M.p x) fun _ => 1 / 2
  start := M.start
  nonneg := by rintro x (Q | b); exacts [M.nonneg x Q, by norm_num]
  split := by
    rintro x (Q | b)
    · exact M.split x Q
    · show (1 / 2 : ℝ) + 1 / 2 = 1; norm_num
  none_iff := by
    rintro x (Q | b)
    · exact M.none_iff x Q
    · exact iff_of_false (by simp) (by show (1 / 2 : ℝ) ≠ 0; norm_num)

/-- a question that is always answered yes, `inr true`, and after which all starts anew -/
def anew : Machine (Proj ℂ V ⊕ Bool) W.State where
  no := Sum.map W.no not
  no_no := by rintro (Q | b); exacts [congrArg Sum.inl (W.no_no Q), congrArg Sum.inr (Bool.not_not b)]
  next x := Sum.elim (M.next x) fun b => if b then some M.start else none
  p x := Sum.elim (M.p x) fun b => if b then 1 else 0
  start := M.start
  nonneg := by rintro x (Q | (_ | _)) <;> [exact M.nonneg x Q; exact le_refl _; exact zero_le_one]
  split := by rintro x (Q | (_ | _)) <;> [exact M.split x Q; exact zero_add _; exact add_zero _]
  none_iff := by
    rintro x (Q | (_ | _))
    · exact M.none_iff x Q
    · exact iff_of_true rfl rfl
    · exact iff_of_false (by simp) (by show (1 : ℝ) ≠ 0; norm_num)

section

variable (N : Machine (Proj ℂ V ⊕ Bool) W.State) (hn : ∀ x Q, N.next x (.inl Q) = M.next x Q) (hp : ∀ x Q, N.p x (.inl Q) = M.p x Q)
include hn

theorem run_inl (x : W.State) (v : List (Proj ℂ V)) : Run N.next x (v.map Sum.inl) = Run M.next x v := by
  induction v generalizing x with
  | nil => rfl
  | cons Q v ih =>
    show (N.next x (.inl Q)).bind _ = (M.next x Q).bind _
    rw [hn]
    cases M.next x Q with
    | none => rfl
    | some y => exact ih y

include hp

theorem val_inl (x : W.State) (v : List (Proj ℂ V)) : N.val x (v.map Sum.inl) = M.val x v := by
  induction v generalizing x with
  | nil => rfl
  | cons Q v ih =>
    cases h : M.next x Q with
    | none => rw [M.val_cons_none h, List.map_cons, N.val_cons_none (by rw [hn, h])]
    | some y => rw [M.val_cons h, List.map_cons, N.val_cons (by rw [hn, h]), hp, ih]

theorem frame_inl (start : N.start = M.start) : Frame N.ranking N.next N.start N.rel := by
  refine N.ranking_frame (fun x => ?_) (fun y => ?_) (fun {x y} h => N.rel_inj (ans := fun x => .inl (ans x)) (fun x y => ?_) h)
  · obtain ⟨u, hu⟩ := good.zero again x
    exact ⟨u.map Sum.inl, by rw [val_inl N hn hp, hu]⟩
  · obtain ⟨w, hw⟩ := reach y
    exact ⟨w.map Sum.inl, by rw [start, run_inl N hn, hw]⟩
  · rw [hp]; exact good.asks x y

end

theorem frameCoin : Frame coin.ranking coin.next coin.start coin.rel := frame_inl coin (fun _ _ => rfl) (fun _ _ => rfl) rfl

theorem goodCoin : coin.Good fun x => .inl (ans x) where
  asks x y := good.asks x y
  chain := by
    rintro x (Q | b) h z
    · have := good.chain x Q h z
      refine ⟨?_, ?_⟩
      · rw [show [Sum.inl Q, .inl (ans x)] = [Q, ans x].map (Sum.inl : _ → _ ⊕ Bool) from rfl,
          show [Sum.inl (ans x)] = [ans x].map (Sum.inl : _ → _ ⊕ Bool) from rfl, val_inl coin (fun _ _ => rfl) (fun _ _ => rfl),
          val_inl coin (fun _ _ => rfl) (fun _ _ => rfl)]
        exact this.1
      · rw [show [Sum.inl Q, .inl (ans x)] = [Q, ans x].map (Sum.inl : _ → _ ⊕ Bool) from rfl,
          show [Sum.inl (ans x)] = [ans x].map (Sum.inl : _ → _ ⊕ Bool) from rfl, run_inl coin (fun _ _ => rfl),
          run_inl coin (fun _ _ => rfl)]
        exact this.2
    · have h' : (1 / 2 : ℝ) = 1 := h
      norm_num at h'

theorem minimalCoin : ∃ (A : Type) (R : Plausibility A),
    (∃ (ans : R.State → A) (a b c x y z : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
      ∀ j : Clause, j ≠ .again → j.Holds R ans a b x y z) ∧
    ¬ ∃ (ans : R.State → A) (a b x y z : R.State), ∀ j : Clause, j.Holds R ans a b x y z := by
  obtain ⟨ab, ac, bc, om, rt⟩ := facts_of frameCoin (fun x => .inl (ans x)) (fun _ _ => rfl) fun _ _ => rfl
  obtain ⟨u, hu⟩ : ∃ u, coin.val coin.start u = 0 := by
    obtain ⟨u, hu⟩ := good.zero again M.start
    exact ⟨u.map Sum.inl, (val_inl coin (fun _ _ => rfl) (fun _ _ => rfl) _ _).trans hu⟩
  refine ⟨_, coin.ranking, ⟨frameCoin.ask _, _, _, _, frameCoin.states (q 0), frameCoin.states (q 1), frameCoin.states (q 2), ab, ac, bc, fun j hj => ?_⟩, ?_⟩
  · cases j with
    | total => exact fun w v => le_total _ _
    | transitive => exact fun w v u h k => le_trans k h
    | start =>
      refine ⟨u, fun h => ?_⟩
      have h' : (1 : ℝ) ≤ coin.val coin.start u := h
      rw [hu] at h'; exact not_le.2 one_pos h'
    | again => exact absurd rfl hj
    | reverse =>
      intro w Q S h
      show coin.val coin.start (w ++ [coin.no Q]) ≤ coin.val coin.start (w ++ [coin.no S])
      have h' : coin.val coin.start (w ++ [S]) ≤ coin.val coin.start (w ++ [Q]) := h
      have := coin.val_split coin.start w Q; have := coin.val_split coin.start w S; linarith
    | addsUp => exact frameCoin.addsUp (fun x v v' h => h.le) fun x u v _ _ h => h
    | asks => exact frameCoin.asks _ goodCoin.rel_iff
    | chain =>
      refine frameCoin.chain _ fun x Q hQ w => ?_
      have h : coin.p x Q = 1 := le_antisymm (coin.p_le_one _ _) (by rw [← coin.val_one]; exact hQ)
      have e := (goodCoin.chain_all h coin.start w).1
      exact ⟨e.ge, e.le⟩
    | orderMatters => exact om
    | exchanges => exact rt
  · rintro ⟨_, _, _, _, _, _, h⟩
    -- tails after heads
    have k : coin.val coin.start [.inr true, .inr false] ≤ coin.val coin.start u := h .again u [] (.inr true) []
    have e : coin.val coin.start [.inr true, .inr false] = 1 / 2 * (1 / 2 * 1) := rfl
    rw [hu, e] at k; norm_num at k

/-! ### `chain`: all starts anew -/

theorem frameAnew : Frame anew.ranking anew.next anew.start anew.rel := frame_inl anew (fun _ _ => rfl) (fun _ _ => rfl) rfl

theorem againAnew : anew.Again := by
  rintro x (Q | (_ | _)) y h
  · exact again (x := x) (Q := Q) h
  · cases h
  · rfl

theorem asksAnew (x y : W.State) : anew.p y (.inl (ans x)) = 1 ↔ y = x := good.asks x y

theorem minimalAnew : ∃ (A : Type) (R : Plausibility A),
    (∃ (ans : R.State → A) (a b c x y z : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
      ∀ j : Clause, j ≠ .chain → j.Holds R ans a b x y z) ∧
    ¬ ∃ (ans : R.State → A) (a b x y z : R.State), ∀ j : Clause, j.Holds R ans a b x y z := by
  obtain ⟨ab, ac, bc, om, rt⟩ := facts_of frameAnew (fun x => .inl (ans x)) (fun _ _ => rfl) fun _ _ => rfl
  have K := anew.ranks againAnew (.inr true)
  refine ⟨_, anew.ranking, ⟨frameAnew.ask _, _, _, _, frameAnew.states (q 0), frameAnew.states (q 1), frameAnew.states (q 2), ab, ac, bc, fun j hj => ?_⟩, ?_⟩
  · cases j with
    | total => exact K.total
    | transitive => exact K.transitive
    | start => exact K.start
    | again => exact K.again
    | reverse => exact K.reverse
    | addsUp => exact frameAnew.addsUp (fun x v v' h => h.le) fun x u v _ _ h => h
    | asks => exact frameAnew.asks _ (anew.rel_iff asksAnew)
    | chain => exact absurd rfl hj
    | orderMatters => exact om
    | exchanges => exact rt
  · rintro ⟨ans', _, _, _, _, _, h⟩
    -- the start would be every state
    have key : ∀ x : W.State, frameAnew.states M.start = frameAnew.states x := by
      intro x
      have c : (frameAnew.states x).Certain (.inr true) := by
        show anew.val x [] ≤ anew.val x [.inr true]
        exact (show (1 : ℝ) = 1 * 1 by norm_num).le
      obtain ⟨w, hw⟩ := reach x
      have hw' : Run anew.next anew.start (w.map Sum.inl) = some x := (run_inl anew (fun _ _ => rfl) M.start w).trans hw
      have k := (h .chain (frameAnew.states x) _ c (w.map Sum.inl)).1
      have k' : anew.rel x [ans' (frameAnew.states x)] [] := ((h .asks) (frameAnew.states x) (frameAnew.states x)).2 rfl
      refine ((h .asks) (frameAnew.states x) (frameAnew.states M.start)).1 ?_
      have k₁ := (anew.rel_hom hw' _ _).1 k
      show anew.val M.start [] ≤ anew.val M.start [ans' (frameAnew.states x)]
      have k₂ : anew.val x [ans' (frameAnew.states x)] ≤ 1 * anew.val M.start [ans' (frameAnew.states x)] := k₁
      rw [one_mul] at k₂
      exact le_trans k' k₂
    exact ne_s (i := 0) (j := 1) (by decide) (frameAnew.states.injective ((key _).symm.trans (key _)))

/-! ### `asks`: the question of the start is taken away -/

theorem o_ne (i : Fin 3) : s i ≠ M.start := fun k => by
  have h : (World.own W).prob [ans (s i)] = 1 / 3 := third i
  rw [← show s i = World.own W from k, one.self] at h; norm_num at h

theorem o_yes (i : Fin 3) : ∃ y, M.next M.start (ans (s i)) = some y := ⟨s i, by have := next_s i; rwa [run_one] at this⟩

/-- the answers that are left: not those that ask for the state at the start, and not their noes -/
@[ext] structure Left : Type where
  val : Proj ℂ V
  two : ¬ (∀ x, M.p x val = 1 ↔ x = M.start) ∧ ¬ ∀ x, M.p x (W.no val) = 1 ↔ x = M.start

def left : Machine Left W.State where
  no Q := ⟨W.no Q.1, Q.2.2, by rw [W.no_no]; exact Q.2.1⟩
  no_no Q := Left.ext (W.no_no Q.1)
  next x Q := M.next x Q.1
  p x Q := M.p x Q.1
  start := M.start
  nonneg x Q := M.nonneg x Q.1
  split x Q := M.split x Q.1
  none_iff x Q := M.none_iff x Q.1

theorem run_left (x : W.State) (v : List Left) : Run left.next x v = Run M.next x (v.map Left.val) := by
  induction v generalizing x with
  | nil => rfl
  | cons Q v ih =>
    show (M.next x Q.1).bind _ = (M.next x Q.1).bind _
    cases M.next x Q.1 with
    | none => rfl
    | some y => exact ih y

theorem val_left (x : W.State) (v : List Left) : left.val x v = M.val x (v.map Left.val) := by
  induction v generalizing x with
  | nil => rfl
  | cons Q v ih =>
    cases h : M.next x Q.1 with
    | none => rw [List.map_cons, M.val_cons_none h, left.val_cons_none (show left.next x Q = none from h)]
    | some y => rw [List.map_cons, M.val_cons h, left.val_cons (show left.next x Q = some y from h), ih]; rfl

theorem againLeft : left.Again := fun {x Q y} h => again (x := x) (Q := Q.1) h

/-- the answer that is never given -/
def never : Proj ℂ V := ⟨0, IsStarProjection.zero _⟩

theorem p_never (x : W.State) : M.p x never = 0 := by
  show x.prob [never] = 0
  rw [r.prob_vec]
  show ‖(0 : V →L[ℂ] V) (r.vec x)‖ ^ 2 = 0
  simp

theorem never_left : ¬ (∀ x, M.p x never = 1 ↔ x = M.start) ∧ ¬ ∀ x, M.p x (W.no never) = 1 ↔ x = M.start := by
  constructor
  · intro h
    have := (h M.start).2 rfl
    rw [p_never] at this; exact zero_ne_one this
  · intro h
    refine o_ne 0 ((h (s 0)).1 ?_)
    have := M.split (s 0) never
    rw [p_never, zero_add] at this; exact this

theorem ans_left {x : W.State} (hx : x ≠ M.start) :
    ¬ (∀ y, M.p y (ans x) = 1 ↔ y = M.start) ∧ ¬ ∀ y, M.p y (W.no (ans x)) = 1 ↔ y = M.start := by
  constructor
  · intro h
    exact hx ((h x).1 ((good.asks x x).2 rfl))
  · intro h
    -- some state excludes both `x` and the start
    have T3 : one.table.Three := ⟨s 0, s 1, s 2, excl (by decide), excl (by decide), excl (by decide)⟩
    obtain ⟨w, h1, h2⟩ := Table.exists_third (T := one.table) (Table.Three.sym T3) T3 hx
    have h1' : w.prob [ans x] = 0 := h1
    have h2' : w.prob [ans M.start] = 0 := h2
    have : w = M.start := (h w).1 (by have := M.split w (ans x); rw [show M.p w (ans x) = 0 from h1', zero_add] at this; exact this)
    rw [this, one.self] at h2'; exact one_ne_zero h2'

open Classical in
/-- the answers that ask for the states; for the state at the start there is none -/
def ansL (x : W.State) : Left := if h : x = M.start then ⟨never, never_left⟩ else ⟨ans x, ans_left h⟩

theorem ansL_ne {x : W.State} (h : x ≠ M.start) : (ansL x).1 = ans x := by unfold ansL; rw [dif_neg h]
theorem ansL_start : (ansL M.start).1 = never := by unfold ansL; rw [dif_pos rfl]

theorem frameLeft : Frame left.ranking left.next left.start left.rel := by
  refine left.ranking_frame (fun x => ⟨[⟨never, never_left⟩], ?_⟩) (fun y => ?_) (fun {x y} h => ?_)
  · rw [left.val_one]; exact p_never x
  · show ∃ w, Run left.next M.start w = some y
    by_cases e : y = M.start
    · exact ⟨[], by rw [e]; rfl⟩
    by_cases p : 0 < (World.own W).prob [ans y]
    · refine ⟨[⟨ans y, ans_left e⟩], ?_⟩
      rw [run_left]
      show Run M.next M.start [ans y] = _
      rw [run_one]; exact Base.run_self one p
    · obtain ⟨z, h1, h2⟩ := one.table.link (World.own W) y
      have h1' : z.prob [ans (World.own W)] ≠ 0 := h1
      have h2' : z.prob [ans y] ≠ 0 := h2
      have h3 : 0 < (World.own W).prob [ans z] :=
        lt_of_le_of_ne ((World.own W).prob_nonneg _) fun k => h1' (one.excludes_symm k.symm)
      have hz : z ≠ M.start := fun k => p (by
        have := lt_of_le_of_ne (z.prob_nonneg _) (Ne.symm h2'); rwa [show z = World.own W from k] at this)
      refine ⟨[⟨ans z, ans_left hz⟩, ⟨ans y, ans_left e⟩], ?_⟩
      rw [run_left]
      show Run M.next M.start ([ans z] ++ [ans y]) = _
      rw [run_append_some (by rw [run_one]; exact Base.run_self one h3), run_one]
      exact Base.run_self one (lt_of_le_of_ne (z.prob_nonneg _) (Ne.symm h2'))
  · have key : ∀ {x y : W.State}, x ≠ M.start → (∀ v v', left.rel x v v' ↔ left.rel y v v') → y = x := fun {x y} hx h => by
      have h1 : left.rel x [⟨ans x, ans_left hx⟩] [] := by
        show left.val x [] ≤ left.val x _
        rw [val_left, val_left]; exact (self_val x).ge
      have h2 : left.val y [] ≤ left.val y [⟨ans x, ans_left hx⟩] := (h _ _).1 h1
      rw [val_left, val_left] at h2
      exact of_one h2
    by_cases hx : x = M.start
    · by_cases hy : y = M.start
      · rw [hx, hy]
      · exact key hy fun v v' => (h v v').symm
    · exact (key hx h).symm

theorem yes_left {x y : W.State} : ¬ frameLeft.Yes ansL x y ↔ y = M.start ∨ ¬ (Base.frame one).Yes ans x y := by
  unfold Frame.Yes
  by_cases h : y = M.start
  · subst h
    refine iff_of_true ?_ (Or.inl rfl)
    rintro ⟨s, hs⟩
    have : M.next x (ansL M.start).1 = none := by rw [ansL_start]; exact (M.none_iff _ _).2 (p_never x)
    rw [show left.next x (ansL M.start) = M.next x (ansL M.start).1 from rfl, this] at hs; cases hs
  · rw [or_iff_right h, show left.next x (ansL y) = M.next x (ansL y).1 from rfl, ansL_ne h]

theorem nay_left {x y : W.State} (h : y ≠ M.start) : frameLeft.Nay ansL x y = (Base.frame one).Nay ans x y := by
  show M.next x (W.no (ansL y).1) = _; rw [ansL_ne h]; rfl

theorem run_nay {ys : List W.State} (h : ∀ y ∈ ys, y ≠ M.start) (x : W.State) :
    Run (frameLeft.Nay ansL) x ys = Run ((Base.frame one).Nay ans) x ys := by
  induction ys generalizing x with
  | nil => rfl
  | cons y ys ih =>
    show (frameLeft.Nay ansL x y).bind _ = ((Base.frame one).Nay ans x y).bind _
    rw [nay_left (h y List.mem_cons_self)]
    cases (Base.frame one).Nay ans x y with
    | none => rfl
    | some z => exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) z

theorem bt_left {i j : Fin 3} (y : W.State) : Bt (frameLeft.Yes ansL) (s i) (s j) y ↔ Bt ((Base.frame one).Yes ans) (s i) (s j) y := by
  constructor
  · intro h z h1 h2
    have hz : z ≠ M.start := fun k => h1 (by rw [k]; exact o_yes i)
    exact (yes_left.1 (h z (yes_left.2 (Or.inr h1)) (yes_left.2 (Or.inr h2)))).resolve_left hz
  · intro h z h1 h2
    exact yes_left.2 (Or.inr (h z ((yes_left.1 h1).resolve_left (o_ne i)) ((yes_left.1 h2).resolve_left (o_ne j))))

theorem bt_ne {y : W.State} (h : Bt ((Base.frame one).Yes ans) (s 0) (s 1) y) : y ≠ M.start := by
  rintro rfl
  have no : ∀ {i j : Fin 3}, i ≠ j → ¬ (Base.frame one).Yes ans (s i) (s j) := fun {i j} ij => by
    rintro ⟨y, hy⟩
    rw [(M.none_iff _ _).2 (excl ij)] at hy; cases hy
  exact h (s 2) (no (by decide)) (no (by decide)) (o_yes 2)

theorem exc_left (ys : List W.State) :
    Exc (frameLeft.Yes ansL) (frameLeft.Nay ansL) (s 0) (s 1) ys ↔ Exc ((Base.frame one).Yes ans) ((Base.frame one).Nay ans) (s 0) (s 1) ys := by
  have key : (∀ y ∈ ys, Bt ((Base.frame one).Yes ans) (s 0) (s 1) y) →
      Run (frameLeft.Nay ansL) (s 0) (ys ++ [s 1]) = Run ((Base.frame one).Nay ans) (s 0) (ys ++ [s 1]) := fun h =>
    run_nay (fun y hy => (List.mem_append.1 hy).elim (fun k => bt_ne (h y k)) fun k => by rw [List.mem_singleton.1 k]; exact o_ne 1) _
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := fun y hy => (bt_left y).1 (h1 y hy)
    exact ⟨h1', by rw [← key h1']; exact h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun y hy => (bt_left y).2 (h1 y hy), by rw [key h1]; exact h2⟩

theorem minimalLeft : ∃ (A : Type) (R : Plausibility A),
    (∃ (ans : R.State → A) (a b c x y z : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
      ∀ j : Clause, j ≠ .asks → j.Holds R ans a b x y z) ∧
    ¬ ∃ (ans : R.State → A) (a b x y z : R.State), ∀ j : Clause, j.Holds R ans a b x y z := by
  have ex : ∀ {i j : Fin 3}, i ≠ j → Excludes (frameLeft.ask ansL) (frameLeft.states (s i)) (frameLeft.states (s j)) := fun {i j} h => by
    refine (frameLeft.excludes_iff ansL _ _).2 (yes_left.2 (Or.inr ?_))
    rintro ⟨y, hy⟩
    rw [(M.none_iff _ _).2 (excl h)] at hy; cases hy
  have K := left.ranks againLeft ⟨never, never_left⟩
  refine ⟨_, left.ranking, ⟨frameLeft.ask ansL, _, _, _, frameLeft.states (q 0), frameLeft.states (q 1), frameLeft.states (q 2),
    ex (i := 0) (j := 1) (by decide), ex (i := 0) (j := 2) (by decide), ex (by decide), fun j hj => ?_⟩, ?_⟩
  · cases j with
    | total => exact K.total
    | transitive => exact K.transitive
    | start => exact K.start
    | again => exact K.again
    | reverse => exact K.reverse
    | addsUp => exact frameLeft.addsUp (fun x v v' h => h.le) fun x u v _ _ h => h
    | asks => exact absurd rfl hj
    | chain =>
      refine frameLeft.chain ansL fun x Q hQ w => ?_
      show left.val M.start (w ++ [ansL x]) ≤ left.val M.start (w ++ [Q, ansL x]) ∧ left.val M.start (w ++ [Q, ansL x]) ≤ left.val M.start (w ++ [ansL x])
      rw [val_left, val_left, List.map_append, List.map_append]
      by_cases hx : x = M.start
      · subst hx
        have z : ∀ v, M.val M.start (v ++ [never]) = 0 := fun v => by
          rcases run_none_or M.start v with ⟨h, -⟩ | ⟨y, h, -⟩
          · exact M.val_append_none h _
          · rw [M.val_append h, M.val_one, p_never, mul_zero]
        rw [show [ansL M.start].map Left.val = [never] from congrArg (fun Q => [Q]) ansL_start,
          show [Q, ansL M.start].map Left.val = [Q.1] ++ [never] from congrArg (fun S => [Q.1, S]) ansL_start, ← List.append_assoc, z, z]
        exact ⟨le_refl _, le_refl _⟩
      · have h : M.p x Q.1 = 1 := le_antisymm (M.p_le_one _ _) (by
          have : left.val x [] ≤ left.val x [Q] := hQ
          rw [val_left, val_left] at this; rw [← M.val_one]; exact this)
        have e := (good.chain_all h M.start (w.map Left.val)).1
        rw [show [ansL x].map Left.val = [ans x] from congrArg (fun Q => [Q]) (ansL_ne hx),
          show [Q, ansL x].map Left.val = [Q.1, ans x] from congrArg (fun S => [Q.1, S]) (ansL_ne hx)]
        exact ⟨e.ge, e.le⟩
    | orderMatters =>
      refine frameLeft.order_of ansL ?_
      obtain ⟨hy, hz, E1, E2, t, t', r1, r2, ne⟩ := Base.order one two.1
      have n : ∀ {y z : W.State}, Bt ((Base.frame one).Yes ans) (s 0) (s 1) y → Bt ((Base.frame one).Yes ans) (s 0) (s 1) z →
          ∀ t ∈ [y, z, s 1], t ≠ M.start := fun {y z} hy hz t ht => by
        rcases List.mem_cons.1 ht with rfl | ht
        · exact bt_ne hy
        rcases List.mem_cons.1 ht with rfl | ht
        · exact bt_ne hz
        rw [List.mem_singleton.1 ht]; exact o_ne 1
      exact ⟨(bt_left _).2 hy, (bt_left _).2 hz, (exc_left _).2 E1, (exc_left _).2 E2, t, t',
        by rw [run_nay (n hy hz)]; exact r1, by rw [run_nay (n hz hy)]; exact r2, ne⟩
    | exchanges =>
      refine frameLeft.exchange_of ansL fun zs E2 => ?_
      have E1' := (Base.order one two.1).2.2.1
      have E2' := (exc_left _).1 E2
      obtain ⟨t, r1, r2⟩ := Base.exchange one two.2 zs E2'
      have n : ∀ {ys : List W.State}, Exc ((Base.frame one).Yes ans) ((Base.frame one).Nay ans) (s 0) (s 1) ys →
          ∀ t ∈ ys ++ [s 1], t ≠ M.start := fun {ys} h t ht =>
        (List.mem_append.1 ht).elim (fun k => bt_ne (h.1 t k)) fun k => by rw [List.mem_singleton.1 k]; exact o_ne 1
      refine ⟨t, ?_, ?_⟩
      · rw [run_nay fun t ht => (List.mem_append.1 ht).elim (n E1' t) (n E2' t)]; exact r1
      · rw [run_nay fun t ht => (List.mem_append.1 ht).elim (n E2' t) (n E1' t)]; exact r2
  · rintro ⟨ans', _, _, _, _, _, h⟩
    have k := h .asks (frameLeft.states M.start)
    refine (ans' (frameLeft.states M.start)).2.1 fun y => ?_
    have k' := k (frameLeft.states y)
    rw [show frameLeft.states y = frameLeft.states M.start ↔ y = M.start from frameLeft.states.injective.eq_iff] at k'
    refine Iff.trans ?_ k'
    show _ ↔ left.val y [] ≤ left.val y [_]
    rw [left.val_one]
    exact ⟨fun j => j.ge, fun j => le_antisymm (M.p_le_one _ _) j⟩

end ChainLaw.Plausibility.Three
