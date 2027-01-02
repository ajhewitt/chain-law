import Reconstruction.Limits
import Reconstruction.Proofs.Limits.Three

/-!
# Four other orders: `sameEnd`, `transitive`, `start` and `reverse`

The answers, the states and the numbers are those of all projections in three dimensions.  Only the order of the sequences is changed.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.Plausibility.Three

open Reconstruction

theorem good : M.Good ans := Base.good one
theorem again : M.Again := Base.again
theorem reach (y : W.State) : ∃ w, Run M.next M.start w = some y := Base.reach y

/-- **Premise (2) holds** if exclusion and what is between two of the three states are as in three dimensions, and if in Premise (2) the
    more likely sequence is the more plausible one. -/
theorem premise2_of {A : Type} {R : Plausibility A} {next : W.State → A → Option W.State} {start : W.State}
    {rel : W.State → List A → List A → Prop} (F : Frame R next start rel) (ans' : W.State → A)
    (ex : ∀ {i j : Fin 3}, i ≠ j → Excludes (F.ask ans') (F.states (s i)) (F.states (s j)))
    (be : ∀ {i j : Fin 3} {y}, i ≠ j →
      (Between (F.ask ans') (F.states (s i)) (F.states (s j)) (F.states y) ↔ World.StrictlyBetween ans (s i) (s j) y))
    (more : ∀ x, World.StrictlyBetween ans (s 0) (s 2) x →
      ¬ rel x [R.no (ans' (q 1)), R.no (ans' (q 0)), R.no (ans' (s 1)), R.no (ans' (q 2)), R.no (ans' (q 3)), ans' x]
        [R.no (ans' (q 0)), R.no (ans' (q 1)), R.no (ans' (s 1)), R.no (ans' (q 2)), R.no (ans' (q 3)), ans' x]) :
    (∃ a b c, Excludes (F.ask ans') a b ∧ Excludes (F.ask ans') a c ∧ Excludes (F.ask ans') b c) ∧ R.Premise2 (F.ask ans') := by
  have E : Excludes (F.ask ans') (F.states (s 0)) (F.states (s 1)) ∧ Excludes (F.ask ans') (F.states (s 0)) (F.states (s 2)) ∧
      Excludes (F.ask ans') (F.states (s 1)) (F.states (s 2)) := ⟨ex (by decide), ex (by decide), ex (by decide)⟩
  obtain ⟨-, ⟨hy, hz⟩, hs, ht⟩ := seven
  refine ⟨⟨_, _, _, E⟩, _, _, _, F.states (q 0), F.states (q 1), F.states (q 2), F.states (q 3), ⟨E, ⟨(be (by decide)).2 hy, (be (by decide)).2 hz⟩,
    (be (by decide)).2 hs, (be (by decide)).2 ht⟩, fun X hX => ?_⟩
  obtain ⟨x, rfl⟩ := F.states.surjective X
  rw [F.row_eq ans', F.row_eq ans']
  exact more x ((be (by decide)).1 hX)

/-- Premise (2) holds whenever the answers that ask for the states are possible in the same states. -/
theorem facts_of {A : Type} {R : Plausibility A} {next : W.State → A → Option W.State} {start : W.State}
    {rel : W.State → List A → List A → Prop} (F : Frame R next start rel) (ans' : W.State → A)
    (h1 : ∀ x y, next x (ans' y) = M.next x (ans y))
    (more : ∀ x y z b s t, M.val x [W.no (ans z), W.no (ans y), W.no (ans b), W.no (ans s), W.no (ans t), ans x] <
      M.val x [W.no (ans y), W.no (ans z), W.no (ans b), W.no (ans s), W.no (ans t), ans x] →
      ¬ rel x [R.no (ans' z), R.no (ans' y), R.no (ans' b), R.no (ans' s), R.no (ans' t), ans' x]
        [R.no (ans' y), R.no (ans' z), R.no (ans' b), R.no (ans' s), R.no (ans' t), ans' x]) :
    (∃ a b c, Excludes (F.ask ans') a b ∧ Excludes (F.ask ans') a c ∧ Excludes (F.ask ans') b c) ∧ R.Premise2 (F.ask ans') := by
  have yes : ∀ {x y}, ¬ F.Yes ans' x y ↔ World.Excludes ans x y := fun {x y} => by
    refine Iff.trans ?_ (M.none_iff x (ans y))
    unfold Frame.Yes; rw [h1]
    cases M.next x (ans y) <;> simp
  refine premise2_of F ans' (fun h => (F.excludes_iff ans' _ _).2 (yes.2 (excl h))) (fun {i j y} _ => ?_) fun x hx => more _ _ _ _ _ _ ?_
  · rw [F.between_iff ans']
    simp only [yes]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h3, h1, h2⟩, fun ⟨h3, h1, h2⟩ => ⟨h1, h2, h3⟩⟩
  · rw [Base.val, Base.val]; exact agree x hx

/-- the same for a ranking of the same sequences -/
theorem facts {R : Plausibility (Proj ℂ V)} {rel : W.State → List (Proj ℂ V) → List (Proj ℂ V) → Prop} (F : Frame R M.next M.start rel)
    (hno : R.no = W.no) (more : ∀ x (v v' : List (Proj ℂ V)), v.length = v'.length → M.val x v' < M.val x v → ¬ rel x v' v) :
    (∃ a b c, Excludes (F.ask ans) a b ∧ Excludes (F.ask ans) a c ∧ Excludes (F.ask ans) b c) ∧ R.Premise2 (F.ask ans) :=
  facts_of F ans (fun _ _ => rfl) fun x y z b s t h => by rw [hno]; exact more x _ _ rfl h

theorem run_none_or (x : W.State) (v : List (Proj ℂ V)) : (Run M.next x v = none ∧ M.val x v = 0) ∨ ∃ y, Run M.next x v = some y ∧ 0 < M.val x v := by
  cases h : Run M.next x v with
  | none => exact Or.inl ⟨rfl, M.val_none h⟩
  | some y => exact Or.inr ⟨y, rfl, M.val_pos h⟩

theorem self_next (x : W.State) : Run M.next x [ans x] = some x := by
  rw [run_one]; exact Base.run_self one (by rw [one.self]; exact one_pos)

theorem self_val (x : W.State) : M.val x [ans x] = 1 := by rw [M.val_one]; exact (good.asks x x).2 rfl

theorem of_one {x y : W.State} (h : 1 ≤ M.val y [ans x]) : y = x := by
  rw [M.val_one] at h; exact (good.asks x y).1 (le_antisymm (M.p_le_one _ _) h)

theorem val_third (i : Fin 3) : M.val M.start [ans (s i)] = 1 / 3 := by rw [M.val_one]; exact third i

theorem next_s (i : Fin 3) : Run M.next M.start [ans (s i)] = some (s i) := by
  rw [run_one]; exact Base.run_self one (show 0 < (World.own W).prob [ans (s i)] by rw [third i]; norm_num)

/-- two answers that lead to the same state, equally probable, have noes that lead to the same state -/
theorem no_same {x : W.State} {Q S : Proj ℂ V} (h : M.next x Q = M.next x S) : M.next x (W.no Q) = M.next x (W.no S) := by
  have key : Q.1 (r.vec x) = S.1 (r.vec x) := by
    have p : ∀ Q : Proj ℂ V, x.prob [Q] = ‖Q.1 (r.vec x)‖ ^ 2 := fun Q => r.prob_vec x [Q]
    have zero : ∀ {Q : Proj ℂ V}, M.next x Q = none → Q.1 (r.vec x) = 0 := fun {Q} k => by
      have : x.prob [Q] = 0 := (M.none_iff x Q).1 k
      rw [p] at this; exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have some' : ∀ {Q : Proj ℂ V} {y : W.State}, M.next x Q = some y → Q.1 (r.vec x) = ⟪r.vec y, r.vec x⟫_ℂ • r.vec y := fun {Q y} k => by
      obtain ⟨z, z0, hz⟩ := r.leads ((Base.run x y [Q]).1 (by rw [run_one]; exact k))
      have hz' : Q.1 (r.vec x) = z • r.vec y := hz
      have fix : Q.1 (r.vec y) = r.vec y := by
        have := proj_twice Q.2 (r.vec x)
        rw [hz', map_smul] at this
        exact smul_right_injective _ z0 this
      have : ⟪r.vec y, r.vec x⟫_ℂ = z := by
        rw [← fix, proj_symm Q.2, hz', inner_smul_right, r.vec_self, mul_one]
      rw [this]; exact hz'
    cases k : M.next x S with
    | none => rw [zero (h.trans k), zero k]
    | some y => rw [some' (h.trans k), some' k]
  have key' : World.apply (fun Q : Proj ℂ V => Q.1) [W.no Q] (r.vec x) = World.apply (fun Q : Proj ℂ V => Q.1) [W.no S] (r.vec x) := by
    show r.vec x - Q.1 (r.vec x) = r.vec x - S.1 (r.vec x); rw [key]
  have both : ∀ {Q S : Proj ℂ V}, World.apply (fun Q : Proj ℂ V => Q.1) [Q] (r.vec x) = World.apply (fun Q : Proj ℂ V => Q.1) [S] (r.vec x) →
      ∀ y, M.next x Q = some y → M.next x S = some y := fun {Q S} k y hy => by
    have h1 := (Base.run x y [Q]).1 (by rw [run_one]; exact hy)
    have h2 := (Base.run x y [S]).2 (r.leads_same k h1)
    rwa [run_one] at h2
  cases k : M.next x (W.no S) with
  | none =>
    cases k' : M.next x (W.no Q) with
    | none => rfl
    | some y => rw [both key' y k'] at k; cases k
  | some y => exact both key'.symm y k

/-! ### `sameEnd`: ties only between sequences that lead to the same state -/

/-- the greater number, or the same number and the same state -/
def relT (x : W.State) (v v' : List (Proj ℂ V)) : Prop :=
  M.val x v' < M.val x v ∨ (M.val x v' = M.val x v ∧ Run M.next x v' = Run M.next x v)

def rankT : Plausibility (Proj ℂ V) := ⟨W.no, W.no_no, relT M.start⟩

theorem relT_ans (x y : W.State) : relT y [ans x] [] ↔ y = x := by
  constructor
  · intro h
    exact of_one (h.elim (fun k => k.le) fun k => k.1.le)
  · rintro rfl
    exact Or.inr ⟨(self_val y).symm, (self_next y).symm⟩

theorem relT_none {x : W.State} {v : List (Proj ℂ V)} (h : Run M.next x v = none) (u : List (Proj ℂ V)) : relT x u v := by
  rcases run_none_or x u with ⟨h1, h2⟩ | ⟨y, -, h2⟩
  · exact Or.inr ⟨by rw [M.val_none h, h2], by rw [h, h1]⟩
  · exact Or.inl (by rw [M.val_none h]; exact h2)

theorem frameT : Frame rankT M.next M.start relT := by
  refine .of_rel (fun _ _ => Iff.rfl) ?_ ?_ ?_ reach
  · intro x v y h u u'
    unfold relT
    rw [M.val_append h, M.val_append h, run_append_some h, run_append_some h, mul_lt_mul_iff_right₀ (M.val_pos h),
      mul_right_inj' (M.val_pos h).ne']
  · intro x v
    constructor
    · rintro ⟨u, hu⟩
      cases h : Run M.next x v with
      | none => exact absurd (relT_none h u) hu
      | some y => exact ⟨y, rfl⟩
    · rintro ⟨y, h⟩
      obtain ⟨u, hu⟩ := good.zero again x
      refine ⟨u, ?_⟩
      have := M.val_pos h
      rintro (k | ⟨k, -⟩) <;> rw [hu] at k <;> linarith
  · intro x y h
    exact ((relT_ans x y).1 ((h _ _).1 ((relT_ans x x).2 rfl))).symm

theorem minimalT : Clause.Alone .sameEnd rankT := by
  obtain ⟨three, two⟩ := facts frameT rfl fun x v v' len h => by
    rintro (k | ⟨k, -⟩)
    · exact lt_asymm h k
    · exact h.ne k.symm
  refine ⟨⟨frameT.ask ans, three, fun j hj => ?_⟩, ?_⟩
  · cases j with
    | sameEnd => exact absurd rfl hj
    | transitive =>
      rintro w v u (h | ⟨h1, h2⟩) (k | ⟨k1, k2⟩)
      · exact Or.inl (k.trans h)
      · exact Or.inl (k1.trans_lt h)
      · exact Or.inl (k.trans_eq h1)
      · exact Or.inr ⟨k1.trans h1, k2.trans h2⟩
    | start =>
      obtain ⟨u, hu⟩ := good.zero again M.start
      refine ⟨u, ?_⟩
      rintro (k | ⟨k, -⟩) <;> rw [hu, M.val_nil] at k <;> linarith
    | again =>
      intro v w Q
      refine relT_none ?_ v
      rcases run_none_or M.start (w ++ [Q, W.no Q]) with ⟨h, -⟩ | ⟨y, -, h⟩
      · exact h
      · rw [show M.val M.start (w ++ [Q, W.no Q]) = 0 from M.val_again again _ _ _] at h; exact absurd h (lt_irrefl _)
    | reverse =>
      intro w Q S h
      cases k : Run M.next M.start w with
      | none => exact relT_none (run_append_none k _) _
      | some y =>
        have hom := @frameT.hom M.start w y k
        have h' : relT y [Q] [S] := (hom _ _).1 h
        refine (hom _ _).2 ?_
        have e1 := M.split y Q; have e2 := M.split y S
        rcases h' with h' | ⟨h1, h2⟩
        · refine Or.inl ?_
          rw [M.val_one, M.val_one] at h' ⊢
          show M.p y (M.no Q) < M.p y (M.no S); linarith
        · refine Or.inr ⟨?_, ?_⟩
          · rw [M.val_one, M.val_one] at h1 ⊢
            show M.p y (M.no Q) = M.p y (M.no S); linarith
          · rw [run_one, run_one] at h2 ⊢; exact no_same h2.symm
    | addsUp =>
      refine frameT.addsUp (fun x v v' h => Or.inl h) fun x u v hu hv h => ?_
      exact h.lt_or_eq.elim Or.inl fun k => Or.inr ⟨k, hu.trans hv.symm⟩
    | asks => exact frameT.asks ans relT_ans
    | premise1 =>
      refine frameT.chain ans fun x Q hQ w => ?_
      have h : M.p x Q = 1 := le_antisymm (M.p_le_one _ _) (by
        rw [← M.val_one]; exact hQ.elim (fun k => k.le) fun k => k.1.le)
      obtain ⟨e1, e2⟩ := good.chain_all h M.start w
      exact ⟨Or.inr ⟨e1.symm, e2.symm⟩, Or.inr ⟨e1, e2⟩⟩
    | premise2 => exact two
  · rintro ⟨_, h⟩
    have := (Own.mk (h .asks) (h .premise1)).ranked ⟨h .sameEnd, h .transitive, h .start, h .again, h .reverse⟩ (h .premise2)
    have ne : ∀ {i j : Fin 3}, i ≠ j → ¬ relT M.start [ans (s i)] [ans (s j)] := fun {i j} ij => by
      rintro (k | ⟨-, k⟩)
      · rw [val_third, val_third] at k; exact lt_irrefl _ k
      · rw [next_s, next_s] at k; exact ne_s ij (Option.some.inj k).symm
    exact (Plausibility.total (R := rankT) [ans (s 0)] [ans (s 1)]).elim (ne (by decide)) (ne (by decide))

/-! ### `transitive`: ties between sequences of very different lengths -/

/-- the greater number, or possible and of a very different length -/
def relL (x : W.State) (v v' : List (Proj ℂ V)) : Prop :=
  M.val x v' ≤ M.val x v ∨ (0 < M.val x v ∧ (v.length + 2 ≤ v'.length ∨ v'.length + 2 ≤ v.length))

def rankL : Plausibility (Proj ℂ V) := ⟨W.no, W.no_no, relL M.start⟩

theorem relL_ans (x y : W.State) : relL y [ans x] [] ↔ y = x := by
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact of_one h
    · simp at h
  · rintro rfl; exact Or.inl (self_val y).ge

theorem frameL : Frame rankL M.next M.start relL := by
  refine .of_rel (fun _ _ => Iff.rfl) ?_ ?_ ?_ reach
  · intro x v y h u u'
    unfold relL
    rw [M.val_append h, M.val_append h, mul_le_mul_iff_right₀ (M.val_pos h), mul_pos_iff_of_pos_left (M.val_pos h)]
    simp only [List.length_append]
    refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
    omega
  · intro x v
    rw [← M.val_pos_iff]
    constructor
    · rintro ⟨u, hu⟩
      by_contra k
      exact hu (Or.inl ((not_lt.1 k).trans (M.val_nonneg x u)))
    · intro h
      obtain ⟨u, hu⟩ := good.zero again x
      refine ⟨u, ?_⟩
      rintro (k | ⟨k, -⟩) <;> rw [hu] at k <;> linarith
  · intro x y h
    exact ((relL_ans x y).1 ((h _ _).1 ((relL_ans x x).2 rfl))).symm

theorem minimalL : Clause.Alone .transitive rankL := by
  obtain ⟨three, two⟩ := facts frameL rfl fun x v v' len h => by
    rintro (k | ⟨-, k⟩)
    · exact not_le.2 h k
    · omega
  refine ⟨⟨frameL.ask ans, three, fun j hj => ?_⟩, ?_⟩
  · cases j with
    | sameEnd => exact fun w v Q => (le_total _ _).elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr (Or.inl h)
    | transitive => exact absurd rfl hj
    | start =>
      obtain ⟨u, hu⟩ := good.zero again M.start
      refine ⟨u, ?_⟩
      rintro (k | ⟨k, -⟩) <;> rw [hu] at k
      · rw [M.val_nil] at k; linarith
      · exact lt_irrefl _ k
    | again =>
      intro v w Q
      refine Or.inl ?_
      show M.val M.start (w ++ [Q, W.no Q]) ≤ _
      rw [show M.val M.start (w ++ [Q, W.no Q]) = 0 from M.val_again again _ _ _]
      exact M.val_nonneg _ _
    | reverse =>
      rintro w Q S (h | ⟨-, h⟩)
      · refine Or.inl ?_
        have := M.val_split M.start w Q; have := M.val_split M.start w S
        show M.val M.start (w ++ [M.no Q]) ≤ M.val M.start (w ++ [M.no S]); linarith
      · simp at h
    | addsUp => exact frameL.addsUp (fun x v v' h => Or.inl h.le) fun x u v _ _ h => Or.inl h
    | asks => exact frameL.asks ans relL_ans
    | premise1 =>
      refine frameL.chain ans fun x Q hQ w => ?_
      have h : M.p x Q = 1 := le_antisymm (M.p_le_one _ _) (by
        rw [← M.val_one]
        rcases hQ with k | ⟨-, k⟩
        · exact k
        · simp at k)
      have e := (good.chain_all h M.start w).1
      exact ⟨Or.inl e.ge, Or.inl e.le⟩
    | premise2 => exact two
  · rintro ⟨_, h⟩
    have e : M.val M.start [ans (s 0), ans (s 0)] = 1 / 3 := by
      have := M.val_append (next_s 0) [ans (s 0)]
      rw [self_val, val_third, mul_one] at this; exact this
    have h1 : relL M.start [ans (s 0), ans (s 0)] [] := Or.inr ⟨by rw [e]; norm_num, Or.inr (by simp)⟩
    have h2 : relL M.start [] [ans M.start] := Or.inl (self_val M.start).le
    rcases h .transitive _ _ _ h1 h2 with k | ⟨-, k⟩
    · rw [e, self_val] at k; norm_num at k
    · simp at k

/-! ### `start`: the empty sequence after all others -/

/-- the number, but zero for the empty sequence -/
def num : List (Proj ℂ V) → ℝ
  | [] => 0
  | Q :: v => M.val M.start (Q :: v)

theorem num_eq {v : List (Proj ℂ V)} (h : v ≠ []) : num v = M.val M.start v := by
  cases v with
  | nil => exact absurd rfl h
  | cons Q v => rfl

theorem num_app (w : List (Proj ℂ V)) (Q : Proj ℂ V) (u : List (Proj ℂ V)) : num (w ++ (Q :: u)) = M.val M.start (w ++ (Q :: u)) :=
  num_eq (by simp)

theorem num_nonneg (v : List (Proj ℂ V)) : 0 ≤ num v := by
  cases v with
  | nil => exact le_refl _
  | cons Q v => exact M.val_nonneg _ _

def rankS : Plausibility (Proj ℂ V) := ⟨W.no, W.no_no, fun w v => num v ≤ num w⟩

theorem possS {w : List (Proj ℂ V)} (h : rankS.Possible w) : w ≠ [] ∧ 0 < M.val M.start w := by
  obtain ⟨v, hv⟩ := h
  have p : 0 < num w := (num_nonneg v).trans_lt (not_le.1 hv)
  have ne : w ≠ [] := fun e => by rw [e] at p; exact lt_irrefl _ p
  exact ⟨ne, by rwa [num_eq ne] at p⟩

theorem frameS : Frame rankS M.next M.start M.rel where
  after := fun {w y} hw h v v' => by
    have ne : ∀ u, w ++ u ≠ [] := fun u k => (possS hw).1 (List.append_eq_nil_iff.1 k).1
    show num (w ++ v') ≤ num (w ++ v) ↔ _
    rw [num_eq (ne _), num_eq (ne _)]; exact M.rel_hom h v v'
  runs h := (M.val_pos_iff _ _).1 (possS h).2
  reach y := by
    obtain ⟨w, hw⟩ := reach y
    have h : Run M.next M.start (w ++ [ans y]) = some y := by rw [run_append_some hw, self_next]
    refine ⟨w ++ [ans y], ⟨[], ?_⟩, h⟩
    show ¬ num (w ++ [ans y]) ≤ 0
    rw [num_app]; exact not_le.2 (M.val_pos h)
  hom h := M.rel_hom h
  poss := M.rel_poss (good.zero again)
  inj := good.rel_inj

theorem minimalS : Clause.Alone .start rankS := by
  obtain ⟨three, two⟩ := facts frameS rfl fun x v v' len h => not_le.2 h
  refine ⟨⟨frameS.ask ans, three, fun j hj => ?_⟩, ?_⟩
  · cases j with
    | sameEnd => exact fun w v Q => le_total _ _
    | transitive => exact fun w v u h k => le_trans k h
    | start => exact absurd rfl hj
    | again =>
      intro v w Q
      show num (w ++ [Q, W.no Q]) ≤ num v
      rw [num_eq (by simp), show M.val M.start (w ++ [Q, W.no Q]) = 0 from M.val_again again _ _ _]
      exact num_nonneg v
    | reverse =>
      intro w Q S h
      have h' : num (w ++ [S]) ≤ num (w ++ [Q]) := h
      show num (w ++ [W.no Q]) ≤ num (w ++ [W.no S])
      rw [num_app, num_app] at h' ⊢
      have := M.val_split M.start w Q; have := M.val_split M.start w S
      show M.val M.start (w ++ [M.no Q]) ≤ M.val M.start (w ++ [M.no S]); linarith
    | addsUp => exact frameS.addsUp (fun x v v' h => h.le) fun x u v _ _ h => h
    | asks => exact frameS.asks ans good.rel_iff
    | premise1 =>
      refine frameS.chain ans fun x Q hQ w => ?_
      have h : M.p x Q = 1 := le_antisymm (M.p_le_one _ _) (by rw [← M.val_one]; exact hQ)
      have e := (good.chain_all h M.start w).1
      show num (w ++ [ans x]) ≤ num (w ++ [Q, ans x]) ∧ num (w ++ [Q, ans x]) ≤ num (w ++ [ans x])
      rw [num_app, num_app]; exact ⟨e.ge, e.le⟩
    | premise2 => exact two
  · rintro ⟨_, h⟩
    exact (possS (h .start)).1 rfl

/-! ### `reverse`: one state is preferred -/

/-- the greater number; among equal numbers, the sequences that lead to the state `s 0` come before the others -/
def relR (x : W.State) (v v' : List (Proj ℂ V)) : Prop :=
  M.val x v' < M.val x v ∨ (M.val x v' = M.val x v ∧ (Run M.next x v' = some (s 0) → Run M.next x v = some (s 0)))

def rankR : Plausibility (Proj ℂ V) := ⟨W.no, W.no_no, relR M.start⟩

theorem relR_ans (x y : W.State) : relR y [ans x] [] ↔ y = x := by
  constructor
  · intro h
    exact of_one (h.elim (fun k => k.le) fun k => k.1.le)
  · rintro rfl
    exact Or.inr ⟨(self_val y).symm, fun h => by rw [self_next]; exact h⟩

theorem relR_none {x : W.State} {v : List (Proj ℂ V)} (h : Run M.next x v = none) (u : List (Proj ℂ V)) : relR x u v := by
  rcases run_none_or x u with ⟨h1, h2⟩ | ⟨y, -, h2⟩
  · exact Or.inr ⟨by rw [M.val_none h, h2], fun k => by rw [h] at k; cases k⟩
  · exact Or.inl (by rw [M.val_none h]; exact h2)

theorem frameR : Frame rankR M.next M.start relR := by
  refine .of_rel (fun _ _ => Iff.rfl) ?_ ?_ ?_ reach
  · intro x v y h u u'
    unfold relR
    rw [M.val_append h, M.val_append h, run_append_some h, run_append_some h, mul_lt_mul_iff_right₀ (M.val_pos h),
      mul_right_inj' (M.val_pos h).ne']
  · intro x v
    constructor
    · rintro ⟨u, hu⟩
      cases h : Run M.next x v with
      | none => exact absurd (relR_none h u) hu
      | some y => exact ⟨y, rfl⟩
    · rintro ⟨y, h⟩
      obtain ⟨u, hu⟩ := good.zero again x
      refine ⟨u, ?_⟩
      have := M.val_pos h
      rintro (k | ⟨k, -⟩) <;> rw [hu] at k <;> linarith
  · intro x y h
    exact ((relR_ans x y).1 ((h _ _).1 ((relR_ans x x).2 rfl))).symm

theorem minimalR : Clause.Alone .reverse rankR := by
  obtain ⟨three, two⟩ := facts frameR rfl fun x v v' len h => by
    rintro (k | ⟨k, -⟩)
    · exact lt_asymm h k
    · exact h.ne k.symm
  refine ⟨⟨frameR.ask ans, three, fun j hj => ?_⟩, ?_⟩
  · cases j with
    | sameEnd =>
      intro w' v' Q
      generalize w' ++ [Q] = w
      generalize v' ++ [Q] = v
      rcases lt_trichotomy (M.val M.start w) (M.val M.start v) with h | h | h
      · exact Or.inr (Or.inl h)
      · by_cases k : Run M.next M.start w = some (s 0)
        · exact Or.inl (Or.inr ⟨h.symm, fun _ => k⟩)
        · exact Or.inr (Or.inr ⟨h, fun j => absurd j k⟩)
      · exact Or.inl (Or.inl h)
    | transitive =>
      rintro w v u (h | ⟨h1, h2⟩) (k | ⟨k1, k2⟩)
      · exact Or.inl (k.trans h)
      · exact Or.inl (k1.trans_lt h)
      · exact Or.inl (k.trans_eq h1)
      · exact Or.inr ⟨k1.trans h1, fun j => h2 (k2 j)⟩
    | start =>
      obtain ⟨u, hu⟩ := good.zero again M.start
      refine ⟨u, ?_⟩
      rintro (k | ⟨k, -⟩) <;> rw [hu, M.val_nil] at k <;> linarith
    | again =>
      intro v w Q
      refine relR_none ?_ v
      rcases run_none_or M.start (w ++ [Q, W.no Q]) with ⟨h, -⟩ | ⟨y, -, h⟩
      · exact h
      · rw [show M.val M.start (w ++ [Q, W.no Q]) = 0 from M.val_again again _ _ _] at h; exact absurd h (lt_irrefl _)
    | reverse => exact absurd rfl hj
    | addsUp =>
      refine frameR.addsUp (fun x v v' h => Or.inl h) fun x u v hu hv h => ?_
      exact h.lt_or_eq.elim Or.inl fun k => Or.inr ⟨k, fun j => by rw [hv, ← hu]; exact j⟩
    | asks => exact frameR.asks ans relR_ans
    | premise1 =>
      refine frameR.chain ans fun x Q hQ w => ?_
      have h : M.p x Q = 1 := le_antisymm (M.p_le_one _ _) (by
        rw [← M.val_one]; exact hQ.elim (fun k => k.le) fun k => k.1.le)
      obtain ⟨e1, e2⟩ := good.chain_all h M.start w
      exact ⟨Or.inr ⟨e1.symm, fun j => e2.trans j⟩, Or.inr ⟨e1, fun j => e2.symm.trans j⟩⟩
    | premise2 => exact two
  · rintro ⟨_, h⟩
    have h1 := M.split M.start (ans (s 0)); have h2 := M.split M.start (ans (s 1))
    rw [← M.val_one, val_third] at h1 h2
    -- what the no to `s 1` leaves is not `s 0`, for it does not exclude `s 2`
    have ne : Run M.next M.start [W.no (ans (s 1))] ≠ some (s 0) := by
      intro k
      have certain : (s 2).prob [W.no (ans (s 1))] = 1 := by
        have h3 := (s 2).prob_one (ans (s 1)); have h4 : (s 2).prob [ans (s 1)] = 0 := excl (by decide); linarith
      have e := (good.chain (s 2) _ certain M.start).1
      have e' := M.val_append k [ans (s 2)]
      have z : M.val (s 0) [ans (s 2)] = 0 := by rw [M.val_one]; exact excl (by decide)
      rw [z, mul_zero] at e'
      rw [show M.val M.start [W.no (ans (s 1)), ans (s 2)] = 0 from e', val_third] at e
      norm_num at e
    have k : relR M.start ([] ++ [W.no (ans (s 0))]) ([] ++ [W.no (ans (s 1))]) := by
      refine Or.inr ⟨?_, fun j => absurd j ne⟩
      show M.val M.start [M.no (ans (s 1))] = M.val M.start [M.no (ans (s 0))]
      rw [M.val_one, M.val_one]; linarith
    have k' := h .reverse [] _ _ k
    have e : ∀ Q, rankR.no (W.no Q) = Q := W.no_no
    rw [e, e, List.nil_append, List.nil_append] at k'
    rcases k' with j | ⟨-, j⟩
    · rw [val_third, val_third] at j; exact lt_irrefl _ j
    · have := j (next_s 0)
      rw [next_s] at this
      exact ne_s (by decide) (Option.some.inj this)

end ChainLaw.Plausibility.Three
