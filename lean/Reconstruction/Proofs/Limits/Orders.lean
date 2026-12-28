import Reconstruction.Limits
import Reconstruction.Proofs.Limits.Three

/-!
# Four other orders: `total`, `transitive`, `start` and `reverse`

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

/-- what the premises say of three states holds whenever the answers lead to the same states -/
theorem facts_of {A : Type} {R : Plausibility A} {next : W.State → A → Option W.State} {start : W.State}
    {rel : W.State → List A → List A → Prop} (F : Frame R next start rel) (ans' : W.State → A)
    (h1 : ∀ x y, next x (ans' y) = M.next x (ans y)) (h2 : ∀ x y, next x (R.no (ans' y)) = M.next x (W.no (ans y))) :
    Excludes (F.ask ans') (F.states (s 0)) (F.states (s 1)) ∧ Excludes (F.ask ans') (F.states (s 0)) (F.states (s 2)) ∧
      Excludes (F.ask ans') (F.states (s 1)) (F.states (s 2)) ∧
      OrderMatters (F.ask ans') (F.states (s 0)) (F.states (s 1)) (F.states (q 0)) (F.states (q 1)) (F.states (q 2)) ∧
      Exchanges (F.ask ans') (F.states (s 0)) (F.states (s 1)) (F.states (q 0)) (F.states (q 1)) (F.states (q 2)) := by
  have ex : ∀ {i j : Fin 3}, i ≠ j → Excludes (F.ask ans') (F.states (s i)) (F.states (s j)) := fun {i j} h => by
    refine (F.excludes_iff ans' _ _).2 ?_
    rintro ⟨y, hy⟩
    have : M.next (s i) (ans (s j)) = none := (M.none_iff _ _).2 (excl h)
    rw [h1, this] at hy; cases hy
  have e : F.Nay ans' = (Base.frame one).Nay ans := by funext x y; exact h2 x y
  have e' : F.Yes ans' = (Base.frame one).Yes ans := by
    funext x y; show (∃ s, next x (ans' y) = some s) = (∃ s, M.next x (ans y) = some s); rw [h1]
  refine ⟨ex (by decide), ex (by decide), ex (by decide), F.order_of ans' ?_, F.exchange_of ans' ?_⟩
  · rw [e, e']; exact Base.order one two.1
  · rw [e, e']; exact Base.exchange one two.2

theorem facts {R : Plausibility (Proj ℂ V)} {rel : W.State → List (Proj ℂ V) → List (Proj ℂ V) → Prop} (F : Frame R M.next M.start rel)
    (hno : R.no = W.no) :
    Excludes (F.ask ans) (F.states (s 0)) (F.states (s 1)) ∧ Excludes (F.ask ans) (F.states (s 0)) (F.states (s 2)) ∧
      Excludes (F.ask ans) (F.states (s 1)) (F.states (s 2)) ∧
      OrderMatters (F.ask ans) (F.states (s 0)) (F.states (s 1)) (F.states (q 0)) (F.states (q 1)) (F.states (q 2)) ∧
      Exchanges (F.ask ans) (F.states (s 0)) (F.states (s 1)) (F.states (q 0)) (F.states (q 1)) (F.states (q 2)) :=
  facts_of F ans (fun _ _ => rfl) fun x y => by rw [hno]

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

/-! ### `total`: ties only between sequences that lead to the same state -/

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

theorem minimalT : ∃ (A : Type) (R : Plausibility A),
    (∃ (ans : R.State → A) (a b c x y z : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
      ∀ j : Clause, j ≠ .total → j.Holds R ans a b x y z) ∧
    ¬ ∃ (ans : R.State → A) (a b x y z : R.State), ∀ j : Clause, j.Holds R ans a b x y z := by
  obtain ⟨ab, ac, bc, om, rt⟩ := facts frameT rfl
  refine ⟨_, rankT, ⟨frameT.ask ans, _, _, _, frameT.states (q 0), frameT.states (q 1), frameT.states (q 2), ab, ac, bc, fun j hj => ?_⟩, ?_⟩
  · cases j with
    | total => exact absurd rfl hj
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
      intro v w Q u
      refine relT_none ?_ v
      rcases run_none_or M.start (w ++ [Q, W.no Q] ++ u) with ⟨h, -⟩ | ⟨y, -, h⟩
      · exact h
      · rw [show M.val M.start (w ++ [Q, W.no Q] ++ u) = 0 from M.val_again again _ _ _ _] at h; exact absurd h (lt_irrefl _)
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
    | chain =>
      refine frameT.chain ans fun x Q hQ w => ?_
      have h : M.p x Q = 1 := le_antisymm (M.p_le_one _ _) (by
        rw [← M.val_one]; exact hQ.elim (fun k => k.le) fun k => k.1.le)
      obtain ⟨e1, e2⟩ := good.chain_all h M.start w
      exact ⟨Or.inr ⟨e1.symm, e2.symm⟩, Or.inr ⟨e1, e2⟩⟩
    | orderMatters => exact om
    | exchanges => exact rt
  · rintro ⟨_, _, _, _, _, _, h⟩
    have ne : ∀ {i j : Fin 3}, i ≠ j → ¬ relT M.start [ans (s i)] [ans (s j)] := fun {i j} ij => by
      rintro (k | ⟨-, k⟩)
      · rw [val_third, val_third] at k; exact lt_irrefl _ k
      · rw [next_s, next_s] at k; exact ne_s ij (Option.some.inj k).symm
    exact (h .total [ans (s 0)] [ans (s 1)]).elim (ne (by decide)) (ne (by decide))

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

theorem minimalL : ∃ (A : Type) (R : Plausibility A),
    (∃ (ans : R.State → A) (a b c x y z : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
      ∀ j : Clause, j ≠ .transitive → j.Holds R ans a b x y z) ∧
    ¬ ∃ (ans : R.State → A) (a b x y z : R.State), ∀ j : Clause, j.Holds R ans a b x y z := by
  obtain ⟨ab, ac, bc, om, rt⟩ := facts frameL rfl
  refine ⟨_, rankL, ⟨frameL.ask ans, _, _, _, frameL.states (q 0), frameL.states (q 1), frameL.states (q 2), ab, ac, bc, fun j hj => ?_⟩, ?_⟩
  · cases j with
    | total => exact fun w v => (le_total _ _).elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr (Or.inl h)
    | transitive => exact absurd rfl hj
    | start =>
      obtain ⟨u, hu⟩ := good.zero again M.start
      refine ⟨u, ?_⟩
      rintro (k | ⟨k, -⟩) <;> rw [hu] at k
      · rw [M.val_nil] at k; linarith
      · exact lt_irrefl _ k
    | again =>
      intro v w Q u
      refine Or.inl ?_
      show M.val M.start (w ++ [Q, W.no Q] ++ u) ≤ _
      rw [show M.val M.start (w ++ [Q, W.no Q] ++ u) = 0 from M.val_again again _ _ _ _]
      exact M.val_nonneg _ _
    | reverse =>
      rintro w Q S (h | ⟨-, h⟩)
      · refine Or.inl ?_
        have := M.val_split M.start w Q; have := M.val_split M.start w S
        show M.val M.start (w ++ [M.no Q]) ≤ M.val M.start (w ++ [M.no S]); linarith
      · simp at h
    | addsUp => exact frameL.addsUp (fun x v v' h => Or.inl h.le) fun x u v _ _ h => Or.inl h
    | asks => exact frameL.asks ans relL_ans
    | chain =>
      refine frameL.chain ans fun x Q hQ w => ?_
      have h : M.p x Q = 1 := le_antisymm (M.p_le_one _ _) (by
        rw [← M.val_one]
        rcases hQ with k | ⟨-, k⟩
        · exact k
        · simp at k)
      have e := (good.chain_all h M.start w).1
      exact ⟨Or.inl e.ge, Or.inl e.le⟩
    | orderMatters => exact om
    | exchanges => exact rt
  · rintro ⟨_, _, _, _, _, _, h⟩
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

theorem minimalS : ∃ (A : Type) (R : Plausibility A),
    (∃ (ans : R.State → A) (a b c x y z : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
      ∀ j : Clause, j ≠ .start → j.Holds R ans a b x y z) ∧
    ¬ ∃ (ans : R.State → A) (a b x y z : R.State), ∀ j : Clause, j.Holds R ans a b x y z := by
  obtain ⟨ab, ac, bc, om, rt⟩ := facts frameS rfl
  refine ⟨_, rankS, ⟨frameS.ask ans, _, _, _, frameS.states (q 0), frameS.states (q 1), frameS.states (q 2), ab, ac, bc, fun j hj => ?_⟩, ?_⟩
  · cases j with
    | total => exact fun w v => le_total _ _
    | transitive => exact fun w v u h k => le_trans k h
    | start => exact absurd rfl hj
    | again =>
      intro v w Q u
      show num (w ++ [Q, W.no Q] ++ u) ≤ num v
      rw [num_eq (by simp), show M.val M.start (w ++ [Q, W.no Q] ++ u) = 0 from M.val_again again _ _ _ _]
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
    | chain =>
      refine frameS.chain ans fun x Q hQ w => ?_
      have h : M.p x Q = 1 := le_antisymm (M.p_le_one _ _) (by rw [← M.val_one]; exact hQ)
      have e := (good.chain_all h M.start w).1
      show num (w ++ [ans x]) ≤ num (w ++ [Q, ans x]) ∧ num (w ++ [Q, ans x]) ≤ num (w ++ [ans x])
      rw [num_app, num_app]; exact ⟨e.ge, e.le⟩
    | orderMatters => exact om
    | exchanges => exact rt
  · rintro ⟨_, _, _, _, _, _, h⟩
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

theorem minimalR : ∃ (A : Type) (R : Plausibility A),
    (∃ (ans : R.State → A) (a b c x y z : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
      ∀ j : Clause, j ≠ .reverse → j.Holds R ans a b x y z) ∧
    ¬ ∃ (ans : R.State → A) (a b x y z : R.State), ∀ j : Clause, j.Holds R ans a b x y z := by
  obtain ⟨ab, ac, bc, om, rt⟩ := facts frameR rfl
  refine ⟨_, rankR, ⟨frameR.ask ans, _, _, _, frameR.states (q 0), frameR.states (q 1), frameR.states (q 2), ab, ac, bc, fun j hj => ?_⟩, ?_⟩
  · cases j with
    | total =>
      intro w v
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
      intro v w Q u
      refine relR_none ?_ v
      rcases run_none_or M.start (w ++ [Q, W.no Q] ++ u) with ⟨h, -⟩ | ⟨y, -, h⟩
      · exact h
      · rw [show M.val M.start (w ++ [Q, W.no Q] ++ u) = 0 from M.val_again again _ _ _ _] at h; exact absurd h (lt_irrefl _)
    | reverse => exact absurd rfl hj
    | addsUp =>
      refine frameR.addsUp (fun x v v' h => Or.inl h) fun x u v hu hv h => ?_
      exact h.lt_or_eq.elim Or.inl fun k => Or.inr ⟨k, fun j => by rw [hv, ← hu]; exact j⟩
    | asks => exact frameR.asks ans relR_ans
    | chain =>
      refine frameR.chain ans fun x Q hQ w => ?_
      have h : M.p x Q = 1 := le_antisymm (M.p_le_one _ _) (by
        rw [← M.val_one]; exact hQ.elim (fun k => k.le) fun k => k.1.le)
      obtain ⟨e1, e2⟩ := good.chain_all h M.start w
      exact ⟨Or.inr ⟨e1.symm, fun j => e2.trans j⟩, Or.inr ⟨e1, fun j => e2.symm.trans j⟩⟩
    | orderMatters => exact om
    | exchanges => exact rt
  · rintro ⟨_, _, _, _, _, _, h⟩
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
