import Mathlib.Analysis.SpecialFunctions.Exp
import Reconstruction.Limits
import Reconstruction.Proofs.Exclusive

/-!
# Rankings by numbers in which something impossible becomes possible again

A table has a number for every answer and for every no in every state, and says what a no leaves.  Unlike a `Machine`
(`Reconstruction/Proofs/Limits/Numbers.lean`) it also says what follows the no of a state to itself.  This no is impossible, but what
comes after it need not be.  The numbers of an answer and of its no do not add up to one: one order is the reverse of the other, no
more.  Such a table gives a ranking for which all clauses hold except the two about round trips (`Table.rank`).

To find a table, one gives heights to its rows (`Moves`).  A no moves a row down, and costs the difference in height.  For the two
clauses about round trips one needs a few rows more (`Moves.Arm`).

`Reconstruction/Proofs/Limits/OneWay.lean` has rows of this kind.
-/

set_option autoImplicit false

namespace ChainLaw.Plausibility.OneWay

open Classical

/-- **A table of numbers**: in the state `x` the answer `y` has the number `p x y`, and its no has the number `q x y`. -/
structure Table (X : Type*) where
  p : X → X → ℝ
  q : X → X → ℝ
  p_nonneg : ∀ x y, 0 ≤ p x y
  p_le : ∀ x y, p x y ≤ 1
  q_nonneg : ∀ x y, 0 ≤ q x y
  /-- the answer `y` is certain in the state `y` and in no other -/
  own : ∀ x, p x x = 1
  one : ∀ x y, p x y = 1 → x = y
  /-- its no is impossible there, and certain only where the answer is impossible -/
  q_own : ∀ x, q x x = 0
  q_one : ∀ x y, 1 ≤ q x y → p x y = 0
  /-- in every state the order of the noes is the reverse of the order of the answers -/
  rev_pp : ∀ x y u, p x u ≤ p x y → q x y ≤ q x u
  rev_pq : ∀ x y u, q x u ≤ p x y → q x y ≤ p x u
  rev_qp : ∀ x y u, p x u ≤ q x y → p x y ≤ q x u
  rev_qq : ∀ x y u, q x u ≤ q x y → p x y ≤ p x u
  /-- `N y x` is what the no to `y` leaves of another state `x`; it excludes `y`, and the chain law holds -/
  N : X → X → X
  N_excl : ∀ x y, x ≠ y → p (N y x) y = 0
  N_law : ∀ x y, x ≠ y → ∀ u, p u y = 0 → p x u = q x y * p (N y x) u
  /-- what would follow the impossible no of a state to itself -/
  g : X → X
  c : X → ℝ
  c_nonneg : ∀ x, 0 ≤ c x
  g_excl : ∀ x, c x * p (g x) x = 0
  g_law : ∀ x u, p u x = 0 → p x u = c x * p (g x) u

variable {X : Type*} (T : Table X)

namespace Table

/-- the number of a sequence of answers, from the state `x` on; `(y, true)` is the answer `y`, `(y, false)` its no -/
noncomputable def val : X → List (X × Bool) → ℝ
  | _, [] => 1
  | x, (y, true) :: l => T.p x y * val y l
  | x, [(y, false)] => T.q x y
  | x, (y, false) :: a :: l => if y = x then T.c x * val (T.g x) (a :: l) else T.q x y * val (T.N y x) (a :: l)

@[simp] theorem val_nil (x : X) : T.val x [] = 1 := by simp [val]
@[simp] theorem val_yes (x y : X) (l : List (X × Bool)) : T.val x ((y, true) :: l) = T.p x y * T.val y l := by simp [val]
@[simp] theorem val_no1 (x y : X) : T.val x [(y, false)] = T.q x y := by simp [val]

theorem val_self (x : X) {l : List (X × Bool)} (h : l ≠ []) : T.val x ((x, false) :: l) = T.c x * T.val (T.g x) l := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [val]

theorem val_no {x y : X} (n : x ≠ y) (l : List (X × Bool)) : T.val x ((y, false) :: l) = T.q x y * T.val (T.N y x) l := by
  rcases l with _ | ⟨a, l⟩
  · simp
  · simp [val, Ne.symm n]

theorem val_nonneg (l : List (X × Bool)) : ∀ x, 0 ≤ T.val x l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rintro x; obtain ⟨y, b⟩ := a
    cases b
    · by_cases e : x = y
      · subst e
        rcases eq_or_ne l [] with rfl | h
        · simp [T.q_own]
        · rw [T.val_self x h]; exact mul_nonneg (T.c_nonneg _) (ih _)
      · rw [T.val_no e]; exact mul_nonneg (T.q_nonneg x y) (ih _)
    · rw [val_yes]; exact mul_nonneg (T.p_nonneg _ _) (ih _)

/-- after any sequence things go on as from some state, up to a factor -/
theorem after (w : List (X × Bool)) : ∀ x, ∃ (k : ℝ) (x' : X), 0 ≤ k ∧ ∀ v, v ≠ [] → T.val x (w ++ v) = k * T.val x' v := by
  induction w with
  | nil => intro x; exact ⟨1, x, zero_le_one, fun v _ => by simp⟩
  | cons a w ih =>
    intro x; obtain ⟨y, b⟩ := a
    cases b
    · by_cases e : x = y
      · subst e
        obtain ⟨k, x', hk, f⟩ := ih (T.g x)
        refine ⟨T.c x * k, x', mul_nonneg (T.c_nonneg _) hk, fun v hv => ?_⟩
        rw [List.cons_append, T.val_self x (by simp [hv]), f v hv, mul_assoc]
      · obtain ⟨k, x', hk, f⟩ := ih (T.N y x)
        refine ⟨T.q x y * k, x', mul_nonneg (T.q_nonneg x y) hk, fun v hv => ?_⟩
        rw [List.cons_append, T.val_no e, f v hv, mul_assoc]
    · obtain ⟨k, x', hk, f⟩ := ih y
      refine ⟨T.p x y * k, x', mul_nonneg (T.p_nonneg _ _) hk, fun v hv => ?_⟩
      rw [List.cons_append, val_yes, f v hv, mul_assoc]

/-- a possible sequence leaves a state -/
theorem leaves (w : List (X × Bool)) : ∀ x, 0 < T.val x w → ∃ x', ∀ v, T.val x (w ++ v) = T.val x w * T.val x' v := by
  induction w with
  | nil => intro x _; exact ⟨x, fun v => by simp⟩
  | cons a w ih =>
    intro x h; obtain ⟨y, b⟩ := a
    cases b
    · by_cases e : x = y
      · subst e
        rcases eq_or_ne w [] with rfl | hw
        · simp [T.q_own] at h
        · rw [T.val_self x hw] at h
          obtain ⟨x', f⟩ := ih (T.g x) (pos_of_mul_pos_right h (T.c_nonneg _))
          exact ⟨x', fun v => by rw [List.cons_append, T.val_self x (by simp [hw]), T.val_self x hw, f v, mul_assoc]⟩
      · rw [T.val_no e] at h
        obtain ⟨x', f⟩ := ih (T.N y x) (pos_of_mul_pos_right h (T.q_nonneg x y))
        exact ⟨x', fun v => by rw [List.cons_append, T.val_no e, T.val_no e, f v, mul_assoc]⟩
    · rw [val_yes] at h
      obtain ⟨x', f⟩ := ih y (pos_of_mul_pos_right h (T.p_nonneg _ _))
      exact ⟨x', fun v => by rw [List.cons_append, val_yes, val_yes, f v, mul_assoc]⟩

/-- the ranking, from the state `s` on -/
noncomputable def rank (s : X) : Plausibility (X × Bool) where
  no := fun a => (a.1, !a.2)
  no_no := fun a => by simp
  ge := fun w v => T.val s v ≤ T.val s w

variable {T} {s : X}

theorem no_order (x : X) (Q S : X × Bool) (h : T.val x [S] ≤ T.val x [Q]) : T.val x [(T.rank s).no Q] ≤ T.val x [(T.rank s).no S] := by
  obtain ⟨y, a⟩ := Q; obtain ⟨u, b⟩ := S
  cases a <;> cases b <;> simp only [rank, Bool.not_true, Bool.not_false, val_yes, val_no1, val_nil, mul_one] at h ⊢
  exacts [T.rev_qq _ _ _ h, T.rev_qp _ _ _ h, T.rev_pq _ _ _ h, T.rev_pp _ _ _ h]

theorem poss {w : List (X × Bool)} : (T.rank s).Possible w ↔ 0 < T.val s w := by
  constructor
  · rintro ⟨v, hv⟩; exact lt_of_le_of_lt (T.val_nonneg v s) (not_le.1 hv)
  · intro h; exact ⟨[(s, true), (s, false)], by simpa [rank, T.q_own] using h⟩

/-- the entry of the table that belongs to a state -/
theorem ex_key (x : (T.rank s).State) : ∃ k : X, ∀ v u, x.1 v u ↔ T.val k u ≤ T.val k v := by
  obtain ⟨r, w, hw, e⟩ := x
  have h := poss.1 hw
  obtain ⟨k, f⟩ := T.leaves w s h
  refine ⟨k, fun v u => (e v u).trans ?_⟩
  show T.val s (w ++ u) ≤ T.val s (w ++ v) ↔ _
  rw [f, f]; exact mul_le_mul_iff_right₀ h

noncomputable def key (x : (T.rank s).State) : X := (ex_key x).choose
theorem key_spec (x : (T.rank s).State) (v u : List (X × Bool)) : x.1 v u ↔ T.val (key x) u ≤ T.val (key x) v := (ex_key x).choose_spec v u

theorem key_inj {x y : (T.rank s).State} (e : key x = key y) : x = y :=
  Subtype.ext (funext fun v => funext fun u => propext (by rw [key_spec, key_spec, e]))

noncomputable def ask (x : (T.rank s).State) : X × Bool := (key x, true)

theorem certain {x : (T.rank s).State} {Q : X × Bool} : x.Certain Q ↔ 1 ≤ T.val (key x) [Q] := by
  unfold State.Certain; rw [key_spec, val_nil]

theorem asks : Asks (ask (T := T) (s := s)) := by
  intro x y
  rw [certain, ask, val_yes, val_nil, mul_one]
  exact ⟨fun h => key_inj (T.one _ _ (le_antisymm (T.p_le _ _) h)), fun e => by rw [e, T.own]⟩

theorem chain : Chain (ask (T := T) (s := s)) := by
  intro x Q hQ w
  obtain ⟨k, x', _, f⟩ := T.after w s
  have : T.val x' [Q, ask x] = T.val x' [ask x] := by
    rw [certain] at hQ
    obtain ⟨y, b⟩ := Q
    cases b
    · rw [val_no1] at hQ
      have z : T.p (key x) y = 0 := T.q_one _ _ hQ
      by_cases e : x' = y
      · subst e; rw [T.val_self x' (by simp)]; simp [ask, T.g_law x' _ z]
      · rw [T.val_no e]; simp [ask, T.N_law x' y e _ z]
    · rw [val_yes, val_nil, mul_one] at hQ
      have := T.one _ _ (le_antisymm (T.p_le _ _) hQ)
      subst this; simp [ask, T.own]
  constructor <;> (show T.val s _ ≤ T.val s _; rw [f _ (by simp), f _ (by simp), this])

theorem reverse : (T.rank s).Reverse := by
  intro w Q S h
  obtain ⟨k, x', hk, f⟩ := T.after w s
  change T.val s _ ≤ T.val s _ at h ⊢
  rw [f _ (by simp), f _ (by simp)] at h ⊢
  rcases hk.eq_or_lt with rfl | k0
  · simp
  · exact mul_le_mul_of_nonneg_left (no_order x' Q S (le_of_mul_le_mul_left h k0)) hk

theorem pair (v w : List (X × Bool)) (Q : X × Bool) : (T.rank s).ge v (w ++ [Q, (T.rank s).no Q]) := by
  obtain ⟨k, x', _, f⟩ := T.after w s
  have : T.val x' [Q, (T.rank s).no Q] = 0 := by
    obtain ⟨y, b⟩ := Q
    cases b
    · by_cases e : x' = y
      · subst e; rw [T.val_self x' (by simp)]; simpa [rank] using T.g_excl x'
      · rw [T.val_no e]; simp [rank, T.N_excl x' y e]
    · simp [rank, T.q_own]
  show T.val s _ ≤ T.val s _
  rw [f _ (by simp), this, mul_zero]; exact T.val_nonneg _ _

theorem trip {x : (T.rank s).State} {u : List (X × Bool)} (h : Leads x u x) :
    0 < T.val (key x) u ∧ ∀ v, T.val (key x) (u ++ v) = T.val (key x) u * T.val (key x) v := by
  obtain ⟨⟨r, hr⟩, e⟩ := h
  have pos : 0 < T.val (key x) u := by rw [key_spec, not_le] at hr; exact lt_of_le_of_lt (T.val_nonneg _ _) hr
  obtain ⟨k, f⟩ := T.leaves u (key x) pos
  have : k = key x := by
    have a := (e [(key x, true)] []).1 ((key_spec x _ _).2 (by simp [T.own]))
    rw [key_spec, f, f, mul_le_mul_iff_right₀ pos] at a
    exact T.one _ _ (le_antisymm (T.p_le _ _) (by simpa using a))
  subst this; exact ⟨pos, f⟩

theorem trips {x : (T.rank s).State} {u : List (X × Bool)} (h : Leads x u x) (t : List (X × Bool)) :
    ∀ n, T.val (key x) (times n u ++ t) = T.val (key x) u ^ n * T.val (key x) t := by
  intro n
  induction n with
  | zero => simp [times]
  | succ n ih => rw [times, List.append_assoc, (trip h).2, ih, pow_succ]; ring

theorem addsUp : (T.rank s).AddsUp := by
  intro x u v t hu hv n ht
  rw [key_spec, not_le] at n
  have a := (trip hu).1; have b := (trip hv).1
  have c : 0 < T.val (key x) t := by obtain ⟨r, hr⟩ := ht; rw [key_spec, not_le] at hr; exact lt_of_le_of_lt (T.val_nonneg _ _) hr
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one c ((div_lt_one a).2 n)
  refine ⟨m, (key_spec x _ _).2 ?_⟩
  have := trips hv [] m
  rw [List.append_nil, val_nil, mul_one] at this
  rw [this, trips hu]
  rw [div_pow, div_lt_iff₀ (pow_pos a m)] at hm
  linarith [mul_comm (T.val (key x) t) (T.val (key x) u ^ m)]

end Table

/-! ### Rows with heights, and noes that go down -/

/-- **Rows and moves.**  Every row `p` has a height `H p`.  The no to `t` moves `p` to `n t p` and costs the difference in height.  The yes
    to `t` costs `H p - lam t p`, unless the no leaves `p` as it is: then the yes is impossible. -/
structure Moves (X : Type*) where
  H : X → ℝ
  n : X → X → X
  lam : X → X → ℝ
  ne : ∀ t, n t t ≠ t
  idem : ∀ t p, n t (n t p) = n t p
  down : ∀ t p, n t p ≠ p → H (n t p) < H p
  self : ∀ t, lam t t = H t
  lt : ∀ t p, p ≠ t → n t p ≠ p → lam t p < H p
  /-- the order of the noes is the reverse of the order of the answers -/
  rev : ∀ p t u, p ≠ t → p ≠ u → n t p ≠ p → n u p ≠ p → (lam u p ≤ lam t p ↔ H (n t p) ≤ H (n u p)) ∧
    (H (n u p) ≤ lam t p ↔ H (n t p) ≤ lam u p) ∧ (lam u p ≤ H (n t p) ↔ lam t p ≤ H (n u p))
  /-- the chain law -/
  keep : ∀ s t p, n t s = s → (n s (n t p) = n t p ↔ n s p = p)
  law : ∀ s t p, n t s = s → lam s (n t p) = lam s p

namespace Moves

variable (h : Moves X)

/-- the number of the yes to `t` in the row `p` -/
noncomputable def yes (p t : X) : ℝ := if h.n t p = p then 0 else Real.exp (-(h.H p - h.lam t p))
/-- the number of the no to `t` in the row `p` -/
noncomputable def noN (p t : X) : ℝ := if p = t then 0 else Real.exp (-(h.H p - h.H (h.n t p)))

theorem yes_self (p : X) : h.yes p p = 1 := by simp [yes, h.ne p, h.self p]
theorem yes_fix {p t : X} (e : h.n t p = p) : h.yes p t = 0 := if_pos e
theorem yes_open {p t : X} (e : h.n t p ≠ p) : h.yes p t = Real.exp (-(h.H p - h.lam t p)) := if_neg e
theorem yes_nonneg (p t : X) : 0 ≤ h.yes p t := by unfold yes; split_ifs <;> positivity
theorem yes_lt {p t : X} (a : p ≠ t) : h.yes p t < 1 := by
  by_cases e : h.n t p = p
  · rw [h.yes_fix e]; exact one_pos
  · rw [h.yes_open e, Real.exp_lt_one_iff]; linarith [h.lt t p a e]
theorem yes_zero {p t : X} : h.yes p t = 0 ↔ h.n t p = p :=
  ⟨fun z => by by_contra e; rw [h.yes_open e] at z; exact (Real.exp_pos _).ne' z, h.yes_fix⟩

theorem no_self (p : X) : h.noN p p = 0 := if_pos rfl
theorem no_ne {p t : X} (a : p ≠ t) : h.noN p t = Real.exp (-(h.H p - h.H (h.n t p))) := if_neg a
theorem no_fix {p t : X} (e : h.n t p = p) : h.noN p t = 1 := by
  have a : p ≠ t := by rintro rfl; exact h.ne p e
  rw [h.no_ne a, e, sub_self, neg_zero, Real.exp_zero]
theorem no_open {p t : X} (e : h.n t p ≠ p) : h.noN p t < 1 := by
  by_cases a : p = t
  · subst a; rw [h.no_self]; exact one_pos
  · rw [h.no_ne a, Real.exp_lt_one_iff]; linarith [h.down t p e]
theorem no_nonneg (p t : X) : 0 ≤ h.noN p t := by unfold noN; split_ifs <;> positivity
theorem no_pos {p t : X} (a : p ≠ t) : 0 < h.noN p t := by rw [h.no_ne a]; exact Real.exp_pos _
theorem no_le (p t : X) : h.noN p t ≤ 1 := by
  by_cases e : h.n t p = p
  · exact (h.no_fix e).le
  · exact (h.no_open e).le

theorem rev1 (x y u : X) : (h.yes x u ≤ h.yes x y ↔ h.noN x y ≤ h.noN x u) ∧ (h.noN x u ≤ h.yes x y ↔ h.noN x y ≤ h.yes x u) ∧
    (h.yes x u ≤ h.noN x y → h.yes x y ≤ h.noN x u) := by
  have yp : ∀ {t}, h.n t x ≠ x → 0 < h.yes x t := fun e => by rw [h.yes_open e]; exact Real.exp_pos _
  by_cases a : x = y
  · subst a
    rw [h.yes_self, h.no_self]
    refine ⟨iff_of_true ?_ (h.no_nonneg _ _), iff_of_true (h.no_le _ _) (h.yes_nonneg _ _), fun e => ?_⟩
    · by_cases b : x = u
      · subst b; rw [h.yes_self]
      · exact (h.yes_lt b).le
    · rw [h.no_fix (h.yes_zero.1 (le_antisymm e (h.yes_nonneg _ _)))]
  by_cases b : x = u
  · subst b
    rw [h.yes_self, h.no_self]
    refine ⟨iff_of_false (not_le.2 (h.yes_lt a)) (not_le.2 (h.no_pos a)), iff_of_true (h.yes_nonneg _ _) (h.no_le _ _), fun e => ?_⟩
    have f : h.n y x = x := by by_contra n; linarith [h.no_open n]
    rw [h.yes_fix f]
  by_cases fy : h.n y x = x
  · rw [h.yes_fix fy, h.no_fix fy]
    refine ⟨?_, ?_, fun _ => h.no_nonneg _ _⟩
    · by_cases fu : h.n u x = x
      · rw [h.yes_fix fu, h.no_fix fu]; exact iff_of_true le_rfl le_rfl
      · exact iff_of_false (not_le.2 (yp fu)) (not_le.2 (h.no_open fu))
    · exact iff_of_false (not_le.2 (h.no_pos b)) (not_le.2 (h.yes_lt b))
  · by_cases fu : h.n u x = x
    · rw [h.yes_fix fu, h.no_fix fu]
      exact ⟨iff_of_true (h.yes_nonneg _ _) (h.no_le _ _), iff_of_false (not_le.2 (h.yes_lt a)) (not_le.2 (h.no_pos a)), fun _ => (h.yes_lt a).le⟩
    · obtain ⟨r1, r2, r3⟩ := h.rev x y u a b fy fu
      rw [h.yes_open fy, h.yes_open fu, h.no_ne a, h.no_ne b]
      simp only [Real.exp_le_exp, neg_le_neg_iff, sub_le_sub_iff_left]
      exact ⟨r1, r2, r3.1⟩

theorem chain {s t : X} (e : h.n t s = s) (p : X) : h.yes p s = Real.exp (-(h.H p - h.H (h.n t p))) * h.yes (h.n t p) s := by
  by_cases f : h.n s p = p
  · rw [h.yes_fix f, h.yes_fix ((h.keep s t p e).2 f), mul_zero]
  · rw [h.yes_open f, h.yes_open fun a => f ((h.keep s t p e).1 a), ← Real.exp_add, h.law s t p e]; ring_nf

/-- rows and moves are a table -/
noncomputable def table : Table X where
  p := h.yes
  q := h.noN
  p_nonneg := h.yes_nonneg
  p_le := fun x y => by
    by_cases a : x = y
    · subst a; rw [h.yes_self]
    · exact (h.yes_lt a).le
  q_nonneg := h.no_nonneg
  own := h.yes_self
  one := fun x y e => by by_contra a; exact (h.yes_lt a).ne e
  q_own := h.no_self
  q_one := fun x y e => by rw [h.yes_zero]; by_contra n; linarith [h.no_open n]
  rev_pp := fun x y u => (h.rev1 x y u).1.1
  rev_pq := fun x y u => (h.rev1 x y u).2.1.1
  rev_qp := fun x y u => (h.rev1 x y u).2.2
  rev_qq := fun x y u => (h.rev1 x u y).1.2
  N := h.n
  N_excl := fun x y _ => h.yes_fix (h.idem y x)
  N_law := fun x y a u e => by rw [h.no_ne a]; exact h.chain (h.yes_zero.1 e) x
  g := fun x => h.n x x
  c := fun x => Real.exp (-(h.H x - h.H (h.n x x)))
  c_nonneg := fun x => (Real.exp_pos _).le
  g_excl := fun x => by rw [h.yes_fix (h.idem x x), mul_zero]
  g_law := fun x u e => h.chain (h.yes_zero.1 e) x

/-- the row that a sequence of noes leaves -/
def go : X → List X → X
  | r, [] => r
  | r, t :: l => go (h.n t r) l

theorem go_append (l l' : List X) : ∀ r, h.go r (l ++ l') = h.go (h.go r l) l' := by
  induction l with
  | nil => intro r; rfl
  | cons t l ih => intro r; exact ih _

/-- noes that never meet their own row -/
def Free : X → List X → Prop
  | _, [] => True
  | r, t :: l => r ≠ t ∧ Free (h.n t r) l

def noList (l : List X) : List (X × Bool) := l.map fun t => (t, false)

theorem walk (l : List X) : ∀ r, h.Free r l → ∃ k : ℝ, 0 < k ∧ ∀ v, h.table.val r (noList l ++ v) = k * h.table.val (h.go r l) v := by
  induction l with
  | nil => intro r _; exact ⟨1, one_pos, fun v => by simp [noList, go]⟩
  | cons t l ih =>
    rintro r ⟨a, f⟩
    obtain ⟨k, hk, e⟩ := ih _ f
    refine ⟨Real.exp (-(h.H r - h.H (h.n t r))) * k, mul_pos (Real.exp_pos _) hk, fun v => ?_⟩
    show h.table.val r ((t, false) :: (noList l ++ v)) = _
    rw [Table.val_no _ a, mul_assoc]
    have q : h.table.q r t = Real.exp (-(h.H r - h.H (h.n t r))) := h.no_ne a
    rw [q]; exact congrArg _ (e v)

/-! ### The two clauses about round trips -/

/-- the row `r` excludes every row that excludes `a` and `b` -/
def Bt (a b r : X) : Prop := ∀ u, h.n a u = u → h.n b u = u → h.n u r = r

/-- what the two clauses about round trips need: a few rows `S` around `x`, closed under all noes that matter, and among them a row `e`
    where the noes to `y`, `z`, `b` always end -/
structure Arm (a b x y z : X) where
  y_bt : h.Bt a b y
  z_bt : h.Bt a b z
  free : h.Free a [y, z, b]
  free' : h.Free a [z, y, b]
  S : Set X
  x_mem : x ∈ S
  closed : ∀ r ∈ S, ∀ u, h.Bt a b u ∨ u = b → r ≠ u ∧ h.n u r ∈ S
  e : X
  e_mem : e ∈ S
  e_fix : ∀ u, h.Bt a b u ∨ u = b → h.n u e = e
  to_e : ∀ r ∈ S, h.go r [y, z, b] = e
  other : h.go x [z, y, b] ≠ e

variable {h} {o : X}

theorem val_pos {x : (h.table.rank o).State} {v : List (X × Bool)} : x.Possible v ↔ 0 < h.table.val (Table.key x) v := by
  constructor
  · rintro ⟨u, hu⟩; rw [Table.key_spec, not_le] at hu; exact lt_of_le_of_lt (h.table.val_nonneg _ _) hu
  · intro p; refine ⟨[(Table.key x, true), (Table.key x, false)], ?_⟩
    rw [Table.key_spec, not_le]; simpa [h.table.q_own] using p

theorem excludes {x y : (h.table.rank o).State} : Excludes Table.ask x y ↔ h.n (Table.key y) (Table.key x) = Table.key x := by
  unfold Excludes
  rw [val_pos, Table.ask, Table.val_yes, Table.val_nil, mul_one, not_lt, ← h.yes_zero]
  exact ⟨fun e => le_antisymm e (h.yes_nonneg _ _), fun e => e.le⟩

/-- every row is a state if it can be reached from the start -/
theorem ex_state (reach : ∀ r, h.n r o ≠ o) (r : X) : ∃ x : (h.table.rank o).State, Table.key x = r := by
  have v : ∀ u, h.table.val o ([(r, true)] ++ u) = h.yes o r * h.table.val r u := fun u => by
    rw [List.singleton_append, Table.val_yes]; rfl
  have rp : 0 < h.yes o r := by rw [h.yes_open (reach r)]; exact Real.exp_pos _
  have p : (h.table.rank o).Possible [(r, true)] := Table.poss.2 (by have := v []; simp at this ⊢; exact rp)
  refine ⟨⟨fun a b => (h.table.rank o).ge ([(r, true)] ++ a) ([(r, true)] ++ b), [(r, true)], p, fun _ _ => Iff.rfl⟩, ?_⟩
  set x : (h.table.rank o).State := ⟨_, _⟩
  have a : x.1 [(r, true)] [] := by
    show h.table.val o _ ≤ h.table.val o _
    rw [v, v]; simp [h.table.own]
  rw [Table.key_spec, Table.val_nil, Table.val_yes, Table.val_nil, mul_one] at a
  exact h.table.one _ _ (le_antisymm (h.table.p_le _ _) a)

theorem between (reach : ∀ r, h.n r o ≠ o) {a b y : (h.table.rank o).State} :
    Between Table.ask a b y ↔ h.Bt (Table.key a) (Table.key b) (Table.key y) := by
  constructor
  · intro B u ha hb
    obtain ⟨z, rfl⟩ := ex_state reach u
    exact excludes.1 (B z (excludes.2 ha) (excludes.2 hb))
  · intro B z ha hb; exact excludes.2 (B _ (excludes.1 ha) (excludes.1 hb))

theorem noes_eq (ys : List (h.table.rank o).State) (b : (h.table.rank o).State) :
    noes Table.ask ys b = noList (ys.map Table.key ++ [Table.key b]) := by
  unfold noes noList; rw [List.map_append, List.map_map]; rfl

theorem leads {x s : (h.table.rank o).State} {l : List X} (f : h.Free (Table.key x) l) (e : h.go (Table.key x) l = Table.key s) :
    Leads x (noList l) s := by
  obtain ⟨k, hk, w⟩ := h.walk l _ f
  refine ⟨val_pos.2 ?_, fun u u' => ?_⟩
  · have := w []; rw [List.append_nil, Table.val_nil, mul_one] at this; rwa [this]
  · rw [Table.key_spec, Table.key_spec, w, w, e]; exact (mul_le_mul_iff_right₀ hk).symm

theorem in_S {a b x y z : X} (A : h.Arm a b x y z) (l : List X) : ∀ r ∈ A.S, (∀ u ∈ l, h.Bt a b u ∨ u = b) → h.Free r l ∧ h.go r l ∈ A.S := by
  induction l with
  | nil => intro r hr _; exact ⟨trivial, hr⟩
  | cons t l ih =>
    intro r hr hl
    have c := A.closed r hr t (hl t (by simp))
    have i := ih _ c.2 fun u hu => hl u (by simp [hu])
    exact ⟨⟨c.1, i.1⟩, i.2⟩

theorem stays_e {a b x y z : X} (A : h.Arm a b x y z) (l : List X) (hl : ∀ u ∈ l, h.Bt a b u ∨ u = b) : h.go A.e l = A.e := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [go, A.e_fix t (hl t (by simp))]; exact ih fun u hu => hl u (by simp [hu])

theorem free_append (l l' : List X) : ∀ r, h.Free r l → h.Free (h.go r l) l' → h.Free r (l ++ l') := by
  induction l with
  | nil => intro r _ f; exact f
  | cons t l ih => rintro r ⟨a, f⟩ f'; exact ⟨a, ih _ f f'⟩

/-- **`OrderMatters` and `Exchanges` hold** -/
theorem one_trip (reach : ∀ r, h.n r o ≠ o) {a b x y z : X} (A : h.Arm a b x y z) : OneTrip (Table.ask (T := h.table) (s := o)) := by
  obtain ⟨a, rfl⟩ := ex_state reach a
  obtain ⟨b, rfl⟩ := ex_state reach b
  obtain ⟨x, rfl⟩ := ex_state reach x
  obtain ⟨y, rfl⟩ := ex_state reach y
  obtain ⟨z, rfl⟩ := ex_state reach z
  obtain ⟨e, he⟩ := ex_state reach A.e
  obtain ⟨t, ht⟩ := ex_state reach (h.go (Table.key x) [Table.key z, Table.key y, Table.key b])
  have by_ := (between reach).2 A.y_bt
  have bz := (between reach).2 A.z_bt
  have m : ∀ u ∈ [Table.key y, Table.key z, Table.key b], h.Bt (Table.key a) (Table.key b) u ∨ u = Table.key b := by
    intro u hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl
    exacts [.inl A.y_bt, .inl A.z_bt, .inr rfl]
  have m' : ∀ u ∈ [Table.key z, Table.key y, Table.key b], h.Bt (Table.key a) (Table.key b) u ∨ u = Table.key b := by
    intro u hu; exact m u (by simp at hu ⊢; tauto)
  have poss : ∀ l, h.Free (Table.key a) l → a.Possible (noList l) := fun l f => by
    obtain ⟨k, hk, w⟩ := h.walk l _ f
    have := w []; rw [List.append_nil, Table.val_nil, mul_one] at this
    exact val_pos.2 (by rwa [this])
  refine ⟨a, b, x, y, z, ⟨by_, bz, ⟨[y, z], by simp [by_, bz], rfl, ?_⟩, ⟨[z, y], by simp [by_, bz], rfl, ?_⟩, e, t, ?_, ?_, ?_⟩, ?_⟩
  · rw [noes_eq]; exact poss _ A.free
  · rw [noes_eq]; exact poss _ A.free'
  · rw [noes_eq]; exact leads (in_S A _ _ A.x_mem m).1 ((A.to_e _ A.x_mem).trans he.symm)
  · rw [noes_eq]; exact leads (in_S A _ _ A.x_mem m').1 ht.symm
  · rintro rfl; exact A.other (ht.symm.trans he)
  · rintro L ⟨ys, hy, rfl, _⟩
    have ml : ∀ u ∈ ys.map Table.key ++ [Table.key b], h.Bt (Table.key a) (Table.key b) u ∨ u = Table.key b := by
      intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu; exact .inl ((between reach).1 (hy w hw))
      · exact .inr (by simpa using hu)
    have sp : ∀ l l' : List X, noList l ++ noList l' = noList (l ++ l') := fun l l' => by simp [noList]
    refine ⟨e, ?_, ?_⟩
    · rw [noes_eq, noes_eq, sp]
      refine leads (free_append _ _ _ (in_S A _ _ A.x_mem m).1 (in_S A _ _ (in_S A _ _ A.x_mem m).2 ml).1) ?_
      rw [go_append]; show h.go (h.go _ [_, _, _]) _ = _
      rw [A.to_e _ A.x_mem, stays_e A _ ml, he]
    · rw [noes_eq, noes_eq, sp]
      refine leads (free_append _ _ _ (in_S A _ _ A.x_mem ml).1 (in_S A _ _ (in_S A _ _ A.x_mem ml).2 m).1) ?_
      rw [go_append]; exact (A.to_e _ (in_S A _ _ A.x_mem ml).2).trans he.symm

end Moves

/-- **Rows and moves of this kind give all ten clauses**, and a sequence that a further answer makes more plausible. -/
theorem of_moves (h : Moves X) {o a b x y z : X} (reach : ∀ r, h.n r o ≠ o) (A : h.Arm a b x y z) : ∃ R : Plausibility (X × Bool),
    (∃ (ans : R.State → X × Bool) (a b x y z : R.State), ∀ j : Reconstruction.Clause, j.Holds R ans a b x y z) ∧ ∃ w Q, ¬ R.ge w (w ++ [Q]) := by
  obtain ⟨a, b, x, y, z, om, ex⟩ := Moves.one_trip reach A
  refine ⟨h.table.rank o, ⟨Table.ask, a, b, x, y, z, fun j => ?_⟩, [(o, true), (o, false)], (o, false), fun k => ?_⟩
  · cases j with
    | total => exact fun w v => le_total _ _
    | transitive => exact fun w v u a b => le_trans b a
    | start => exact Table.poss.2 (by simp)
    | again => exact Table.pair
    | reverse => exact Table.reverse
    | addsUp => exact Table.addsUp
    | asks => exact Table.asks
    | chain => exact Table.chain
    | orderMatters => exact om
    | exchanges => exact ex
  · -- the no of the start to itself is impossible, and put twice it is not
    change h.table.val o _ ≤ h.table.val o _ at k
    have e : h.table.val o ([(o, true), (o, false)] ++ [(o, false)]) = Real.exp (-(h.H o - h.H (h.n o o))) := by
      show h.table.val o ((o, true) :: (o, false) :: [(o, false)]) = _
      rw [Table.val_yes, Table.val_self _ o (by simp), Table.val_no1, h.table.own]
      simp [Moves.table, h.no_fix (h.idem o o)]
    rw [e] at k
    simp [h.table.q_own] at k
    exact absurd k (not_le.2 (Real.exp_pos _))

end ChainLaw.Plausibility.OneWay
