import Rankings.Proofs.Ruled
import Rankings.Proofs.StepTable

/-!
# The ranking is the order of the products

One half of the proof of `Rankings.hilbert_space`: under (R1)–(R6) the
ranking at `a` is the order of the products of the numbers of a table with single exclusion and the sum
rule.
-/

set_option autoImplicit false

noncomputable section

universe u

open ChainLaw.PointPlane ChainLaw.OSpace

namespace ChainLaw.Excl

variable {X : Type u} {E : Excl X} {a : X} {R : E.Ranking a}

/-! ### Rule (R2) excludes the case of the maximum -/

/-- a detour is worth less, wherever it is inserted -/
theorem Ranking.detour_gt (t : R.Total) (h2 : R.R2) (h4 : R.R4) {x : X} (P : E.Seq a x) (L : E.Seq x x) (G : E.Seq x a)
    (d : L.length ≠ 0) : ¬ R.ge (P.app (L.app G)).fr (P.app G).fr := by
  intro k
  rw [← Seq.app_assoc] at k
  exact (h2.many P L d).2 ((h4.1 (P.app L) P G).2 k)

section

variable {w : X → X → ℝ} (W : E.Costs a w)
  (pos : ∀ U : E.Seq a a, 0 ≤ U.cost w) (conn : ∀ x y, Nonempty (E.Seq x y))
  (ord : ∀ U V : E.Seq a a, R.ge U.fr V.fr ↔ U.cost w ≤ V.cost w)

include W ord conn in
/-- every detour `(u, v, u)` costs something -/
theorem back_pos (t : R.Total) (h2 : R.R2) (h4 : R.R4) {u v : X} (ne : u ≠ v) (uv : ¬ E.perp u v) :
    0 < w u v + w v u := by
  have vu : ¬ E.perp v u := fun k => uv (E.symm k)
  obtain ⟨P⟩ := conn a u
  obtain ⟨G⟩ := conn u a
  by_contra k
  push Not at k
  refine R.detour_gt t h2 h4 P ((Seq.step uv).app (Seq.step vu)) G ?_ ((ord _ _).2 ?_)
  · rw [Seq.length_app, Seq.length_step uv ne]; omega
  · rw [Seq.cost_app, Seq.cost_app, Seq.cost_app, Seq.cost_app, Seq.cost_step W.self, Seq.cost_step W.self]
    linarith

include W pos conn in
theorem tab_back {u v : X} (uv : ¬ E.perp u v) :
    E.tab a w u v * E.tab a w v u = Real.exp (-(w u v + w v u)) := by
  rw [tab_step uv, tab_step fun k => uv (E.symm k), ← Real.exp_add]; congr 1; ring

end

theorem Rich3.detour (rich : E.Rich3) (a : X) : ∃ L : E.Seq a a, L.length ≠ 0 := by
  -- a state that is neither equal nor orthogonal
  obtain ⟨b, c, d, bc, bd, cd⟩ := rich.three
  have : ∃ b, a ≠ b := by
    by_cases k : a = b
    · exact ⟨c, fun k' => E.irrefl b (by rw [← k] at bc ⊢; rwa [← k'] at bc)⟩
    · exact ⟨b, k⟩
  obtain ⟨b, ab⟩ := this
  obtain ⟨U⟩ := rich.conn a b
  cases U with
  | nil => exact absurd rfl ab
  | cons _ ne h S =>
    refine ⟨(Seq.step h).app (Seq.step fun k => h (E.symm k)), ?_⟩
    rw [Seq.length_app, Seq.length_step h ne]; omega

/-- the products along a sequence are positive -/
theorem Seq.val_pos {p : X → X → ℝ} (h : ∀ {x y}, ¬ E.perp x y → 0 < p x y) {x y : X} (U : E.Seq x y) :
    0 < U.val p := by
  induction U with
  | nil => exact one_pos
  | cons x ne k S ih => exact mul_pos ih (h k)

theorem Seq.val_rpow {g : X → X → ℝ} (h : ∀ x y, 0 ≤ g x y) (α : ℝ) {x y : X} (U : E.Seq x y) :
    U.val (fun x y => g x y ^ α) = U.val g ^ α ∧ 0 ≤ U.val g := by
  induction U with
  | nil => exact ⟨(Real.one_rpow α).symm, zero_le_one⟩
  | cons x ne k S ih =>
    refine ⟨?_, mul_nonneg ih.2 (h _ _)⟩
    show S.val _ * _ = (S.val g * g _ _) ^ α
    rw [Real.mul_rpow ih.2 (h _ _), ih.1]

theorem Seq.val_rev {p : X → X → ℝ} (h : ∀ x y, p x y = p y x) (self : ∀ x, p x x = 1) {x y : X} (U : E.Seq x y) :
    U.rev.val p = U.val p := by
  induction U with
  | nil => rfl
  | cons x ne k S ih =>
    have k' : ¬ E.perp _ x := fun j => k (E.symm j)
    have e1 : (Seq.cons x ne k S).rev = S.rev.app (Seq.step k') := by rw [Seq.step_ne k' ne.symm]; rfl
    rw [e1, Seq.val_app, Seq.val_step _ _ self, ih, h]
    exact mul_comm _ _

/-- the products along a sequence of several steps are less than one -/
theorem Seq.val_lt_one {T : Table X} (zero : ∀ x y, T.p x y = 0 ↔ E.perp x y) {x y : X} (L : E.Seq x y) (hL : L.length ≠ 0) :
    L.val T.p < 1 := by
  have le : ∀ {x y} (U : E.Seq x y), U.val T.p ≤ 1 := by
    intro x y U
    induction U with
    | nil => exact le_rfl
    | cons x ne h S ih => exact mul_le_one₀ ih (T.nonneg _ _) (T.le_one _ _)
  cases L with
  | nil => exact absurd rfl hL
  | cons _ ne h S =>
    show S.val T.p * T.p _ _ < 1
    have := le S
    have := T.lt_one ne
    have : 0 < T.p _ _ := lt_of_le_of_ne (T.nonneg _ _) fun e => h ((zero _ _).1 e.symm)
    have := S.val_pos (p := T.p) fun {x y} h => lt_of_le_of_ne (T.nonneg x y) fun e => h ((zero x y).1 e.symm)
    nlinarith

/-- **What excludes vanishing readings**: on some line through `a`, the readings of the two alternatives of a test are not
    both arbitrarily small. -/
def Readings (E : Excl X) (a : X) (w : X → X → ℝ) : Prop :=
  ∃ b, b ≠ a ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ z z', z ∈ E.Line a b → z' ∈ E.Line a b → E.perp z z' → z ≠ a →
    ¬ E.perp a z → ¬ E.perp a z' → ε ≤ E.tab a w a z ∨ ε ≤ E.tab a w a z'

/-- **From costs to a table** with single exclusion and the sum rule.  The returns are ranked by the products of its numbers,
    and of two sequences with different products the one with the greater product is the more plausible, whatever their ends. -/
theorem exists_table_of (rich : E.Rich3) (t : R.Total) (h2 : R.R2) (h4 : R.R4) {w : X → X → ℝ} (W : E.Costs a w)
    (pos : ∀ U : E.Seq a a, 0 ≤ U.cost w) (ord : ∀ U V : E.Seq a a, R.ge U.fr V.fr ↔ U.cost w ≤ V.cost w)
    (h6 : Readings E a w) : ∃ T : Table X, (∀ x y, T.p x y = 0 ↔ E.perp x y) ∧ T.own = a ∧
      (∀ x y, T.p x y = T.p y x) ∧ (∀ U V : E.Seq a a, R.ge U.fr V.fr ↔ V.val T.p ≤ U.val T.p) ∧
      ∀ U V : E.From a, V.2.val T.p < U.2.val T.p → R.gt U V := by
  have conn := rich.conn
  have G := tab_isGTable W pos conn rich
  set g := E.tab a w with hg
  have perp_iff : ∀ {x y}, G.space.orth x y ↔ E.perp x y := tab_zero
  have ret : ∀ U : E.Seq a a, U.val g = Real.exp (-U.cost w) := fun U => by
    rw [hg, val_tab, dist_self W pos conn]; congr 1; ring
  rcases G.cases with k | ⟨α, k⟩ | k
  · -- the maximum
    exfalso
    obtain ⟨u, v, ne, e1, e2⟩ := G.free_detour k
    have uv : ¬ E.perp u v := fun k => by
      rw [hg, tab_perp k] at e1; exact zero_ne_one e1
    have p := back_pos W conn ord t h2 h4 ne uv
    have := tab_back W pos conn uv
    rw [← hg, e1, e2, one_mul, eq_comm, Real.exp_eq_one_iff] at this
    linarith
  swap
  · -- vanishing readings
    exfalso
    obtain ⟨b, ba, δ, δ0, hb⟩ := h6
    obtain ⟨y, y1, y2⟩ := G.space.ex ba
    have ay : G.space.orth a y := G.space.symm y1
    have span : ∀ z, G.space.Span2 a y z → z ∈ E.Line a b := fun z hz t ta tb => by
      have ta' := perp_iff.2 ta
      exact perp_iff.1 (hz t ta' ((y2 t ta').1 (perp_iff.2 tb)))
    obtain ⟨u, v, U, hy, -⟩ := exists_plane (S := G.space) (x := a)
      (T := (G.exists_tri' a).choose_spec.choose_spec) (fun _ k _ _ => k) y
    set ε := min δ 1 with hε
    have ε0 : 0 < ε := lt_min δ0 one_pos
    have ε1 : ε ≤ 1 := min_le_right _ _
    have ha : G.space.Span3 a u v a := fun _ k _ _ => k
    have ne : G.pt U a ha ≠ G.pt U y hy := fun e => by
      have := PointPlane.Lat.pt.inj (congrArg Subtype.val e)
      exact ne_of_orth ay (congrArg Subtype.val this)
    obtain ⟨z, z', hz, hz', zz, lt⟩ := IsGTable.line_row (h := G) (T := U) ha hy ay
      ((k U).h _ _ ⟨_, _, ne, rfl⟩ le_sup_left) ε ε0
    rw [zero_add] at lt
    have l1 := (le_max_left _ _).trans_lt lt
    have l2 := (le_max_right _ _).trans_lt lt
    have za : z ≠ a := fun e => by rw [e, G.self] at l1; linarith
    have za' : z' ≠ a := fun e => by rw [e, G.self] at l2; linarith
    have ya : G.space.orth y a := G.space.symm ay
    have flip : ∀ {z}, G.space.Span2 a y z → G.space.Span2 y a z := fun h t t1 t2 => h t t2 t1
    have az : ¬ E.perp a z := fun k => by
      have e := on_line_orth ay hz (perp_iff.2 (E.symm k))
      exact za' (on_line_orth ya (flip hz') (by rw [← e]; exact zz))
    have az' : ¬ E.perp a z' := fun k => by
      have e := on_line_orth ay hz' (perp_iff.2 (E.symm k))
      exact za (on_line_orth ya (flip hz) (by rw [← e]; exact G.space.symm zz))
    rcases hb z z' (span z hz) (span z' hz') (E.symm (perp_iff.1 zz)) za az az' with k | k
    · exact absurd l1 (not_lt.2 ((min_le_left _ _).trans k))
    · exact absurd l2 (not_lt.2 ((min_le_left _ _).trans k))
  -- the sum
  have α0 : 0 < α := (k G.exists_tri.choose_spec.choose_spec.choose_spec).pos
  set T := G.table k a with hT
  have Tp : ∀ x y, T.p x y = g x y ^ α := fun _ _ => rfl
  have sym : ∀ x y, T.p x y = T.p y x := fun x y => by rw [Tp, Tp, G.symm k]
  have zero : ∀ x y, T.p x y = 0 ↔ E.perp x y := fun x y => by
    rw [Tp, Real.rpow_eq_zero (G.nonneg _ _) α0.ne']; exact tab_zero
  have ps : ∀ {x y}, ¬ E.perp x y → 0 < T.p x y := fun {x y} h =>
    lt_of_le_of_ne (T.nonneg x y) fun e => h ((zero x y).1 e.symm)
  have vp : ∀ {x y} (U : E.Seq x y), 0 < U.val T.p := fun U => U.val_pos ps
  have val : ∀ {x y} (U : E.Seq x y), U.val T.p = U.val g ^ α := fun U => (U.val_rpow G.nonneg α).1
  have app : ∀ {x y z} (U : E.Seq x y) (V : E.Seq y z), (U.app V).val T.p = U.val T.p * V.val T.p :=
    fun U V => (Seq.val_app _ _ _).trans (mul_comm _ _)
  -- returns
  have ordr : ∀ U V : E.Seq a a, R.ge U.fr V.fr ↔ V.val T.p ≤ U.val T.p := by
    intro U V
    rw [ord, val, val, ret, ret, Real.rpow_le_rpow_iff (Real.exp_pos _).le (Real.exp_pos _).le α0,
      Real.exp_le_exp, neg_le_neg_iff]
  -- there are ways between any two states with a product near to one
  have near : ∀ (x y : X) {η : ℝ}, η < 1 → ∃ L : E.Seq x y, η < L.val T.p := by
    have from_a : ∀ (x : X) {η : ℝ}, 0 < η → η < 1 → ∃ S : E.Seq a x, η < S.val T.p := by
      intro x η η0 η1
      have l : 0 < -Real.log η / α := div_pos (neg_pos.2 (Real.log_neg η0 η1)) α0
      obtain ⟨S, hS⟩ := exists_near (w := w) (a := a) conn x l
      refine ⟨S, ?_⟩
      rw [val, hg, val_tab, dist_self W pos conn, ← Real.exp_mul, ← Real.log_lt_iff_lt_exp η0]
      rw [← sub_lt_iff_lt_add', lt_div_iff₀ α0] at hS
      linarith
    intro x y η η1
    obtain ⟨θ, θ1, θ2⟩ := exists_between (max_lt η1 (zero_lt_one (α := ℝ)))
    have θ0 : 0 < θ := (le_max_right _ _).trans_lt θ1
    have s0 : 0 < √θ := Real.sqrt_pos.2 θ0
    have s1 : √θ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using θ2
    obtain ⟨S, hS⟩ := from_a x s0 s1
    obtain ⟨S', hS'⟩ := from_a y s0 s1
    refine ⟨S.rev.app S', ?_⟩
    rw [app, Seq.val_rev sym T.self]
    have := mul_lt_mul'' hS hS' s0.le s0.le
    rw [Real.mul_self_sqrt θ0.le] at this
    exact ((le_max_left _ _).trans_lt θ1).trans this
  -- the greater product is the more plausible
  have gt : ∀ {x y} (U : E.Seq a x) (V : E.Seq a y), V.val T.p < U.val T.p → R.gt U.fr V.fr := by
    intro x y U V lt
    obtain ⟨L, hL⟩ := near x y ((div_lt_one (vp U)).2 lt)
    rw [div_lt_iff₀ (vp U), mul_comm] at hL
    obtain ⟨S⟩ := conn y a
    have g1 : V.val T.p * S.val T.p < (U.app L).val T.p * S.val T.p := by
      rw [app]; exact mul_lt_mul_of_pos_right hL (vp S)
    have e1 : R.ge (U.app L).fr V.fr := (h4.1 _ _ S).2 ((ordr _ _).2 (by rw [app, app]; exact g1.le))
    have e2 : ¬ R.ge V.fr (U.app L).fr := fun k => by
      have := (ordr _ _).1 ((h4.1 _ _ S).1 k)
      rw [app (U.app L) S, app V S] at this; linarith
    have e3 : R.ge U.fr (U.app L).fr := by
      by_cases l0 : L.length = 0
      · cases L with
        | nil => rw [Seq.app_nil]; exact R.refl _
        | cons _ _ _ S => exact absurd l0 (Nat.succ_ne_zero _)
      · exact (h2.many U L l0).1
    exact ⟨R.trans e3 e1, fun k => e2 (R.trans k e3)⟩
  exact ⟨T, zero, rfl, sym, ordr, fun U V => gt U.2 V.2⟩

variable (rich : E.Rich3) (t : R.Total) (h1 : R.R1) (h2 : R.R2) (h3 : R.R3) (h4 : R.R4) (h5 : R.R5) (h6 : R.R6)

include rich t h1 h2 h3 h4 h5 h6 in
/-- **`Rankings.hilbert_space`, one half**: a ranking with (R1)–(R6) is the order of the products of the numbers of a
    table with single exclusion and the sum rule. -/
theorem exists_table : ∃ T : Table X, (∀ x y, T.p x y = 0 ↔ E.perp x y) ∧ T.own = a ∧
    (∀ x y, T.p x y = T.p y x) ∧ ∀ U V : E.From a, R.ge U V ↔ V.2.val T.p ≤ U.2.val T.p := by
  have conn := rich.conn
  obtain ⟨w, W, pos, ord⟩ := R.exists_costs t h1 h2 h3 h4 h5 conn (rich.detour a)
  have G := tab_isGTable W pos conn rich
  -- (R6) speaks of the detours
  have read : Readings E a w := by
    obtain ⟨b, T, ba, hb⟩ := h6
    refine ⟨b, ba, Real.exp (-T.cost w), Real.exp_pos _, fun z z' hz hz' zz za az az' => ?_⟩
    have bound : ∀ {z} (h : ¬ E.perp a z), R.ge (Seq.back h).fr T.fr → Real.exp (-T.cost w) ≤ E.tab a w a z := by
      intro z h k
      rw [ord] at k
      have e := tab_back W pos conn h
      have c : (Seq.back h).cost w = w a z + w z a := by
        unfold Seq.back; rw [Seq.cost_app, Seq.cost_step W.self, Seq.cost_step W.self]
      rw [← c] at e
      have m1 : E.tab a w a z * E.tab a w z a ≤ E.tab a w a z := mul_le_of_le_one_right (G.nonneg _ _) (G.le_one _ _)
      have m2 : Real.exp (-T.cost w) ≤ Real.exp (-(Seq.back h).cost w) := Real.exp_le_exp.2 (by linarith)
      linarith
    rcases hb z z' hz hz' zz za az az' with k | k
    · exact Or.inl (bound az k)
    · exact Or.inr (bound az' k)
  obtain ⟨T, zero, own, sym, -, gt⟩ := exists_table_of rich t h2 h4 W pos ord read
  refine ⟨T, zero, own, sym, fun U V => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra k
    push Not at k
    exact (gt V U k).2 h
  · rcases h.lt_or_eq with k | k
    · exact (gt U V k).1
    · by_contra n
      have : R.gt V U := ⟨(t U V).resolve_left n, n⟩
      obtain ⟨L, hL, h7⟩ := h3 V.2 U this
      have vp : 0 < V.2.val T.p := V.2.val_pos fun {x y} h => lt_of_le_of_ne (T.nonneg x y) fun e => h ((zero x y).1 e.symm)
      have l1 : (V.2.app L).val T.p < U.2.val T.p := by
        rw [Seq.val_app, ← k]; exact mul_lt_of_lt_one_left vp (L.val_lt_one zero hL)
      exact (gt U ⟨_, V.2.app L⟩ l1).2 h7

end ChainLaw.Excl
