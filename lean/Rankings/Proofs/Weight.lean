import Rankings.Proofs.Turn
import Rankings.Results
import Shared.Space.UnitVectors

/-!
# The Born weight of sequences

`Rankings.chain_law` and `Rankings.turning`: a sequence that is less
probable than another one from the same state turns into a continuation of it.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open Excl

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V}

omit [NormedAlgebra ℝ K] [Scalars K] [StarRing K] in
theorem vec_spec (x : Point (Submodule Kᵐᵒᵖ V)) : vec x ∈ x.1 ∧ vec x ≠ 0 :=
  ((Submodule.ne_bot_iff x.1).1 x.2.1).choose_spec

/-- the weight of a step between two rays -/
theorem pr_line {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) : H.pr (line K u hu) (line K v hv) = H.wt u v := by
  have key : ∀ {w : V} (hw : w ≠ 0), ∃ a : K, a ≠ 0 ∧ vec (line K w hw) = w <• a := by
    intro w hw
    obtain ⟨h1, h2⟩ := vec_spec (line K w hw)
    obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 h1
    refine ⟨a.unop, fun k => h2 ?_, by rw [MulOpposite.op_unop]; exact e.symm⟩
    rw [← e, ← MulOpposite.op_unop a, k, smul_zero']
  obtain ⟨a, a0, e1⟩ := key hu
  obtain ⟨b, b0, e2⟩ := key hv
  unfold pr; rw [e1, e2, wt_smul a0 b0]

variable (I : H.Inner)

include I

theorem pr_self (x : Point (Submodule Kᵐᵒᵖ V)) : H.pr x x = 1 := by
  obtain ⟨u, hu, h1, rfl⟩ := exists_uline I x
  rw [pr_line, wt_unit h1 h1, h1, norm_one, one_pow]

omit I in
theorem pr_comm (x y : Point (Submodule Kᵐᵒᵖ V)) : H.pr x y = H.pr y x := by
  unfold pr wt; rw [H.symm (vec y) (vec x), norm_star, mul_comm]

theorem pr_pos {x y : Point (Submodule Kᵐᵒᵖ V)} (h : ¬ H.excl.perp x y) : 0 < H.pr x y := by
  obtain ⟨u, hu, h1, rfl⟩ := exists_uline I x
  obtain ⟨v, hv, h2, rfl⟩ := exists_uline I y
  rw [H.perp_line] at h
  rw [pr_line, wt_unit h1 h2]; have := norm_pos_iff.2 h; positivity

theorem pr_le_one (x y : Point (Submodule Kᵐᵒᵖ V)) : H.pr x y ≤ 1 := by
  obtain ⟨u, hu, h1, rfl⟩ := exists_uline I x
  obtain ⟨v, hv, h2, rfl⟩ := exists_uline I y
  rw [pr_line, wt_unit h1 h2]
  have := rest_unit h1 h2
  rw [show H.form (v - u <• H.form u v) (v - u <• H.form u v) =
    rk (H.len (v - u <• H.form u v) ^ 2) from q_eq I _] at this
  have := rk_inj this
  have := sq_nonneg (H.len (v - u <• H.form u v))
  linarith

theorem pr_eq_one {x y : Point (Submodule Kᵐᵒᵖ V)} (h : H.pr x y = 1) : x = y := by
  obtain ⟨u, hu, h1, rfl⟩ := exists_uline I x
  obtain ⟨v, hv, h2, rfl⟩ := exists_uline I y
  rw [pr_line, wt_unit h1 h2] at h
  have := rest_unit h1 h2
  rw [h, sub_self] at this
  have e := sub_eq_zero.1 (H.aniso _ (this.trans (map_zero (algebraMap ℝ K))))
  have a0 : H.form u v ≠ 0 := fun k => by rw [k, norm_zero] at h; norm_num at h
  have := line_smul (D := K) hu a0
  rw [← this]; congr 1; exact e.symm

theorem pr_lt_one {x y : Point (Submodule Kᵐᵒᵖ V)} (h : x ≠ y) : H.pr x y < 1 :=
  lt_of_le_of_ne (pr_le_one I x y) fun e => h (pr_eq_one I e)

omit I in
/-- **The chain law** -/
theorem pr_chain {x z y : Point (Submodule Kᵐᵒᵖ V)} (h : H.excl.Implied x z y) :
    H.pr z y * H.pr x z = H.pr x y := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨w, hw, rfl⟩ := exists_line z
  obtain ⟨u, hu, rfl⟩ := exists_line y
  rw [implied_iff] at h
  rw [pr_comm (line K w hw), pr_comm (line K v hv), pr_comm (line K v hv), pr_line, pr_line, pr_line]
  unfold wt
  rw [← h, norm_mul, norm_mul, norm_inv]
  have n1 := (q_norm_pos (H := H) hv).ne'
  have n2 := (q_norm_pos (H := H) hw).ne'
  have n3 := (q_norm_pos (H := H) hu).ne'
  field_simp

/-- **`U ≈ V` implies `π(U) = π(V)`.** -/
theorem pi_eqv {x y : Point (Submodule Kᵐᵒᵖ V)} {U W : H.excl.Seq x y} (h : Seq.Eqv U W) : H.pi U = H.pi W :=
  h.val H.pr (pr_self I) fun _ _ _ i => pr_chain i

omit I [Scalars K] in
theorem pi_app {x y z : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) (W : H.excl.Seq y z) :
    H.pi (U.app W) = H.pi U * H.pi W := (Seq.val_app _ _ _).trans (mul_comm _ _)

theorem pi_step {x y : Point (Submodule Kᵐᵒᵖ V)} (h : ¬ H.excl.perp x y) : H.pi (Seq.step h) = H.pr x y :=
  Seq.val_step _ _ (pr_self I)

theorem pi_pos {x y : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) : 0 < H.pi U := by
  induction U with
  | nil => exact one_pos
  | cons x ne h S ih => exact mul_pos ih (pr_pos I h)

theorem pi_le_one {x y : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) : H.pi U ≤ 1 := by
  induction U with
  | nil => exact le_rfl
  | cons x ne h S ih => exact mul_le_one₀ ih (pr_pos I h).le (pr_le_one I _ _)

/-- only a sequence without steps is certain -/
theorem pi_lt_one {x y : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) (h : U.length ≠ 0) : H.pi U < 1 := by
  cases U with
  | nil => exact absurd rfl h
  | cons _ ne k S =>
    show H.pi S * H.pr _ _ < 1
    have h1 := pi_le_one I S
    have h2 := pr_lt_one I ne
    have h3 := pr_pos I k
    nlinarith

/-! ### States around a state -/

/-- a state that `⟨e⟩` does not exclude -/
theorem exists_around {e : V} (he : H.form e e = 1) (e0 : e ≠ 0) {y : Point (Submodule Kᵐᵒᵖ V)}
    (h : ¬ H.excl.perp (line K e e0) y) :
    ∃ (s : V) (_ : H.form e s = 0) (hs : H.form (e + s) e ≠ 0), y = line K (e + s) (ne_left H hs) := by
  obtain ⟨v, hv, rfl⟩ := exists_line y
  rw [H.perp_line] at h
  have es : H.form e (v <• (H.form e v)⁻¹ - e) = 0 := by
    rw [H.sub_right, H.smul_right, he, mul_inv_cancel₀ h, sub_self]
  have hs : H.form (e + (v <• (H.form e v)⁻¹ - e)) e ≠ 0 := by rw [from_e he es]; exact one_ne_zero
  refine ⟨_, es, hs, ?_⟩
  have := line_smul (D := K) hv (inv_ne_zero h)
  rw [← this]; congr 1; abel

/-- its weight -/
theorem pr_around {e s : V} (he : H.form e e = 1) (e0 : e ≠ 0) (es : H.form e s = 0) (n : e + s ≠ 0) :
    H.pr (line K e e0) (line K (e + s) n) = (1 + H.len s ^ 2)⁻¹ := by
  have h1 : H.form e (e + s) = 1 := by rw [H.add_right, he, es, add_zero]
  have h2 : H.q (e + s) = rk (1 + H.len s ^ 2) := by
    show H.form (e + s) (e + s) = _
    rw [H.add_left, h1, H.add_right, H.symm0 es, zero_add, show H.form s s = rk (H.len s ^ 2) from q_eq I s]
    show 1 + algebraMap ℝ K _ = algebraMap ℝ K _
    rw [map_add, map_one]
  rw [pr_line]
  unfold wt
  rw [h1, h2, show H.q e = 1 from he, norm_one, one_pow, one_mul, rk_norm,
    abs_of_pos (by positivity), one_div]

variable (big : H.Big)

include big

/-- **`Rankings.turning`** for one step -/
theorem turn_one {x y w : Point (Submodule Kᵐᵒᵖ V)} (xy : ¬ H.excl.perp x y) (xw : ¬ H.excl.perp x w)
    (h : H.pr x y < H.pr x w) : ∃ L : H.excl.Seq w y, Seq.Eqv (Seq.step xy) ((Seq.step xw).app L) := by
  by_cases wx : x = w
  · subst wx; exact ⟨Seq.step xy, by rw [Seq.step_self]; exact .refl _⟩
  obtain ⟨e, e0, he, rfl⟩ := exists_uline I x
  obtain ⟨s, es, hs, rfl⟩ := exists_around I he e0 xy
  obtain ⟨s', es', hs', rfl⟩ := exists_around I he e0 xw
  have s0 : s' ≠ 0 := by
    rintro rfl; apply wx; congr 1; exact (add_zero e).symm
  rw [pr_around I he e0 es, pr_around I he e0 es'] at h
  have lt : H.len s' < H.len s := by
    have h1 := sq_nonneg (H.len s)
    have h2 := sq_nonneg (H.len s')
    rw [inv_lt_inv₀ (by positivity) (by positivity)] at h
    exact lt_of_pow_lt_pow_left₀ 2 (len_nonneg s) (by linarith)
  obtain ⟨_, _, L, hL⟩ := Rch.all I he big es es' s0 lt
  exact ⟨L, hL⟩

/-- a state at a given distance, in a direction orthogonal to two states -/
theorem exists_side (x y : Point (Submodule Kᵐᵒᵖ V)) {μ : ℝ} (m0 : 0 < μ) (m1 : μ < 1) :
    ∃ (m : Point (Submodule Kᵐᵒᵖ V)) (h : ¬ H.excl.perp y m), H.pr y m = μ ∧ y ≠ m ∧
      (∀ h' : ¬ H.excl.perp x y, ∃ h'' : ¬ H.excl.perp x m, H.excl.Implied x y m) := by
  obtain ⟨v, v0, hv, rfl⟩ := exists_uline I x
  obtain ⟨u, u0, hu, rfl⟩ := exists_uline I y
  obtain ⟨g, hg, h1, h2⟩ := exists_perp_unit I hu big v u
  have inv1 : 0 < 1 / μ - 1 := by rw [sub_pos, lt_div_iff₀ m0]; linarith
  set c := √(1 / μ - 1) with hc
  have c0 : 0 < c := Real.sqrt_pos.2 inv1
  have c2 : c ^ 2 = 1 / μ - 1 := Real.sq_sqrt inv1.le
  set t := g <• (rk c : K) with ht
  have ut : H.form u t = 0 := by rw [ht, H.smul_right, h2, zero_mul]
  have vt : H.form v t = 0 := by rw [ht, H.smul_right, h1, zero_mul]
  have f1 : H.form (u + t) u = 1 := from_e hu ut
  have n : u + t ≠ 0 := ne_left H (by rw [f1]; exact one_ne_zero)
  have lt : H.len t = c := by rw [ht, len_smul I, len_eq_one I hg, one_mul, rk_norm, abs_of_pos c0]
  have e1 : H.pr (line K u u0) (line K (u + t) n) = μ := by
    rw [pr_around I hu u0 ut n, lt, c2]; field_simp; ring
  refine ⟨line K (u + t) n, ?_, e1, ?_, fun h' => ?_⟩
  · rw [H.perp_line]; intro k; have := H.symm0 k; rw [f1] at this; exact one_ne_zero this
  · intro k
    rw [← k, pr_self I] at e1; linarith
  · rw [H.perp_line] at h' ⊢
    have h3 : H.form (u + t) v = H.form u v := by rw [H.add_left, H.symm0 vt, add_zero]
    refine ⟨fun k => h' (H.symm0 (h3 ▸ H.symm0 k)), ?_⟩
    rw [implied_iff, f1, show H.q u = 1 from hu, inv_one, one_mul, one_mul, h3]

/-- **`Rankings.turning`** for a sequence in the place of the step -/
theorem turn_two {x b w : Point (Submodule Kᵐᵒᵖ V)} (W : H.excl.Seq x b) (xw : ¬ H.excl.perp x w)
    (h : H.pi W < H.pr x w) : ∃ L : H.excl.Seq w b, Seq.Eqv W ((Seq.step xw).app L) := by
  revert w
  refine Seq.ind (P := fun {x b} (W : H.excl.Seq x b) => ∀ {w : Point (Submodule Kᵐᵒᵖ V)}
    (xw : ¬ H.excl.perp x w), H.pi W < H.pr x w →
      ∃ L : H.excl.Seq w b, Seq.Eqv W ((Seq.step xw).app L)) ?_ ?_ W
  · intro x w xw h
    exact absurd h (not_lt.2 (pr_le_one I x w))
  · intro x y b xy S ne ih w xw h
    rw [pi_app, pi_step I] at h
    have p0 := pr_pos I xy
    have p1 := pi_pos I S
    by_cases k : H.pr x y < H.pr x w
    · obtain ⟨L, hL⟩ := turn_one I big xy xw k
      exact ⟨L.app S, by rw [← Seq.app_assoc]; exact hL.right S⟩
    · push Not at k
      have w0 := pr_pos I xw
      have w1 := pr_le_one I x w
      have y1 := pr_lt_one I ne
      -- a number between
      have lt : H.pi S < H.pr x w / H.pr x y := by rw [lt_div_iff₀ p0, mul_comm]; exact h
      have le : H.pr x w / H.pr x y ≤ 1 := (div_le_one p0).2 k
      obtain ⟨μ, h1, h2⟩ := exists_between lt
      have m0 : 0 < μ := p1.trans h1
      obtain ⟨m, ym, e1, -, h3⟩ := exists_side I big x y m0 (h2.trans_le le)
      obtain ⟨xm, i⟩ := h3 xy
      obtain ⟨L', hL'⟩ := ih ym (by rw [e1]; exact h1)
      have e2 := pr_chain i
      obtain ⟨L, hL⟩ := turn_one I big xm xw (by
        rw [← e2, e1, mul_comm, ← lt_div_iff₀' p0]; exact h2)
      refine ⟨L.app L', ?_⟩
      have s1 := hL'.left (Seq.step xy)
      have s2 := (Seq.Eqv.one xm xy ym i).symm.right L'
      rw [← Seq.app_assoc] at s1 ⊢
      exact s1.trans (s2.trans (hL.right L'))

/-- **`Rankings.turning`**: a sequence that is less probable turns into a continuation of the other one. -/
theorem turn {x c b : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x c) (W : H.excl.Seq x b)
    (h : H.pi W < H.pi U) : ∃ L : H.excl.Seq c b, Seq.Eqv W (U.app L) := by
  revert b
  refine Seq.ind (P := fun {x c} (U : H.excl.Seq x c) => ∀ {b : Point (Submodule Kᵐᵒᵖ V)}
    (W : H.excl.Seq x b), H.pi W < H.pi U → ∃ L : H.excl.Seq c b, Seq.Eqv W (U.app L)) ?_ ?_ U
  · intro x b W _; exact ⟨W, .refl _⟩
  · intro x w c xw S _ ih b W h
    rw [pi_app, pi_step I] at h
    have p0 := pr_pos I xw
    obtain ⟨L, hL⟩ := turn_two I big W xw (lt_of_lt_of_le h (mul_le_of_le_one_right p0.le (pi_le_one I S)))
    have e := pi_eqv I hL
    rw [pi_app, pi_step I] at e
    obtain ⟨L', hL'⟩ := ih L (by rw [e] at h; exact lt_of_mul_lt_mul_left h p0.le)
    refine ⟨L', hL.trans ?_⟩
    rw [Seq.app_assoc]; exact hL'.left _

omit [Scalars K] I in
/-- any two states are joined by a sequence -/
theorem exists_seq (x y : Point (Submodule Kᵐᵒᵖ V)) : Nonempty (H.excl.Seq x y) := by
  by_cases h : H.excl.perp x y
  · obtain ⟨u, hu, rfl⟩ := exists_line x
    obtain ⟨v, hv, rfl⟩ := exists_line y
    rw [H.perp_line] at h
    have h1 : H.form u (u + v) ≠ 0 := by rw [H.add_right, h, add_zero]; exact H.q_ne hu
    have h2 : H.form (u + v) v ≠ 0 := by rw [H.add_left, h, zero_add]; exact H.q_ne hv
    exact ⟨(Seq.step (y := line K (u + v) (ne_left H h2)) (by rw [H.perp_line]; exact h1)).app
      (Seq.step (by rw [H.perp_line]; exact h2))⟩
  · exact ⟨Seq.step h⟩

end ChainLaw.Herm
