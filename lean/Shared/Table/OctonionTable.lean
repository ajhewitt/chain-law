import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Positivity
import Shared.Table.OctonionSymmetries
import Shared.Table.Table

/-!
# The octonion plane is a table with single exclusion

The points of the octonion plane, with `p(x, y) = tr(x ∘ y)`, are a table in the sense of `Shared/Table/Table.lean`,
and they are the points of `OP2`.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ComplexConjugate Quaternion

namespace ChainLaw

local notation "N" => Oct.num

namespace Pt

/-- What the no to `(1, 0, 0)` leaves of another point. -/
def lv0 (s : Pt) (h : s.d0 ≠ 1) : Pt := by
  have sq := s.sq
  have t := s.tr
  have n0 : s.d1 + s.d2 ≠ 0 := fun k => h (by linarith)
  exact
  { d0 := 0
    d1 := s.d1 / (s.d1 + s.d2)
    d2 := s.d2 / (s.d1 + s.d2)
    a := 0
    b := (s.d1 + s.d2)⁻¹ • s.b
    c := 0
    h0 := by rw [norm_zero]; norm_num
    h1 := by
      rw [norm_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq.2.1]; field_simp; ring
    h2 := by
      rw [norm_zero, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, sq.2.1]; field_simp; ring
    ha := by simp
    hb := by simp
    hc := by simp
    tr := by field_simp; ring }

theorem lv0_p (s : Pt) (h : s.d0 ≠ 1) (x : Pt) (hx : x.d0 = 0) :
    s.p x = (1 - s.d0) * (lv0 s h).p x := by
  have t := s.tr
  have n0 : s.d1 + s.d2 ≠ 0 := fun k => h (by linarith)
  have za : x.a = 0 := by
    have := x.sq.1; rw [hx, zero_mul] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have zc : x.c = 0 := by
    have := x.sq.2.2; rw [hx, zero_mul] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have e : 1 - s.d0 = s.d1 + s.d2 := by linarith
  rw [e]
  show s.d0 * x.d0 + s.d1 * x.d1 + s.d2 * x.d2 + 2 * (⟪s.a, x.a⟫_ℝ + ⟪s.b, x.b⟫_ℝ + ⟪s.c, x.c⟫_ℝ) =
    (s.d1 + s.d2) * (0 * x.d0 + s.d1 / (s.d1 + s.d2) * x.d1 + s.d2 / (s.d1 + s.d2) * x.d2 +
      2 * (⟪(0 : Oct), x.a⟫_ℝ + ⟪(s.d1 + s.d2)⁻¹ • s.b, x.b⟫_ℝ + ⟪(0 : Oct), x.c⟫_ℝ))
  rw [hx, za, zc, inner_zero_right, inner_zero_right, inner_zero_right, real_inner_smul_left]
  field_simp
  ring

/-- **Single exclusion**: for every point `z` and every other point `s` there is a point that the no to
    `z` leaves of `s`. -/
theorem exclusion (z s : Pt) (h : s ≠ z) : ∃ w : Pt, w.p z = 0 ∧
    ∀ x : Pt, x.p z = 0 → s.p x = (1 - s.p z) * w.p x := by
  obtain ⟨φ, ψ, S, hz⟩ := homogeneous z
  have d : ∀ x, x.p z = (φ x).d0 := fun x => by rw [← S.1, hz, p_o]
  have n1 : (φ s).d0 ≠ 1 := fun k => h (eq_of_one (by rw [d, k]))
  refine ⟨ψ (lv0 (φ s) n1), by rw [d, S.2.2]; rfl, fun x hx => ?_⟩
  rw [d] at hx
  have : (ψ (lv0 (φ s) n1)).p x = (lv0 (φ s) n1).p (φ x) := by rw [← S.1, S.2.2]
  rw [this, d s, ← S.1 s x]
  exact lv0_p _ _ _ hx

theorem p_nonneg (x y : Pt) : 0 ≤ x.p y := by
  obtain ⟨φ, ψ, S, hz⟩ := homogeneous y
  rw [← S.1, hz, p_o]; exact (φ x).pos.1

open Classical in
/-- What the no to `z` leaves of `s`. -/
def lv (z s : Pt) : Pt := if h : s = z then z else Classical.choose (exclusion z s h)

theorem lv_spec {z s : Pt} (h : s ≠ z) : (lv z s).p z = 0 ∧
    ∀ x : Pt, x.p z = 0 → s.p x = (1 - s.p z) * (lv z s).p x := by
  unfold lv; rw [dif_neg h]; exact Classical.choose_spec (exclusion z s h)

/-- The points `(0, 1, 0)` and `(0, 0, 1)`. -/
def o1 : Pt where
  d0 := 0
  d1 := 1
  d2 := 0
  a := 0
  b := 0
  c := 0
  h0 := by rw [norm_zero]; norm_num
  h1 := by rw [norm_zero]; norm_num
  h2 := by rw [norm_zero]; norm_num
  ha := by simp
  hb := by simp
  hc := by simp
  tr := by norm_num

/-- The point `(1, ū, 0)/√2` for a unit octonion `u`. -/
def half (u : Oct) (hu : ‖u‖ = 1) : Pt where
  d0 := 1 / 2
  d1 := 1 / 2
  d2 := 0
  a := (1 / 2 : ℝ) • u
  b := 0
  c := 0
  h0 := by rw [norm_smul, hu, norm_zero, Real.norm_eq_abs, abs_of_pos] <;> norm_num
  h1 := by rw [norm_smul, hu, norm_zero, Real.norm_eq_abs, abs_of_pos] <;> norm_num
  h2 := by rw [norm_zero]; norm_num
  ha := by simp
  hb := by simp
  hc := by simp
  tr := by norm_num

theorem half_p (u v : Oct) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (half u hu).p (half v hv) = (1 + ⟪u, v⟫_ℝ) / 2 := by
  show (1 / 2 : ℝ) * (1 / 2) + 1 / 2 * (1 / 2) + 0 * 0 +
    2 * (⟪(1 / 2 : ℝ) • u, (1 / 2 : ℝ) • v⟫_ℝ + ⟪(0 : Oct), 0⟫_ℝ + ⟪(0 : Oct), 0⟫_ℝ) = _
  rw [real_inner_smul_left, real_inner_smul_right, inner_zero_left]; ring

theorem half_o (u : Oct) (hu : ‖u‖ = 1) : (half u hu).p o = 1 / 2 := p_o _

theorem half_o1 (u : Oct) (hu : ‖u‖ = 1) : (half u hu).p o1 = 1 / 2 := by
  show (1 / 2 : ℝ) * 0 + 1 / 2 * 1 + 0 * 0 + 2 * (⟪(1 / 2 : ℝ) • u, (0 : Oct)⟫_ℝ + ⟪(0 : Oct), 0⟫_ℝ +
    ⟪(0 : Oct), 0⟫_ℝ) = _
  rw [inner_zero_right, inner_zero_right]; norm_num

/-- **The table of the octonion plane.** -/
def table : Table Pt where
  p := p
  nonneg := p_nonneg
  le_one := p_le_one
  self := p_self
  eq_of_one := eq_of_one
  symm0 h := by rw [p_comm, h]
  lv := lv
  lv_self b := by unfold lv; rw [dif_pos rfl]
  lv_perp h := (lv_spec h).1
  p_lv {b x} h := by
    have := (lv_spec h).2 _ (lv_spec h).1
    rwa [p_self, mul_one] at this
  single h hy := (lv_spec h).2 _ hy
  own := o
  reach x := by
    -- from `(1, 0, 0)` to `x`, by way of `(1, 1, 0)/√2` or `(0, 1, 0)`-like points if needed
    have q : ∀ x : Pt, ∃ w : Pt, o.p w ≠ 0 ∧ w.p x ≠ 0 := by
      intro x
      by_cases h : x.d0 = 0
      · -- go by way of a point between `(1, 0, 0)` and `x`
        obtain ⟨φ, ψ, S, hz⟩ := homogeneous x
        by_contra k
        push Not at k
        -- every point that is not orthogonal to `o` is orthogonal to `x`
        have k1 := k (half (N).one (N).norm_one) (by rw [p_comm, half_o]; norm_num)
        let u : Oct := -(N).one
        have hu : ‖u‖ = 1 := by rw [norm_neg, (N).norm_one]
        have k2 := k (half u hu) (by rw [p_comm, half_o]; norm_num)
        have za : x.a = 0 := by
          have := x.sq.1; rw [h, zero_mul] at this
          exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
        have d1 : x.d1 = 0 := by
          have e : (half (N).one (N).norm_one).p x = x.d1 / 2 := by
            show 1 / 2 * x.d0 + 1 / 2 * x.d1 + 0 * x.d2 + 2 * (⟪(1 / 2 : ℝ) • (N).one, x.a⟫_ℝ +
              ⟪(0 : Oct), x.b⟫_ℝ + ⟪(0 : Oct), x.c⟫_ℝ) = _
            rw [h, za, inner_zero_right, inner_zero_left, inner_zero_left]; ring
          rw [e] at k1; linarith
        have d2 : x.d2 = 1 := by have := x.tr; linarith
        have k3 := k (swap (half (N).one (N).norm_one)) (by
          rw [p_comm, p_o]; show (1 / 2 : ℝ) ≠ 0; norm_num)
        have e : (swap (half (N).one (N).norm_one)).p x = x.d2 / 2 := by
          have zc : x.c = 0 := by
            have := x.sq.2.2; rw [h, zero_mul] at this
            exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
          have zb : x.b = 0 := by
            have := x.sq.2.1; rw [d1, zero_mul] at this
            exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
          show 1 / 2 * x.d0 + 0 * x.d1 + 1 / 2 * x.d2 + 2 * (⟪(0 : Oct), x.a⟫_ℝ +
            ⟪(N).conj 0, x.b⟫_ℝ + ⟪(1 / 2 : ℝ) • (N).one, x.c⟫_ℝ) = _
          rw [h, zc, zb, inner_zero_right, inner_zero_right, inner_zero_left]; ring
        rw [e, d2] at k3; norm_num at k3
      · exact ⟨o, by rw [p_self]; exact one_ne_zero, by rw [p_comm, p_o]; exact h⟩
    obtain ⟨w, w1, w2⟩ := q x
    show Relation.ReflTransGen (fun x y : Pt => x.p y ≠ 0) o x
    exact Relation.ReflTransGen.head w1 (Relation.ReflTransGen.single w2)

/-! ### The entries as a matrix -/

/-- The point of `𝕆P²` with these entries. -/
def toOP2 (x : Pt) : OP2 where
  x i j := ![![x.d0 • (N).one, x.a, x.c], ![(N).conj x.a, x.d1 • (N).one, x.b],
    ![(N).conj x.c, (N).conj x.b, x.d2 • (N).one]] i j
  herm i j := by
    have cr : ∀ r : ℝ, (N).conj (r • (N).one) = r • (N).one := fun r => by
      rw [(N).conj_smul, (N).conj_one]
    rw [← Oct.num_conj]
    fin_cases i <;> fin_cases j
    exacts [(cr _).symm, rfl, rfl, ((N).conj_conj _).symm, (cr _).symm, rfl, ((N).conj_conj _).symm,
      ((N).conj_conj _).symm, (cr _).symm]
  idem i j := by
    have t := x.tr
    have r1 : ∀ z : Oct, (N).mul z ((N).conj z) = ‖z‖ ^ 2 • (N).one := OP2.num_sq
    have r2 : ∀ z : Oct, (N).mul ((N).conj z) z = ‖z‖ ^ 2 • (N).one := fun z => by
      have := OP2.num_sq ((N).conj z)
      rwa [(N).conj_conj, (N).conj_norm] at this
    have cc : ∀ z w : Oct, (N).conj ((N).mul z w) = (N).mul ((N).conj w) ((N).conj z) := (N).conj_mul
    have ha' : (N).mul x.b ((N).conj x.c) = x.d2 • (N).conj x.a := by
      have := congrArg (N).conj x.ha; rwa [cc, (N).conj_conj, (N).conj_smul] at this
    have hb' : (N).mul ((N).conj x.c) x.a = x.d0 • (N).conj x.b := by
      have := congrArg (N).conj x.hb; rwa [cc, (N).conj_conj, (N).conj_smul] at this
    have hc' : (N).mul ((N).conj x.b) ((N).conj x.a) = x.d1 • (N).conj x.c := by
      have := congrArg (N).conj x.hc; rwa [cc, (N).conj_smul] at this
    simp only [← Oct.num_mul, Fin.sum_univ_three]
    have e0 : x.d0 = 1 - x.d1 - x.d2 := by linarith
    fin_cases i <;> fin_cases j
    · show (N).mul (x.d0 • (N).one) (x.d0 • (N).one) + (N).mul x.a ((N).conj x.a) +
        (N).mul x.c ((N).conj x.c) = x.d0 • (N).one
      rw [r1, r1, map_smul, (N).mul_one, smul_smul, ← add_smul, ← add_smul, ← pow_two, x.h0]
    · show (N).mul (x.d0 • (N).one) x.a + (N).mul x.a (x.d1 • (N).one) + (N).mul x.c ((N).conj x.b) = x.a
      rw [x.ha, map_smul, map_smul, LinearMap.smul_apply, (N).one_mul, (N).mul_one, ← add_smul,
        ← add_smul, t, one_smul]
    · show (N).mul (x.d0 • (N).one) x.c + (N).mul x.a x.b + (N).mul x.c (x.d2 • (N).one) = x.c
      rw [x.hc, map_smul, map_smul, LinearMap.smul_apply, (N).one_mul, (N).mul_one, ← add_smul,
        ← add_smul, t, one_smul]
    · show (N).mul ((N).conj x.a) (x.d0 • (N).one) + (N).mul (x.d1 • (N).one) ((N).conj x.a) +
        (N).mul x.b ((N).conj x.c) = (N).conj x.a
      rw [ha', map_smul, map_smul, LinearMap.smul_apply, (N).one_mul, (N).mul_one, ← add_smul,
        ← add_smul, t, one_smul]
    · show (N).mul ((N).conj x.a) x.a + (N).mul (x.d1 • (N).one) (x.d1 • (N).one) +
        (N).mul x.b ((N).conj x.b) = x.d1 • (N).one
      rw [r1, r2, map_smul, (N).mul_one, smul_smul, ← add_smul, ← add_smul, ← pow_two,
        show ‖x.a‖ ^ 2 + x.d1 ^ 2 + ‖x.b‖ ^ 2 = x.d1 by linarith [x.h1]]
    · show (N).mul ((N).conj x.a) x.c + (N).mul (x.d1 • (N).one) x.b + (N).mul x.b (x.d2 • (N).one) = x.b
      rw [x.hb, map_smul, map_smul, LinearMap.smul_apply, (N).one_mul, (N).mul_one, ← add_smul,
        ← add_smul, t, one_smul]
    · show (N).mul ((N).conj x.c) (x.d0 • (N).one) + (N).mul ((N).conj x.b) ((N).conj x.a) +
        (N).mul (x.d2 • (N).one) ((N).conj x.c) = (N).conj x.c
      rw [hc', map_smul, map_smul, LinearMap.smul_apply, (N).one_mul, (N).mul_one, ← add_smul,
        ← add_smul, t, one_smul]
    · show (N).mul ((N).conj x.c) x.a + (N).mul ((N).conj x.b) (x.d1 • (N).one) +
        (N).mul (x.d2 • (N).one) ((N).conj x.b) = (N).conj x.b
      rw [hb', map_smul, map_smul, LinearMap.smul_apply, (N).one_mul, (N).mul_one, ← add_smul,
        ← add_smul, t, one_smul]
    · show (N).mul ((N).conj x.c) x.c + (N).mul ((N).conj x.b) x.b +
        (N).mul (x.d2 • (N).one) (x.d2 • (N).one) = x.d2 • (N).one
      rw [r2, r2, map_smul, (N).mul_one, smul_smul, ← add_smul, ← add_smul, ← pow_two,
        show ‖x.c‖ ^ 2 + ‖x.b‖ ^ 2 + x.d2 ^ 2 = x.d2 by linarith [x.h2]]
  trace := by
    rw [Fin.sum_univ_three]
    show x.d0 • (N).one + x.d1 • (N).one + x.d2 • (N).one = (N).one
    rw [← add_smul, ← add_smul, x.tr, one_smul]

theorem toOP2_p (x y : Pt) : x.toOP2.p y.toOP2 = x.p y := by
  have cc : ∀ z w : Oct, ⟪(N).conj z, (N).conj w⟫_ℝ = ⟪z, w⟫_ℝ := fun z w => by
    rw [(N).conj_inner, (N).conj_conj]
  unfold OP2.p
  simp only [Fin.sum_univ_three]
  show ⟪x.d0 • (N).one, y.d0 • (N).one⟫_ℝ + ⟪x.a, y.a⟫_ℝ + ⟪x.c, y.c⟫_ℝ +
    (⟪(N).conj x.a, (N).conj y.a⟫_ℝ + ⟪x.d1 • (N).one, y.d1 • (N).one⟫_ℝ + ⟪x.b, y.b⟫_ℝ) +
    (⟪(N).conj x.c, (N).conj y.c⟫_ℝ + ⟪(N).conj x.b, (N).conj y.b⟫_ℝ +
      ⟪x.d2 • (N).one, y.d2 • (N).one⟫_ℝ) = _
  simp only [cc, real_inner_smul_left, real_inner_smul_right, (N).one_one]
  unfold p; ring

theorem toOP2_surj : Function.Surjective toOP2 := by
  intro X
  obtain ⟨t, α, β, h, rfl⟩ := X.exists_ray
  have cr : ∀ r : ℝ, (N).conj (r • (N).one) = r • (N).one := fun r => by
    rw [(N).conj_smul, (N).conj_one]
  have ns : ∀ (r : ℝ) (z : Oct), ‖r • z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := fun r z => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have nc : ∀ z : Oct, ‖(N).conj z‖ = ‖z‖ := (N).conj_norm
  refine ⟨{ d0 := t ^ 2, d1 := ‖α‖ ^ 2, d2 := ‖β‖ ^ 2, a := t • (N).conj α,
            b := (N).mul α ((N).conj β), c := t • (N).conj β, h0 := ?_, h1 := ?_, h2 := ?_, ha := ?_,
            hb := ?_, hc := ?_, tr := h }, ?_⟩
  · rw [ns, ns, nc, nc]; linear_combination t ^ 2 * h
  · rw [ns, (N).norm_mul, nc, nc, mul_pow]; linear_combination ‖α‖ ^ 2 * h
  · rw [ns, (N).norm_mul, nc, mul_pow]; linear_combination ‖β‖ ^ 2 * h
  · rw [(N).conj_mul, (N).conj_conj, map_smul, LinearMap.smul_apply, (N).cancel_left, smul_comm]
  · rw [(N).conj_smul, (N).conj_conj, map_smul, map_smul, LinearMap.smul_apply, smul_smul, ← pow_two]
  · rw [map_smul, LinearMap.smul_apply, (N).cancel_left, smul_comm]
  · refine OP2.ext' fun i j => ?_
    have l4 : ∀ z : Oct, (N).mul z ((N).conj z) = ‖z‖ ^ 2 • (N).one := OP2.num_sq
    fin_cases i <;> fin_cases j
    · show t ^ 2 • (N).one = (N).mul (t • (N).one) ((N).conj (t • (N).one))
      rw [l4, ns, (N).norm_one]; norm_num
    · show t • (N).conj α = (N).mul (t • (N).one) ((N).conj α)
      rw [map_smul, LinearMap.smul_apply, (N).one_mul]
    · show t • (N).conj β = (N).mul (t • (N).one) ((N).conj β)
      rw [map_smul, LinearMap.smul_apply, (N).one_mul]
    · show (N).conj (t • (N).conj α) = (N).mul α ((N).conj (t • (N).one))
      rw [cr, map_smul, (N).mul_one, (N).conj_smul, (N).conj_conj]
    · show ‖α‖ ^ 2 • (N).one = (N).mul α ((N).conj α); rw [l4]
    · rfl
    · show (N).conj (t • (N).conj β) = (N).mul β ((N).conj (t • (N).one))
      rw [cr, map_smul, (N).mul_one, (N).conj_smul, (N).conj_conj]
    · show (N).conj ((N).mul α ((N).conj β)) = (N).mul β ((N).conj α)
      rw [(N).conj_mul, (N).conj_conj]
    · show ‖β‖ ^ 2 • (N).one = (N).mul β ((N).conj β); rw [l4]

end Pt

end ChainLaw
