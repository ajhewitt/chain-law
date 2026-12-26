import Mathlib.Analysis.SpecificLimits.Basic
import Shared.Table.Table

/-!
# The table is symmetric

`Answers.symmetric`: `p x y = p y x`.  One goes round from the line of `c` and
`u` to the line of `c` and `v` and back, again and again, and lets `v` tend to `u`.
-/

set_option autoImplicit false

open Filter Topology

namespace ChainLaw.Table

variable {X : Type*} {T : Table X}

/-- `c`, `u`, `t` exclude one another, and `v`, `v'` are opposite states on the line of `u` and
    `t`. -/
structure Round (T : Table X) (c u t v v' : X) : Prop where
  cu : T.p c u = 0
  ct : T.p c t = 0
  ut : T.p u t = 0
  vv : T.p v v' = 0
  same : ∀ w, (T.p w u = 0 ∧ T.p w t = 0) ↔ (T.p w v = 0 ∧ T.p w v' = 0)
  on : ∀ z, T.p z v + T.p z v' = 1 ↔ T.p z u + T.p z t = 1

/-- From three states that exclude one another and a state of the line of two of them. -/
theorem Round.of {c u t v : X} (cu : T.p c u = 0) (ct : T.p c t = 0) (ut : T.p u t = 0)
    (hv : T.p v u + T.p v t = 1) : ∃ v', T.Round c u t v v' := by
  obtain ⟨v', h1, h2, h3⟩ := T.opp ut hv
  exact ⟨v', cu, ct, ut, h1, h2, h3⟩

namespace Round

variable {c u t v v' : X}

theorem cv (R : T.Round c u t v v') : T.p c v = 0 := ((R.same c).1 ⟨R.cu, R.ct⟩).1
theorem cv' (R : T.Round c u t v v') : T.p c v' = 0 := ((R.same c).1 ⟨R.cu, R.ct⟩).2

theorem symm (R : T.Round c u t v v') : T.Round c v v' u t :=
  ⟨R.cv, R.cv', R.vv, R.ut, fun w => (R.same w).symm, fun z => (R.on z).symm⟩

theorem uv (R : T.Round c u t v v') : T.p u v + T.p u v' = 1 :=
  (R.on u).2 (by rw [T.self, R.ut, add_zero])
theorem tv (R : T.Round c u t v v') : T.p t v + T.p t v' = 1 :=
  (R.on t).2 (by rw [T.self, T.symm0 R.ut, zero_add])

/-- The factor of one round. -/
def fac (_ : T.Round c u t v v') : ℝ := T.p u v * T.p v u

/-- Half a round: the no to `v'` leads from the line of `c` and `u` to that of `c` and `v`. -/
theorem half (R : T.Round c u t v v') {y : X} (hy : T.p y c + T.p y u = 1) (hc : T.p y c ≠ 0) :
    y ≠ v' ∧ T.p y c = (1 - T.p y v') * T.p (T.lv v' y) c ∧
      T.p y u * T.p u v = (1 - T.p y v') * T.p (T.lv v' y) v ∧
      T.p (T.lv v' y) c + T.p (T.lv v' y) v = 1 ∧ T.p (T.lv v' y) c ≠ 0 := by
  have huc := T.symm0 R.cu
  have hne : y ≠ v' := T.ne_of_ne hc (T.symm0 R.cv')
  have e1 := T.single hne R.cv'
  have e2 := T.single hne R.vv
  have e3 : T.p y v = T.p y u * T.p u v := T.on_mul huc hy (T.symm0 R.cv)
  have e4 : T.p y v' = T.p y u * T.p u v' := T.on_mul huc hy (T.symm0 R.cv')
  have h1 : 1 - T.p y v' ≠ 0 := by have := T.lt_one hne; intro k; linarith
  refine ⟨hne, e1, by rw [← e3, e2], ?_, fun k => hc (by rw [e1, k, mul_zero])⟩
  refine mul_left_cancel₀ h1 ?_
  rw [mul_add, ← e1, ← e2, e3, e4, mul_one]
  have := R.uv
  linear_combination hy + T.p y u * this

/-- Half a round, seen from the other end. -/
theorem half' (R : T.Round c u t v v') {y : X} (hy : T.p y c + T.p y u = 1) (hc : T.p y c ≠ 0) :
    T.p c y = T.p c (T.lv v' y) * T.p (T.lv v' y) y ∧
      T.p v u * T.p u y = T.p v (T.lv v' y) * T.p (T.lv v' y) y := by
  obtain ⟨hne, _⟩ := R.half hy hc
  refine ⟨T.both R.cv' hne, ?_⟩
  rw [← T.both R.vv hne, T.on_mul' (T.symm0 R.cu) hy (T.symm0 R.cv)]

/-- Once round. -/
def go (_ : T.Round c u t v v') (y : X) : X := T.lv t (T.lv v' y)

theorem go_on (R : T.Round c u t v v') {y : X} (hy : T.p y c + T.p y u = 1)
    (hc : T.p y c ≠ 0) :
    (T.p (R.go y) c + T.p (R.go y) u = 1 ∧ T.p (R.go y) c ≠ 0) ∧
      T.p (R.go y) u * T.p y c = R.fac * T.p y u * T.p (R.go y) c := by
  obtain ⟨hne, a1, a2, a3, a4⟩ := R.half hy hc
  obtain ⟨hne', b1, b2, b3, b4⟩ := R.symm.half a3 a4
  refine ⟨⟨b3, b4⟩, ?_⟩
  have h1 : 1 - T.p (T.lv v' y) t ≠ 0 := by have := T.lt_one hne'; intro k; linarith
  refine mul_left_cancel₀ h1 ?_
  unfold go fac
  rw [a1]
  linear_combination (-(1 - T.p y v') * T.p (T.lv v' y) c) * b2 +
    (-T.p v u * T.p (T.lv v' y) c) * a2 + (T.p u v * T.p v u * T.p y u) * b1

/-- Once round, seen from the other end. -/
theorem go_on' (R : T.Round c u t v v') {y : X} (hy : T.p y c + T.p y u = 1)
    (hc : T.p y c ≠ 0) :
    T.p u (R.go y) * T.p c y = R.fac * T.p u y * T.p c (R.go y) := by
  obtain ⟨_, _, _, a3, a4⟩ := R.half hy hc
  obtain ⟨a5, a6⟩ := R.half' hy hc
  obtain ⟨b5, b6⟩ := R.symm.half' a3 a4
  have h1 : T.p (T.lv t (T.lv v' y)) (T.lv v' y) ≠ 0 := fun k =>
    a4 (T.symm0 (by rw [b5, k, mul_zero]))
  refine mul_right_cancel₀ h1 ?_
  unfold go fac
  rw [a5]
  linear_combination (-(T.p c (T.lv v' y) * T.p (T.lv v' y) y)) * b6 +
    (-T.p u v * T.p c (T.lv v' y)) * a6 + (T.p u v * T.p v u * T.p u y) * b5

/-- Going round is symmetric. -/
theorem go_symm (R : T.Round c u t v v') {y z : X} (hy : T.p y c + T.p y u = 1)
    (hyc : T.p y c ≠ 0) (hz : T.p z c + T.p z u = 1) (hzc : T.p z c ≠ 0) :
    T.p (R.go y) z * T.p y c * T.p c (R.go z) = T.p y (R.go z) * T.p (R.go y) c * T.p c z := by
  obtain ⟨hne, a1, _, a3, a4⟩ := R.half hy hyc
  obtain ⟨hne', b1, _, _, _⟩ := R.symm.half a3 a4
  obtain ⟨hz1, _, _, c3, c4⟩ := R.half hz hzc
  obtain ⟨hz2, _, _, _, _⟩ := R.symm.half c3 c4
  obtain ⟨d5, _⟩ := R.half' hz hzc
  obtain ⟨e5, _⟩ := R.symm.half' c3 c4
  have hzt : T.p z t = 0 := T.symm0 ((T.line_iff R.cu z).1 hz t (T.symm0 R.ct) (T.symm0 R.ut))
  have hyt : T.p y t = 0 := T.symm0 ((T.line_iff R.cu y).1 hy t (T.symm0 R.ct) (T.symm0 R.ut))
  have r1 : T.p (T.lv v' y) z = (1 - T.p (T.lv v' y) t) * T.p (T.lv t (T.lv v' y)) z :=
    T.single hne' hzt
  have r3 : T.p (T.lv v' y) z = T.p (T.lv v' y) (T.lv v' z) * T.p (T.lv v' z) z :=
    T.both (T.lv_perp hne) hz1
  have r5 : T.p y (T.lv v' z) = (1 - T.p y v') * T.p (T.lv v' y) (T.lv v' z) :=
    T.single hne (T.lv_perp hz1)
  have r7 : T.p y (T.lv v' z) = T.p y (T.lv t (T.lv v' z)) *
      T.p (T.lv t (T.lv v' z)) (T.lv v' z) := T.both hyt hz2
  have h1 : 1 - T.p (T.lv v' y) t ≠ 0 := by have := T.lt_one hne'; intro k; linarith
  have h2 : T.p (T.lv t (T.lv v' z)) (T.lv v' z) ≠ 0 := fun k =>
    c4 (T.symm0 (by rw [e5, k, mul_zero]))
  unfold go
  refine mul_left_cancel₀ (mul_ne_zero h1 h2) ?_
  calc _ = ((1 - T.p (T.lv v' y) t) * T.p (T.lv t (T.lv v' y)) z) * T.p y c *
        (T.p c (T.lv t (T.lv v' z)) * T.p (T.lv t (T.lv v' z)) (T.lv v' z)) := by ring
    _ = (T.p (T.lv v' y) (T.lv v' z) * T.p (T.lv v' z) z) *
        ((1 - T.p y v') * T.p (T.lv v' y) c) * T.p c (T.lv v' z) := by
          rw [← r1, ← e5, r3, a1]
    _ = ((1 - T.p y v') * T.p (T.lv v' y) (T.lv v' z)) * T.p (T.lv v' y) c *
        (T.p c (T.lv v' z) * T.p (T.lv v' z) z) := by ring
    _ = (T.p y (T.lv t (T.lv v' z)) * T.p (T.lv t (T.lv v' z)) (T.lv v' z)) *
        ((1 - T.p (T.lv v' y) t) * T.p (T.lv t (T.lv v' y)) c) * T.p c z := by
          rw [← r5, r7, ← d5, ← b1]
    _ = _ := by ring

/-! ### Again and again -/

theorem iter_on (R : T.Round c u t v v') {y : X} (hy : T.p y c + T.p y u = 1)
    (hc : T.p y c ≠ 0) (n : ℕ) :
    T.p (R.go^[n] y) c + T.p (R.go^[n] y) u = 1 ∧ T.p (R.go^[n] y) c ≠ 0 := by
  induction n with
  | zero => exact ⟨hy, hc⟩
  | succ n ih => rw [Function.iterate_succ_apply']; exact (R.go_on ih.1 ih.2).1

theorem iter_odds (R : T.Round c u t v v') {y : X} (hy : T.p y c + T.p y u = 1)
    (hc : T.p y c ≠ 0) (n : ℕ) :
    T.p (R.go^[n] y) u = R.fac ^ n * (T.p y u / T.p y c) * T.p (R.go^[n] y) c := by
  induction n with
  | zero => simp [div_mul_cancel₀ _ hc]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := R.iter_on hy hc n
    have h3 := (R.go_on h1 h2).2
    rw [Function.iterate_succ_apply']
    refine mul_right_cancel₀ h2 ?_
    rw [h3, ih, pow_succ]; ring

theorem iter_eq (R : T.Round c u t v v') {y : X} (hy : T.p y c + T.p y u = 1)
    (hc : T.p y c ≠ 0) (n : ℕ) :
    T.p (R.go^[n] y) c * (1 + R.fac ^ n * (T.p y u / T.p y c)) = 1 := by
  have h1 := (R.iter_on hy hc n).1
  rw [R.iter_odds hy hc n] at h1
  linear_combination h1

theorem iter_odds' (R : T.Round c u t v v') {y : X} (hy : T.p y c + T.p y u = 1)
    (hc : T.p y c ≠ 0) (n : ℕ) :
    T.p u (R.go^[n] y) * T.p c y = R.fac ^ n * T.p u y * T.p c (R.go^[n] y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := R.iter_on hy hc n
    have h3 := R.go_on' h1 h2
    have h4 : T.p c (R.go^[n] y) ≠ 0 := fun k => h2 (T.symm0 k)
    rw [Function.iterate_succ_apply']
    refine mul_right_cancel₀ h4 ?_
    calc _ = (T.p u (R.go (R.go^[n] y)) * T.p c (R.go^[n] y)) * T.p c y := by ring
      _ = R.fac * (T.p u (R.go^[n] y) * T.p c y) * T.p c (R.go (R.go^[n] y)) := by rw [h3]; ring
      _ = _ := by rw [ih, pow_succ]; ring

theorem fac_nonneg (R : T.Round c u t v v') : 0 ≤ R.fac :=
  mul_nonneg (T.nonneg _ _) (T.nonneg _ _)

theorem fac_lt_one (R : T.Round c u t v v') (h : u ≠ v) : R.fac < 1 := by
  have h1 := T.lt_one h
  have h2 := T.le_one v u
  have h3 := T.nonneg v u
  have h4 := T.nonneg u v
  unfold fac; nlinarith

/-- Going round does not lower the probability of `c`. -/
theorem go_le (R : T.Round c u t v v') (huv : u ≠ v) {y : X} (hy : T.p y c + T.p y u = 1)
    (hc : T.p y c ≠ 0) : T.p c y ≤ T.p (R.go y) c := by
  set r := T.p y u / T.p y c with hr
  have pos : ∀ n, 0 < T.p (R.go^[n] y) c := fun n =>
    lt_of_le_of_ne (T.nonneg _ _) (R.iter_on hy hc n).2.symm
  have key : ∀ n, T.p c (R.go^[n] y) * T.p (R.go^[n + 2] y) c ≤
      T.p (R.go^[n + 1] y) c * T.p c (R.go^[n + 1] y) := by
    intro n
    obtain ⟨h1, h2⟩ := R.iter_on hy hc n
    obtain ⟨h3, h4⟩ := R.iter_on hy hc (n + 1)
    have h5 := R.go_symm h3 h4 h1 h2
    rw [← Function.iterate_succ_apply' R.go, ← Function.iterate_succ_apply' R.go, T.self] at h5
    have h6 := T.le_one (R.go^[n + 2] y) (R.go^[n] y)
    have h7 : 0 ≤ T.p (R.go^[n + 1] y) c * T.p c (R.go^[n + 1] y) :=
      mul_nonneg (T.nonneg _ _) (T.nonneg _ _)
    calc T.p c (R.go^[n] y) * T.p (R.go^[n + 2] y) c
        = 1 * T.p (R.go^[n + 1 + 1] y) c * T.p c (R.go^[n] y) := by ring
      _ = T.p (R.go^[n + 2] y) (R.go^[n] y) *
          (T.p (R.go^[n + 1] y) c * T.p c (R.go^[n + 1] y)) := by rw [← h5]; ring
      _ ≤ _ := by nlinarith
  have tele : ∀ n, T.p c y * T.p (R.go^[n + 1] y) c ≤ T.p (R.go y) c * T.p c (R.go^[n] y) := by
    intro n
    induction n with
    | zero => simp [mul_comm]
    | succ n ih =>
      have h1 := key n
      have h2 := pos (n + 1)
      have h3 := pos (n + 2)
      have h4 := pos 1
      simp only [Function.iterate_one] at h4
      refine le_of_mul_le_mul_left ?_ h2
      calc T.p (R.go^[n + 1] y) c * (T.p c y * T.p (R.go^[n + 1 + 1] y) c)
          = (T.p c y * T.p (R.go^[n + 1] y) c) * T.p (R.go^[n + 2] y) c := by ring
        _ ≤ (T.p (R.go y) c * T.p c (R.go^[n] y)) * T.p (R.go^[n + 2] y) c :=
            mul_le_mul_of_nonneg_right ih h3.le
        _ = T.p (R.go y) c * (T.p c (R.go^[n] y) * T.p (R.go^[n + 2] y) c) := by ring
        _ ≤ T.p (R.go y) c * (T.p (R.go^[n + 1] y) c * T.p c (R.go^[n + 1] y)) :=
            mul_le_mul_of_nonneg_left h1 h4.le
        _ = _ := by ring
  have bound : ∀ n, T.p c y ≤ T.p (R.go y) c * (1 + R.fac ^ (n + 1) * r) := by
    intro n
    have h1 := tele n
    have h2 := R.iter_eq hy hc (n + 1)
    have h3 := T.le_one c (R.go^[n] y)
    have h4 := pos 1
    simp only [Function.iterate_one] at h4
    have h5 : 0 ≤ R.fac ^ (n + 1) * r :=
      mul_nonneg (pow_nonneg R.fac_nonneg _) (div_nonneg (T.nonneg _ _) (T.nonneg _ _))
    calc T.p c y = (T.p c y * T.p (R.go^[n + 1] y) c) * (1 + R.fac ^ (n + 1) * r) := by
          rw [mul_assoc, h2, mul_one]
      _ ≤ (T.p (R.go y) c * T.p c (R.go^[n] y)) * (1 + R.fac ^ (n + 1) * r) :=
          mul_le_mul_of_nonneg_right h1 (by linarith)
      _ ≤ T.p (R.go y) c * (1 + R.fac ^ (n + 1) * r) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          nlinarith
  have lim : Tendsto (fun n => T.p (R.go y) c * (1 + R.fac ^ (n + 1) * r)) atTop
      (𝓝 (T.p (R.go y) c * (1 + 0 * r))) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one R.fac_nonneg (R.fac_lt_one huv)).comp
      (tendsto_add_atTop_nat 1)
    exact ((h0.mul_const r).const_add 1).const_mul _
  have := ge_of_tendsto' lim bound
  simpa using this

end Round

/-! ### The factor can be as near to one as we like -/

/-- States `v` of the line of `u` and `t` with `p u v` near one. -/
theorem near_left {c u t : X} (cu : T.p c u = 0) (ct : T.p c t = 0) (ut : T.p u t = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ v, T.p v u + T.p v t = 1 ∧ T.p v u ≠ 0 ∧ T.p v t ≠ 0 ∧ 1 - ε < T.p u v := by
  obtain ⟨v1, h1, h1u, h1c⟩ := T.third (T.symm0 cu)
  obtain ⟨v1', R⟩ := Round.of (c := t) (T.symm0 ut) (T.symm0 ct) (T.symm0 cu) h1
  obtain ⟨y, hy, hyu, hyt⟩ := T.third ut
  have hy' : T.p y t + T.p y u = 1 := by linarith
  have huv1 : u ≠ v1 := (T.ne_of_ne h1c (T.symm0 cu)).symm
  have f0 : 0 < R.fac := mul_pos
    (lt_of_le_of_ne (T.nonneg _ _) fun k => h1u (T.symm0 k.symm))
    (lt_of_le_of_ne (T.nonneg _ _) h1u.symm)
  have hty : 0 < T.p t y := lt_of_le_of_ne (T.nonneg _ _) fun k => hyt (T.symm0 k.symm)
  have huy : 0 < T.p u y := lt_of_le_of_ne (T.nonneg _ _) fun k => hyu (T.symm0 k.symm)
  have lim : Tendsto (fun n => R.fac ^ n * (T.p u y / T.p t y)) atTop
      (𝓝 (0 * (T.p u y / T.p t y))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one f0.le (R.fac_lt_one huv1)).mul_const _
  rw [zero_mul] at lim
  obtain ⟨n, hn⟩ := ((tendsto_order.1 lim).2 ε hε).exists
  obtain ⟨i1, i2⟩ := R.iter_on hy' hyt n
  have i3 := R.iter_odds' hy' hyt n
  set z := R.go^[n] y with hz
  have k1 : T.p u z ≤ R.fac ^ n * (T.p u y / T.p t y) := by
    have : T.p u z = R.fac ^ n * (T.p u y / T.p t y) * T.p t z := by
      field_simp; linear_combination i3
    rw [this]
    have := T.le_one t z
    have : 0 ≤ R.fac ^ n * (T.p u y / T.p t y) := by positivity
    nlinarith
  have k2 : T.p u z ≠ 0 := by
    have h5 : 0 < T.p t z := lt_of_le_of_ne (T.nonneg _ _) fun k => i2 (T.symm0 k.symm)
    intro k
    rw [k, zero_mul] at i3
    have : 0 < R.fac ^ n * T.p u y * T.p t z := by positivity
    linarith
  obtain ⟨w, w1, _, w3⟩ := T.opp ut (v := z) (by linarith)
  have hw := (w3 w).1 (by rw [T.symm0 w1, T.self, zero_add])
  have hu := (w3 u).2 (by rw [T.self, ut, add_zero])
  refine ⟨w, hw, fun k => ?_, fun k => ?_, by linarith⟩
  · have := T.symm0 k; linarith
  · rw [k, add_zero] at hw
    have := T.eq_of_one hw
    subst this
    exact k2 (T.symm0 w1)

/-- States `v` of the line of `u` and `t` with `p u v * p v u` near one. -/
theorem near_one {c u t : X} (cu : T.p c u = 0) (ct : T.p c t = 0) (ut : T.p u t = 0)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) :
    ∃ v, T.p v u + T.p v t = 1 ∧ T.p v t ≠ 0 ∧ 1 - ε < T.p u v * T.p v u := by
  obtain ⟨y, hy, hyu, hyt, hy1⟩ := near_left cu ct ut (half_pos hε) (by linarith)
  obtain ⟨v1, h1, h1t, h1c⟩ := T.third (T.symm0 ct)
  obtain ⟨v1', R⟩ := Round.of (c := u) ut (T.symm0 cu) (T.symm0 ct) h1
  have htv1 : t ≠ v1 := (T.ne_of_ne h1c (T.symm0 ct)).symm
  have f0 : 0 < R.fac := mul_pos
    (lt_of_le_of_ne (T.nonneg _ _) fun k => h1t (T.symm0 k.symm))
    (lt_of_le_of_ne (T.nonneg _ _) h1t.symm)
  set r := T.p y t / T.p y u with hr
  have r0 : 0 < r := div_pos (lt_of_le_of_ne (T.nonneg _ _) hyt.symm)
    (lt_of_le_of_ne (T.nonneg _ _) hyu.symm)
  have lim : Tendsto (fun n => R.fac ^ n * r) atTop (𝓝 (0 * r)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one f0.le (R.fac_lt_one htv1)).mul_const _
  rw [zero_mul] at lim
  obtain ⟨n, hn⟩ := ((tendsto_order.1 lim).2 (ε / 2) (half_pos hε)).exists
  obtain ⟨i1, i2⟩ := R.iter_on hy hyu n
  have i3 := R.iter_eq hy hyu n
  have i4 := R.iter_odds hy hyu n
  have mono : ∀ m, T.p u y ≤ T.p u (R.go^[m] y) := by
    intro m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      obtain ⟨j1, j2⟩ := R.iter_on hy hyu m
      obtain ⟨_, _, _, a3, a4⟩ := R.half j1 j2
      obtain ⟨a5, _⟩ := R.half' j1 j2
      obtain ⟨b5, _⟩ := R.symm.half' a3 a4
      rw [Function.iterate_succ_apply']
      refine ih.trans ?_
      have e1 := T.le_one (T.lv v1' (R.go^[m] y)) (R.go^[m] y)
      have e2 := T.nonneg u (T.lv v1' (R.go^[m] y))
      have e3 := T.le_one (T.lv c (T.lv v1' (R.go^[m] y))) (T.lv v1' (R.go^[m] y))
      have e4 := T.nonneg u (T.lv c (T.lv v1' (R.go^[m] y)))
      show _ ≤ T.p u (T.lv c (T.lv v1' (R.go^[m] y)))
      calc T.p u (R.go^[m] y) ≤ T.p u (T.lv v1' (R.go^[m] y)) := by rw [a5]; nlinarith
        _ ≤ _ := by rw [b5]; nlinarith
  have p0 : 0 < T.p (R.go^[n] y) u := lt_of_le_of_ne (T.nonneg _ _) i2.symm
  refine ⟨R.go^[n] y, i1, ?_, ?_⟩
  · rw [i4]; exact (by positivity : (0 : ℝ) < _).ne'
  · have m1 := mono n
    have m2 : 1 - ε / 2 < T.p (R.go^[n] y) u := by
      have q0 : 0 < R.fac ^ n * r := by positivity
      nlinarith
    nlinarith

/-- **`Answers.symmetric`, symmetry.** -/
theorem Three.sym (h : T.Three) (x y : X) : T.p x y = T.p y x := by
  have le : ∀ c y, T.p c y ≤ T.p y c := by
    intro c y
    by_cases hc : T.p y c = 0
    · rw [T.symm0 hc, hc]
    by_cases hyc : y = c
    · subst hyc; exact le_rfl
    set u := T.lv c y with hu
    have huc : T.p u c = 0 := T.lv_perp hyc
    have hy : T.p y c + T.p y u = 1 := by rw [hu, T.p_lv hyc]; ring
    obtain ⟨t, htc, htu⟩ := h.apart (T.ne_of_zero huc).symm
    set r := T.p y u / T.p y c with hr
    have c0 : 0 < T.p y c := lt_of_le_of_ne (T.nonneg _ _) (Ne.symm hc)
    have r0 : 0 ≤ r := div_nonneg (T.nonneg _ _) (T.nonneg _ _)
    have hr1 : T.p y c * (1 + r) = 1 := by rw [hr]; field_simp; linarith
    have all : ∀ ε, 0 < ε → ε < 1 → T.p c y * (1 + (1 - ε) * r) ≤ 1 := by
      intro ε h0 h1
      obtain ⟨v, v1, v2, v3⟩ := near_one (T.symm0 huc) (T.symm0 htc) (T.symm0 htu) h0 h1
      obtain ⟨v', R⟩ := Round.of (T.symm0 huc) (T.symm0 htc) (T.symm0 htu) v1
      have huv : u ≠ v := (T.ne_of_ne v2 (T.symm0 htu)).symm
      have g1 := R.go_le huv hy hc
      have g2 := R.iter_eq hy hc 1
      simp only [Function.iterate_one, pow_one] at g2
      have g3 : 1 - ε < R.fac := v3
      have g4 := T.nonneg c y
      calc T.p c y * (1 + (1 - ε) * r) ≤ T.p c y * (1 + R.fac * r) := by
            refine mul_le_mul_of_nonneg_left ?_ g4
            nlinarith
        _ ≤ T.p (R.go y) c * (1 + R.fac * r) := by
            refine mul_le_mul_of_nonneg_right g1 ?_
            have := mul_nonneg R.fac_nonneg r0
            linarith
        _ = 1 := g2
    have lim : Tendsto (fun ε : ℝ => T.p c y * (1 + (1 - ε) * r)) (𝓝[>] 0)
        (𝓝 (T.p c y * (1 + (1 - 0) * r))) := by
      apply Tendsto.mono_left _ nhdsWithin_le_nhds
      exact (Continuous.tendsto (by fun_prop) 0)
    have h2 : T.p c y * (1 + (1 - 0) * r) ≤ 1 := by
      refine le_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
      exact all ε hε.1 hε.2
    rw [sub_zero, one_mul] at h2
    have : 0 < 1 + r := by linarith
    exact le_of_mul_le_mul_right (h2.trans hr1.ge) this
  exact le_antisymm (le x y) (le y x)

end ChainLaw.Table
