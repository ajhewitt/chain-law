import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-!
# The partner map of a chart

`Geometry.partner_as_origin`: on a dense part of a real inner product space, a map that changes distances like
an inversion and obeys the contact condition is `x ↦ -x/|x|²`, and this gives the sum rule.  No differential
equation has to be integrated: it is enough that a function that changes by at most a multiple of the square of
the distance is constant.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- the partner map of a chart, with the two weights -/
structure Polar (S : Set E) (π : E → E) (k : ℝ) (W V : E → ℝ) : Prop where
  dense : Dense S
  zero : (0 : E) ∈ S
  on : ∀ x ∈ S, x ≠ 0 → π x ∈ S ∧ π x ≠ 0 ∧ π (π x) = x
  k0 : 0 < k
  n1 : ∀ x ∈ S, x ≠ 0 → ‖π x‖ = k / ‖x‖
  n2 : ∀ x ∈ S, ∀ y ∈ S, x ≠ 0 → y ≠ 0 → ‖π x - π y‖ = k * ‖x - y‖ / (‖x‖ * ‖y‖)
  W1 : ∀ x ∈ S, 1 ≤ W x
  V1 : ∀ x ∈ S, 1 ≤ V x
  W0 : W 0 = 1
  V0 : V 0 = 1
  le : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ W x * V y
  eq : ∀ x ∈ S, x ≠ 0 → ‖x - π x‖ = W x * V (π x)

namespace Polar

variable {S : Set E} {π : E → E} {k : ℝ} {W V : E → ℝ}

/-- the two weights can be exchanged -/
theorem swap (P : Polar S π k W V) : Polar S π k V W where
  dense := P.dense
  zero := P.zero
  on := P.on
  k0 := P.k0
  n1 := P.n1
  n2 := P.n2
  W1 := P.V1
  V1 := P.W1
  W0 := P.V0
  V0 := P.W0
  le x hx y hy := by rw [norm_sub_rev, mul_comm]; exact P.le y hy x hx
  eq x hx h0 := by
    obtain ⟨h1, h2, h3⟩ := P.on x hx h0
    have := P.eq _ h1 h2
    rw [h3] at this
    rw [norm_sub_rev, this, mul_comm]

variable (P : Polar S π k W V)

include P

/-- inner products are kept, up to the lengths -/
theorem inner_pi {x y : E} (hx : x ∈ S) (hy : y ∈ S) (x0 : x ≠ 0) (y0 : y ≠ 0) :
    ⟪π x, π y⟫_ℝ = k ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) * ⟪x, y⟫_ℝ := by
  have h1 := norm_sub_sq_real (π x) (π y)
  have h2 := norm_sub_sq_real x y
  have nx := (norm_pos_iff.2 x0).ne'
  have ny := (norm_pos_iff.2 y0).ne'
  rw [P.n2 x hx y hy x0 y0, P.n1 x hx x0, P.n1 y hy y0, div_pow, mul_pow, h2] at h1
  have e : 2 * ⟪π x, π y⟫_ℝ = 2 * (k ^ 2 / (‖x‖ ^ 2 * ‖y‖ ^ 2) * ⟪x, y⟫_ℝ) := by
    have : 2 * ⟪π x, π y⟫_ℝ = (k / ‖x‖) ^ 2 + (k / ‖y‖) ^ 2 -
        k ^ 2 * (‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2) / (‖x‖ * ‖y‖) ^ 2 := by linarith
    rw [this]; field_simp; ring
  linarith

/-- `T x = |x|² π x / k`, which keeps lengths and inner products -/
def T (π : E → E) (k : ℝ) (x : E) : E := (‖x‖ ^ 2 / k) • π x

theorem T_norm {x : E} (hx : x ∈ S) (x0 : x ≠ 0) : ‖T π k x‖ = ‖x‖ := by
  have k0 := P.k0
  have nx := (norm_pos_iff.2 x0).ne'
  unfold T
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), P.n1 x hx x0]
  field_simp

theorem T_inner {x y : E} (hx : x ∈ S) (hy : y ∈ S) (x0 : x ≠ 0) (y0 : y ≠ 0) :
    ⟪T π k x, T π k y⟫_ℝ = ⟪x, y⟫_ℝ := by
  have k0 := P.k0.ne'
  have nx := (norm_pos_iff.2 x0).ne'
  have ny := (norm_pos_iff.2 y0).ne'
  unfold T
  rw [real_inner_smul_left, real_inner_smul_right, P.inner_pi hx hy x0 y0]
  field_simp

theorem T_symm {x y : E} (hx : x ∈ S) (hy : y ∈ S) (x0 : x ≠ 0) (y0 : y ≠ 0) :
    ⟪T π k x, y⟫_ℝ = ⟪x, T π k y⟫_ℝ := by
  have k0 := P.k0.ne'
  obtain ⟨h1, h2, h3⟩ := P.on y hy y0
  have nx := (norm_pos_iff.2 x0).ne'
  have ny := (norm_pos_iff.2 y0).ne'
  -- `y` is a multiple of `T (π y)`
  have e : y = (‖y‖ ^ 2 / k) • T π k (π y) := by
    unfold T
    rw [h3, smul_smul, P.n1 y hy y0]
    have : ‖y‖ ^ 2 / k * ((k / ‖y‖) ^ 2 / k) = 1 := by field_simp
    rw [this, one_smul]
  conv_lhs => rw [e]
  rw [real_inner_smul_right, P.T_inner hx h1 x0 h2]
  unfold T
  rw [real_inner_smul_right]

theorem near {v : E} (hv : v ≠ 0) (w : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ z ∈ S, z ≠ 0 ∧ ‖z - w‖ < ε := by
  have : Nontrivial E := ⟨v, 0, hv⟩
  have : (nhdsWithin (0 : E) {0}ᶜ).NeBot := Module.punctured_nhds_neBot ℝ E 0
  obtain ⟨z, ⟨h1, h2⟩, h3⟩ := (P.dense.sdiff_singleton 0).exists_dist_lt w hε
  exact ⟨z, h1, h2, by rwa [dist_comm, dist_eq_norm] at h3⟩

/-- **The partner is on the opposite ray.** -/
theorem pi_eq {x : E} (hx : x ∈ S) (x0 : x ≠ 0) : π x = -(k / ‖x‖ ^ 2) • x := by
  have k0 := P.k0
  have nx := norm_pos_iff.2 x0
  -- it is enough that `T x = -x`
  suffices h : x + T π k x = 0 by
    have h1 : T π k x = -x := by rw [← sub_eq_zero, sub_neg_eq_add, add_comm]; exact h
    unfold T at h1
    have h2 := congrArg (fun v => (k / ‖x‖ ^ 2) • v) h1
    beta_reduce at h2
    rw [smul_smul, show k / ‖x‖ ^ 2 * (‖x‖ ^ 2 / k) = 1 by field_simp, one_smul, smul_neg] at h2
    rw [h2, neg_smul]
  by_contra w0
  set w := x + T π k x with hw
  have nw := norm_pos_iff.2 w0
  set r : ℝ := √k / ‖w‖ with hr
  have r0 : 0 < r := by positivity
  set w' := r • w with hw'
  have nw' : ‖w'‖ = √k := by
    rw [hw', norm_smul, Real.norm_eq_abs, abs_of_pos r0, hr]; field_simp
  have sk : 0 < √k := Real.sqrt_pos.2 k0
  have sk2 : √k ^ 2 = k := Real.sq_sqrt k0.le
  -- near `w'` the partner map has almost a fixed point
  obtain ⟨z, hz, z0, hd⟩ := P.near x0 w' (ε := min (√k / 2) (1 / 8)) (by positivity)
  set δ := ‖z - w'‖ with hδ
  have d0 : 0 ≤ δ := norm_nonneg _
  have d1 : δ < √k / 2 := hd.trans_le (min_le_left _ _)
  have d2 : δ < 1 / 8 := hd.trans_le (min_le_right _ _)
  have nz := norm_pos_iff.2 z0
  have zz : |‖z‖ - √k| ≤ δ := by rw [← nw']; exact abs_norm_sub_norm_le z w'
  have zl : √k / 2 < ‖z‖ := by have := (abs_le.1 zz).1; linarith
  have zu : ‖z‖ < 3 * √k / 2 := by have := (abs_le.1 zz).2; linarith
  have iw : ⟪T π k z, w'⟫_ℝ = ⟪z, w'⟫_ℝ := by
    rw [hw', real_inner_smul_right, real_inner_smul_right, hw, inner_add_right, inner_add_right,
      P.T_symm hz hx z0 x0, P.T_inner hz hx z0 x0, add_comm]
  have Tw : ‖T π k z - w'‖ = δ := by
    have : ‖T π k z - w'‖ ^ 2 = δ ^ 2 := by
      rw [norm_sub_sq_real, iw, P.T_norm hz z0, hδ, norm_sub_sq_real]
    exact (sq_eq_sq₀ (norm_nonneg _) d0).1 this
  have pz : T π k z - π z = ((‖z‖ ^ 2 - k) / k) • π z := by
    unfold T
    have : (‖z‖ ^ 2 - k) / k = ‖z‖ ^ 2 / k - 1 := by field_simp
    rw [this, sub_smul, one_smul]
  have e1 : ‖T π k z - π z‖ ≤ 5 * δ := by
    rw [pz, norm_smul, P.n1 z hz z0, Real.norm_eq_abs, abs_div, abs_of_pos k0]
    have : |‖z‖ ^ 2 - k| ≤ δ * (5 * √k / 2) := by
      have e : ‖z‖ ^ 2 - k = (‖z‖ - √k) * (‖z‖ + √k) := by linear_combination sk2
      rw [e, abs_mul]
      refine mul_le_mul zz ?_ (abs_nonneg _) d0
      rw [abs_of_pos (by positivity)]; linarith
    have e : |‖z‖ ^ 2 - k| / k * (k / ‖z‖) = |‖z‖ ^ 2 - k| / ‖z‖ := by field_simp
    rw [e, div_le_iff₀ nz]
    nlinarith
  have low : 1 ≤ ‖z - π z‖ := by
    obtain ⟨h1, -, -⟩ := P.on z hz z0
    rw [P.eq z hz z0]
    nlinarith [P.W1 z hz, P.V1 _ h1]
  have up : ‖z - π z‖ ≤ 7 * δ := by
    have e : z - π z = (z - w') - (T π k z - w') + (T π k z - π z) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := norm_sub_le (z - w') (T π k z - w')
    rw [Tw] at this
    linarith
  linarith

/-- `W x²/(|x|² + k)` changes little, -/
theorem quot_le {x y : E} (hx : x ∈ S) (hy : y ∈ S) (y0 : y ≠ 0) :
    W y ^ 2 / (‖y‖ ^ 2 + k) * (1 - ‖x - y‖ ^ 2 / k) ≤ W x ^ 2 / (‖x‖ ^ 2 + k) := by
  have k0 := P.k0
  have ny := norm_pos_iff.2 y0
  obtain ⟨h1, h2, h3⟩ := P.on y hy y0
  have Wy := P.W1 y hy
  have Wx := P.W1 x hx
  have Vy := P.V1 _ h1
  -- the condition of contact at `y`
  have h4 : W y * ‖x - π y‖ ≤ W x * ‖y - π y‖ := by
    rw [P.eq y hy y0]
    have := mul_le_mul_of_nonneg_left (P.le x hx _ h1) (by linarith : 0 ≤ W y)
    linarith
  have h5 : W y ^ 2 * ‖x - π y‖ ^ 2 ≤ W x ^ 2 * ‖y - π y‖ ^ 2 := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (by linarith) (norm_nonneg _)) h4 2
  have e1 : ‖x - π y‖ ^ 2 = ((‖x‖ ^ 2 + k) * (‖y‖ ^ 2 + k) - k * ‖x - y‖ ^ 2) / ‖y‖ ^ 2 := by
    rw [P.pi_eq hy y0, norm_sub_sq_real, norm_smul, real_inner_smul_right, norm_sub_sq_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    field_simp; ring
  have e2 : ‖y - π y‖ ^ 2 = (‖y‖ ^ 2 + k) ^ 2 / ‖y‖ ^ 2 := by
    have : y - π y = (1 + k / ‖y‖ ^ 2) • y := by
      rw [P.pi_eq hy y0, neg_smul, sub_neg_eq_add, add_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  rw [e1, e2, mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right (by positivity)] at h5
  set A := ‖x‖ ^ 2 + k with hA
  set B := ‖y‖ ^ 2 + k with hB
  have Ak : k ≤ A := by rw [hA]; have := sq_nonneg ‖x‖; linarith
  have Bk : k ≤ B := by rw [hB]; have := sq_nonneg ‖y‖; linarith
  have A0 : 0 < A := by linarith
  have B0 : 0 < B := by linarith
  rw [div_mul_eq_mul_div, div_le_div_iff₀ B0 A0]
  -- `k d²/(A B) ≤ d²/k`
  have h6 : A * B * (1 - ‖x - y‖ ^ 2 / k) ≤ A * B - k * ‖x - y‖ ^ 2 := by
    have : k * ‖x - y‖ ^ 2 ≤ A * B * (‖x - y‖ ^ 2 / k) := by
      rw [mul_div_assoc', le_div_iff₀ k0]
      have : k * k ≤ A * B := mul_le_mul Ak Bk k0.le A0.le
      nlinarith [sq_nonneg ‖x - y‖]
    linarith
  have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (W y))
  refine le_of_mul_le_mul_right ?_ B0
  calc W y ^ 2 * (1 - ‖x - y‖ ^ 2 / k) * A * B = W y ^ 2 * (A * B * (1 - ‖x - y‖ ^ 2 / k)) := by ring
    _ ≤ W y ^ 2 * (A * B - k * ‖x - y‖ ^ 2) := h7
    _ ≤ W x ^ 2 * B ^ 2 := h5
    _ = W x ^ 2 * B * B := by ring

/-- so it is constant, by many small steps -/
theorem quot_const {x y : E} (hx : x ∈ S) (hy : y ∈ S) (x0 : x ≠ 0) (y0 : y ≠ 0) :
    W y ^ 2 / (‖y‖ ^ 2 + k) ≤ W x ^ 2 / (‖x‖ ^ 2 + k) := by
  have k0 := P.k0
  set Q : E → ℝ := fun x => W x ^ 2 / (‖x‖ ^ 2 + k) with hQ
  have Q0 : ∀ x, 0 ≤ Q x := fun x => by positivity
  set d := ‖x - y‖ + 2 with hd
  have d0 : 0 < d := by have := norm_nonneg (x - y); linarith
  -- with `N` steps
  have steps : ∀ N : ℕ, 0 < N → d ^ 2 / (N : ℝ) ^ 2 ≤ k → Q y * (1 - d ^ 2 / (N * k)) ≤ Q x := by
    intro N hN hk
    have N0 : (0 : ℝ) < N := by exact_mod_cast hN
    choose p hp using fun j : ℕ => P.near x0 (y + ((j : ℝ) / N) • (x - y)) (ε := 1 / N) (by positivity)
    let q : ℕ → E := fun j => if j = 0 then y else if j = N then x else p j
    have qS : ∀ j, q j ∈ S ∧ q j ≠ 0 ∧ ‖q j - (y + ((j : ℝ) / N) • (x - y))‖ ≤ 1 / N := by
      intro j
      show (ite _ _ _ : E) ∈ S ∧ _ ∧ _
      by_cases h1 : j = 0
      · rw [show q j = y from if_pos h1, if_pos h1]
        refine ⟨hy, y0, ?_⟩
        rw [h1, Nat.cast_zero, zero_div, zero_smul, add_zero, sub_self, norm_zero]; positivity
      by_cases h2 : j = N
      · have e : q j = x := by show (ite _ _ _ : E) = x; rw [if_neg h1, if_pos h2]
        rw [e, if_neg h1, if_pos h2]
        refine ⟨hx, x0, ?_⟩
        rw [h2, div_self N0.ne', one_smul, add_sub_cancel, sub_self, norm_zero]; positivity
      · have e : q j = p j := by show (ite _ _ _ : E) = _; rw [if_neg h1, if_neg h2]
        rw [e, if_neg h1, if_neg h2]
        exact ⟨(hp j).1, (hp j).2.1, (hp j).2.2.le⟩
    have qstep : ∀ j, ‖q (j + 1) - q j‖ ^ 2 ≤ d ^ 2 / N ^ 2 := by
      intro j
      have h1 := (qS (j + 1)).2.2
      have h2 := (qS j).2.2
      have e : q (j + 1) - q j = (q (j + 1) - (y + (((j + 1 : ℕ) : ℝ) / N) • (x - y))) -
          (q j - (y + ((j : ℝ) / N) • (x - y))) + (1 / (N : ℝ)) • (x - y) := by
        have : (((j + 1 : ℕ) : ℝ) / N) = (j : ℝ) / N + 1 / N := by push_cast; ring
        rw [this, add_smul]; abel
      have : ‖q (j + 1) - q j‖ ≤ d / N := by
        rw [e]
        refine (norm_add_le _ _).trans ?_
        have h3 := norm_sub_le (q (j + 1) - (y + (((j + 1 : ℕ) : ℝ) / N) • (x - y)))
          (q j - (y + ((j : ℝ) / N) • (x - y)))
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hd, add_div]
        have : 1 / (N : ℝ) * ‖x - y‖ = ‖x - y‖ / N := by ring
        rw [this]
        have : (2 : ℝ) / N = 1 / N + 1 / N := by ring
        linarith
      rw [← div_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) this 2
    have ind : ∀ j, Q y * (1 - j * (d ^ 2 / (N ^ 2 * k))) ≤ Q (q j) := by
      intro j
      induction j with
      | zero => rw [Nat.cast_zero, zero_mul, sub_zero, mul_one]; exact le_of_eq rfl
      | succ j ih =>
        have h1 := P.quot_le (qS (j + 1)).1 (qS j).1 (qS j).2.1
        set t := d ^ 2 / (N ^ 2 * k) with ht
        have t0 : 0 ≤ t := by positivity
        have h2 : ‖q (j + 1) - q j‖ ^ 2 / k ≤ t := by
          rw [ht, ← div_div]; exact div_le_div_of_nonneg_right (qstep j) k0.le
        have t1 : t ≤ 1 := by rw [ht, ← div_div, div_le_one k0]; exact hk
        have h3 : Q (q j) * (1 - t) ≤ Q (q (j + 1)) :=
          (mul_le_mul_of_nonneg_left (by linarith) (Q0 _)).trans h1
        have h4 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - t)
        have h5 : Q y * (1 - ((j + 1 : ℕ) : ℝ) * t) ≤ Q y * (1 - j * t) * (1 - t) := by
          have : Q y * (1 - j * t) * (1 - t) = Q y * (1 - ((j + 1 : ℕ) : ℝ) * t) + Q y * (j * t * t) := by
            push_cast; ring
          rw [this]
          have : 0 ≤ Q y * (j * t * t) := mul_nonneg (Q0 _) (by positivity)
          linarith
        exact h5.trans (h4.trans h3)
    have := ind N
    have e : q N = x := by
      show (ite _ _ _ : E) = x; rw [if_neg hN.ne', if_pos rfl]
    rw [e] at this
    have e2 : (N : ℝ) * (d ^ 2 / (N ^ 2 * k)) = d ^ 2 / (N * k) := by field_simp
    rwa [e2] at this
  show Q y ≤ Q x
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (d ^ 2 / k) (Q y * d ^ 2 / (k * ε))))
  have N1 : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have N2 : d ^ 2 / k < N := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
  have N3 : Q y * d ^ 2 / (k * ε) < N := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN
  have N0 : (0 : ℝ) < N := by linarith
  have := steps N (by exact_mod_cast N0) (by
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ k0] at N2
    nlinarith)
  rw [div_lt_iff₀ (by positivity)] at N3
  have h : Q y * (d ^ 2 / (N * k)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith
  linarith

/-- the weight up to the constant `k` -/
theorem W_sq {x : E} (hx : x ∈ S) (x0 : x ≠ 0) : W x ^ 2 = (‖x‖ ^ 2 + k) / k := by
  have k0 := P.k0
  have nx := norm_pos_iff.2 x0
  set q := W x ^ 2 / (‖x‖ ^ 2 + k) with hq
  have const : ∀ y ∈ S, y ≠ 0 → W y ^ 2 / (‖y‖ ^ 2 + k) = q := fun y hy y0 =>
    le_antisymm (P.quot_const hx hy x0 y0) (P.quot_const hy hx y0 x0)
  -- near the origin
  have bounds : ∀ y ∈ S, y ≠ 0 → 1 ≤ q * (‖y‖ ^ 2 + k) ∧ q * k ^ 2 ≤ ‖y‖ ^ 2 + k := by
    intro y hy y0
    have ny := norm_pos_iff.2 y0
    have h1 := const y hy y0
    rw [div_eq_iff (by positivity)] at h1
    have W1 := P.W1 y hy
    obtain ⟨h2, h3, h4⟩ := P.on y hy y0
    constructor
    · rw [← h1]; nlinarith
    · -- `W y ≤ 1 + |y|²/k`
      have a1 := P.le 0 P.zero _ h2
      rw [P.W0, one_mul, zero_sub, norm_neg, P.n1 y hy y0] at a1
      have a2 := P.eq y hy y0
      have a3 : ‖y - π y‖ ≤ ‖y‖ + k / ‖y‖ := by
        have := norm_sub_le y (π y); rwa [P.n1 y hy y0] at this
      have a4 : W y * (k / ‖y‖) ≤ ‖y‖ + k / ‖y‖ := by
        have := mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ W y); linarith
      have a5 : W y * k ≤ ‖y‖ ^ 2 + k := by
        have := mul_le_mul_of_nonneg_right a4 ny.le
        have e1 : W y * (k / ‖y‖) * ‖y‖ = W y * k := by field_simp
        have e2 : (‖y‖ + k / ‖y‖) * ‖y‖ = ‖y‖ ^ 2 + k := by field_simp
        rwa [e1, e2] at this
      have a6 : (W y * k) ^ 2 ≤ (‖y‖ ^ 2 + k) ^ 2 := pow_le_pow_left₀ (by positivity) a5 2
      rw [mul_pow, h1] at a6
      have p : 0 < ‖y‖ ^ 2 + k := by positivity
      refine le_of_mul_le_mul_right ?_ p
      linarith [a6]
  have qk : q * k = 1 := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨y, hy, y0, h⟩ := P.near x0 0 (ε := min 1 (k * ε)) (by positivity)
      rw [sub_zero] at h
      have h1 := h.trans_le (min_le_left _ _)
      have h2 := h.trans_le (min_le_right _ _)
      have ny := norm_pos_iff.2 y0
      have h3 : ‖y‖ ^ 2 ≤ k * ε := by nlinarith
      have h4 := (bounds y hy y0).2
      refine le_of_mul_le_mul_right ?_ k0
      nlinarith
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      have q0 : 0 ≤ q := by positivity
      obtain ⟨y, hy, y0, h⟩ := P.near x0 0 (ε := min 1 (ε / (q + 1))) (by positivity)
      rw [sub_zero] at h
      have h1 := h.trans_le (min_le_left _ _)
      have h2 := h.trans_le (min_le_right _ _)
      have ny := norm_pos_iff.2 y0
      rw [lt_div_iff₀ (by positivity)] at h2
      have h4 := (bounds y hy y0).1
      nlinarith
  have := const x hx x0
  rw [div_eq_iff (by positivity)] at this
  rw [this, eq_div_iff k0.ne']
  linear_combination (‖x‖ ^ 2 + k) * qk

/-- **The constant is one.** -/
theorem k_eq {x : E} (hx : x ∈ S) (x0 : x ≠ 0) : k = 1 := by
  have k0 := P.k0
  have nx := norm_pos_iff.2 x0
  obtain ⟨h1, h2, h3⟩ := P.on x hx x0
  have a := P.W_sq hx x0
  have b := P.swap.W_sq h1 h2
  rw [P.n1 x hx x0] at b
  have c := congrArg (· ^ 2) (P.eq x hx x0)
  beta_reduce at c
  have e2 : ‖x - π x‖ ^ 2 = (‖x‖ ^ 2 + k) ^ 2 / ‖x‖ ^ 2 := by
    have : x - π x = (1 + k / ‖x‖ ^ 2) • x := by
      rw [P.pi_eq hx x0, neg_smul, sub_neg_eq_add, add_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  rw [e2, mul_pow, a, b] at c
  field_simp at c
  have p : 0 < (‖x‖ ^ 2 + k) ^ 2 := by positivity
  nlinarith

/-- **The sum rule**: `W x² = 1 + |x|²`. -/
theorem sum_rule {x : E} (hx : x ∈ S) : W x ^ 2 = 1 + ‖x‖ ^ 2 := by
  by_cases x0 : x = 0
  · rw [x0, P.W0, norm_zero]; ring
  rw [P.W_sq hx x0, P.k_eq hx x0, div_one, add_comm]

end Polar

end ChainLaw
