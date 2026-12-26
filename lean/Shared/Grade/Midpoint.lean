import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Completion

/-!
# Midpoints in a space with interpolation maps and the inequality of Ptolemy

Foertsch, Lytchak and Schroeder have shown: a geodesic space with
the inequality of Ptolemy and a continuous midpoint map is uniquely geodesic.  Here their argument is
carried out with explicit errors (`almost_unique`).  So approximate midpoints converge in the
completion, and no ultrapower is needed.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace ChainLaw

/-- **The inequality of Ptolemy** -/
def Ptolemy (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ x y z w : Y, dist x y * dist z w ≤ dist x z * dist y w + dist x w * dist y z

/-- An interpolation map: it takes `(u, u)` to `u` and multiplies all distances by `R` in the left variable and
    by `S` in the right one, and in the right one it is onto. -/
structure Interp (Y : Type*) [PseudoMetricSpace Y] (R S : ℝ) where
  f : Y → Y → Y
  R0 : 0 ≤ R
  S0 : 0 < S
  same : ∀ u, f u u = u
  left : ∀ u u' v, dist (f u v) (f u' v) = R * dist u u'
  right : ∀ u v v', dist (f u v) (f u v') = S * dist v v'
  sur : ∀ u z, ∃ v, f u v = z

/-- There are interpolation maps for the point at the part `1/n` of the way, up to any error. -/
def HasInterp (Y : Type*) [PseudoMetricSpace Y] : Prop :=
  ∀ (n : ℕ) (κ : ℝ), 2 ≤ n → 0 < κ → κ < n →
    ∃ R S, Nonempty (Interp Y R S) ∧ κ * S ≤ 1 ∧ κ * R ≤ n - 1

namespace Interp

variable {Y : Type*} [PseudoMetricSpace Y] {R S : ℝ} (T : Interp Y R S)

theorem dist_left (u v : Y) : dist (T.f u v) u = S * dist u v := by
  have := T.right u v u
  rwa [T.same, dist_comm v u] at this

theorem dist_right (u v : Y) : dist (T.f u v) v = R * dist u v := by
  have := T.left u v v
  rwa [T.same] at this

theorem two (u v w z : Y) : dist (T.f u v) (T.f w z) ≤ R * dist u w + S * dist v z := by
  refine (dist_triangle _ (T.f w v) _).trans ?_
  rw [T.left, T.right]

theorem one_le (T : Interp Y R S) {u v : Y} (h : 0 < dist u v) : 1 ≤ R + S := by
  have := dist_triangle u (T.f u v) v
  rw [dist_comm u (T.f u v), T.dist_left, T.dist_right, ← add_mul] at this
  by_contra k
  push Not at k
  have := mul_lt_mul_of_pos_right k h
  linarith

end Interp

section

variable {Y : Type*} [PseudoMetricSpace Y]

theorem arith_a {e : ℝ} (e0 : 0 < e) (e2 : e ≤ 1 / 1024) :
    (1 + 2 * e) ^ 3 ≤ 1 + 7 * e ∧ (1 + 2 * e) * 23 ≤ 24 ∧ (1 + e) * (1 + 2 * e) ≤ 2 := by
  refine ⟨by nlinarith [sq_nonneg e, mul_pos e0 e0], by linarith, by nlinarith⟩

/-- the products of the four distances -/
theorem arith_b {e σ l l₁ A A' B B' R S dm : ℝ} (e0 : 0 < e) (σ0 : 0 < σ) (l0 : 0 ≤ l)
    (l10 : 0 ≤ l₁) (el : 2 * e * l ≤ σ) (R1 : R ≤ 1 / 2 + e) (S1 : S ≤ 1 / 2 + e) (RS : 1 ≤ R + S)
    (R0 : 0 ≤ R) (S0 : 0 ≤ S) (dm2 : dm ≤ 2 * σ)
    (h5 : A * B ≤ dm * σ + S * l * (S * l₁)) (h5' : A' * B' ≤ dm * σ + R * l * (R * l₁))
    (a1 : A ≤ S * l + σ) (a2 : S * l ≤ A + σ) (a1' : A' ≤ R * l + σ) (a2' : R * l ≤ A' + σ)
    (b1 : B ≤ 2 * σ + S * l) (b2 : S * l ≤ B + 2 * σ) (b1' : B' ≤ 2 * σ + R * l)
    (b2' : R * l ≤ B' + 2 * σ) :
    (A + A') * (B + B') ≤ 23 * σ ^ 2 + (1 + 2 * e) ^ 2 * (l * l₁) := by
  have SR1 : S * l - R * l ≤ 2 * e * l := by
    rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (by linarith) l0
  have SR2 : R * l - S * l ≤ 2 * e * l := by
    rw [← sub_mul]; exact mul_le_mul_of_nonneg_right (by linarith) l0
  have dA : |A - A'| ≤ 3 * σ := abs_le.2 ⟨by linarith, by linarith⟩
  have dB : |B - B'| ≤ 5 * σ := abs_le.2 ⟨by linarith, by linarith⟩
  have prod : -(15 * σ ^ 2) ≤ (A - A') * (B - B') := by
    have h : |(A - A') * (B - B')| ≤ 3 * σ * (5 * σ) := by
      rw [abs_mul]; exact mul_le_mul dA dB (abs_nonneg _) (by linarith)
    have h1 := (abs_le.1 h).1
    have h2 : 3 * σ * (5 * σ) = 15 * σ ^ 2 := by ring
    linarith
  have lll : 0 ≤ l * l₁ := mul_nonneg l0 l10
  have h1 : S * S ≤ (1 / 2 + e) * (1 / 2 + e) := mul_le_mul S1 S1 S0 (by linarith)
  have h2 : R * R ≤ (1 / 2 + e) * (1 / 2 + e) := mul_le_mul R1 R1 R0 (by linarith)
  have h3 := mul_le_mul_of_nonneg_right h1 lll
  have h4 := mul_le_mul_of_nonneg_right h2 lll
  have dms : dm * σ ≤ 2 * σ * σ := mul_le_mul_of_nonneg_right dm2 σ0.le
  have id : (A + A') * (B + B') = 2 * (A * B + A' * B') - (A - A') * (B - B') := by ring
  rw [id]
  have e1 : S * l * (S * l₁) = S * S * (l * l₁) := by ring
  have e2 : R * l * (R * l₁) = R * R * (l * l₁) := by ring
  have e3 : (1 + 2 * e) ^ 2 * (l * l₁) = 4 * ((1 / 2 + e) * (1 / 2 + e) * (l * l₁)) := by ring
  have e4 : 2 * σ * σ = 2 * σ ^ 2 := by ring
  rw [e1] at h5
  rw [e2] at h5'
  rw [e3]
  rw [e4] at dms
  linarith

/-- the arithmetic at the end of the proof -/
theorem almost_arith {N e s σ l l₁ A A' B B' R S dm : ℝ} (hN : 32 ≤ N) (he : e * N ^ 2 = 1)
    (hs : 0 < s) (hσ : σ * N = 2 * s) (l0 : 0 ≤ l) (l10 : 0 ≤ l₁) (l3 : l ≤ 3 * s)
    (ll : l ≤ l₁ + 2 * σ) (A0 : 0 ≤ A) (A0' : 0 ≤ A')
    (R1 : R ≤ 1 / 2 + e) (S1 : S ≤ 1 / 2 + e) (RS : 1 ≤ R + S) (R0 : 0 ≤ R) (S0 : 0 ≤ S)
    (dm2 : dm ≤ 2 * σ)
    (h3 : l₁ ≤ A + A') (h4 : (1 + 1 / N - 7 * e) * l ≤ (1 + 2 * e) * (B + B'))
    (h5 : A * B ≤ dm * σ + S * l * (S * l₁)) (h5' : A' * B' ≤ dm * σ + R * l * (R * l₁))
    (a1 : A ≤ S * l + σ) (a2 : S * l ≤ A + σ) (a1' : A' ≤ R * l + σ) (a2' : R * l ≤ A' + σ)
    (b1 : B ≤ 2 * σ + S * l) (b2 : S * l ≤ B + 2 * σ) (b1' : B' ≤ 2 * σ + R * l)
    (b2' : R * l ≤ B' + 2 * σ) : l ^ 2 * N ≤ 204 * s ^ 2 := by
  have N0 : 0 < N := by linarith
  have e0 : 0 < e := by
    by_contra k; push Not at k
    have : e * N ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg k (sq_nonneg N)
    linarith
  have e1 : e * N ≤ 1 / 32 := by
    have h1 : e * N * 32 ≤ e * N * N := mul_le_mul_of_nonneg_left hN (mul_pos e0 N0).le
    have h2 : e * N * N = e * N ^ 2 := by ring
    linarith
  have e2 : e ≤ 1 / 1024 := by
    have h1 : e * 32 ≤ e * N := mul_le_mul_of_nonneg_left hN e0.le
    linarith
  have σ0 : 0 < σ := by
    by_contra k; push Not at k
    have : σ * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg k N0.le
    linarith
  -- `2 e l ≤ σ`
  have el : 2 * e * l ≤ σ := by
    have h1 : e * N * l ≤ 1 / 32 * (3 * s) := mul_le_mul e1 l3 l0 (by norm_num)
    have h2 : 2 * e * l * N = 2 * (e * N * l) := by ring
    refine le_of_mul_le_mul_right ?_ N0
    rw [hσ, h2]; linarith
  obtain ⟨c1, c2, -⟩ := arith_a e0 e2
  have up := arith_b e0 σ0 l0 l10 el R1 S1 RS R0 S0 dm2 h5 h5' a1 a2 a1' a2' b1 b2 b1' b2'
  have lll : 0 ≤ l * l₁ := mul_nonneg l0 l10
  have low : l₁ * ((1 + 1 / N - 7 * e) * l) ≤ (A + A') * ((1 + 2 * e) * (B + B')) := by
    refine mul_le_mul h3 h4 ?_ (by linarith)
    have : 0 ≤ 1 / N := by positivity
    exact mul_nonneg (by linarith) l0
  have k1 : l * l₁ * (1 / N - 14 * e) ≤ 24 * σ ^ 2 := by
    have h1 : (1 + 2 * e) * ((A + A') * (B + B')) ≤
        (1 + 2 * e) * (23 * σ ^ 2 + (1 + 2 * e) ^ 2 * (l * l₁)) :=
      mul_le_mul_of_nonneg_left up (by linarith)
    have h3 := mul_le_mul_of_nonneg_right c1 lll
    have h4 := mul_le_mul_of_nonneg_right c2 (sq_nonneg σ)
    have i1 : (A + A') * ((1 + 2 * e) * (B + B')) = (1 + 2 * e) * ((A + A') * (B + B')) := by ring
    have i2 : (1 + 2 * e) * (23 * σ ^ 2 + (1 + 2 * e) ^ 2 * (l * l₁)) =
        (1 + 2 * e) * 23 * σ ^ 2 + (1 + 2 * e) ^ 3 * (l * l₁) := by ring
    have i3 : l₁ * ((1 + 1 / N - 7 * e) * l) = l * l₁ * (1 / N - 14 * e) + (1 + 7 * e) * (l * l₁) := by
      ring
    rw [i1] at low
    rw [i2] at h1
    rw [i3] at low
    linarith
  have k2 : l * l₁ ≤ 48 * σ ^ 2 * N := by
    have h1 : 1 / 2 ≤ (1 / N - 14 * e) * N := by
      have : (1 / N - 14 * e) * N = 1 - 14 * (e * N) := by field_simp
      rw [this]; linarith
    have h2 := mul_le_mul_of_nonneg_right k1 N0.le
    have h3 := mul_le_mul_of_nonneg_left h1 lll
    have i1 : l * l₁ * (1 / N - 14 * e) * N = l * l₁ * ((1 / N - 14 * e) * N) := by ring
    rw [i1] at h2
    linarith
  have k3 : σ ^ 2 * N ^ 2 = 4 * s ^ 2 := by rw [← mul_pow, hσ]; ring
  have k4 : l * l₁ * N ≤ 192 * s ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right k2 N0.le
    have i1 : 48 * σ ^ 2 * N * N = 48 * (σ ^ 2 * N ^ 2) := by ring
    rw [i1, k3] at h1; linarith
  have k5 : l * l ≤ l * (l₁ + 2 * σ) := mul_le_mul_of_nonneg_left ll l0
  have k6 : σ * N * l ≤ 2 * s * (3 * s) := by
    rw [hσ]; exact mul_le_mul_of_nonneg_left l3 (by linarith)
  have k7 := mul_le_mul_of_nonneg_right k5 N0.le
  have i1 : l * (l₁ + 2 * σ) * N = l * l₁ * N + 2 * (σ * N * l) := by ring
  have i2 : l ^ 2 * N = l * l * N := by ring
  rw [i2]
  rw [i1] at k7
  have i3 : 2 * s * (3 * s) = 6 * s ^ 2 := by ring
  rw [i3] at k6
  linarith

/-- **Points that are almost midpoints of the same two points are close to one another.** -/
theorem almost_unique (pt : Ptolemy Y) (int : HasInterp Y) {N : ℕ} (hN : 32 ≤ N) {p z x y : Y} {s : ℝ}
    (hs : 0 < s) (pz : dist p z = 2 * s) (px : dist p x ≤ s * (1 + 2 / (N : ℝ) ^ 2))
    (xz : dist x z ≤ s * (1 + 2 / (N : ℝ) ^ 2)) (py : dist p y ≤ s * (1 + 2 / (N : ℝ) ^ 2))
    (yz : dist y z ≤ s * (1 + 2 / (N : ℝ) ^ 2)) : dist x y ^ 2 * N ≤ 204 * s ^ 2 := by
  have N32 : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have N0 : (0 : ℝ) < N := by linarith
  set e : ℝ := 1 / (N : ℝ) ^ 2 with he
  have eN : e * (N : ℝ) ^ 2 = 1 := by rw [he]; field_simp
  have e0 : 0 < e := by positivity
  have e2 : 2 / (N : ℝ) ^ 2 = 2 * e := by rw [he]; ring
  rw [e2] at px xz py yz
  have eb : e ≤ 1 / 1024 := by
    rw [he, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (32 : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) N32 2
    linarith
  obtain ⟨-, -, c3⟩ := arith_a e0 eb
  -- the two interpolation maps
  obtain ⟨R, S, ⟨T⟩, hS, hR⟩ := int 2 (2 / (1 + 2 * e)) le_rfl (by positivity) (by
    rw [div_lt_iff₀ (by positivity)]; push_cast; linarith)
  obtain ⟨R', S', ⟨T'⟩, hS', hR'⟩ := int N (N / (1 + e)) (by omega) (by positivity) (by
    rw [div_lt_iff₀ (by positivity), mul_add, mul_one]; linarith [mul_pos N0 e0])
  have S1 : S ≤ 1 / 2 + e := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)] at hS; linarith
  have R1 : R ≤ 1 / 2 + e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hR
    push_cast at hR; linarith
  have S1' : S' * N ≤ 1 + e := by
    rw [div_mul_eq_mul_div, div_le_one (by positivity)] at hS'; linarith
  have R1' : R' * N ≤ (N - 1) * (1 + e) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hR'; linarith
  have pz0 : 0 < dist p z := by rw [pz]; linarith
  have RS := T.one_le pz0
  set σ : ℝ := 2 * s / N with hσ
  have σN : σ * N = 2 * s := by rw [hσ]; field_simp
  have σ0 : 0 < σ := by positivity
  -- a small step from `x` and from `y` towards `z`
  set x₁ := T'.f x z with hx₁
  set y₁ := T'.f y z with hy₁
  have step : ∀ {w : Y}, dist w z ≤ s * (1 + 2 * e) → dist (T'.f w z) w ≤ σ ∧
      dist (T'.f w z) z ≤ (1 - 1 / N + 4 * e) * s := by
    intro w hw
    constructor
    · rw [T'.dist_left]
      refine le_of_mul_le_mul_right ?_ N0
      rw [σN]
      have h1 : S' * N * dist w z ≤ (1 + e) * (s * (1 + 2 * e)) :=
        mul_le_mul S1' hw dist_nonneg (by linarith)
      have h2 := mul_le_mul_of_nonneg_right c3 hs.le
      have i1 : S' * dist w z * N = S' * N * dist w z := by ring
      have i2 : (1 + e) * (s * (1 + 2 * e)) = (1 + e) * (1 + 2 * e) * s := by ring
      rw [i1]; rw [i2] at h1; linarith
    · rw [T'.dist_right]
      have h1 : R' ≤ 1 - 1 / N + e := by
        have : (N - 1) * (1 + e) / N ≤ 1 - 1 / N + e := by
          rw [div_le_iff₀ N0]
          have h1 : (1 - 1 / (N : ℝ) + e) * N = N - 1 + e * N := by field_simp
          have h2 : ((N : ℝ) - 1) * (1 + e) = N - 1 + e * N - e := by ring
          rw [h1, h2]; linarith
        exact ((le_div_iff₀ N0).2 R1').trans this
      have iN : 0 < 1 / (N : ℝ) := by positivity
      have iN1 : 1 / (N : ℝ) ≤ 1 / 32 := by
        rw [div_le_div_iff₀ N0 (by norm_num)]; linarith
      have h2 : R' * dist w z ≤ (1 - 1 / N + e) * (s * (1 + 2 * e)) :=
        mul_le_mul h1 hw dist_nonneg (by linarith)
      have h3 : (1 - 1 / N + e) * (1 + 2 * e) ≤ 1 - 1 / N + 4 * e := by
        have i1 : (1 - 1 / (N : ℝ) + e) * (1 + 2 * e) =
          1 - 1 / N + 3 * e - 2 * (1 / N * e) + 2 * (e * e) := by ring
        have i2 : 0 < 1 / (N : ℝ) * e := mul_pos iN e0
        have i3 : e * e ≤ 1 / 1024 * e := mul_le_mul_of_nonneg_right eb e0.le
        rw [i1]; linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hs.le
      have i1 : (1 - 1 / (N : ℝ) + e) * (s * (1 + 2 * e)) = (1 - 1 / N + e) * (1 + 2 * e) * s := by ring
      rw [i1] at h2; linarith
  obtain ⟨xx, x1z⟩ := step xz
  obtain ⟨yy, y1z⟩ := step yz
  set m := T.f x y with hm
  set m₁ := T.f x₁ y₁ with hm₁
  have R0 := T.R0
  have S0 := T.S0.le
  have iN : 0 < 1 / (N : ℝ) := by positivity
  have iN1 : 1 / (N : ℝ) ≤ 1 / 32 := by rw [div_le_div_iff₀ N0 (by norm_num)]; linarith
  have zm : dist z m₁ ≤ (1 - 1 / N + 7 * e) * s := by
    have h1 := T.two z z x₁ y₁
    rw [T.same, dist_comm z x₁, dist_comm z y₁] at h1
    have h2 : R * dist x₁ z ≤ (1 / 2 + e) * ((1 - 1 / N + 4 * e) * s) :=
      mul_le_mul R1 x1z dist_nonneg (by linarith)
    have h3 : S * dist y₁ z ≤ (1 / 2 + e) * ((1 - 1 / N + 4 * e) * s) :=
      mul_le_mul S1 y1z dist_nonneg (by linarith)
    have h4 : (1 + 2 * e) * (1 - 1 / N + 4 * e) ≤ 1 - 1 / N + 7 * e := by
      have i1 : (1 + 2 * e) * (1 - 1 / (N : ℝ) + 4 * e) =
        1 - 1 / N + 6 * e - 2 * (1 / N * e) + 8 * (e * e) := by ring
      have i2 : 0 < 1 / (N : ℝ) * e := mul_pos iN e0
      have i3 : e * e ≤ 1 / 1024 * e := mul_le_mul_of_nonneg_right eb e0.le
      rw [i1]; linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hs.le
    have i1 : (1 / 2 + e) * ((1 - 1 / (N : ℝ) + 4 * e) * s) + (1 / 2 + e) * ((1 - 1 / N + 4 * e) * s) =
      (1 + 2 * e) * (1 - 1 / N + 4 * e) * s := by ring
    linarith
  have pm : (1 + 1 / N - 7 * e) * s ≤ dist p m₁ := by
    have := dist_triangle p m₁ z
    rw [pz, dist_comm m₁ z] at this
    have i1 : (1 + 1 / (N : ℝ) - 7 * e) * s = 2 * s - (1 - 1 / N + 7 * e) * s := by ring
    rw [i1]; linarith
  have dm : dist m m₁ ≤ 2 * σ := by
    have h1 := T.two x y x₁ y₁
    rw [dist_comm x x₁, dist_comm y y₁] at h1
    have h2 : R * dist x₁ x ≤ (1 / 2 + e) * σ := mul_le_mul R1 xx dist_nonneg (by linarith)
    have h3 : S * dist y₁ y ≤ (1 / 2 + e) * σ := mul_le_mul S1 yy dist_nonneg (by linarith)
    have h4 : e * σ ≤ 1 / 1024 * σ := mul_le_mul_of_nonneg_right eb σ0.le
    have i1 : (1 / 2 + e) * σ = 1 / 2 * σ + e * σ := by ring
    rw [i1] at h2 h3; linarith
  have mx : dist m x = S * dist x y := T.dist_left x y
  have my : dist m y = R * dist x y := T.dist_right x y
  have mx1 : dist m₁ x₁ = S * dist x₁ y₁ := T.dist_left _ _
  have my1 : dist m₁ y₁ = R * dist x₁ y₁ := T.dist_right _ _
  have dm' : dist m₁ m ≤ 2 * σ := by rw [dist_comm]; exact dm
  refine almost_arith (e := e) (σ := σ) (l₁ := dist x₁ y₁) (A := dist m x₁) (A' := dist m y₁)
    (B := dist m₁ x) (B' := dist m₁ y) (R := R) (S := S) (dm := dist m m₁) N32 eN hs σN dist_nonneg
    dist_nonneg ?_ ?_ dist_nonneg dist_nonneg R1 S1 RS R0 S0 dm
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 := dist_triangle x p y
    rw [dist_comm x p] at h1
    have h2 : s * e ≤ s * (1 / 1024) := mul_le_mul_of_nonneg_left eb hs.le
    have i1 : s * (1 + 2 * e) = s + 2 * (s * e) := by ring
    rw [i1] at px py; linarith
  · have h1 := dist_triangle x x₁ y
    have h2 := dist_triangle x₁ y₁ y
    rw [dist_comm x x₁] at h1; linarith
  · have := dist_triangle x₁ m y₁
    rwa [dist_comm x₁ m] at this
  · have h1 := pt p m₁ x y
    have h2 : dist p x * dist m₁ y ≤ s * (1 + 2 * e) * dist m₁ y :=
      mul_le_mul_of_nonneg_right px dist_nonneg
    have h3 : dist p y * dist m₁ x ≤ s * (1 + 2 * e) * dist m₁ x :=
      mul_le_mul_of_nonneg_right py dist_nonneg
    have h4 := mul_le_mul_of_nonneg_right pm (dist_nonneg (x := x) (y := y))
    have h5 : s * ((1 + 1 / N - 7 * e) * dist x y) ≤ s * ((1 + 2 * e) * (dist m₁ x + dist m₁ y)) := by
      have i1 : s * ((1 + 1 / (N : ℝ) - 7 * e) * dist x y) = (1 + 1 / N - 7 * e) * s * dist x y := by
        ring
      have i2 : s * ((1 + 2 * e) * (dist m₁ x + dist m₁ y)) =
        s * (1 + 2 * e) * dist m₁ y + s * (1 + 2 * e) * dist m₁ x := by ring
      rw [i1, i2]; linarith
    exact le_of_mul_le_mul_left h5 hs
  · -- Ptolemy for `m`, `x₁`, `m₁`, `x`
    have h1 := pt m x₁ m₁ x
    rw [mx, dist_comm x₁ m₁, mx1] at h1
    refine h1.trans ?_
    have : dist m m₁ * dist x₁ x ≤ dist m m₁ * σ := mul_le_mul_of_nonneg_left xx dist_nonneg
    linarith
  · have h1 := pt m y₁ m₁ y
    rw [my, dist_comm y₁ m₁, my1] at h1
    refine h1.trans ?_
    have : dist m m₁ * dist y₁ y ≤ dist m m₁ * σ := mul_le_mul_of_nonneg_left yy dist_nonneg
    linarith
  · have := dist_triangle m x x₁
    rw [mx, dist_comm x x₁] at this; linarith
  · have := dist_triangle m x₁ x
    rw [mx] at this; linarith
  · have := dist_triangle m y y₁
    rw [my, dist_comm y y₁] at this; linarith
  · have := dist_triangle m y₁ y
    rw [my] at this; linarith
  · have := dist_triangle m₁ m x
    rw [mx] at this; linarith
  · have := dist_triangle m m₁ x
    rw [mx] at this; linarith
  · have := dist_triangle m₁ m y
    rw [my] at this; linarith
  · have := dist_triangle m m₁ y
    rw [my] at this; linarith

end

end ChainLaw
