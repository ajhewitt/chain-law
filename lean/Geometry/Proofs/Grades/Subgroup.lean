import Mathlib.Analysis.InnerProductSpace.Basic
import Shared.Grade.Midpoint

/-!
# A dense part with interpolation maps is an additive subgroup

Part of `Geometry.line_as_space`: let `Y` be a
dense part of a real inner product space `E`, with an interpolation map that is onto in both variables.  Then
`f(u, v) = f(u, o) + f(o, v)`, and `Y` is an additive subgroup of `E`.  The proof uses one interpolation map and
not a sequence of them.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw

variable {Y : Type*} [MetricSpace Y] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- a map that multiplies distances and keeps the origin multiplies the distances from multiples as well -/
theorem norm_sub_smul_of_dist {ι φ : Y → E} {R : ℝ} {o : Y} (ho : ι o = 0) (hφ : φ o = 0) (h : ∀ x y, ‖φ x - φ y‖ = R * ‖ι x - ι y‖) (x y : Y) (c : ℝ) :
    ‖φ x - c • φ y‖ ^ 2 = R ^ 2 * ‖ι x - c • ι y‖ ^ 2 := by
  have n : ∀ x, ‖φ x‖ ^ 2 = R ^ 2 * ‖ι x‖ ^ 2 := fun x => by
    have := h x o; rw [ho, hφ, sub_zero, sub_zero] at this; rw [this, mul_pow]
  have i : ⟪φ x, φ y⟫_ℝ = R ^ 2 * ⟪ι x, ι y⟫_ℝ := by
    have h1 := norm_sub_sq_real (φ x) (φ y)
    have h2 := norm_sub_sq_real (ι x) (ι y)
    rw [h, mul_pow, n, n] at h1
    rw [h2] at h1
    linarith
  rw [norm_sub_sq_real, norm_sub_sq_real, inner_smul_right, inner_smul_right, norm_smul, norm_smul, mul_pow, mul_pow, n, n, i]
  ring

/-- **`f(u, v) = f(u, o) + f(o, v)`** -/
theorem Interp.add {ι : Y → E} (iso : ∀ x y, ‖ι x - ι y‖ = dist x y) (dense : DenseRange ι) {o : Y} (ho : ι o = 0) {R S : ℝ} (T : Interp Y R S) (u v : Y) :
    ι (T.f u v) = ι (T.f u o) + ι (T.f o v) := by
  -- the difference is bounded in `u`
  have bd : ∀ w, ‖(ι (T.f w v) - ι (T.f o v)) - ι (T.f w o)‖ ≤ 2 * (S * dist v o) := fun w => by
    have e : (ι (T.f w v) - ι (T.f o v)) - ι (T.f w o) = (ι (T.f w v) - ι (T.f w o)) - (ι (T.f o v) - ι (T.f o o)) := by rw [T.same o, ho]; abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    rw [iso, iso, T.right, T.right]; linarith
  have s1 : ∀ x y, ‖(ι (T.f x v) - ι (T.f o v)) - (ι (T.f y v) - ι (T.f o v))‖ = R * ‖ι x - ι y‖ := fun x y => by
    rw [sub_sub_sub_cancel_right, iso, T.left, iso]
  have s2 : ∀ x y, ‖ι (T.f x o) - ι (T.f y o)‖ = R * ‖ι x - ι y‖ := fun x y => by rw [iso, T.left, iso]
  have z1 : ι (T.f o v) - ι (T.f o v) = 0 := sub_self _
  have z2 : ι (T.f o o) = 0 := by rw [T.same]; exact ho
  set δ := (ι (T.f u v) - ι (T.f o v)) - ι (T.f u o) with hδ
  have key : ∀ N : ℕ, N * ‖δ‖ ≤ 2 * R + 2 * (S * dist v o) := fun N => by
    obtain ⟨w, hw⟩ := dense.exists_dist_lt ((N : ℝ) • ι u) one_pos
    have hw : ‖ι w - (N : ℝ) • ι u‖ ≤ 1 := by rw [dist_comm, dist_eq_norm] at hw; exact hw.le
    have sq : ∀ {a b : ℝ}, 0 ≤ a → a ^ 2 = R ^ 2 * b ^ 2 → 0 ≤ b → b ≤ 1 → a ≤ R := fun {a b} a0 e b0 b1 => by
      have : a = R * b := by rw [← mul_pow] at e; exact (pow_left_inj₀ a0 (mul_nonneg T.R0 b0) two_ne_zero).1 e
      rw [this]; exact mul_le_of_le_one_right T.R0 b1
    have a1 := sq (norm_nonneg _) (norm_sub_smul_of_dist (φ := fun x => ι (T.f x v) - ι (T.f o v)) ho z1 s1 w u N) (norm_nonneg _) hw
    have a2 := sq (norm_nonneg _) (norm_sub_smul_of_dist (φ := fun x => ι (T.f x o)) ho z2 s2 w u N) (norm_nonneg _) hw
    have e : (N : ℝ) • δ = -((ι (T.f w v) - ι (T.f o v)) - (N : ℝ) • (ι (T.f u v) - ι (T.f o v))) + (ι (T.f w o) - (N : ℝ) • ι (T.f u o)) +
        ((ι (T.f w v) - ι (T.f o v)) - ι (T.f w o)) := by
      rw [hδ, smul_sub]; abel
    have : ‖(N : ℝ) • δ‖ ≤ R + R + 2 * (S * dist v o) := by
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ a2)) (bd w))
      rw [norm_neg]; exact a1
    rw [norm_smul, Real.norm_natCast] at this
    linarith
  have δ0 : δ = 0 := by
    by_contra k
    have p := norm_pos_iff.2 k
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * R + 2 * (S * dist v o)) / ‖δ‖)
    rw [div_lt_iff₀ p] at hN
    exact absurd (key N) (not_le.2 hN)
  rw [hδ, sub_sub, sub_eq_zero] at δ0
  rw [δ0, add_comm]

/-- **The part is an additive subgroup.** -/
theorem Interp.subgroup {ι : Y → E} (iso : ∀ x y, ‖ι x - ι y‖ = dist x y) (dense : DenseRange ι) {o : Y} (ho : ι o = 0) {R S : ℝ} (T : Interp Y R S) (sur' : ∀ v z, ∃ u, T.f u v = z) :
    (∀ x y, ∃ z, ι z = ι x + ι y) ∧ ∀ x, ∃ z, ι z = -ι x := by
  constructor
  · intro x y
    obtain ⟨u, hu⟩ := sur' o x
    obtain ⟨v, hv⟩ := T.sur o y
    exact ⟨T.f u v, by rw [T.add iso dense ho, hu, hv]⟩
  · intro x
    obtain ⟨u, hu⟩ := sur' o x
    obtain ⟨v, hv⟩ := T.sur u o
    refine ⟨T.f o v, ?_⟩
    have := T.add iso dense ho u v
    rw [hv, ho, hu] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm

end ChainLaw
