import Shared.Table.Hurwitz

/-!
# The identities of Moufang

For a product in which lengths multiply, `(u x)(y u) = u (x y) u` and its two relatives.  They are used
for the symmetries of the octonion plane.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.LengthMul

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] (C : LengthMul K)

theorem conj_norm (x : K) : ‖C.conj x‖ = ‖x‖ := by
  have h : ‖C.conj x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, C.conj_inner, C.conj_conj, real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- `x̄(x y) = |x|² y` -/
theorem cancel_left (x y : K) : C.mul (C.conj x) (C.mul x y) = ‖x‖ ^ 2 • y := by
  have h := C.alt_left x x y
  rw [real_inner_self_eq_norm_sq] at h
  have : (2 : ℝ) • (C.mul (C.conj x) (C.mul x y) - ‖x‖ ^ 2 • y) = 0 := by
    linear_combination (norm := module) h
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left two_ne_zero)

/-- `x (x̄ y) = |x|² y` -/
theorem cancel_left' (x y : K) : C.mul x (C.mul (C.conj x) y) = ‖x‖ ^ 2 • y := by
  have := C.cancel_left (C.conj x) y
  rwa [C.conj_conj, C.conj_norm] at this

/-- `(y x) x̄ = |x|² y` -/
theorem cancel_right (x y : K) : C.mul (C.mul y x) (C.conj x) = ‖x‖ ^ 2 • y := by
  have h := C.alt_right x x y
  rw [real_inner_self_eq_norm_sq] at h
  have : (2 : ℝ) • (C.mul (C.mul y x) (C.conj x) - ‖x‖ ^ 2 • y) = 0 := by
    linear_combination (norm := module) h
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left two_ne_zero)

/-- `(y x̄) x = |x|² y` -/
theorem cancel_right' (x y : K) : C.mul (C.mul y (C.conj x)) x = ‖x‖ ^ 2 • y := by
  have := C.cancel_right (C.conj x) y
  rwa [C.conj_conj, C.conj_norm] at this

/-- `u x u`, by its formula. -/
def sand (u x : K) : K := (2 * ⟪x, C.conj u⟫_ℝ) • u - ‖u‖ ^ 2 • C.conj x

/-- **The middle identity**: `(u x)(y u) = u (x y) u`. -/
theorem moufang (u x y : K) : C.mul (C.mul u x) (C.mul y u) = C.sand u (C.mul x y) := by
  refine ext_inner_right ℝ fun t => ?_
  have h := C.exch u x t (C.mul (C.conj u) (C.conj y))
  rw [C.adj_right (C.mul u x), C.conj_mul]
  have e1 : ⟪C.mul t x, C.mul u (C.mul (C.conj u) (C.conj y))⟫_ℝ =
      ‖u‖ ^ 2 * ⟪C.conj (C.mul x y), t⟫_ℝ := by
    rw [C.cancel_left', real_inner_smul_right, C.adj_right t x, C.conj_mul, real_inner_comm t]
  have e2 : ⟪x, C.mul (C.conj u) (C.conj y)⟫_ℝ = ⟪C.mul x y, C.conj u⟫_ℝ := by
    rw [C.adj_right x y]
  rw [e1, e2] at h
  unfold sand
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
  linear_combination h

theorem sand_eq (u x : K) : C.mul (C.mul u x) u = C.sand u x := by
  have := C.moufang u x C.one
  rwa [C.one_mul, C.mul_one] at this

/-- **The left identity**: `(u x u) y = u (x (u y))`. -/
theorem moufang_left (u x y : K) : C.mul (C.sand u x) y = C.mul u (C.mul x (C.mul u y)) := by
  refine ext_inner_right ℝ fun t => ?_
  have h := C.exch x (C.mul u y) (C.conj u) t
  rw [C.cancel_left, real_inner_smul_left] at h
  rw [C.adj_left u, sand, map_sub, map_smul, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.smul_apply, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    C.adj_left (C.conj x), C.conj_conj]
  linear_combination -h

theorem conj_sand (u x : K) : C.conj (C.sand u x) = C.sand (C.conj u) (C.conj x) := by
  rw [← C.sand_eq, C.conj_mul, C.conj_mul]
  have := C.moufang (C.conj u) C.one (C.conj x)
  rwa [C.mul_one, C.one_mul] at this

/-- **The right identity**: `y (u x u) = ((y u) x) u`. -/
theorem moufang_right (u x y : K) : C.mul y (C.sand u x) = C.mul (C.mul (C.mul y u) x) u := by
  have h := congrArg C.conj (C.moufang_left (C.conj u) (C.conj x) (C.conj y))
  rw [C.conj_mul, ← C.conj_sand, C.conj_conj, C.conj_conj, C.conj_mul, C.conj_conj, C.conj_mul,
    C.conj_conj, C.conj_mul, C.conj_conj, C.conj_conj] at h
  exact h

theorem sand_inner {u : K} (hu : ‖u‖ = 1) (x y : K) : ⟪C.sand u x, C.sand u y⟫_ℝ = ⟪x, y⟫_ℝ := by
  rw [← C.sand_eq, ← C.sand_eq, C.inner_right, C.inner_left, hu]; ring

theorem sand_sand {u : K} (hu : ‖u‖ = 1) (x : K) : C.sand u (C.sand (C.conj u) x) = x := by
  rw [← C.sand_eq, ← C.sand_eq (C.conj u)]
  -- `u ((ū x) ū) = x ū`, by the middle identity
  have h2 := C.moufang (C.conj u) x C.one
  rw [C.one_mul, C.mul_one] at h2
  rw [h2]
  have e : C.mul u (C.sand (C.conj u) x) = C.mul x (C.conj u) := by
    have h3 := C.moufang (C.conj u) C.one x
    rw [C.one_mul, C.mul_one] at h3
    rw [← h3, C.cancel_left', hu, one_pow, one_smul]
  rw [e, C.cancel_right', hu, one_pow, one_smul]

end ChainLaw.LengthMul
