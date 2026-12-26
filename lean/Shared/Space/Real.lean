import Shared.Space.Embedding

/-!
# Real numbers among the scalars

Over `K = ℝ`, `ℂ` or `ℍ` the real numbers commute with all scalars, and an inner product is real on real
combinations of orthonormal vectors.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  [AddCommGroup V] [Module Kᵐᵒᵖ V]

/-- a real number as a scalar -/
abbrev rk (r : ℝ) : K := algebraMap ℝ K r

theorem rk_comm (r : ℝ) (z : K) : rk r * z = z * rk r := Algebra.commutes r z

theorem rk_inj {r s : ℝ} (h : (rk r : K) = rk s) : r = s := (algebraMap ℝ K).injective h

theorem rk_zero {r : ℝ} : (rk r : K) = 0 ↔ r = 0 := map_eq_zero _

theorem rk_norm (r : ℝ) : ‖(rk r : K)‖ = |r| := by rw [norm_algebraMap', Real.norm_eq_abs]

theorem rk_ne {r : ℝ} (h : r ≠ 0) : (rk r : K) ≠ 0 := fun k => h (rk_zero.1 k)

theorem rk_mul (a b : ℝ) : (rk (a * b) : K) = rk a * rk b := map_mul _ _ _

theorem rk_one : (rk 1 : K) = 1 := map_one _

theorem rk_z : (rk 0 : K) = 0 := map_zero _

/-- `star` fixes the real numbers -/
theorem star_rk (r : ℝ) : star (rk r : K) = rk r := by
  by_cases h : r = 0
  · rw [h]; show star (algebraMap ℝ K 0) = algebraMap ℝ K 0; rw [map_zero, star_zero]
  have h1 := Scalars.star_mul_self' (rk r : K)
  rw [rk_norm, sq_abs, pow_two, map_mul] at h1
  exact mul_right_cancel₀ (fun k => h (rk_zero.1 k)) h1

theorem star_mul_self (z : K) : star z * z = rk (‖z‖ ^ 2) := Scalars.star_mul_self' z

theorem norm_star (z : K) : ‖star z‖ = ‖z‖ := by
  by_cases h : z = 0
  · rw [h, star_zero]
  have h1 := congrArg norm (star_mul_self z)
  rw [norm_mul, rk_norm, abs_of_nonneg (sq_nonneg _), pow_two] at h1
  exact mul_right_cancel₀ (norm_ne_zero_iff.2 h) h1

theorem mul_star_self (z : K) : z * star z = rk (‖z‖ ^ 2) := by
  have := star_mul_self (star z)
  rwa [star_star, norm_star] at this

variable (H : Herm K V)

variable {H} (I : H.Inner)

include I

theorem q_eq (v : V) : H.q v = rk (H.len v ^ 2) := by
  by_cases h : v = 0
  · subst h
    have : H.q 0 = 0 := H.zero_right 0
    unfold len; rw [this, norm_zero, Real.sqrt_zero]; simp
  · obtain ⟨r, r0, e⟩ := I v h
    have : ‖H.q v‖ = r := by rw [e]; exact (rk_norm r).trans (abs_of_pos r0)
    unfold len; rw [this, Real.sq_sqrt r0.le, e]

omit [Scalars K] I in
theorem len_nonneg (v : V) : 0 ≤ H.len v := Real.sqrt_nonneg _

theorem len_pos {v : V} (h : v ≠ 0) : 0 < H.len v := by
  refine lt_of_le_of_ne (len_nonneg v) fun e => H.q_ne h ?_
  rw [q_eq I, ← e]; simp

theorem len_zero {v : V} : H.len v = 0 ↔ v = 0 := by
  constructor
  · intro h; by_contra k; exact (len_pos I k).ne' h
  · rintro rfl; unfold len; rw [show H.q 0 = 0 from H.zero_right 0, norm_zero, Real.sqrt_zero]

theorem len_smul (v : V) (a : K) : H.len (v <• a) = H.len v * ‖a‖ := by
  have h : H.q (v <• a) = rk ((H.len v * ‖a‖) ^ 2) := by
    rw [H.q_smul, q_eq I, ← rk_comm, mul_assoc, star_mul_self, ← map_mul, mul_pow]
  unfold len at h ⊢
  rw [h, rk_norm, abs_of_nonneg (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- a unit vector on the ray of a vector -/
theorem exists_unit {v : V} (h : v ≠ 0) : ∃ u : V, H.len u = 1 ∧ v = u <• (rk (H.len v) : K) := by
  have h0 := len_pos I h
  refine ⟨v <• (rk (H.len v)⁻¹ : K), ?_, ?_⟩
  · rw [len_smul I, rk_norm, abs_of_pos (inv_pos.2 h0), mul_inv_cancel₀ h0.ne']
  · have : (rk (H.len v)⁻¹ : K) * rk (H.len v) = 1 := by
      show algebraMap ℝ K _ * algebraMap ℝ K _ = 1
      rw [← map_mul, inv_mul_cancel₀ h0.ne', map_one]
    rw [← smul_mul, this, smul_one']

omit I [Scalars K] in
theorem unit_ne {u : V} (h : H.len u = 1) : u ≠ 0 := by
  rintro rfl
  unfold len at h
  rw [show H.q 0 = 0 from H.zero_right 0, norm_zero, Real.sqrt_zero] at h
  exact zero_ne_one h

theorem unit_form {u : V} (h : H.len u = 1) : H.form u u = 1 := by
  have := q_eq I u
  rw [h, one_pow] at this
  exact this.trans (map_one (algebraMap ℝ K))

theorem len_eq_one {u : V} (h : H.form u u = 1) : H.len u = 1 := by
  unfold len; rw [show H.q u = 1 from h, norm_one, Real.sqrt_one]

omit [Scalars K] in
theorem form_smul_rk (u v : V) (r : ℝ) : H.form u (v <• (rk r : K)) = H.form u v * rk r := H.smul_right _ _ _

omit I in
theorem form_rk_smul (u v : V) (r : ℝ) : H.form (u <• (rk r : K)) v = rk r * H.form u v := by
  rw [H.smul_left, star_rk]

/-! ### Real combinations of orthonormal vectors -/

variable {n : ℕ}

variable (H) in
omit [Scalars K] [NormedAlgebra ℝ K] I in
/-- an orthonormal family -/
def ON (b : Fin n → V) : Prop := ∀ i j, H.form (b i) (b j) = if i = j then 1 else 0

omit [Scalars K] [StarRing K] I in
/-- a real combination -/
def lc (b : Fin n → V) (x : Fin n → ℝ) : V := ∑ i, b i <• (rk (x i) : K)

omit I in
theorem form_lc {b : Fin n → V} (h : H.ON b) (x y : Fin n → ℝ) :
    H.form (lc (K := K) b x) (lc (K := K) b y) = rk (∑ i, x i * y i) := by
  unfold lc
  rw [H.form_sum_left]
  have : ∀ i, H.form (b i <• (rk (x i) : K)) (∑ j, b j <• (rk (y j) : K)) = rk (x i * y i) := by
    intro i
    rw [H.form_sum_right, Finset.sum_eq_single i]
    · rw [H.smul_right, form_rk_smul, h, if_pos rfl, mul_one]; exact (map_mul (algebraMap ℝ K) _ _).symm
    · intro j _ ji
      rw [H.smul_right, form_rk_smul, h, if_neg (Ne.symm ji), mul_zero, zero_mul]
    · intro k; exact absurd (Finset.mem_univ i) k
  rw [Finset.sum_congr rfl fun i _ => this i]
  exact (map_sum (algebraMap ℝ K) _ _).symm

end ChainLaw.Herm
