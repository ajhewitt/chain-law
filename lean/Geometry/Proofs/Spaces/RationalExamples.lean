import Geometry.Proofs.Spaces.Diag
import Geometry.Proofs.Spaces.Rational

/-!
# Three rational forms

`Geometry.two_types`, `Geometry.three_rational_forms` and `Geometry.another_law`: the
forms `v₁² + v₂² + v₃²`, `v₁² + v₂² + 3v₃²` and `v₁² + v₂² - 3v₃²` on `ℚ³`.
-/

set_option autoImplicit false

open scoped RightActions Quaternion

namespace ChainLaw

namespace Herm

local notation "mx" => Max.max (α := ℝ)

/-! ### The prime 3 -/

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- `‖x² + y²‖ = max(‖x‖², ‖y‖²)` over `ℚ₃`, because `-1` is not a square modulo `3` -/
theorem sq_add_sq_three (x y : ℚ_[3]) : ‖x * x + y * y‖ = mx (‖x‖ * ‖x‖) (‖y‖ * ‖y‖) := by
  by_cases e : ‖x‖ = ‖y‖
  · by_cases y0 : y = 0
    · have x0 : x = 0 := by rw [y0, norm_zero] at e; exact norm_eq_zero.1 e
      rw [x0, y0]; simp
    have ny : 0 < ‖y‖ := norm_pos_iff.2 y0
    -- the quotient is a unit
    have u1 : ‖x / y‖ = 1 := by rw [norm_div, e, div_self ny.ne']
    let u : ℤ_[3] := ⟨x / y, u1.le⟩
    have h : ‖u * u + 1‖ = 1 := by
      rw [unit_iff, map_add, map_mul, map_one]
      have : ∀ a : ZMod 3, a * a + 1 ≠ 0 := by decide
      exact this _
    have h' : ‖x / y * (x / y) + 1‖ = 1 := h
    have : x * x + y * y = (x / y * (x / y) + 1) * (y * y) := by field_simp
    rw [this, norm_mul, h', one_mul, norm_mul, e, max_self]
  · have ne : ‖x * x‖ ≠ ‖y * y‖ := by
      rw [norm_mul, norm_mul]
      intro k
      exact e ((mul_self_inj (norm_nonneg _) (norm_nonneg _)).1 k)
    rw [Padic.add_eq_max_of_ne ne, norm_mul, norm_mul]

/-- the forms `x² + y² ± 3z²` have no nonzero zero over `ℚ₃` -/
theorem no_zero_three {d : ℚ_[3]} (hd : ‖d‖ = (3 : ℝ)⁻¹) (x y z : ℚ_[3]) (h : x * x + y * y + d * (z * z) = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have e : x * x + y * y = -(d * (z * z)) := by linear_combination h
  have n := congrArg norm e
  rw [sq_add_sq_three, norm_neg, norm_mul, norm_mul, hd] at n
  have l0 : (3 : ℝ) ≠ 0 := by norm_num
  by_cases z0 : z = 0
  · rw [z0, norm_zero, mul_zero, mul_zero] at n
    have hx : ‖x‖ * ‖x‖ ≤ 0 := by rw [← n]; exact le_max_left _ _
    have hy : ‖y‖ * ‖y‖ ≤ 0 := by rw [← n]; exact le_max_right _ _
    exact ⟨norm_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm hx (mul_self_nonneg _))),
      norm_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm hy (mul_self_nonneg _))), z0⟩
  exfalso
  -- the parities of the valuations differ
  obtain ⟨k, hk⟩ := exists_norm z0
  have inj : Function.Injective fun n : ℤ => (3 : ℝ) ^ n := zpow_right_injective₀ (by norm_num) (by norm_num)
  have r : (3 : ℝ)⁻¹ * (‖z‖ * ‖z‖) = (3 : ℝ) ^ (2 * k - 1) := by
    rw [hk, two_mul, zpow_sub₀ l0, zpow_add₀ l0, zpow_one]; push_cast; ring
  rw [r] at n
  have sq : ∀ {t : ℚ_[3]}, ‖t‖ * ‖t‖ = (3 : ℝ) ^ (2 * k - 1) → False := by
    intro t ht
    have t0 : t ≠ 0 := fun h => by
      rw [h, norm_zero, mul_zero] at ht
      exact zpow_ne_zero (2 * k - 1) l0 ht.symm
    obtain ⟨m, hm⟩ := exists_norm t0
    rw [hm] at ht
    have : (3 : ℝ) ^ (2 * m) = (3 : ℝ) ^ (2 * k - 1) := by rw [← ht, two_mul, zpow_add₀ l0]; push_cast; rfl
    have := inj this
    omega
  rcases le_total (‖x‖ * ‖x‖) (‖y‖ * ‖y‖) with l | l
  · rw [max_eq_right l] at n; exact sq n
  · rw [max_eq_left l] at n; exact sq n

theorem norm_three : ‖((3 : ℚ) : ℚ_[3])‖ = (3 : ℝ)⁻¹ := by
  have := lad_prime 3
  unfold lad at this
  push_cast at this ⊢; exact this

/-! ### The three forms -/

/-- `v₁² + v₂² + v₃²` -/
def Q111 : Herm ℚ (Fin 3 → ℚ) := diag ![1, 1, 1] fun v h => by
  rw [Fin.sum_univ_three] at h
  simp only [Matrix.cons_val] at h
  have := mul_self_nonneg (v 0); have := mul_self_nonneg (v 1); have := mul_self_nonneg (v 2)
  have h0 : v 0 = 0 := mul_self_eq_zero.1 (by linarith)
  have h1 : v 1 = 0 := mul_self_eq_zero.1 (by linarith)
  have h2 : v 2 = 0 := mul_self_eq_zero.1 (by linarith)
  funext i; fin_cases i <;> assumption

/-- `v₁² + v₂² + 3v₃²` -/
def Q113 : Herm ℚ (Fin 3 → ℚ) := diag ![1, 1, 3] fun v h => by
  rw [Fin.sum_univ_three] at h
  simp only [Matrix.cons_val] at h
  have := mul_self_nonneg (v 0); have := mul_self_nonneg (v 1); have := mul_self_nonneg (v 2)
  have h0 : v 0 = 0 := mul_self_eq_zero.1 (by linarith)
  have h1 : v 1 = 0 := mul_self_eq_zero.1 (by linarith)
  have h2 : v 2 = 0 := mul_self_eq_zero.1 (by linarith)
  funext i; fin_cases i <;> assumption

/-- `v₁² + v₂² - 3v₃²` -/
def Q11m3 : Herm ℚ (Fin 3 → ℚ) := diag ![1, 1, -3] fun v h => by
  rw [Fin.sum_univ_three] at h
  simp only [Matrix.cons_val] at h
  have h' : ((v 0 : ℚ) : ℚ_[3]) * v 0 + v 1 * v 1 + ((-3 : ℚ) : ℚ_[3]) * (v 2 * v 2) = 0 := by
    have := congrArg (fun a : ℚ => (a : ℚ_[3])) h
    push_cast at this ⊢; linear_combination this
  have := no_zero_three (d := ((-3 : ℚ) : ℚ_[3])) (by rw [Rat.cast_neg, norm_neg]; exact norm_three) _ _ _ h'
  funext i; fin_cases i
  · exact_mod_cast this.1
  · exact_mod_cast this.2.1
  · exact_mod_cast this.2.2

theorem Q111_q (v : Fin 3 → ℚ) : Q111.q v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
  show ∑ i, (![1, 1, 1] : Fin 3 → ℚ) i * (v i * v i) = _; rw [Fin.sum_univ_three]; simp
theorem Q113_q (v : Fin 3 → ℚ) : Q113.q v = v 0 * v 0 + v 1 * v 1 + 3 * (v 2 * v 2) := by
  show ∑ i, (![1, 1, 3] : Fin 3 → ℚ) i * (v i * v i) = _; rw [Fin.sum_univ_three]; simp
theorem Q113_form (u v : Fin 3 → ℚ) : Q113.form u v = u 0 * v 0 + u 1 * v 1 + 3 * (u 2 * v 2) := by
  show ∑ i, (![1, 1, 3] : Fin 3 → ℚ) i * (u i * v i) = _; rw [Fin.sum_univ_three]; simp
theorem Q11m3_q (v : Fin 3 → ℚ) : Q11m3.q v = v 0 * v 0 + v 1 * v 1 - 3 * (v 2 * v 2) := by
  show ∑ i, (![1, 1, -3] : Fin 3 → ℚ) i * (v i * v i) = _; rw [Fin.sum_univ_three]; simp; ring

/-- the forms have no zero over `ℚ₃` -/
theorem Q113_nz (x : Fin 3 → ℚ_[3]) (h : ∑ i, ((Q113.q (Pi.single i 1) : ℚ) : ℚ_[3]) * (x i * x i) = 0) : x = 0 := by
  have q : ∀ i, Q113.q (Pi.single i 1) = ![1, 1, 3] i := fun i => diag_q_single i
  rw [Fin.sum_univ_three, q, q, q] at h
  simp only [Matrix.cons_val] at h
  have := no_zero_three (d := ((3 : ℚ) : ℚ_[3])) norm_three (x 0) (x 1) (x 2) (by rw [← h]; push_cast; ring)
  funext i; fin_cases i
  · exact this.1
  · exact this.2.1
  · exact this.2.2

theorem Q11m3_nz (x : Fin 3 → ℚ_[3]) (h : ∑ i, ((Q11m3.q (Pi.single i 1) : ℚ) : ℚ_[3]) * (x i * x i) = 0) : x = 0 := by
  have q : ∀ i, Q11m3.q (Pi.single i 1) = ![1, 1, -3] i := fun i => diag_q_single i
  rw [Fin.sum_univ_three, q, q, q] at h
  simp only [Matrix.cons_val] at h
  have := no_zero_three (d := ((-3 : ℚ) : ℚ_[3])) (by rw [Rat.cast_neg, norm_neg]; exact norm_three) (x 0) (x 1) (x 2)
    (by rw [← h]; push_cast; ring)
  funext i; fin_cases i
  · exact this.1
  · exact this.2.1
  · exact this.2.2

/-! ### Which possibilities they carry -/

/-- the scale of a gauge belongs to an odd prime at which the form has no zero, so not to a prime at which the
    coefficients are units -/
theorem scale_at {d : Fin 3 → ℚ} {an : ∀ v : Fin 3 → ℚ, ∑ i, d i * (v i * v i) = 0 → v = 0} {N : (Fin 3 → ℚ) → ℝ} {c : ℚ → ℝ}
    (G : (diag d an).IsGauge N c) (tr : ¬ IsTrivialScale c) : ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (σ : ℝ), 0 < σ ∧ ℓ ≠ 2 ∧
      (∀ a, c a = lad ℓ a ^ σ) ∧ ∃ i, lad ℓ (d i) ≠ 1 := by
  obtain ⟨e₁, e₂, e₃, h₁, h₂, h₃, o₁₂, o₁₃, o₂₃⟩ := exists_three (H := diag d an) (by rw [diag_dim])
  obtain ⟨ℓ, hℓ, σ, s0, hc⟩ := scale_padic G h₁ h₂ h₃ o₁₂ o₁₃ o₂₃ tr
  have odd := scale_odd G h₁ h₂ h₃ o₁₂ o₁₃ o₂₃ s0 hc
  refine ⟨ℓ, hℓ, σ, s0, odd, hc, ?_⟩
  by_contra k
  push Not at k
  obtain ⟨x, x0, hx⟩ := parity_zero (diag_basis (d := d) (h := an)) odd (j := id) Function.injective_id (m := fun _ => 0) (k := 0)
    fun i => by rw [diag_q_single]; simp only [id]; rw [k]; simp
  exact x0 (no_zero diag_basis G s0 hc x hx)

theorem lad_unit {ℓ : ℕ} [Fact ℓ.Prime] {n : ℕ} (h : ¬ ℓ ∣ n) : lad ℓ (n : ℚ) = 1 := by
  unfold lad
  rw [Rat.cast_natCast]
  have h1 := Padic.norm_int_le_one (p := ℓ) (n : ℤ)
  have h2 : ¬ ‖(n : ℚ_[ℓ])‖ < 1 := fun k => h (Padic.norm_natCast_lt_one_iff.1 k)
  push_cast at h1
  exact le_antisymm h1 (not_lt.1 h2)

/-- **`Geometry.three_rational_forms` (a)**: for `v₁² + v₂² + v₃²` the support is the only transition possibility. -/
theorem Q111_support {p : Point (Submodule ℚᵐᵒᵖ (Fin 3 → ℚ)) → Submodule ℚᵐᵒᵖ (Fin 3 → ℚ) → ℝ} (hp : Q111.ortho.IsPossibility p) :
    Q111.ortho.IsSupport p := by
  have dim : 3 ≤ Module.finrank ℚᵐᵒᵖ (Fin 3 → ℚ) := by rw [diag_dim]
  obtain ⟨N, c, G, h⟩ := exists_gauge dim hp
  by_cases tr : IsTrivialScale c
  · exact (G.support dim tr h).2
  · obtain ⟨ℓ, hℓ, -, -, -, -, i, hi⟩ := scale_at G tr
    exact absurd (by fin_cases i <;> (unfold lad; simp)) hi

/-- **`Geometry.three_rational_forms` (b), (c)**: for `v₁² + v₂² ± 3v₃²` the scales that are not trivial belong
    to the prime `3`. -/
theorem Q113_prime {N : (Fin 3 → ℚ) → ℝ} {c : ℚ → ℝ} (G : Q113.IsGauge N c) (tr : ¬ IsTrivialScale c) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ a, c a = lad 3 a ^ σ := by
  obtain ⟨ℓ, hℓ, σ, s0, -, hc, i, hi⟩ := scale_at G tr
  have : ℓ = 3 := by
    by_contra k
    have nd : ¬ ℓ ∣ 3 := fun h => k ((Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_three).1 h)
    refine absurd ?_ hi
    fin_cases i
    · unfold lad; simp
    · unfold lad; simp
    · exact_mod_cast lad_unit nd
  subst this
  exact ⟨σ, s0, hc⟩

theorem Q11m3_prime {N : (Fin 3 → ℚ) → ℝ} {c : ℚ → ℝ} (G : Q11m3.IsGauge N c) (tr : ¬ IsTrivialScale c) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ a, c a = lad 3 a ^ σ := by
  obtain ⟨ℓ, hℓ, σ, s0, -, hc, i, hi⟩ := scale_at G tr
  have : ℓ = 3 := by
    by_contra k
    have nd : ¬ ℓ ∣ 3 := fun h => k ((Nat.prime_dvd_prime_iff_eq hℓ.out Nat.prime_three).1 h)
    refine absurd ?_ hi
    fin_cases i
    · unfold lad; simp
    · unfold lad; simp
    · show lad ℓ (-3) = 1
      have : lad ℓ (-3) = lad ℓ ((3 : ℕ) : ℚ) := by unfold lad; push_cast; rw [norm_neg]
      rw [this]; exact lad_unit nd
  subst this
  exact ⟨σ, s0, hc⟩

/-- `|q|₃` is a gauge for `v₁² + v₂² + 3v₃²` and for `v₁² + v₂² - 3v₃²` -/
theorem Q113_gauge {τ : ℝ} (t0 : 0 < τ) : Q113.IsGauge (fun v => lad 3 (Q113.q v) ^ τ) fun a => lad 3 a ^ (2 * τ) :=
  padic_gauge diag_basis (by norm_num) Q113_nz t0

theorem Q11m3_gauge {τ : ℝ} (t0 : 0 < τ) : Q11m3.IsGauge (fun v => lad 3 (Q11m3.q v) ^ τ) fun a => lad 3 a ^ (2 * τ) :=
  padic_gauge diag_basis (by norm_num) Q11m3_nz t0

end Herm

end ChainLaw
