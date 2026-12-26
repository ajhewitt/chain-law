import Geometry.Proofs.Spaces.RationalExamples
import Geometry.Proofs.Spaces.RationalTypes

/-!
# Two types: an example over the rational numbers

`Geometry.two_types`: the gauges
`N_t` on `ℚ³` with `q(v) = v₁² + v₂² + 3v₃²`.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

namespace Herm

local notation "mx" => Max.max (α := ℝ)

/-- a vector is even if the `3`-adic valuation of `q(v)` is even -/
def Even3 (v : Fin 3 → ℚ) : Prop := ∃ n : ℤ, lad 3 (Q113.q v) = (3 : ℝ) ^ (2 * n)

open Classical in
/-- **`N_t`**: `|q(v)|₃` for even `v` and `t |q(v)|₃` for odd `v` -/
noncomputable def Nt (t : ℝ) (v : Fin 3 → ℚ) : ℝ := if Even3 v then lad 3 (Q113.q v) else t * lad 3 (Q113.q v)

theorem lad3_three : lad 3 3 = (3 : ℝ)⁻¹ := by have := lad_prime 3; push_cast at this; exact this

theorem lad3_unit {n : ℕ} (h : ¬ 3 ∣ n) : lad 3 (n : ℚ) = 1 := lad_unit h

theorem Nt_even {t : ℝ} {v : Fin 3 → ℚ} {n : ℤ} (h : lad 3 (Q113.q v) = (3 : ℝ) ^ (2 * n)) : Nt t v = (3 : ℝ) ^ (2 * n) := by
  unfold Nt; rw [if_pos ⟨n, h⟩, h]

theorem Nt_odd {t : ℝ} {v : Fin 3 → ℚ} {n : ℤ} (h : lad 3 (Q113.q v) = (3 : ℝ) ^ (2 * n + 1)) :
    Nt t v = t * (3 : ℝ) ^ (2 * n + 1) := by
  have : ¬ Even3 v := by
    rintro ⟨m, hm⟩
    rw [h] at hm
    have := zpow_right_injective₀ (a := (3 : ℝ)) (by norm_num) (by norm_num) hm
    omega
  unfold Nt; rw [if_neg this, h]

theorem pow_swap (n : ℤ) : ((3 : ℝ) ^ (2 * n)) ^ 2 = ((3 : ℝ) ^ 2) ^ (2 * n) := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

/-- `N_t` as one of the maps `N_{c,t}` -/
theorem Nt_eq (t : ℝ) (v : Fin 3 → ℚ) : Nt t v = Q113.typeGauge (fun a => lad 3 a ^ (2 : ℝ)) (((3 : ℕ) : ℝ) ^ (2 : ℝ)) t v := by
  have f : Q113.formGauge (fun a => lad 3 a ^ (2 : ℝ)) v = lad 3 (Q113.q v) := by
    show √(lad 3 (Q113.q v) ^ (2 : ℝ)) = _
    rw [Real.rpow_two, Real.sqrt_sq (lad_nonneg _ _)]
  have e : Even3 v ↔ Q113.Even (fun a => lad 3 a ^ (2 : ℝ)) (((3 : ℕ) : ℝ) ^ (2 : ℝ)) v := by
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      show lad 3 (Q113.q v) ^ (2 : ℝ) = _
      rw [hn, Real.rpow_two, Real.rpow_two]; push_cast
      exact pow_swap n
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have hn : lad 3 (Q113.q v) ^ (2 : ℝ) = (((3 : ℕ) : ℝ) ^ (2 : ℝ)) ^ (2 * n) := hn
      rw [Real.rpow_two, Real.rpow_two] at hn; push_cast at hn
      exact (sq_eq_sq₀ (lad_nonneg _ _) (by positivity)).1 (hn.trans (pow_swap n).symm)
  unfold Nt typeGauge
  rw [f]
  by_cases h : Even3 v
  · rw [if_pos h, if_pos (e.1 h)]
  · rw [if_neg h, if_neg fun k => h (e.2 k)]

theorem sqrt_nine : √(((3 : ℕ) : ℝ) ^ (2 : ℝ)) = 3 := by
  rw [Real.rpow_two]; push_cast; exact Real.sqrt_sq (by norm_num)

/-- the vectors of the example -/
theorem lad_e1 : lad 3 (Q113.q ![1, 0, 0]) = (3 : ℝ) ^ (2 * (0 : ℤ)) := by rw [Q113_q]; simp [lad]
theorem lad_e3 : lad 3 (Q113.q ![0, 0, 1]) = (3 : ℝ) ^ (2 * (-1 : ℤ) + 1) := by
  rw [Q113_q]; simp only [Matrix.cons_val]; norm_num; rw [lad3_three]; norm_num
theorem lad_e13 : lad 3 (Q113.q ![1, 0, 1]) = (3 : ℝ) ^ (2 * (0 : ℤ)) := by
  rw [Q113_q]; simp only [Matrix.cons_val]; norm_num
  exact_mod_cast lad3_unit (n := 4) (by norm_num)

/-- **`Geometry.two_types`**: `N_t` is a gauge if and only if `1/3 ≤ t ≤ 3`. -/
theorem Nt_gauge_iff {t : ℝ} (t0 : 0 < t) : (∃ c, Q113.IsGauge (Nt t) c) ↔ 1 / 3 ≤ t ∧ t ≤ 3 := by
  constructor
  · rintro ⟨c, G⟩
    constructor
    · -- `e₃ ⊥ 3e₁`
      have o : Q113.form ![0, 0, 1] ![3, 0, 0] = 0 := by rw [Q113_form]; simp
      have h := G.max _ _ o
      have a1 : lad 3 (Q113.q ![3, 0, 0]) = (3 : ℝ) ^ (2 * (-1 : ℤ)) := by
        rw [Q113_q]; simp only [Matrix.cons_val]
        have : (3 * 3 + 0 * 0 + 3 * (0 * 0) : ℚ) = 3 * 3 := by norm_num
        rw [this, lad_mul, lad3_three]; norm_num
      have a2 : lad 3 (Q113.q (![0, 0, 1] + ![3, 0, 0])) = (3 : ℝ) ^ (2 * (-1 : ℤ) + 1) := by
        rw [Q113_q]
        simp only [Pi.add_apply, Matrix.cons_val]
        have : ((0 + 3) * (0 + 3) + (0 + 0) * (0 + 0) + 3 * ((1 + 0) * (1 + 0)) : ℚ) = 3 * ((4 : ℕ) : ℚ) := by norm_num
        rw [this, lad_mul, lad3_three, lad3_unit (by norm_num)]; norm_num
      rw [Nt_odd a2, Nt_odd lad_e3, Nt_even a1] at h
      have := (le_max_right _ _).trans h.ge
      norm_num at this
      linarith
    · -- `e₁ ⊥ e₃`
      have o : Q113.form ![1, 0, 0] ![0, 0, 1] = 0 := by rw [Q113_form]; simp
      have h := G.max _ _ o
      have a : (![1, 0, 0] + ![0, 0, 1] : Fin 3 → ℚ) = ![1, 0, 1] := by funext i; fin_cases i <;> simp
      rw [a, Nt_even lad_e13, Nt_even lad_e1, Nt_odd lad_e3] at h
      have := (le_max_right _ _).trans h.ge
      norm_num at this
      linarith
  · rintro ⟨t1, t2⟩
    have dim : 3 ≤ Module.finrank ℚᵐᵒᵖ (Fin 3 → ℚ) := by rw [diag_dim]
    refine ⟨_, ((rational_types (ℓ := 3) (σ := 2) dim (by norm_num) (by norm_num) (diag_basis (F := ℚ)) Q113_nz).2.2 (Nt t)).2
      ⟨1, t, one_pos, ?_, ?_, fun v => ?_⟩⟩
    · rw [sqrt_nine]; linarith
    · rw [sqrt_nine]; exact t2
    · rw [one_mul]; exact Nt_eq t v

theorem v3_ne : (![0, 0, 1] : Fin 3 → ℚ) ≠ 0 := fun k => one_ne_zero (congrFun k 2)
theorem v13_ne : (![1, 0, 1] : Fin 3 → ℚ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)

/-- **the values** `Π(⟨(1, 0, 1)⟩, ⟨e₃⟩) = t/3` and `Π(⟨e₃⟩, ⟨(1, 0, 1)⟩) = 1/(3t)` for `N_t`, so the
    possibilities are different for different `t`, and for `t ≠ 1` not symmetric -/
theorem Nt_values {t : ℝ} (t0 : 0 < t) {c : ℚ → ℝ} (G : Q113.IsGauge (Nt t) c)
    {p : Point (Submodule ℚᵐᵒᵖ (Fin 3 → ℚ)) → Submodule ℚᵐᵒᵖ (Fin 3 → ℚ) → ℝ} (h : Q113.Reads (Nt t) p) :
    p (line ℚ _ v13_ne) (line ℚ _ v3_ne).1 = t / 3 ∧ p (line ℚ _ v3_ne) (line ℚ _ v13_ne).1 = 1 / (3 * t) := by
  have n1 : Nt t ![1, 0, 1] = 1 := by rw [Nt_even lad_e13]; norm_num
  have n2 : Nt t ![0, 0, 1] = t / 3 := by rw [Nt_odd lad_e3]; norm_num; ring
  constructor
  · have c1 : Q113.co ![0, 0, 1] ![1, 0, 1] = 1 := by
      unfold Herm.co; rw [Q113_q, Q113_form]; simp
    rw [h _ v13_ne _ _ (Q113.isProj_line v3_ne _), c1, smul_one', n1, n2, div_one]
  · have c1 : Q113.co ![1, 0, 1] ![0, 0, 1] = 3 / 4 := by
      unfold Herm.co; rw [Q113_q, Q113_form]; simp; norm_num
    have n3 : Nt t (![1, 0, 1] <• (3 / 4 : ℚ)) = 1 / 9 := by
      have : lad 3 (Q113.q (![1, 0, 1] <• (3 / 4 : ℚ))) = (3 : ℝ) ^ (2 * (-1 : ℤ)) := by
        rw [Q113.q_smul, star_trivial, lad_mul, lad_mul, lad_e13]
        have : lad 3 (3 / 4) = (3 : ℝ)⁻¹ := by
          have e : (3 / 4 : ℚ) * ((4 : ℕ) : ℚ) = 3 := by norm_num
          have := congrArg (lad 3) e
          rwa [lad_mul, lad3_unit (by norm_num), mul_one, lad3_three] at this
        rw [this]; norm_num
      rw [Nt_even this]; norm_num
    rw [h _ v3_ne _ _ (Q113.isProj_line v13_ne _), c1, n3, n2]; field_simp; norm_num

/-- **all gauges with scale `|·|₃²`** are the positive multiples of the `N_t` with `1/3 ≤ t ≤ 3`. -/
theorem Nt_all (N : (Fin 3 → ℚ) → ℝ) : Q113.IsGauge N (fun a => lad 3 a ^ (2 : ℝ)) ↔
    ∃ a t, 0 < a ∧ 1 / 3 ≤ t ∧ t ≤ 3 ∧ ∀ v, N v = a * Nt t v := by
  have dim : 3 ≤ Module.finrank ℚᵐᵒᵖ (Fin 3 → ℚ) := by rw [diag_dim]
  have T : Q113.IsGauge N (fun a => lad 3 a ^ (2 : ℝ)) ↔ _ :=
    (rational_types (ℓ := 3) (σ := 2) dim (by norm_num) (by norm_num) (diag_basis (F := ℚ)) Q113_nz).2.2 N
  rw [T, sqrt_nine]
  constructor
  · rintro ⟨a, t, a0, t1, t2, h⟩
    exact ⟨a, t, a0, by rw [one_div]; exact t1, t2, fun v => (h v).trans (congrArg (a * ·) (Nt_eq t v).symm)⟩
  · rintro ⟨a, t, a0, t1, t2, h⟩
    exact ⟨a, t, a0, by rw [← one_div]; exact t1, t2, fun v => (h v).trans (congrArg (a * ·) (Nt_eq t v))⟩

end Herm

end ChainLaw
