import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Geometry.Proofs.Spaces.Symmetry

/-!
# Types and symmetry

`Geometry.types_differ`, `Geometry.symmetric_or_two_types` and `Geometry.type_reversed`.  Which of
the gauges `N_{c,t}` give different possibilities, and which gauges give symmetric ones.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

namespace Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V]
variable {H : Herm D V} {N : V → ℝ} {c : D → ℝ}
variable {p p' : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ}

/-- `N` is a multiple of `N_{c,t}` for some `t` in the interval -/
theorem power_types' (G : H.IsGauge N c) {γ : ℝ} (P : PowerScale c γ) (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) :
    ∃ a t, 0 < a ∧ (√γ)⁻¹ ≤ t ∧ t ≤ √γ ∧ ∀ v, N v = a * H.typeGauge c γ t v := by
  obtain ⟨e₁, e₂, -, h₁, h₂, -, o₁₂, -⟩ := exists_three (H := H) dim
  obtain ⟨a, t, a0, t1, t2, he, ho⟩ := power_types G h₁ h₂ o₁₂ P
  refine ⟨a, t, a0, t1, t2, fun v => ?_⟩
  unfold typeGauge
  by_cases ev : H.Even c γ v
  · rw [if_pos ev, he v ev]
  · rw [if_neg ev, ho v ev, mul_assoc]

/-- **The proposition on types, (d)**: with even and odd vectors the possibilities of the gauges `N_{c,t}` are
    all different. -/
theorem types_different (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) (G : H.IsGauge N c) {γ : ℝ} (P : PowerScale c γ) {t t' : ℝ}
    (t1 : (√γ)⁻¹ ≤ t) (t2 : t ≤ √γ) (t1' : (√γ)⁻¹ ≤ t') (t2' : t' ≤ √γ) (h : H.Reads (H.typeGauge c γ t) p)
    (h' : H.Reads (H.typeGauge c γ t') p') (ev : ∃ u, u ≠ 0 ∧ H.Even c γ u) (od : ∃ w, w ≠ 0 ∧ ¬ H.Even c γ w) (e : p = p') : t = t' := by
  obtain ⟨e₁, e₂, -, h₁, h₂, -, o₁₂, -⟩ := exists_three (H := H) dim
  have G₁ := typeGauge_gauge G h₁ h₂ o₁₂ P t1 t2
  have G₂ := typeGauge_gauge G h₁ h₂ o₁₂ P t1' t2'
  subst e
  obtain ⟨a, a0, k⟩ := IsWeight.unique dim G₁.toIsWeight G₂.toIsWeight h h'
  obtain ⟨u, u0, eu⟩ := ev
  obtain ⟨w, w0, ow⟩ := od
  have nu := formGauge_pos G u0
  have nw := formGauge_pos G w0
  have k1 := k u
  have k2 := k w
  unfold typeGauge at k1 k2
  rw [if_pos eu, if_pos eu] at k1
  rw [if_neg ow, if_neg ow] at k2
  have a1 : a = 1 := by
    have : (a - 1) * H.formGauge c u = 0 := by linear_combination -k1
    rcases mul_eq_zero.1 this with z | z
    · linarith
    · exact absurd z nu.ne'
  rw [a1, one_mul] at k2
  exact (mul_right_cancel₀ nw.ne' k2).symm

/-- **The proposition on types, (d)**: with one type only, every gauge with the scale `c` is a multiple of `N_c`. -/
theorem types_one (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) (G : H.IsGauge N c) {γ : ℝ} (P : PowerScale c γ)
    (one : (∀ v, v ≠ 0 → H.Even c γ v) ∨ ∀ v, v ≠ 0 → ¬ H.Even c γ v) : ∃ a, 0 < a ∧ ∀ v, N v = a * H.formGauge c v := by
  obtain ⟨e₁, e₂, -, h₁, h₂, -, o₁₂, -⟩ := exists_three (H := H) dim
  obtain ⟨a, t, a0, t1, t2, k⟩ := power_types' G P dim
  have t0 : 0 < t := (inv_pos.2 (one_pos.trans (sqrt_gt G P))).trans_le t1
  have z : H.formGauge c 0 = 0 := ((formGauge_gauge G h₁ h₂ o₁₂).zero_iff 0).2 rfl
  have z' : H.typeGauge c γ t 0 = 0 := by unfold typeGauge; rw [z, mul_zero, ite_self]
  rcases one with e | o
  · refine ⟨a, a0, fun v => ?_⟩
    by_cases hv : v = 0
    · rw [k, hv, z, z']
    · rw [k]; unfold typeGauge; rw [if_pos (e v hv)]
  · refine ⟨a * t, mul_pos a0 t0, fun v => ?_⟩
    by_cases hv : v = 0
    · rw [k, hv, z, z', mul_zero, mul_zero]
    · rw [k]; unfold typeGauge; rw [if_neg (o v hv), mul_assoc]

/-- **The proposition on symmetry, (c)**: a gauge that is not trivial is a positive multiple of `N_c`, and then
    its possibility is symmetric; or the values of its scale are the powers of some `γ`, both types occur, it is
    a positive multiple of `N_{c,t}` for some `t ≠ 1`, the values in the two directions between an even and an
    odd line differ by the factor `t²`, and its possibility is not symmetric. -/
theorem symmetry_cases (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) (G : H.IsGauge N c) (tr : ¬ IsTrivialScale c) (h : H.Reads N p) :
    ((∃ a, 0 < a ∧ ∀ v, N v = a * H.formGauge c v) ∧ ∀ x y : Point (Submodule Dᵐᵒᵖ V), p x y.1 = p y x.1) ∨
    ∃ γ, PowerScale c γ ∧ (∃ u, u ≠ 0 ∧ H.Even c γ u) ∧ (∃ w, w ≠ 0 ∧ ¬ H.Even c γ w) ∧
      ∃ a t, 0 < a ∧ (√γ)⁻¹ ≤ t ∧ t ≤ √γ ∧ t ≠ 1 ∧ (∀ v, N v = a * H.typeGauge c γ t v) ∧
        (∀ (v w : V) (hv : v ≠ 0) (hw : w ≠ 0), H.Even c γ v → ¬ H.Even c γ w →
          p (line D v hv) (line D w hw).1 = t ^ 2 * p (line D w hw) (line D v hv).1) ∧
        (∀ (v w : V) (hv : v ≠ 0) (hw : w ≠ 0), (H.Even c γ v ↔ H.Even c γ w) →
          p (line D v hv) (line D w hw).1 = p (line D w hw) (line D v hv).1) ∧
        ¬ ∀ x y : Point (Submodule Dᵐᵒᵖ V), p x y.1 = p y x.1 := by
  obtain ⟨e₁, e₂, -, h₁, h₂, -, o₁₂, -⟩ := exists_three (H := H) dim
  have : Nontrivial V := ⟨e₁, 0, h₁⟩
  by_cases m : ∃ a, 0 < a ∧ ∀ v, N v = a * H.formGauge c v
  · obtain ⟨a, a0, ha⟩ := m
    exact Or.inl ⟨⟨a, a0, ha⟩, symm_of_multiple G h₁ h₂ o₁₂ h ha⟩
  right
  rcases dense_or_power G.toIsWeight tr with d | ⟨γ, P⟩
  · exact absurd (dense_types G h₁ h₂ o₁₂ d) m
  have ev : ∃ u, u ≠ 0 ∧ H.Even c γ u := by
    by_contra k
    push Not at k
    exact m (types_one dim G P (Or.inr k))
  have od : ∃ w, w ≠ 0 ∧ ¬ H.Even c γ w := by
    by_contra k
    push Not at k
    exact m (types_one dim G P (Or.inl k))
  obtain ⟨a, t, a0, t1, t2, k⟩ := power_types' G P dim
  have t0 : 0 < t := (inv_pos.2 (one_pos.trans (sqrt_gt G P))).trans_le t1
  have G₀ := typeGauge_gauge G h₁ h₂ o₁₂ P t1 t2
  have h₀ : H.Reads (H.typeGauge c γ t) p := fun v hv Q u hu => by
    rw [h v hv Q u hu, k, k, mul_div_mul_left _ _ a0.ne']
  refine ⟨γ, P, ev, od, a, t, a0, t1, t2, ?_, k, fun v w hv hw e o => typeGauge_swap G h₁ h₂ o₁₂ P t0 h₀ G₀ hv hw e o, fun v w hv hw e => ?_,
    fun sy => m (multiple_of_symm G h₁ h₂ o₁₂ h sy)⟩
  · rintro rfl
    refine m ⟨a, a0, fun v => ?_⟩
    rw [k]; unfold typeGauge; rw [one_mul, ite_self]
  · -- one type
    have b := gauge_balance G₀ h₁ h₂ o₁₂ h₀ hv hw
    have f : factor (H.typeGauge c γ t) c H v = factor (H.typeGauge c γ t) c H w := by
      unfold factor typeGauge
      by_cases ev : H.Even c γ v
      · rw [if_pos ev, if_pos (e.1 ev), div_self (formGauge_pos G hv).ne', div_self (formGauge_pos G hw).ne']
      · rw [if_neg ev, if_neg fun k => ev (e.2 k), mul_div_cancel_right₀ _ (formGauge_pos G hv).ne', mul_div_cancel_right₀ _ (formGauge_pos G hw).ne']
    rw [f] at b
    exact mul_right_cancel₀ (pow_ne_zero 2 (factor_pos G₀ hw).ne') b

/-- **The proposition on symmetry, (c)**: `t ↦ 1/t` reverses the possibility. -/
theorem reversed (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) (G : H.IsGauge N c) {γ : ℝ} (P : PowerScale c γ) {t : ℝ} (t1 : (√γ)⁻¹ ≤ t) (t2 : t ≤ √γ)
    (h : H.Reads (H.typeGauge c γ t) p) (h' : H.Reads (H.typeGauge c γ t⁻¹) p') :
    ((√γ)⁻¹ ≤ t⁻¹ ∧ t⁻¹ ≤ √γ) ∧ ∀ x y : Point (Submodule Dᵐᵒᵖ V), p' x y.1 = p y x.1 := by
  obtain ⟨e₁, e₂, -, h₁, h₂, -, o₁₂, -⟩ := exists_three (H := H) dim
  have s0 : (0 : ℝ) < √γ := one_pos.trans (sqrt_gt G P)
  have t0 : 0 < t := (inv_pos.2 s0).trans_le t1
  have t1' : (√γ)⁻¹ ≤ t⁻¹ := inv_anti₀ t0 t2
  have t2' : t⁻¹ ≤ √γ := by have := inv_anti₀ (inv_pos.2 s0) t1; rwa [inv_inv] at this
  refine ⟨⟨t1', t2'⟩, fun x y => ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨w, hw, rfl⟩ := exists_line y
  have G₁ := typeGauge_gauge G h₁ h₂ o₁₂ P t1 t2
  have G₂ := typeGauge_gauge G h₁ h₂ o₁₂ P t1' t2'
  rw [gauge_lines G₂ h₁ h₂ o₁₂ h' hv hw, gauge_lines G₁ h₁ h₂ o₁₂ h hw hv, H.symm v w, gauge_star G h₁ h₂ o₁₂, mul_comm (√(c (H.q w)))]
  congr 1
  have nv := (formGauge_pos G hv).ne'
  have nw := (formGauge_pos G hw).ne'
  unfold factor typeGauge
  by_cases ev : H.Even c γ v <;> by_cases ew : H.Even c γ w
  · rw [if_pos ev, if_pos ew, if_pos ev, if_pos ew, div_self nv, div_self nw]
  · rw [if_pos ev, if_neg ew, if_pos ev, if_neg ew, div_self nv, mul_div_cancel_right₀ _ nw, mul_div_cancel_right₀ _ nw, div_one, one_div]
  · rw [if_neg ev, if_pos ew, if_neg ev, if_pos ew, div_self nw, mul_div_cancel_right₀ _ nv, mul_div_cancel_right₀ _ nv, div_one, one_div, inv_inv]
  · rw [if_neg ev, if_neg ew, if_neg ev, if_neg ew, mul_div_cancel_right₀ _ nv, mul_div_cancel_right₀ _ nv, mul_div_cancel_right₀ _ nw,
      mul_div_cancel_right₀ _ nw, div_self t0.ne', div_self (inv_ne_zero t0.ne')]

/-- **An absolute value that the involution does not preserve is not the scale of a gauge**; for instance on
    `ℚ(i)ⁿ` with complex conjugation, the absolute value of one of the two prime factors of a prime `ℓ ≡ 1`
    modulo `4`. -/
theorem not_scale (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) {a : D} (h : c (star a) ≠ c a) : ¬ ∃ N, H.IsGauge N c := by
  rintro ⟨N, G⟩
  obtain ⟨e₁, e₂, -, h₁, h₂, -, o₁₂, -⟩ := exists_three (H := H) dim
  exact h (gauge_star G h₁ h₂ o₁₂ a)

end Herm

end ChainLaw
