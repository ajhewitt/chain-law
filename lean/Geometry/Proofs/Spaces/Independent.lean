import Geometry.Proofs.Spaces.DimTwo
import Geometry.Proofs.Spaces.Ratio
import Geometry.Proofs.Spaces.RationalExamples

/-!
# The sum and the chain law are independent

`Geometry.sums_and_chain_law`, on `ℚ³` with the standard form.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

/-- (T1), with values in `[0, 1]` -/
structure Ortho.IsT1 {L : Type*} [Lattice L] [BoundedOrder L] (O : Ortho L) (p : Point L → L → ℝ) : Prop where
  bounds : ∀ x P, 0 ≤ p x P ∧ p x P ≤ 1
  one_iff : ∀ x P, p x P = 1 ↔ x.1 ≤ P
  zero_iff : ∀ x P, p x P = 0 ↔ x.1 ≤ O.perp P

namespace Herm

theorem Q111_form (u v : Fin 3 → ℚ) : Q111.form u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  show ∑ i, (![1, 1, 1] : Fin 3 → ℚ) i * (u i * v i) = _; rw [Fin.sum_univ_three]; simp

theorem Q111_pos {v : Fin 3 → ℚ} (hv : v ≠ 0) : 0 < Q111.q v := by
  refine lt_of_le_of_ne ?_ (Q111.q_ne hv).symm
  rw [Q111_q]
  have := mul_self_nonneg (v 0); have := mul_self_nonneg (v 1); have := mul_self_nonneg (v 2)
  linarith

/-- the Born weight of `ℚ³` -/
noncomputable def bornStd (x : Point (Submodule ℚᵐᵒᵖ (Fin 3 → ℚ))) (P : Submodule ℚᵐᵒᵖ (Fin 3 → ℚ)) : ℝ := ((Q111.ratio x P : ℚ) : ℝ)

theorem bornStd_transition : Q111.ortho.IsTransition bornStd :=
  ratio_transition (Rat.castHom ℝ) fun v hv => show (0 : ℝ) < ((Q111.q v : ℚ) : ℝ) by exact_mod_cast Q111_pos hv

namespace Indep

theorem n1 : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
theorem n2 : (![0, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun k => one_ne_zero (congrFun k 1)
theorem n111 : (![1, 1, 1] : Fin 3 → ℚ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
theorem n110 : (![1, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)

/-- `x = ⟨(1, 1, 1)⟩`, `Q = ⟨e₁⟩`, `P = ⟨e₁⟩ ⊕ ⟨e₂⟩`, and `y = x_P = ⟨(1, 1, 0)⟩` -/
def x : Point (Submodule ℚᵐᵒᵖ (Fin 3 → ℚ)) := line ℚ _ n111
def Q : Submodule ℚᵐᵒᵖ (Fin 3 → ℚ) := (line ℚ _ n1).1
def P : Submodule ℚᵐᵒᵖ (Fin 3 → ℚ) := (line ℚ _ n1).1 ⊔ (line ℚ _ n2).1
def y : Point (Submodule ℚᵐᵒᵖ (Fin 3 → ℚ)) := line ℚ _ n110

theorem QP : Q ≤ P := le_sup_left

theorem o12 : (line ℚ _ n1).1 ≤ Q111.ortho.perp (line ℚ _ n2).1 := line_orth (H := Q111) n1 n2 (by rw [Q111_form]; simp)

theorem r1 : Q111.ratio x Q = 1 / 3 := by
  unfold x Q; rw [ratio_line, Q111_form, Q111_q, Q111_q]; simp; norm_num
theorem r2 : Q111.ratio x P = 2 / 3 := by
  unfold x P
  rw [ratio_sup _ o12, ratio_line, ratio_line, Q111_form, Q111_form, Q111_q, Q111_q, Q111_q]; simp; norm_num
theorem r3 : Q111.ratio y Q = 1 / 2 := by
  unfold y Q; rw [ratio_line, Q111_form, Q111_q, Q111_q]; simp; norm_num

/-- `y` is the projection of `x` on `P` -/
theorem foot : y.1 = Q111.ortho.foot x.1 P := by
  have h : Q111.IsProj P ![1, 1, 1] ![1, 1, 0] := by
    constructor
    · have : (![1, 1, 0] : Fin 3 → ℚ) = ![1, 0, 0] + ![0, 1, 0] := by funext i; fin_cases i <;> simp
      rw [this]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) (Submodule.mem_span_singleton_self _)
    · intro u hu
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 ha
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [Q111_form]; simp
  exact (Q111.foot_line n111 n110 h).symm

theorem not_perp : ¬ x.1 ≤ Q111.ortho.perp P := by
  rw [← ratio_zero_iff, r2]; norm_num

/-- the chain law at this triple -/
theorem chain_at {p : Point (Submodule ℚᵐᵒᵖ (Fin 3 → ℚ)) → Submodule ℚᵐᵒᵖ (Fin 3 → ℚ) → ℝ} (h : Q111.ortho.Chain p) :
    p x Q = p x P * p y Q := h x P Q QP not_perp y foot

theorem not_le {z : Point (Submodule ℚᵐᵒᵖ (Fin 3 → ℚ))} {R : Submodule ℚᵐᵒᵖ (Fin 3 → ℚ)} (h : Q111.ratio z R ≠ 1) : ¬ z.1 ≤ R :=
  fun k => h (ratio_top z k)

/-- **(a)**: `1/2` between lines that are neither equal nor orthogonal has (T1) and (T2), but not (T3). -/
theorem ex_a : Q111.ortho.IsT1 Q111.ortho.half ∧ (∀ x P, Q111.ortho.half x P + Q111.ortho.half x (Q111.ortho.perp P) = 1) ∧
    ¬ Q111.ortho.Chain Q111.ortho.half := by
  obtain ⟨b, one, zero, add⟩ := Q111.ortho.half_props
  refine ⟨⟨b, one, zero⟩, add, fun h => ?_⟩
  have h := chain_at h
  rw [Ortho.half_half (not_le (by rw [r1]; norm_num)) (by rw [← ratio_zero_iff, r1]; norm_num),
    Ortho.half_half (not_le (by rw [r2]; norm_num)) (by rw [← ratio_zero_iff, r2]; norm_num),
    Ortho.half_half (not_le (by rw [r3]; norm_num)) (by rw [← ratio_zero_iff, r3]; norm_num)] at h
  norm_num at h

/-- `f(t) = t²/(t² + (1 - t)²)` -/
noncomputable def f (t : ℝ) : ℝ := t ^ 2 / (t ^ 2 + (1 - t) ^ 2)

theorem f_den (t : ℝ) : 0 < t ^ 2 + (1 - t) ^ 2 := by nlinarith [sq_nonneg (2 * t - 1)]

/-- **(b)**: `f` applied to the Born weight has (T1) and (T2), but not (T3): `f(1/3) = 1/5` and
    `f(2/3) f(1/2) = 2/5`. -/
theorem ex_b : Q111.ortho.IsT1 (fun x P => f (bornStd x P)) ∧
    (∀ x P, f (bornStd x P) + f (bornStd x (Q111.ortho.perp P)) = 1) ∧ ¬ Q111.ortho.Chain (fun x P => f (bornStd x P)) := by
  have T := bornStd_transition
  have h1 : ∀ t, f t = 1 ↔ t = 1 := fun t => by
    unfold f; rw [div_eq_one_iff_eq (f_den t).ne']
    constructor
    · intro h; have : (1 - t) ^ 2 = 0 := by linarith
      have := pow_eq_zero_iff (two_ne_zero) |>.1 this; linarith
    · rintro rfl; norm_num
  have h0 : ∀ t, f t = 0 ↔ t = 0 := fun t => by
    unfold f; rw [div_eq_zero_iff, or_iff_left (f_den t).ne', pow_eq_zero_iff two_ne_zero]
  have hs : ∀ t, f t + f (1 - t) = 1 := fun t => by
    unfold f
    rw [sub_sub_cancel, add_comm ((1 - t) ^ 2), ← add_div, div_self (f_den t).ne']
  refine ⟨⟨fun x P => ⟨?_, ?_⟩, fun x P => ?_, fun x P => ?_⟩, fun x P => ?_, fun h => ?_⟩
  · exact div_nonneg (sq_nonneg _) (f_den _).le
  · exact (div_le_one (f_den _)).2 (by nlinarith [sq_nonneg (1 - bornStd x P)])
  · exact (h1 _).trans (T.one_iff x P)
  · exact (h0 _).trans (T.zero_iff x P)
  · have e : bornStd x (Q111.ortho.perp P) = 1 - bornStd x P := by linarith [T.add x P]
    show f (bornStd x P) + f (bornStd x (Q111.ortho.perp P)) = 1
    rw [e, hs]
  · have h := chain_at h
    unfold bornStd at h
    rw [r1, r2, r3] at h
    unfold f at h; norm_num at h

/-- **(c)**: the square of the Born weight has (T1) and (T3), but not (T2): `(2/3)² + (1/3)² = 5/9`. -/
theorem ex_c : Q111.ortho.IsT1 (fun x P => bornStd x P ^ 2) ∧ Q111.ortho.Chain (fun x P => bornStd x P ^ 2) ∧
    bornStd x P ^ 2 + bornStd x (Q111.ortho.perp P) ^ 2 = 5 / 9 := by
  have T := bornStd_transition
  refine ⟨⟨fun x P => ⟨sq_nonneg _, pow_le_one₀ (T.nonneg x P) (T.le_one x P)⟩, fun x P => ?_, fun x P => ?_⟩,
    fun x P Q hQ hx y hy => ?_, ?_⟩
  · show bornStd x P ^ 2 = 1 ↔ _
    rw [← T.one_iff]
    constructor
    · intro h; nlinarith [T.nonneg x P, T.le_one x P]
    · intro h; rw [h]; norm_num
  · show bornStd x P ^ 2 = 0 ↔ _
    rw [← T.zero_iff, pow_eq_zero_iff two_ne_zero]
  · show bornStd x Q ^ 2 = bornStd x P ^ 2 * bornStd y Q ^ 2
    rw [T.chain x P Q hQ hx y hy, mul_pow]
  · have e : bornStd x (Q111.ortho.perp P) = 1 - bornStd x P := by linarith [T.add x P]
    rw [e]; unfold bornStd; rw [r2]; norm_num

end Indep

end Herm

end ChainLaw
