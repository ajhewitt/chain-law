import Geometry.Proofs.Spaces.LawExample
import Shared.Grade.PlaneCases

/-!
# A strict grade on a classical plane whose readings vanish

`Geometry.vanishing_occurs`: on the
plane of `ℚ³` with `q(v) = v₁² + v₂² + 3v₃²`, the grade `g = p |p|₃²`, where `p` is the Born weight.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

namespace Vanishing

open Herm

/-- the grade `g = p |p|₃²` -/
noncomputable def g (x : Point L3) (P : L3) : ℝ := ((lawQ x P : ℚ) : ℝ)

/-- the point of `e₁` -/
def a : Point L3 := line ℚ _ v1_ne
/-- the line of `e₁` and `e₂` -/
def l : L3 := (line ℚ _ v1_ne).1 ⊔ (line ℚ _ v2_ne).1

theorem yk_ne (k : ℕ) : (![1, 3 ^ k, 0] : Fin 3 → ℚ) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
theorem yk_ne' (k : ℕ) : (![-(3 ^ k), 1, 0] : Fin 3 → ℚ) ≠ 0 := fun h => one_ne_zero (congrFun h 1)

/-- the points `y_k` -/
def y (k : ℕ) : Point L3 := line ℚ _ (yk_ne k)
/-- the points `y_k'` -/
def y' (k : ℕ) : Point L3 := line ℚ _ (yk_ne' k)

theorem mem_l (w : Fin 3 → ℚ) : w ∈ l ↔ w 2 = 0 := by
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hu
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hv
    simp
  · intro h
    have : w = (![1, 0, 0] : Fin 3 → ℚ) <• w 0 + (![0, 1, 0] : Fin 3 → ℚ) <• w 1 := by
      funext i; fin_cases i <;> simp [h]
    rw [this]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- `y_k'` is the partner of `y_k` on `l` -/
theorem partner (k : ℕ) : l ⊓ Q113.ortho.perp (y k).1 = (y' k).1 := by
  ext w
  rw [Submodule.mem_inf, mem_l, Q113.ortho_perp]
  show _ ∧ w ∈ Q113.perp (Submodule.span ℚᵐᵒᵖ _) ↔ w ∈ Submodule.span ℚᵐᵒᵖ _
  rw [Q113.mem_perp_span, Q113_form, Submodule.mem_span_singleton]
  simp only [Matrix.cons_val]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨MulOpposite.op (w 1), ?_⟩
    funext i; fin_cases i
    · show -(3 ^ k) * w 1 = w 0; linear_combination -h2
    · show 1 * w 1 = w 1; ring
    · show 0 * w 1 = w 2; rw [h1]; ring
  · rintro ⟨s, rfl⟩
    refine ⟨?_, ?_⟩
    · show 0 * s.unop = 0; ring
    · show 1 * (-(3 ^ k) * s.unop) + 3 ^ k * (1 * s.unop) + 3 * (0 * (0 * s.unop)) = 0; ring

theorem y_le (k : ℕ) : (y k).1 ≤ l := (line_le (yk_ne k)).2 ((mem_l _).2 rfl)

/-- **the values** `g(a, y_k) = 1/(1 + 9ᵏ)` for `k ≥ 1` -/
theorem g_y {k : ℕ} (hk : 1 ≤ k) : g a (y k).1 = 1 / (1 + 9 ^ k) := by
  have b : bornQ a (y k).1 = ((1 : ℕ) : ℚ) / ((1 + 9 ^ k : ℕ) : ℚ) := by
    rw [show bornQ a (y k).1 = _ from bornQ_line v1_ne (yk_ne k), Q113_form, Q113_q, Q113_q]
    simp only [Matrix.cons_val]
    push_cast
    rw [show (9 : ℚ) = 3 * 3 by norm_num, mul_pow]
    ring_nf
  have n : ¬ 3 ∣ 1 + 9 ^ k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]; omega
  unfold g lawQ
  rw [b, hThree_unit (by norm_num) n]
  push_cast; rfl

/-- **the values** `g(a, y_k') = 9⁻ᵏ/(1 + 9ᵏ)` for `k ≥ 1` -/
theorem g_y' {k : ℕ} (hk : 1 ≤ k) : g a (y' k).1 = (9 ^ k)⁻¹ / (1 + 9 ^ k) := by
  have b : bornQ a (y' k).1 = 3 ^ (2 * (k : ℤ)) * (((1 : ℕ) : ℚ) / ((1 + 9 ^ k : ℕ) : ℚ)) := by
    rw [show bornQ a (y' k).1 = _ from bornQ_line v1_ne (yk_ne' k), Q113_form, Q113_q, Q113_q]
    simp only [Matrix.cons_val]
    push_cast
    rw [show (9 : ℚ) = 3 * 3 by norm_num, mul_pow, two_mul, zpow_add₀ (by norm_num), zpow_natCast]
    ring_nf
  have n : ¬ 3 ∣ 1 + 9 ^ k := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [pow_succ]; omega
  have a1 : abs3 (((1 : ℕ) : ℚ) / ((1 + 9 ^ k : ℕ) : ℚ)) = 1 := by
    have t : ∀ {n : ℕ}, ¬ 3 ∣ n → abs3 (n : ℚ) = 1 := fun {n} hn => (padicNorm.nat_eq_one_iff (p := 3) n).2 hn
    have t1 := t n
    have t2 := t (show ¬ 3 ∣ 1 by norm_num)
    unfold abs3 at t1 t2 ⊢
    rw [padicNorm.div, t1, t2, div_one]
  unfold g lawQ
  rw [b, hThree_three _ a1]
  push_cast
  rw [zpow_neg, zpow_mul, zpow_natCast]
  norm_num [div_eq_mul_inv]

/-- a grade is nonnegative, so `h` is, and the two sequences bring it to zero -/
theorem h_zero : Q113.ortho.hRow g a l = 0 := by
  unfold Ortho.hRow
  have : Nonempty {y : Point L3 // y.1 ≤ l} := ⟨⟨y 1, y_le 1⟩⟩
  have bd : BddBelow (Set.range fun z : {y : Point L3 // y.1 ≤ l} => max (g a z.1.1) (g a (l ⊓ Q113.ortho.perp z.1.1))) :=
    ⟨0, by rintro _ ⟨z, rfl⟩; exact (lawQ_grade.nonneg a z.1.1).trans (le_max_left _ _)⟩
  refine le_antisymm ?_ (Real.iInf_nonneg fun z => (lawQ_grade.nonneg a z.1.1).trans (le_max_left _ _))
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  rw [zero_add]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (show (1 / 9 : ℝ) < 1 by norm_num)
  refine lt_of_le_of_lt (ciInf_le bd ⟨y (n + 1), y_le _⟩) ?_
  show max (g a (y (n + 1)).1) (g a (l ⊓ Q113.ortho.perp (y (n + 1)).1)) < ε
  have p9 : (0 : ℝ) < 9 ^ (n + 1) := by positivity
  have h1 : (9 : ℝ) ^ (n + 1) ≥ 1 := one_le_pow₀ (by norm_num)
  have key : 1 / (1 + (9 : ℝ) ^ (n + 1)) < ε := by
    refine lt_of_le_of_lt ?_ hn
    rw [one_div_pow]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [pow_succ]; have : (0 : ℝ) < 9 ^ n := by positivity
    linarith
  rw [partner, g_y (by omega), g_y' (by omega)]
  refine max_lt key (lt_of_le_of_lt ?_ key)
  exact div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ h1) (by positivity)

/-- **Example (V)**: `g` is a strict grade on the plane of `ℚ³` with this form, with `h(a, l) = 0`; so it is in
    the case in which readings vanish, on a plane that carries a transition probability. -/
theorem vanishing : Q113.ortho.IsPlane ∧ (Q113.ortho.IsTransition fun x P => ((bornQ x P : ℚ) : ℝ)) ∧
    Q113.ortho.IsGrade g ∧ (∀ x P, g x P = 1 → x.1 ≤ P) ∧ IsLine l ∧ a.1 ≤ l ∧ Q113.ortho.hRow g a l = 0 ∧
    Q113.ortho.CaseV g := by
  have h : Q113.ortho.IsPlane := Q113.isPlane (diag_dim 3)
  have il : IsLine l := ⟨_, _, fun k => by
    obtain ⟨c, -, e⟩ := line_eq v1_ne v2_ne k
    have := congrFun e 0
    simp at this, rfl⟩
  have al : a.1 ≤ l := le_sup_left
  refine ⟨h, bornQ_transition, lawQ_grade, fun x P e => ?_, il, al, h_zero, ?_⟩
  · exact (lawQ_one_iff x P).1 (by exact_mod_cast (show ((lawQ x P : ℚ) : ℝ) = 1 from e))
  · exact (h.decide lawQ_grade il al).2.2.2 h_zero

end Vanishing

end ChainLaw
