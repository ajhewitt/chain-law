import Rankings.Proofs.FieldWeights
import Shared.Space.Functions

/-!
# Rule (R5) is needed

The ranking of `Rankings.needed_R5`, on the rays of `ℝ(t)⁴`
with the order of `ℝ(t)` in which `t` is positive and smaller than every positive real number.  Over any
ordered field the ranking by the weight in the field satisfies the rules other than (R5).
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw

open Herm Excl

variable (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] [StarRing F] [TrivialStar F] (ι : Type*) [Fintype ι]

/-- **The space `Fⁿ` over an ordered field, with the form `∑ uᵢ wᵢ`** -/
def Herm.stdO : Herm F (ι → F) where
  form u w := ∑ i, u i * w i
  add_right u v w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
  smul_right u v a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  symm u v := by
    rw [star_trivial]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  aniso v h := by
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (v i)).1 h i (Finset.mem_univ i)
    exact mul_self_eq_zero.1 this

variable {F ι}

theorem stdO_pos (v : ι → F) (v0 : v ≠ 0) : 0 < (stdO F ι).q v := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun k => v0 ((stdO F ι).aniso v k.symm)

/-- (X1)–(X3) hold -/
theorem stdO_rich : (stdO F (Fin 4)).excl.Rich := by
  have f : ∀ u w : Fin 4 → F, (stdO F (Fin 4)).form u w = ∑ i, u i * w i := fun _ _ => rfl
  refine (stdO F (Fin 4)).rich (a := ![1, 0, 0, 0]) (b := ![0, 1, 0, 0]) (c := ![0, 0, 1, 0]) (d := ![0, 0, 0, 1])
    (fun k => one_ne_zero (congrFun k 0)) (fun k => one_ne_zero (congrFun k 1)) (fun k => one_ne_zero (congrFun k 2))
    (fun k => one_ne_zero (congrFun k 3)) ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [f, Fin.sum_univ_four] <;> simp

/-- **states near to a given one** -/
theorem stdO_near (x : Point (Submodule Fᵐᵒᵖ (Fin 4 → F))) {μ : F} (hμ : μ < 1) :
    ∃ y, y ≠ x ∧ ¬ (stdO F (Fin 4)).excl.perp x y ∧ μ < (stdO F (Fin 4)).prF x y := by
  obtain ⟨b, xb⟩ := stdO_rich.other x
  have A := stdO_pos _ (rep_spec x).1
  have B := stdO_pos _ (rep_spec b).1
  set A₁ := (stdO F (Fin 4)).q (rep x)
  set B₁ := (stdO F (Fin 4)).q (rep b)
  have m : 0 < 1 - μ := by linarith
  set s := min 1 (A₁ * (1 - μ) / (2 * B₁)) with hs
  have s0 : 0 < s := lt_min one_pos (by positivity)
  have s1 : s ≤ 1 := min_le_left _ _
  have s2 : s * B₁ ≤ A₁ * (1 - μ) / 2 := by
    have : s ≤ A₁ * (1 - μ) / (2 * B₁) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  obtain ⟨y, -, -, -, -, ne, xy, -, e⟩ := exists_alternatives xb s0.ne'
  refine ⟨y, ne, xy, ?_⟩
  rw [e, lt_div_iff₀ (by positivity)]
  have s3 : s ^ 2 * B₁ ≤ s * B₁ := mul_le_mul_of_nonneg_right (by nlinarith) B.le
  have s4 : 0 < s ^ 2 * B₁ := by positivity
  have s5 : 0 < A₁ * (1 - μ) := by positivity
  by_cases k : μ ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg k (by positivity)).trans_lt A
  · push Not at k
    have : μ * (s ^ 2 * B₁) < 1 * (A₁ * (1 - μ)) := mul_lt_mul'' hμ (by linarith) k.le s4.le
    linarith

theorem stdO_wts : Wts (stdO F (Fin 4)).excl (stdO F (Fin 4)).prF :=
  wts_of (RingHom.id F) stdO_pos fun x _ hμ => stdO_near x hμ

/-- **Over every ordered field the ranking by the weight in the field satisfies the rules other than (R5).** -/
theorem stdO_rules (a : Point (Submodule Fᵐᵒᵖ (Fin 4 → F))) :
    let R : (stdO F (Fin 4)).excl.Ranking a := Ranking.byVal fun U => (stdO F (Fin 4)).piF U.2
    R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R6 := by
  have W := stdO_wts (F := F)
  obtain ⟨b, ab⟩ := (stdO_rich (F := F)).other a
  exact ⟨Ranking.byVal_total _, W.r1 (chain_of (RingHom.id F)), W.r2, W.r3, W.r4, W.r6 (half_of (RingHom.id F) stdO_pos ab)⟩

/-- **and it satisfies (R5) only if the field is Archimedean** -/
theorem stdO_not_R5 {t : F} (t0 : 0 < t) (small : ∀ n : ℕ, n * t < 1) :
    ¬ (Ranking.byVal fun U => (stdO F (Fin 4)).piF U.2 : (stdO F (Fin 4)).excl.Ranking (e1 F)).R5 := by
  intro h
  have W := stdO_wts (F := F)
  have f : ∀ u w : Fin 4 → F, (stdO F (Fin 4)).form u w = ∑ i, u i * w i := fun _ _ => rfl
  have ne : ∀ r : F, (![1, r, 0, 0] : Fin 4 → F) ≠ 0 := fun r k => one_ne_zero (congrFun k 0)
  have pos : ∀ r, ¬ (stdO F (Fin 4)).excl.perp (e1 F) (line F _ (ne r)) := fun r => by
    rw [e1, (stdO F (Fin 4)).perp_line, f, Fin.sum_univ_four]; simp
  have val : ∀ r, (stdO F (Fin 4)).prF (e1 F) (line F _ (ne r)) = 1 / (1 + r ^ 2) := by
    intro r
    have a1 : (stdO F (Fin 4)).form ![1, 0, 0, 0] ![1, r, 0, 0] = 1 := by rw [f, Fin.sum_univ_four]; simp
    have a2 : (stdO F (Fin 4)).q ![1, 0, 0, 0] = 1 := by show (stdO F (Fin 4)).form _ _ = 1; rw [f, Fin.sum_univ_four]; simp
    have a3 : (stdO F (Fin 4)).q ![1, r, 0, 0] = 1 + r ^ 2 := by
      show (stdO F (Fin 4)).form _ _ = _; rw [f, Fin.sum_univ_four]; simp [pow_two]
    rw [e1, prF_line, a1, a2, a3, one_mul, one_pow]
  have n0 : line F _ (ne t) ≠ e1 F := fun k => by
    obtain ⟨c, -, e⟩ := line_eq (D := F) _ _ k
    have h1 : t = 0 * c := congrFun e 1
    rw [zero_mul] at h1; exact t0.ne' h1
  obtain ⟨n, hn⟩ := h (Seq.back (pos t)) (Wts.back_length _ n0) (Seq.step (pos 1)).fr
  change ((Seq.back (pos t)).pow n).val _ ≤ (Seq.step (pos 1)).val _ at hn
  rw [Wts.val_pow, W.val_back, W.val_step, val, val, ← pow_mul] at hn
  -- the powers of `1/(1 + t²)` stay above one half
  have t1 : t < 1 := by have := small 1; rwa [Nat.cast_one, one_mul] at this
  have h1 : 1 - t ≤ 1 / (1 + t ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith [mul_pos t0 t0, mul_pos (mul_pos t0 t0) t0]
  have h2 : 1 + ((2 * n : ℕ) : F) * (-t) ≤ (1 + -t) ^ (2 * n) := one_add_mul_le_pow (by linarith) _
  have h3 : (1 + -t) ^ (2 * n) ≤ (1 / (1 + t ^ 2)) ^ (2 * n) := pow_le_pow_left₀ (by linarith) (by linarith) _
  have h4 := small (4 * n)
  push_cast at h2 h4
  have h5 : (1 : F) / (1 + 1 ^ 2) = 1 / 2 := by norm_num
  rw [h5] at hn
  linarith

/-! ### `ℝ(t)⁴` -/

/-- **(R5) is needed.** -/
theorem needed_R5 : let R : (stdO Rt (Fin 4)).excl.Ranking (e1 Rt) := Ranking.byVal fun U => (stdO Rt (Fin 4)).piF U.2
    R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ ¬ R.R5 ∧ R.R6 := by
  obtain ⟨h0, h1, h2, h3, h4, h6⟩ := stdO_rules (e1 Rt)
  exact ⟨h0, h1, h2, h3, h4, stdO_not_R5 Rt.t_pos Rt.t_small, h6⟩

end ChainLaw
