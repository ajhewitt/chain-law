import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Subadditive
import Rankings.Proofs.LogIntegral
import Rankings.Proofs.RuleFive

/-!
# Rule (R6) is needed even if there are no gaps

`Rankings.needed_R6_without_gaps`: rank the sequences of rays of `ℝ(t)⁴`
by the integral of `log π(U)`, a function of `t`, over the interval from `0` to `1`.  Then (R1)–(R5) hold, the
ranking has no gaps, and (R6) fails.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

open Polynomial

namespace ChainLaw

open Herm Excl Rt

namespace LogRanking

/-- the space `ℝ(t)⁴` -/
abbrev T4 : Herm Rt (Fin 4 → Rt) := stdO Rt (Fin 4)

/-- a vector of polynomials -/
def pv (w : Fin 4 → ℝ[X]) : Fin 4 → Rt := fun i => po (w i)

/-- the form for polynomials -/
def fo (u w : Fin 4 → ℝ[X]) : ℝ[X] := ∑ i, u i * w i

theorem form_pv (u w : Fin 4 → ℝ[X]) : T4.form (pv u) (pv w) = po (fo u w) := by
  show ∑ i, po (u i) * po (w i) = _
  unfold fo; rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).symm

theorem fo_eval (u w : Fin 4 → ℝ[X]) (t : ℝ) : (fo u w).eval t = ∑ i, (u i).eval t * (w i).eval t := by
  unfold fo; rw [eval_finsetSum]; exact Finset.sum_congr rfl fun i _ => eval_mul

theorem fo_nonneg (u : Fin 4 → ℝ[X]) (t : ℝ) : 0 ≤ (fo u u).eval t := by
  rw [fo_eval]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem cauchy (u w : Fin 4 → ℝ[X]) (t : ℝ) : (fo u w * fo u w).eval t ≤ (fo u u * fo w w).eval t := by
  rw [eval_mul, eval_mul, fo_eval, fo_eval, fo_eval]
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => (u i).eval t) (fun i => (w i).eval t)
  simp only [pow_two] at this
  exact this

/-- the vectors have a common denominator -/
theorem exists_pv (v : Fin 4 → Rt) : ∃ (w : Fin 4 → ℝ[X]) (d : ℝ[X]), d ≠ 0 ∧ v = pv w <• (po d)⁻¹ := by
  classical
  let d : ℝ[X] := ∏ i, RatFunc.denom (v i)
  have dn : ∀ i, RatFunc.denom (v i) ≠ 0 := fun i => RatFunc.denom_ne_zero _
  have d0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => dn i
  refine ⟨fun i => RatFunc.num (v i) * ∏ j ∈ Finset.univ.erase i, RatFunc.denom (v j), d, d0, funext fun i => ?_⟩
  have e : d = RatFunc.denom (v i) * ∏ j ∈ Finset.univ.erase i, RatFunc.denom (v j) := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  have h : v i = po (RatFunc.num (v i)) / po (RatFunc.denom (v i)) := (RatFunc.num_div_denom (v i)).symm
  have r0 : (∏ j ∈ Finset.univ.erase i, RatFunc.denom (v j)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => dn j
  show v i = po (RatFunc.num (v i) * ∏ j ∈ Finset.univ.erase i, RatFunc.denom (v j)) * (po d)⁻¹
  rw [e, map_mul, map_mul, ← div_eq_mul_inv, mul_div_mul_right _ _ (po_ne r0)]
  exact h

/-- every state is the ray of a vector of polynomials -/
theorem exists_line_pv (x : Point (Submodule Rtᵐᵒᵖ (Fin 4 → Rt))) : ∃ (w : Fin 4 → ℝ[X]) (h : pv w ≠ 0), x = line Rt _ h := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨w, d, d0, e⟩ := exists_pv v
  have h : pv w ≠ 0 := fun k => hv (by rw [e, k, smul_zero])
  refine ⟨w, h, point_eq_line (Submodule.mem_span_singleton.2 ⟨MulOpposite.op (po d), ?_⟩) h⟩
  rw [e, ← mul_smul, ← MulOpposite.op_mul, inv_mul_cancel₀ (po_ne d0), MulOpposite.op_one, one_smul]

/-- the number of a step: the geometric mean of the Born weight on `[0, 1]` -/
def c (x y : Point (Submodule Rtᵐᵒᵖ (Fin 4 → Rt))) : ℝ := gm (T4.prF x y)

theorem prF_pv {u w : Fin 4 → ℝ[X]} (hu : pv u ≠ 0) (hw : pv w ≠ 0) :
    T4.prF (line Rt _ hu) (line Rt _ hw) = po (fo u w * fo u w) / po (fo u u * fo w w) := by
  rw [prF_line, form_pv, show T4.q (pv u) = T4.form (pv u) (pv u) from rfl, show T4.q (pv w) = T4.form (pv w) (pv w) from rfl, form_pv, form_pv, map_mul, map_mul, pow_two]

theorem fo_ne {u : Fin 4 → ℝ[X]} (hu : pv u ≠ 0) : fo u u ≠ 0 := fun k => T4.q_ne hu (by
  show T4.form (pv u) (pv u) = 0; rw [form_pv, k, map_zero])

theorem c_lt {x y : Point (Submodule Rtᵐᵒᵖ (Fin 4 → Rt))} (ne : x ≠ y) (h : ¬ T4.excl.perp x y) : c x y < 1 := by
  obtain ⟨u, hu, rfl⟩ := exists_line_pv x
  obtain ⟨w, hw, rfl⟩ := exists_line_pv y
  have f0 : fo u w ≠ 0 := fun k => h (by rw [T4.perp_line, form_pv, k, map_zero])
  have a0 := mul_ne_zero (fo_ne hu) (fo_ne hw)
  have lt : T4.prF (line Rt _ hu) (line Rt _ hw) < 1 := prF_lt (RingHom.id Rt) stdO_pos ne
  have n : fo u w * fo u w ≠ fo u u * fo w w := fun k => by
    rw [prF_pv, k, div_self (po_ne a0)] at lt; exact lt_irrefl _ lt
  unfold c
  rw [prF_pv, gm_div (mul_ne_zero f0 f0) a0, Real.exp_lt_one_iff, sub_neg]
  exact lp_lt (mul_ne_zero f0 f0) (fun t => by rw [eval_mul]; exact mul_self_nonneg _) (cauchy u w) n

/-- states near to a given one -/
theorem c_near (x : Point (Submodule Rtᵐᵒᵖ (Fin 4 → Rt))) {μ : ℝ} (hμ : μ < 1) : ∃ y, y ≠ x ∧ ¬ T4.excl.perp x y ∧ μ < c x y := by
  obtain ⟨b, xb⟩ := (stdO_rich (F := Rt)).other x
  obtain ⟨u, hu, rfl⟩ := exists_line_pv x
  obtain ⟨w, hw, rfl⟩ := exists_line_pv b
  have uw : fo u w = 0 := by
    have := xb; rw [T4.perp_line, form_pv] at this
    exact po_inj (this.trans (map_zero _).symm)
  set A := fo u u with hA
  set B := fo w w with hB
  have A0 : A ≠ 0 := fo_ne hu
  have B0 : B ≠ 0 := fo_ne hw
  have An := fo_nonneg u
  have Bn := fo_nonneg w
  set δ := (1 - μ) / 2 with hδ
  have δ0 : 0 < δ := by linarith
  set ε := √δ with hε
  have ε2 : ε * ε = δ := Real.mul_self_sqrt δ0.le
  have ε0 : 0 < ε := Real.sqrt_pos.2 δ0
  -- the vector `u (1 + A B) + w ε A`
  let v : Fin 4 → ℝ[X] := fun i => u i * (1 + A * B) + w i * (C ε * A)
  have uv : fo u v = A * (1 + A * B) := by
    have e : fo u v = fo u u * (1 + A * B) + fo u w * (C ε * A) := by
      unfold fo; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by show u i * (u i * _ + w i * _) = _; ring
    rw [e, uw, zero_mul, add_zero]
  have wv : fo w v = B * (C ε * A) := by
    have e : fo w v = fo u w * (1 + A * B) + fo w w * (C ε * A) := by
      unfold fo; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by show w i * (u i * _ + w i * _) = _; ring
    rw [e, uw, zero_mul, zero_add]
  have vv : fo v v = A * (1 + A * B) * (1 + A * B) + B * (C ε * A) * (C ε * A) := by
    have e : fo v v = fo u v * (1 + A * B) + fo w v * (C ε * A) := by
      unfold fo; rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by show (u i * _ + w i * _) * _ = _; ring
    rw [e, uv, wv]
  have one0 : (1 + A * B) ≠ 0 := fun k => by
    have := congrArg (eval 0) k
    rw [eval_add, eval_one, eval_mul, eval_zero] at this
    have := mul_nonneg (An 0) (Bn 0); linarith
  have uv0 : fo u v ≠ 0 := by rw [uv]; exact mul_ne_zero A0 one0
  have hv : pv v ≠ 0 := fun k => uv0 (po_inj (by
    rw [← form_pv, k, map_zero]; exact T4.zero_right _))
  have v0 : fo v v ≠ 0 := fo_ne hv
  have possible : ¬ T4.excl.perp (line Rt _ hu) (line Rt _ hv) := by
    rw [T4.perp_line, form_pv]; exact po_ne uv0
  refine ⟨line Rt _ hv, fun k => ?_, possible, ?_⟩
  · -- `w` is orthogonal to `u` and not to `v`
    have : T4.excl.perp (line Rt _ hv) (line Rt _ hw) := by rw [k]; exact xb
    have := T4.excl.symm this
    rw [T4.perp_line, form_pv, wv] at this
    exact po_ne (mul_ne_zero B0 (mul_ne_zero (C_ne_zero.2 ε0.ne') A0)) this
  · unfold c
    rw [prF_pv, gm_div (mul_ne_zero uv0 uv0) (mul_ne_zero A0 v0)]
    have n0 : fo u v * fo u v ≠ 0 := mul_ne_zero uv0 uv0
    have δ1 : (C (1 + δ) : ℝ[X]) ≠ 0 := C_ne_zero.2 (by linarith)
    have le : lp (A * fo v v) 0 1 ≤ lp (C (1 + δ) * (fo u v * fo u v)) 0 1 := by
      refine lp_mono (mul_ne_zero A0 v0) (fun t => by rw [eval_mul]; exact mul_nonneg (An t) (fo_nonneg v t)) (fun t => ?_) zero_le_one
      rw [vv, uv]
      simp only [eval_mul, eval_add, eval_one, eval_C]
      have h1 := An t
      have h2 := Bn t
      set α := A.eval t
      set β := B.eval t
      have h3 : 0 ≤ α * β := mul_nonneg h1 h2
      have h4 : α * β ≤ (1 + α * β) * (1 + α * β) := by nlinarith
      have h5 : 0 ≤ α * α * δ := mul_nonneg (mul_nonneg h1 h1) δ0.le
      have h6 := mul_le_mul_of_nonneg_left h4 h5
      have e : α * (α * (1 + α * β) * (1 + α * β) + β * (ε * α) * (ε * α)) = α * α * ((1 + α * β) * (1 + α * β)) + α * α * (ε * ε) * (α * β) := by ring
      rw [e, ε2]
      nlinarith
    rw [lp_mul δ1 n0, lp_C, sub_zero, one_mul] at le
    have h1 : Real.exp (-Real.log (1 + δ)) ≤ Real.exp (lp (fo u v * fo u v) 0 1 - lp (A * fo v v) 0 1) := Real.exp_le_exp.2 (by linarith)
    refine lt_of_lt_of_le ?_ h1
    rw [Real.exp_neg, Real.exp_log (by linarith), ← one_div, lt_div_iff₀ (by linarith)]
    have := mul_lt_mul_of_pos_right hμ δ0
    linarith

/-- the numbers of the steps, with the chain law -/
theorem c_wts : Wts T4.excl c where
  self x := by unfold c; rw [prF_self, map_one]
  comm x y := by unfold c; rw [prF_comm]
  pos h := gm_pos (prF_pos (RingHom.id Rt) stdO_pos h).ne'
  lt := c_lt
  near x _ hμ := c_near x hμ

theorem c_chain : Chain T4.excl c := fun {x z y} h => by
  unfold c; rw [← map_mul, prF_chain h]

/-! ### No gaps -/

theorem gm_real {s : ℝ} (h : 0 < s) : gm (algebraMap ℝ Rt s) = s := by
  have e : algebraMap ℝ Rt s = po (C s) / po 1 := by
    rw [map_one, div_one]
    show algebraMap ℝ (RatFunc ℝ) s = algebraMap ℝ[X] (RatFunc ℝ) (C s)
    rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
  have l1 : lp (1 : ℝ[X]) 0 1 = 0 := by
    have := lp_C 1 0 1
    rw [map_one, Real.log_one, mul_zero] at this; exact this
  rw [e, gm_div (C_ne_zero.2 h.ne') one_ne_zero, lp_C, l1, sub_zero, sub_zero, one_mul, Real.exp_log h]

/-- the state `(1, r, 0, 0)` for a real number `r` -/
theorem real_ne (r : Rt) : (![1, r, 0, 0] : Fin 4 → Rt) ≠ 0 := fun k => one_ne_zero (congrFun k 0)

theorem T4_form (u w : Fin 4 → Rt) : T4.form u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3 :=
  (Fin.sum_univ_four fun i => u i * w i)

theorem prF_real (r : Rt) : ¬ T4.excl.perp (e1 Rt) (line Rt _ (real_ne r)) ∧ T4.prF (e1 Rt) (line Rt _ (real_ne r)) = 1 / (1 + r ^ 2) := by
  have a1 : T4.form ![1, 0, 0, 0] ![1, r, 0, 0] = 1 := by rw [T4_form]; simp
  have a2 : T4.q ![1, 0, 0, 0] = 1 := by show T4.form _ _ = 1; rw [T4_form]; simp
  have a3 : T4.q ![1, r, 0, 0] = 1 + r ^ 2 := by show T4.form _ _ = _; rw [T4_form]; simp [pow_two]
  constructor
  · rw [e1, T4.perp_line, a1]; exact one_ne_zero
  · rw [e1, prF_line, a1, a2, a3, one_mul, one_pow]

/-- the ranking, by the products of the numbers of the steps -/
def rk4 (a : Point (Submodule Rtᵐᵒᵖ (Fin 4 → Rt))) : T4.excl.Ranking a := Ranking.byProd c

/-- **there are no gaps** -/
theorem noGaps : (rk4 (e1 Rt)).NoGaps := by
  have b0 : (![0, 1, 0, 0] : Fin 4 → Rt) ≠ 0 := fun k => one_ne_zero (congrFun k 1)
  have W := c_wts
  refine ⟨line Rt _ b0, fun k => ?_, ?_⟩
  · obtain ⟨d, d0, h⟩ := line_eq (D := Rt) _ _ k
    have : (0 : Rt) = 1 * d := congrFun h 0
    rw [one_mul] at this; exact d0 this.symm
  intro on le S ne hS ⟨m, hm, bm⟩
  have le_iff : ∀ {m y}, on m → on y → (le m y ↔ c (e1 Rt) m ≤ c (e1 Rt) y) := by
    intro m y hm hy
    have key : ∀ (hy : ¬ T4.excl.perp (e1 Rt) y) (hm : ¬ T4.excl.perp (e1 Rt) m),
        (rk4 (e1 Rt)).ge (Seq.step hy).fr (Seq.step hm).fr ↔ c (e1 Rt) m ≤ c (e1 Rt) y := fun hy hm => by
      show (Seq.step hm).val c ≤ (Seq.step hy).val c ↔ _
      rw [W.val_step, W.val_step]
    exact ⟨fun h => (key hy.2 hm.2).1 (h hy.2 hm.2), fun h hy hm => (key hy hm).2 h⟩
  -- the greatest lower bound of the numbers
  let N : Set ℝ := c (e1 Rt) '' S
  obtain ⟨y₀, hy₀⟩ := ne
  have Nne : N.Nonempty := ⟨_, y₀, hy₀, rfl⟩
  have low : ∀ v ∈ N, c (e1 Rt) m ≤ v := by rintro _ ⟨y, hy, rfl⟩; exact (le_iff hm (hS y hy)).1 (bm y hy)
  have bdd : BddBelow N := ⟨_, low⟩
  set s := sInf N with hs
  have s0 : 0 < s := (W.pos hm.2).trans_le (le_csInf Nne low)
  have s1 : s ≤ 1 := (csInf_le bdd ⟨y₀, hy₀, rfl⟩).trans (by
    by_cases k : e1 Rt = y₀
    · rw [← k, W.self]
    · exact (W.lt k (hS y₀ hy₀).2).le)
  -- it is the number of a real state
  have r2 : 0 ≤ 1 / s - 1 := by rw [sub_nonneg, le_div_iff₀ s0]; linarith
  set r := √(1 / s - 1) with hr
  obtain ⟨h1, h2⟩ := prF_real (algebraMap ℝ Rt r)
  have val : c (e1 Rt) (line Rt _ (real_ne (algebraMap ℝ Rt r))) = s := by
    unfold c
    rw [h2]
    have e : (1 : Rt) / (1 + algebraMap ℝ Rt r ^ 2) = algebraMap ℝ Rt s := by
      rw [← map_pow, Real.sq_sqrt r2, map_sub, map_one, add_sub_cancel, map_div₀, map_one, one_div_one_div]
    rw [e, gm_real s0]
  have hon : on (line Rt _ (real_ne (algebraMap ℝ Rt r))) := by
    refine ⟨Sp.line e1_ne b0 _ ⟨1, algebraMap ℝ Rt r, ?_⟩, h1⟩
    funext i
    fin_cases i <;> simp
  refine ⟨_, hon, fun y hy => (le_iff hon (hS y hy)).2 ?_, fun m' hm' h => (le_iff hm' hon).2 ?_⟩
  · rw [val]; exact csInf_le bdd ⟨y, hy, rfl⟩
  · rw [val]
    refine le_csInf Nne ?_
    rintro _ ⟨y, hy, rfl⟩; exact (le_iff hm' (hS y hy)).1 (h y hy)

/-! ### Alternatives that are both implausible -/

/-- the value of the form at a vector is a quotient of polynomials that are nonnegative at all points -/
theorem exists_q {v : Fin 4 → Rt} (hv : v ≠ 0) : ∃ P Q : ℝ[X], P ≠ 0 ∧ Q ≠ 0 ∧ (∀ t : ℝ, 0 ≤ P.eval t) ∧ (∀ t : ℝ, 0 ≤ Q.eval t) ∧ T4.q v = po P / po Q := by
  obtain ⟨w, d, d0, e⟩ := exists_pv v
  have hw : pv w ≠ 0 := fun k => hv (by rw [e, k, smul_zero])
  refine ⟨fo w w, d * d, fo_ne hw, mul_ne_zero d0 d0, fo_nonneg w, fun t => by rw [eval_mul]; exact mul_self_nonneg _, ?_⟩
  have h : T4.q (pv w) = po (fo w w) := form_pv w w
  rw [e, q_smul_triv, h, map_mul]
  have := po_ne d0
  field_simp

/-- `(2t)^k` -/
def tw (k : ℕ) : ℝ[X] := (C 2 * X) ^ k

theorem two_ne : (C 2 * X : ℝ[X]) ≠ 0 := mul_ne_zero (C_ne_zero.2 two_ne_zero) X_ne_zero

theorem tw_ne (k : ℕ) : tw k ≠ 0 := pow_ne_zero k two_ne

theorem lp_tw (k : ℕ) (a b : ℝ) : lp (tw k) a b = k * lp (C 2 * X) a b := by
  induction k with
  | zero =>
    have := lp_C 1 a b
    rw [map_one, Real.log_one, mul_zero] at this
    rw [tw, pow_zero, this, Nat.cast_zero, zero_mul]
  | succ k ih =>
    have : tw (k + 1) = tw k * (C 2 * X) := pow_succ _ _
    rw [this, lp_mul (tw_ne k) two_ne, ih]; push_cast; ring

theorem two_eval (t : ℝ) : (C 2 * X : ℝ[X]).eval t = 2 * t := by simp

/-- on the right half of the interval the integral of `log 2t` is positive -/
theorem right_pos : 0 < lp (C 2 * X) (1 / 2) 1 := by
  refine intervalIntegral.intervalIntegral_pos_of_pos_on (log_int _ _ _) (fun t ht => ?_) (by norm_num)
  rw [two_eval]
  exact Real.log_pos (by linarith [ht.1])

/-- and on the left half it is negative -/
theorem left_neg : lp (C 2 * X) 0 (1 / 2) < 0 := by
  have : 0 < ∫ t in (0 : ℝ)..(1 / 2), -Real.log ((C 2 * X : ℝ[X]).eval t) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on (log_int _ _ _).neg (fun t ht => ?_) (by norm_num)
    rw [two_eval, neg_pos]
    exact Real.log_neg (by linarith [ht.1]) (by linarith [ht.2])
  rw [intervalIntegral.integral_neg, neg_pos] at this
  exact this

/-- **on every line through `a` there are alternatives that are both as implausible as we like** -/
theorem both_small (a c' : Point (Submodule Rtᵐᵒᵖ (Fin 4 → Rt))) (ac : T4.excl.perp a c') {η : ℝ} (hη : 0 < η) :
    ∃ y y', y ∈ T4.excl.Line a c' ∧ y' ∈ T4.excl.Line a c' ∧ T4.excl.perp y y' ∧ y ≠ a ∧ ¬ T4.excl.perp a y ∧ ¬ T4.excl.perp a y' ∧
      c a y < η ∧ c a y' < η := by
  obtain ⟨P₁, Q₁, P₁0, Q₁0, P₁n, Q₁n, e₁⟩ := exists_q (rep_spec a).1
  obtain ⟨P₂, Q₂, P₂0, Q₂0, P₂n, Q₂n, e₂⟩ := exists_q (rep_spec c').1
  set Q := P₁ * Q₂ with hQ
  set P := P₂ * Q₁ with hP
  have Q0 : Q ≠ 0 := mul_ne_zero P₁0 Q₂0
  have P0 : P ≠ 0 := mul_ne_zero P₂0 Q₁0
  have Qn : ∀ t : ℝ, 0 ≤ Q.eval t := fun t => by rw [hQ, eval_mul]; exact mul_nonneg (P₁n t) (Q₂n t)
  have Pn : ∀ t : ℝ, 0 ≤ P.eval t := fun t => by rw [hP, eval_mul]; exact mul_nonneg (P₂n t) (Q₁n t)
  have r1 := right_pos
  have r0 := left_neg
  set c1 := lp (C 2 * X) (1 / 2) 1
  set c0 := lp (C 2 * X) 0 (1 / 2)
  -- a large power
  obtain ⟨k, hk1, hk0⟩ : ∃ k : ℕ, -Real.log η < 2 * k * c1 + (lp P (1 / 2) 1 - lp Q (1 / 2) 1) ∧
      -Real.log η < -(2 * k * c0) + (lp Q 0 (1 / 2) - lp P 0 (1 / 2)) := by
    obtain ⟨m, hm⟩ := exists_nat_gt (max ((-Real.log η - (lp P (1 / 2) 1 - lp Q (1 / 2) 1)) / (2 * c1)) ((-Real.log η - (lp Q 0 (1 / 2) - lp P 0 (1 / 2))) / (-(2 * c0))))
    have h1 := (le_max_left _ _).trans_lt hm
    have h2 := (le_max_right _ _).trans_lt hm
    rw [div_lt_iff₀ (by linarith)] at h1 h2
    exact ⟨m, by linarith, by linarith⟩
  set S := tw k with hS
  have S0 : S ≠ 0 := tw_ne k
  set R := S * S * P with hR
  have R0 : R ≠ 0 := mul_ne_zero (mul_ne_zero S0 S0) P0
  have Rn : ∀ t : ℝ, 0 ≤ R.eval t := fun t => by rw [hR, eval_mul, eval_mul]; exact mul_nonneg (mul_self_nonneg _) (Pn t)
  have F0 : Q + R ≠ 0 := fun z => Q0 (by
    refine Polynomial.funext fun t => ?_
    have := congrArg (eval t) z
    rw [eval_add, eval_zero] at this
    rw [eval_zero]; linarith [Qn t, Rn t])
  -- the integral of the logarithm of `Q + R`
  have big : lp Q 0 (1 / 2) + lp R (1 / 2) 1 ≤ lp (Q + R) 0 1 := by
    rw [← lp_split (Q + R) 0 (1 / 2) 1]
    refine add_le_add (lp_mono Q0 Qn (fun t => ?_) (by norm_num)) (lp_mono R0 Rn (fun t => ?_) (by norm_num))
    · rw [eval_add]; linarith [Rn t]
    · rw [eval_add]; linarith [Qn t]
  have lR : ∀ a b, lp R a b = 2 * k * lp (C 2 * X) a b + lp P a b := fun a b => by
    rw [hR, lp_mul (mul_ne_zero S0 S0) P0, lp_mul S0 S0, hS, lp_tw]; ring
  have hR1 := lR (1 / 2) 1
  have hR0 := lR 0 (1 / 2)
  have sQ := lp_split Q 0 (1 / 2) 1
  have sR := lp_split R 0 (1 / 2) 1
  obtain ⟨y, y', h1, h2, h3, h4, h5, h6, h7⟩ := exists_alternatives (H := T4) ac (po_ne S0)
  have v1 : T4.prF a y = po Q / po (Q + R) := by
    have n1 := po_ne P₁0
    have n2 := po_ne Q₁0
    have n3 := po_ne P₂0
    have n4 := po_ne Q₂0
    have n5 := po_ne F0
    rw [h7, e₁, e₂]
    have e : po (Q + R) = po P₁ * po Q₂ + po S ^ 2 * (po P₂ * po Q₁) := by
      rw [hQ, hR, hP, map_add, map_mul, map_mul, map_mul, map_mul]; ring
    rw [e] at n5 ⊢
    have n6 : po P₁ / po Q₁ + po S ^ 2 * (po P₂ / po Q₂) ≠ 0 := by
      have : po P₁ / po Q₁ + po S ^ 2 * (po P₂ / po Q₂) = (po P₁ * po Q₂ + po S ^ 2 * (po P₂ * po Q₁)) / (po Q₁ * po Q₂) := by field_simp
      rw [this]; exact div_ne_zero n5 (mul_ne_zero n2 n4)
    rw [div_eq_div_iff n6 n5, hQ, map_mul]
    field_simp
  have v2 : T4.prF a y' = po R / po (Q + R) := by
    have := prF_sum ac h1 h2 h3
    rw [v1] at this
    have n5 := po_ne F0
    rw [eq_div_iff n5]
    have : T4.prF a y' = 1 - po Q / po (Q + R) := by rw [← this]; ring
    rw [this, sub_mul, one_mul, div_mul_cancel₀ _ n5, map_add]; ring
  refine ⟨y, y', h1, h2, h3, h4, h5, h6, ?_, ?_⟩
  · unfold c
    rw [v1, gm_div Q0 F0, ← Real.lt_log_iff_exp_lt hη]; linarith
  · unfold c
    rw [v2, gm_div R0 F0, ← Real.lt_log_iff_exp_lt hη]; linarith

/-- a line through `a` in terms of a state that excludes `a` -/
theorem exists_perp_on {X : Type*} {E : Excl X} (rich : E.Rich) {a b : X} (ba : b ≠ a) : ∃ d, E.perp a d ∧ E.Line a b = E.Line a d := by
  obtain ⟨d, h1, h2, h3⟩ := rich.leaves ba
  exact ⟨d, E.symm h1, Set.ext fun z => ⟨fun h t ta tc => h t ta (E.symm ((h3 t ta).1 (E.symm tc))), fun h t ta tb => h t ta (E.symm ((h3 t ta).2 (E.symm tb)))⟩⟩

/-- **(R6) fails** -/
theorem not_R6 : ¬ (rk4 (e1 Rt)).R6 := by
  have W := c_wts
  rintro ⟨b, T, ba, h⟩
  obtain ⟨d, ad, L⟩ := exists_perp_on (stdO_rich (F := Rt)) ba
  have Tp : 0 < T.val c := W.val_pos T
  obtain ⟨y, y', h1, h2, h3, h4, h5, h6, h7, h8⟩ := both_small (e1 Rt) d ad Tp
  have small : ∀ {z} (hz : ¬ T4.excl.perp (e1 Rt) z), c (e1 Rt) z < T.val c → ¬ (rk4 (e1 Rt)).ge (Seq.back hz).fr T.fr := by
    intro z hz lt k
    have k : T.val c ≤ (Seq.back hz).val c := k
    rw [W.val_back] at k
    have p := W.pos hz
    have : c (e1 Rt) z ≤ 1 := by
      have := W.val_le (Seq.step hz); rwa [W.val_step] at this
    nlinarith
  rcases h y y' (by rw [L]; exact h1) (by rw [L]; exact h2) h3 h4 h5 h6 with k | k
  · exact small h5 h7 k
  · exact small h6 h8 k

/-- the ranking is the one by the integral of `log π(U)` from `0` to `1` -/
theorem rk4_ge {a : Point (Submodule Rtᵐᵒᵖ (Fin 4 → Rt))} (U V : T4.excl.From a) : (rk4 a).ge U V ↔ logInt (T4.piF V.2) ≤ logInt (T4.piF U.2) := by
  have e : ∀ {x y} (U : T4.excl.Seq x y), U.val c = Real.exp (logInt (T4.piF U)) := by
    intro x y U
    have h : U.val c = gm (T4.piF U) := (Seq.val_map (gm : Rt →* ℝ) T4.prF U).symm
    have ne : T4.piF U ≠ 0 := ((stdO_wts (F := Rt)).val_pos U).ne'
    rw [h, gm_ne ne]
  show V.2.val c ≤ U.2.val c ↔ _
  rw [e, e, Real.exp_le_exp]

end LogRanking

open LogRanking in
/-- **(R6) is needed even if there are no gaps**: the ranking of the sequences of rays of `ℝ(t)⁴` by the
    integral of `log π(U)` over the interval from `0` to `1` satisfies (R1)–(R5), it has no gaps, and (R6)
    fails. -/
theorem needed_R6_without_gaps :
    let R : (stdO Rt (Fin 4)).excl.Ranking (e1 Rt) := Ranking.byVal fun U => logInt ((stdO Rt (Fin 4)).piF U.2)
    R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.NoGaps ∧ ¬ R.R6 := by
  have W := c_wts
  have e : (Ranking.byVal fun U => logInt ((stdO Rt (Fin 4)).piF U.2) : (stdO Rt (Fin 4)).excl.Ranking (e1 Rt)) = rk4 (e1 Rt) := by
    have : (Ranking.byVal fun U => logInt ((stdO Rt (Fin 4)).piF U.2) : (stdO Rt (Fin 4)).excl.Ranking (e1 Rt)).ge = (rk4 (e1 Rt)).ge := by
      funext U V; exact propext (rk4_ge U V).symm
    cases h1 : (Ranking.byVal fun U => logInt ((stdO Rt (Fin 4)).piF U.2) : (stdO Rt (Fin 4)).excl.Ranking (e1 Rt))
    cases h2 : rk4 (e1 Rt)
    rw [h1, h2] at this
    cases this; rfl
  intro R
  have : R = rk4 (e1 Rt) := e
  rw [this]
  exact ⟨Ranking.byVal_total _, W.r1 c_chain, W.r2, W.r3, W.r4, W.r5, noGaps, not_R6⟩

end ChainLaw
