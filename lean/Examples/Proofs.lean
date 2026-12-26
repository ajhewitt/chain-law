import Examples.Light
import Rankings.Proofs.Amplitudes
import Rankings.Proofs.Backward
import Rankings.Proofs.Spaces

/-!
# Examples: the proofs
-/

set_option autoImplicit false

open scoped RightActions

namespace Examples

open ChainLaw ChainLaw.Excl ChainLaw.Herm

theorem form2 (u w : Fin 2 → ℂ) : (std ℂ (Fin 2)).form u w = star (u 0) * w 0 + star (u 1) * w 1 := by
  show ∑ i, star (u i) * w i = _
  rw [Fin.sum_univ_two]

theorem form3 (u w : Fin 3 → ℂ) : (std ℂ (Fin 3)).form u w = star (u 0) * w 0 + star (u 1) * w 1 + star (u 2) * w 2 :=
  by
  show ∑ i, star (u i) * w i = _
  rw [Fin.sum_univ_three]

theorem inner2 : (std ℂ (Fin 2)).Inner := std_inner
theorem inner3 : (std ℂ (Fin 3)).Inner := std_inner

/-- the weight of two states of `ℂ²` with given numbers -/
theorem pr2 {u w : Fin 2 → ℂ} (u0 : u ≠ 0) (w0 : w ≠ 0) {f p q : ℂ} (h : (std ℂ (Fin 2)).form u w = f) (hp : (std ℂ (Fin 2)).form u u = p) (hq : (std ℂ (Fin 2)).form w w = q) :
    (std ℂ (Fin 2)).pr (line ℂ u u0) (line ℂ w w0) = ‖f‖ ^ 2 / (‖p‖ * ‖q‖) := by
  rw [pr_line]; unfold wt Herm.q; rw [h, hp, hq]

theorem pr3 {u w : Fin 3 → ℂ} (u0 : u ≠ 0) (w0 : w ≠ 0) {f p q : ℂ} (h : (std ℂ (Fin 3)).form u w = f) (hp : (std ℂ (Fin 3)).form u u = p) (hq : (std ℂ (Fin 3)).form w w = q) :
    (std ℂ (Fin 3)).pr (line ℂ u u0) (line ℂ w w0) = ‖f‖ ^ 2 / (‖p‖ * ‖q‖) := by
  rw [pr_line]; unfold wt Herm.q; rw [h, hp, hq]

theorem filters_proved : filters := by
  have v0 : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
  have h0 : (![0, 1] : Fin 2 → ℂ) ≠ 0 := fun k => one_ne_zero (congrFun k 1)
  have d0 : (![1, 1] : Fin 2 → ℂ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
  have e1 : (std ℂ (Fin 2)).pr (line ℂ _ v0) (line ℂ _ h0) = 0 := by
    rw [pr2 v0 h0 (f := 0) (p := 1) (q := 1) (by rw [form2]; simp) (by rw [form2]; simp) (by rw [form2]; simp)]; norm_num
  have e2 : (std ℂ (Fin 2)).pr (line ℂ _ v0) (line ℂ _ d0) = 1 / 2 := by
    rw [pr2 v0 d0 (f := 1) (p := 1) (q := 2) (by rw [form2]; simp) (by rw [form2]; simp) (by rw [form2]; simp; norm_num)]; norm_num
  have e3 : (std ℂ (Fin 2)).pr (line ℂ _ d0) (line ℂ _ h0) = 1 / 2 := by
    rw [pr2 d0 h0 (f := 1) (p := 2) (q := 1) (by rw [form2]; simp) (by rw [form2]; simp; norm_num) (by rw [form2]; simp)]; norm_num
  exact ⟨v0, h0, d0, e1, e2, e3, by rw [e2, e3]; norm_num⟩

theorem box_proved : box := by
  have p0 : (![1, 1, 1] : Fin 3 → ℂ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
  have b0 : (![1, 1, 0] : Fin 3 → ℂ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
  have o0 : (![0, 0, 1] : Fin 3 → ℂ) ≠ 0 := fun k => one_ne_zero (congrFun k 2)
  have l0 : (![1, 0, 0] : Fin 3 → ℂ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
  have s0 : (![1, 0, 1] : Fin 3 → ℂ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
  have pp : (std ℂ (Fin 3)).form ![1, 1, 1] ![1, 1, 1] = 3 := by rw [form3]; simp; norm_num
  have bb : (std ℂ (Fin 3)).form ![1, 1, 0] ![1, 1, 0] = 2 := by rw [form3]; simp; norm_num
  have oo : (std ℂ (Fin 3)).form ![0, 0, 1] ![0, 0, 1] = 1 := by rw [form3]; simp
  have ll : (std ℂ (Fin 3)).form ![1, 0, 0] ![1, 0, 0] = 1 := by rw [form3]; simp
  have ss : (std ℂ (Fin 3)).form ![1, 0, 1] ![1, 0, 1] = 2 := by rw [form3]; simp; norm_num
  have e1 : (std ℂ (Fin 3)).pr (line ℂ _ p0) (line ℂ _ b0) = 2 / 3 := by rw [pr3 p0 b0 (f := 2) (by rw [form3]; simp; norm_num) pp bb]; norm_num
  have e2 : (std ℂ (Fin 3)).pr (line ℂ _ p0) (line ℂ _ o0) = 1 / 3 := by rw [pr3 p0 o0 (f := 1) (by rw [form3]; simp) pp oo]; norm_num
  have e3 : (std ℂ (Fin 3)).pr (line ℂ _ p0) (line ℂ _ l0) = 1 / 3 := by rw [pr3 p0 l0 (f := 1) (by rw [form3]; simp) pp ll]; norm_num
  have e4 : (std ℂ (Fin 3)).pr (line ℂ _ b0) (line ℂ _ l0) = 1 / 2 := by rw [pr3 b0 l0 (f := 1) (by rw [form3]; simp) bb ll]; norm_num
  have e5 : (std ℂ (Fin 3)).pr (line ℂ _ p0) (line ℂ _ s0) = 2 / 3 := by rw [pr3 p0 s0 (f := 2) (by rw [form3]; simp; norm_num) pp ss]; norm_num
  have e6 : (std ℂ (Fin 3)).pr (line ℂ _ b0) (line ℂ _ s0) = 1 / 4 := by rw [pr3 b0 s0 (f := 1) (by rw [form3]; simp) bb ss]; norm_num
  have e7 : (std ℂ (Fin 3)).pr (line ℂ _ o0) (line ℂ _ s0) = 1 / 2 := by rw [pr3 o0 s0 (f := 1) (by rw [form3]; simp) oo ss]; norm_num
  refine ⟨p0, b0, o0, l0, s0, e1, e2, e3, e4, ?_, e5, e6, e7, by show _ * _ + _ * _ = _; rw [e1, e6, e2, e7]; norm_num, fun h => ?_⟩
  · rw [implied_iff b0 p0 l0, show (std ℂ (Fin 3)).q ![1, 1, 0] = 2 from bb]
    have h1 : (std ℂ (Fin 3)).form ![1, 0, 0] ![1, 1, 0] = 1 := by rw [form3]; simp
    have h2 : (std ℂ (Fin 3)).form ![1, 1, 0] ![1, 1, 1] = 2 := by rw [form3]; simp; norm_num
    have h3 : (std ℂ (Fin 3)).form ![1, 0, 0] ![1, 1, 1] = 1 := by rw [form3]; simp
    rw [h1, h2, h3]; norm_num
  · have := pr_chain h
    rw [e1, e5, e6] at this
    norm_num at this

theorem round_trip_proved : round_trip := by
  have v0 : (![1, 0] : Fin 2 → ℂ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
  have d0 : (![1, 1] : Fin 2 → ℂ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
  have c0 : (![1, Complex.I] : Fin 2 → ℂ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
  have I2 : (starRingEnd ℂ) Complex.I * Complex.I = 1 := by rw [Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg]
  have vv : (std ℂ (Fin 2)).form ![1, 0] ![1, 0] = 1 := by rw [form2]; simp
  have dd : (std ℂ (Fin 2)).form ![1, 1] ![1, 1] = 2 := by rw [form2]; simp; norm_num
  have cc : (std ℂ (Fin 2)).form ![1, Complex.I] ![1, Complex.I] = 2 := by rw [form2]; simp; norm_num
  have dv : (std ℂ (Fin 2)).form ![1, 1] ![1, 0] = 1 := by rw [form2]; simp
  have cd : (std ℂ (Fin 2)).form ![1, Complex.I] ![1, 1] = 1 - Complex.I := by rw [form2]; simp; ring
  have vc : (std ℂ (Fin 2)).form ![1, 0] ![1, Complex.I] = 1 := by rw [form2]; simp
  have vd' : (std ℂ (Fin 2)).form ![1, 0] ![1, 1] = 1 := by rw [form2]; simp
  have dc' : (std ℂ (Fin 2)).form ![1, 1] ![1, Complex.I] = 1 + Complex.I := by rw [form2]; simp
  have cv' : (std ℂ (Fin 2)).form ![1, Complex.I] ![1, 0] = 1 := by rw [form2]; simp
  have n1 : (1 : ℂ) + Complex.I ≠ 0 := fun k => by have := congrArg Complex.im k; simp at this
  have n2 : (1 : ℂ) - Complex.I ≠ 0 := fun k => by have := congrArg Complex.im k; simp at this
  have vd : ¬ (std ℂ (Fin 2)).excl.perp (line ℂ _ v0) (line ℂ _ d0) := fun k => one_ne_zero (vd'.symm.trans (((std ℂ (Fin 2)).perp_line v0 d0).1 k))
  have dc : ¬ (std ℂ (Fin 2)).excl.perp (line ℂ _ d0) (line ℂ _ c0) := fun k => n1 (dc'.symm.trans (((std ℂ (Fin 2)).perp_line d0 c0).1 k))
  have cv : ¬ (std ℂ (Fin 2)).excl.perp (line ℂ _ c0) (line ℂ _ v0) := fun k => one_ne_zero (cv'.symm.trans (((std ℂ (Fin 2)).perp_line c0 v0).1 k))
  have w : (std ℂ (Fin 2)).pi ((Seq.step vd).app ((Seq.step dc).app (Seq.step cv))) = 1 / 8 := by
    have s : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; norm_num
    rw [pi_app, pi_app, pi_step inner2, pi_step inner2, pi_step inner2, pr2 v0 d0 vd' vv dd, pr2 d0 c0 dc' dd cc, pr2 c0 v0 cv' cc vv, s]
    norm_num
  refine ⟨v0, d0, c0, vd, dc, cv, fun r hr rv => ?_, ?_, ?_, w, by rw [pi_rev]; exact w⟩
  · -- the vectors on the other two rays are multiples of `d` and `c`
    have on : ∀ {u : Fin 2 → ℂ} (u0 : u ≠ 0), ∃ a : ℂ, a ≠ 0 ∧ r (line ℂ u u0) = u <• a := fun {u} u0 => by
      obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 (hr (line ℂ u u0)).1
      refine ⟨a.unop, fun k => (hr (line ℂ u u0)).2 ?_, e.symm⟩
      rw [← e, show a = 0 from MulOpposite.unop_injective k, zero_smul]
    obtain ⟨p, p0, rd⟩ := on d0
    obtain ⟨q, q0, rc⟩ := on c0
    have sp : star p ≠ 0 := star_ne_zero.2 p0
    have sq : star q ≠ 0 := star_ne_zero.2 q0
    have co : ∀ (a b : ℂ) (u w : Fin 2 → ℂ), (std ℂ (Fin 2)).co (u <• a) (w <• b) = (star a * (std ℂ (Fin 2)).form u u * a)⁻¹ * (star a * (std ℂ (Fin 2)).form u w * b) := fun a b u w => by
      unfold Herm.co Herm.q; rw [(std ℂ (Fin 2)).smul_left, (std ℂ (Fin 2)).smul_right, (std ℂ (Fin 2)).smul_left, (std ℂ (Fin 2)).smul_right]; ring
    have one : ∀ u : Fin 2 → ℂ, u = u <• (1 : ℂ) := fun u => by rw [MulOpposite.op_one, one_smul]
    constructor
    · rw [amp_app, amp_app, amp_step hr, amp_step hr, amp_step hr, rv, rd, rc, one ![1, 0], co, co, co, star_one, dd, cc, vv, dv, cd, vc]
      field_simp
      norm_num
    · rw [Seq.rev_app, Seq.rev_app, Seq.rev_step, Seq.rev_step, Seq.rev_step, amp_app, amp_app, amp_step hr, amp_step hr, amp_step hr, rv, rd, rc, one ![1, 0], co, co, co, star_one, dd, cc, vv, cv', dc', vd']
      field_simp
      norm_num
  · have h := Complex.arg_mul_cos_add_sin_mul_I (r := √2 / 4) (by positivity) (θ := -(Real.pi / 4)) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [← h]
    congr 1
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have s2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    push_cast
    linear_combination (-(1 - Complex.I) / 8) * s2
  · have h := Complex.arg_mul_cos_add_sin_mul_I (r := √2 / 4) (by positivity) (θ := Real.pi / 4) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    rw [← h]
    congr 1
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
    have s2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    push_cast
    linear_combination (-(1 + Complex.I) / 8) * s2

end Examples

/-! ### The axioms on which the proofs rest -/

#print axioms Examples.filters_proved
#print axioms Examples.box_proved
#print axioms Examples.round_trip_proved
