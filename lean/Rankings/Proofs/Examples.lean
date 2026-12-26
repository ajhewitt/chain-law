import Rankings.Proofs.Amplitudes
import Rankings.Proofs.Removed
import Rankings.Proofs.RulesFourAndSix

/-!
# Examples

Which numbers the amplitudes are (`Rankings.returns`), the three boxes, dimension two, and two observers who differ.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions Quaternion

namespace ChainLaw

open Excl Herm

/-! ### `Rankings.returns` -/

namespace Herm

variable {V : Type*} [AddCommGroup V]

/-- any two returns at `a` can be exchanged -/
def Exchange {X : Type*} (E : Excl X) (a : X) : Prop := ∀ U W : E.Seq a a, Seq.Eqv (U.app W) (W.app U)

/-- some return at `a` cannot be turned into itself read backwards -/
def Sense {X : Type*} (E : Excl X) (a : X) : Prop := ∃ U : E.Seq a a, ¬ Seq.Eqv U U.rev

/-- **`Rankings.returns`, `K = ℝ`**: only (i) holds. -/
theorem returns_real [Module ℝᵐᵒᵖ V] {H : Herm ℝ V} (I : H.Inner) (big : H.Big4) (a : Point (Submodule ℝᵐᵒᵖ V)) :
    Exchange H.excl a ∧ ¬ Sense H.excl a := by
  obtain ⟨r, hr⟩ := exists_units I
  refine ⟨(exchange_iff I hr big a).2 mul_comm, fun h => ?_⟩
  obtain ⟨z, hz⟩ := (sense_iff I hr big a).1 h
  exact hz (star_trivial z)

/-- **`Rankings.returns`, `K = ℂ`**: (i) and (ii) hold. -/
theorem returns_complex [Module ℂᵐᵒᵖ V] {H : Herm ℂ V} (I : H.Inner) (big : H.Big4) (a : Point (Submodule ℂᵐᵒᵖ V)) :
    Exchange H.excl a ∧ Sense H.excl a := by
  obtain ⟨r, hr⟩ := exists_units I
  refine ⟨(exchange_iff I hr big a).2 mul_comm, (sense_iff I hr big a).2 ⟨Complex.I, fun h => ?_⟩⟩
  have := congrArg Complex.im h
  rw [Complex.star_def, Complex.conj_im, Complex.I_im] at this; norm_num at this

/-- **`Rankings.returns`, `K = ℍ`**: only (ii) holds. -/
theorem returns_quat [Module ℍᵐᵒᵖ V] {H : Herm ℍ V} (I : H.Inner) (big : H.Big4) (a : Point (Submodule ℍᵐᵒᵖ V)) :
    ¬ Exchange H.excl a ∧ Sense H.excl a := by
  obtain ⟨r, hr⟩ := exists_units I
  let i : ℍ := ⟨0, 1, 0, 0⟩
  let j : ℍ := ⟨0, 0, 1, 0⟩
  refine ⟨fun h => ?_, (sense_iff I hr big a).2 ⟨i, fun h => ?_⟩⟩
  · have := congrArg QuaternionAlgebra.imK ((exchange_iff I hr big a).1 h i j)
    rw [Quaternion.imK_mul, Quaternion.imK_mul] at this
    simp only [i, j] at this; norm_num at this
  · have := congrArg QuaternionAlgebra.imI h
    rw [Quaternion.imI_star] at this
    simp only [i] at this; norm_num at this

/-! ### The three boxes -/

/-- the form of `ℝ³` -/
theorem R3_form (u w : Fin 3 → ℝ) : (std ℝ (Fin 3)).form u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 := by
  show ∑ i, star (u i) * w i = _
  rw [Fin.sum_univ_three]; rfl

/-- **The three boxes**: between `(1, 1, 1)` and `(1, 1, -1)` the basis states `0` and `1` are implied, although
    they exclude each other, and the basis state `2` is not. -/
theorem three_boxes : ∃ (hx : (![1, 1, 1] : Fin 3 → ℝ) ≠ 0) (hy : (![1, 1, -1] : Fin 3 → ℝ) ≠ 0)
    (h1 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0) (h2 : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0) (h3 : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0),
    ¬ (std ℝ (Fin 3)).excl.perp (line ℝ _ hx) (line ℝ _ hy) ∧
    (std ℝ (Fin 3)).excl.Implied (line ℝ _ hx) (line ℝ _ h1) (line ℝ _ hy) ∧
    (std ℝ (Fin 3)).excl.Implied (line ℝ _ hx) (line ℝ _ h2) (line ℝ _ hy) ∧
    ¬ (std ℝ (Fin 3)).excl.Implied (line ℝ _ hx) (line ℝ _ h3) (line ℝ _ hy) ∧
    (std ℝ (Fin 3)).excl.perp (line ℝ _ h1) (line ℝ _ h2) := by
  refine ⟨fun k => one_ne_zero (congrFun k 0), fun k => one_ne_zero (congrFun k 0), fun k => one_ne_zero (congrFun k 0),
    fun k => one_ne_zero (congrFun k 1), fun k => one_ne_zero (congrFun k 2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [(std ℝ (Fin 3)).perp_line, R3_form]; simp
  · rw [implied_iff]; unfold Herm.q; rw [R3_form, R3_form, R3_form, R3_form]; simp
  · rw [implied_iff]; unfold Herm.q; rw [R3_form, R3_form, R3_form, R3_form]; simp
  · rw [implied_iff]; unfold Herm.q; rw [R3_form, R3_form, R3_form, R3_form]; simp; norm_num
  · rw [(std ℝ (Fin 3)).perp_line, R3_form]; simp

/-! ### Dimension two -/

section two

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Herm D V}

/-- **In dimension two only `x` and `y` themselves are implied between `x` and `y`.** -/
theorem implied_two {p q : V} (p0 : p ≠ 0) (q0 : q ≠ 0) (pq : H.form p q = 0) (all : ∀ v, Sp (K := D) p q v)
    {x z y : Point (Submodule Dᵐᵒᵖ V)} (h : H.excl.Implied x z y) : z = x ∨ z = y := by
  rcases h with h | ⟨ne, w, hw, yw⟩
  · exact Or.inl h
  · right
    obtain ⟨u, hu, rfl⟩ := exists_line z
    obtain ⟨v, hv, rfl⟩ := exists_line y
    obtain ⟨n, hn, rfl⟩ := exists_line w
    have h1 := (H.perp_line _ _).1 hw.1
    have h2 := H.symm0 ((H.perp_line _ _).1 yw)
    obtain ⟨k, e⟩ := Sp.unique q0 p0 pq hn (all n) (all u) (all v) h1 h2 hv
    have k0 : k ≠ 0 := fun h => hu (by rw [e, h, smul_zero'])
    subst e
    exact line_smul hv k0

end two

/-- `ℝ²` with the standard form -/
abbrev Re2 : Herm ℝ (Fin 2 → ℝ) := std ℝ (Fin 2)

theorem Re2_form (u w : Fin 2 → ℝ) : Re2.form u w = u 0 * w 0 + u 1 * w 1 := by
  show ∑ i, star (u i) * w i = _
  rw [Fin.sum_univ_two]; rfl

theorem Re2_space : Re2.excl.IsSpace Re2 (RingHom.id ℝ).fieldRange (imF (RingHom.id ℝ) (Fin 2)) (fun x => mapv (RingHom.id ℝ) (rep x)) :=
  stdF_isSpace (F := ℝ) (K := ℝ) (ι := Fin 2) (RingHom.id ℝ) (fun _ => rfl) Function.surjective_id.denseRange

/-- the Born weights of `ℝ²` as numbers for the steps -/
theorem Re2_wts : Wts Re2.excl Re2.pr where
  self := Re2_space.bw_self
  comm := Re2_space.bw_comm
  pos := Re2_space.bw_pos
  lt h _ := Re2_space.bw_lt_one h
  near x μ hμ := by
    obtain ⟨u, hu, ex⟩ := exists_line x
    have n : (![-u 1, u 0] : Fin 2 → ℝ) ≠ 0 := fun k => hu (by
      funext i; fin_cases i
      · exact congrFun k 1
      · exact neg_eq_zero.1 (congrFun k 0))
    refine Re2_space.exists_near (b := line ℝ _ n) ?_ hμ
    rw [ex, Re2.perp_line, Re2_form]; simp; ring

/-- **`Rankings.dimension_two`**: on `ℝ²` the ranking by products of `3p² - 2p³` satisfies (R1)–(R3), any two
    sequences can be compared, and it is not the Born ranking. -/
theorem dimension_two : ∃ a : Point (Submodule ℝᵐᵒᵖ (Fin 2 → ℝ)),
    let R : Re2.excl.Ranking a := Ranking.byProd fun x y => cub (Re2.pr x y)
    R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ ¬ Re2.IsBorn R := by
  have W := cub_wts Re2_wts
  have p0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
  have q0 : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun k => one_ne_zero (congrFun k 1)
  have u0 : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
  have y0 : (![1, √3] : Fin 2 → ℝ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
  have all : ∀ v : Fin 2 → ℝ, Sp (K := ℝ) ![1, 0] ![0, 1] v := fun v => ⟨v 0, v 1, by
    funext i
    fin_cases i
    · show v 0 = 1 * v 0 + 0 * v 1; ring
    · show v 1 = 0 * v 0 + 1 * v 1; ring⟩
  refine ⟨line ℝ _ p0, Ranking.byVal_total _, ?_, W.r2, W.r3, fun h => ?_⟩
  · -- (R1) says nothing
    refine W.r1 fun {x z y} i => ?_
    rcases implied_two p0 q0 (by rw [Re2_form]; simp) all i with h | h
    · rw [h]; exact (congrArg _ (W.self x)).trans (mul_one _)
    · rw [h]; exact (congrArg (· * _) (W.self y)).trans (one_mul _)
  · -- `(a, u, a)` and `(a, y)` have the weight one quarter
    have s3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have k1 : ¬ Re2.excl.perp (line ℝ _ p0) (line ℝ _ u0) := by rw [Re2.perp_line, Re2_form]; simp
    have k2 : ¬ Re2.excl.perp (line ℝ _ p0) (line ℝ _ y0) := by rw [Re2.perp_line, Re2_form]; simp
    have e1 : Re2.pr (line ℝ _ p0) (line ℝ _ u0) = 1 / 2 := by
      rw [pr_line]; unfold wt Herm.q; rw [Re2_form, Re2_form, Re2_form]; simp; norm_num
    have e2 : Re2.pr (line ℝ _ p0) (line ℝ _ y0) = 1 / 4 := by
      rw [pr_line]; unfold wt Herm.q; rw [Re2_form, Re2_form, Re2_form]; simp [s3]; norm_num
    have := (h (Seq.step k2).fr (Seq.back k1).fr).2 (by
      show Seq.val _ _ ≤ Seq.val _ _
      rw [Re2_wts.val_back, Re2_wts.val_step, e1, e2]; norm_num)
    change Seq.val _ _ ≤ Seq.val _ _ at this
    rw [W.val_back, W.val_step, e1, e2] at this
    unfold cub at this; norm_num at this

/-- the product of two vectors of `ℝ²` in `ℝ² ⊗ ℝ²` -/
def ten (u v : Fin 2 → ℝ) : Fin 2 × Fin 2 → ℝ := fun i => u i.1 * v i.2

theorem ten_form (u v u' v' : Fin 2 → ℝ) : (std ℝ (Fin 2 × Fin 2)).form (ten u v) (ten u' v') = Re2.form u u' * Re2.form v v' := by
  show ∑ i : Fin 2 × Fin 2, star (ten u v i) * ten u' v' i = _
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Re2_form, Re2_form]
  show u 0 * v 0 * (u' 0 * v' 0) + u 0 * v 1 * (u' 0 * v' 1) + (u 1 * v 0 * (u' 1 * v' 0) + u 1 * v 1 * (u' 1 * v' 1)) = _
  ring

theorem ten_ne {u v : Fin 2 → ℝ} (hu : u ≠ 0) (hv : v ≠ 0) : ten u v ≠ 0 := fun k => by
  have : (std ℝ (Fin 2 × Fin 2)).form (ten u v) (ten u v) = 0 := by rw [k]; exact Herm.zero_right _ _
  rw [ten_form] at this
  exact mul_ne_zero (Re2.q_ne hu) (Re2.q_ne hv) this

/-- **A second system removes the exception**: with `a = (1, 0)`, `u = (1, 1)` and `r = (1, 3)`, the state `u ⊗ u` is
    implied between `a ⊗ a` and `r ⊗ a`, and the weights are `1/10 = 4/10 · 1/4`. -/
theorem second_system : ∃ (a0 : (![1, 0] : Fin 2 → ℝ) ≠ 0) (u0 : (![1, 1] : Fin 2 → ℝ) ≠ 0) (r0 : (![1, 3] : Fin 2 → ℝ) ≠ 0),
    (std ℝ (Fin 2 × Fin 2)).excl.Implied (line ℝ _ (ten_ne a0 a0)) (line ℝ _ (ten_ne u0 u0)) (line ℝ _ (ten_ne r0 a0)) ∧
    (std ℝ (Fin 2 × Fin 2)).pr (line ℝ _ (ten_ne a0 a0)) (line ℝ _ (ten_ne r0 a0)) = 1 / 10 ∧
    (std ℝ (Fin 2 × Fin 2)).pr (line ℝ _ (ten_ne a0 a0)) (line ℝ _ (ten_ne u0 u0)) = 1 / 4 ∧
    (std ℝ (Fin 2 × Fin 2)).pr (line ℝ _ (ten_ne u0 u0)) (line ℝ _ (ten_ne r0 a0)) = 4 / 10 := by
  refine ⟨fun k => one_ne_zero (congrFun k 0), fun k => one_ne_zero (congrFun k 0), fun k => one_ne_zero (congrFun k 0), ?_, ?_, ?_, ?_⟩
  · rw [implied_iff]; unfold Herm.q
    simp only [ten_form, Re2_form, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · rw [pr_line]; unfold wt Herm.q
    simp only [ten_form, Re2_form, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · rw [pr_line]; unfold wt Herm.q
    simp only [ten_form, Re2_form, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num
  · rw [pr_line]; unfold wt Herm.q
    simp only [ten_form, Re2_form, Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num

/-! ### Two observers who differ -/

/-- **If there are gaps, two observers can differ.**  Both embeddings of `ℚ(√2)` make the rays of `ℚ(√2)⁴` a set
    of states as in `Rankings.hilbert_space`, with the same relation of exclusion, so both Born rankings satisfy
    the six rules at every state; but one prefers `y` to `x`, and the other `x` to `y`. -/
theorem observers_differ : ∃ φ ψ : Point (Submodule Q2ᵐᵒᵖ (Fin 4 → Q2)) → (Fin 4 → ℝ), ∃ C C' H₀ H₀',
    Q4.excl.IsSpace (std ℝ (Fin 4)) C H₀ φ ∧ Q4.excl.IsSpace (std ℝ (Fin 4)) C' H₀' ψ ∧
    (∀ b, let R : Q4.excl.Ranking b := Ranking.byProd (bw (std ℝ (Fin 4)) φ)
      R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6) ∧
    (∀ b, let R : Q4.excl.Ranking b := Ranking.byProd (bw (std ℝ (Fin 4)) ψ)
      R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6) ∧
    ∃ x y, bw (std ℝ (Fin 4)) φ (e1 Q2) x = 1 / (4 + 2 * √2) ∧ bw (std ℝ (Fin 4)) φ (e1 Q2) y = 1 / 2 ∧
      bw (std ℝ (Fin 4)) ψ (e1 Q2) x = 1 / (4 - 2 * √2) ∧ bw (std ℝ (Fin 4)) ψ (e1 Q2) y = 1 / 2 ∧
      1 / (4 + 2 * √2) < 1 / 2 ∧ 1 / 2 < 1 / (4 - 2 * √2) := by
  have M := stdF_isSpace (ι := Fin 4) Q2.sp (fun _ => rfl) (Q2.dense_of _)
  have M' := stdF_isSpace (ι := Fin 4) Q2.sm (fun _ => rfl) (Q2.dense_of _)
  refine ⟨_, _, _, _, _, _, M, M', fun b => rules_of_space Q4_rich M fun U W => Iff.rfl, fun b =>
    rules_of_space Q4_rich M' fun U W => Iff.rfl, line Q2 _ (Q4_vec (1 + Q2.w)), line Q2 _ (Q4_vec 1), ?_⟩
  -- the weights
  have key : ∀ (σ : Q2 →+* ℝ) (r : Q2), (std ℝ (Fin 4)).wt (mapv σ ![1, 0, 0, 0]) (mapv σ ![1, r, 0, 0]) = 1 / (1 + σ r ^ 2) := by
    intro σ r
    have f : ∀ u w : Fin 4 → ℝ, (std ℝ (Fin 4)).form u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3 := R4_form
    have e1 : mapv σ ![1, 0, 0, 0] = ![1, 0, 0, 0] := by funext i; fin_cases i <;> simp [mapv]
    have e2 : mapv σ ![1, r, 0, 0] = ![1, σ r, 0, 0] := by funext i; fin_cases i <;> simp [mapv]
    unfold wt Herm.q
    rw [e1, e2, f, f, f]
    have : 0 < 1 + σ r * σ r := by nlinarith [mul_self_nonneg (σ r)]
    simp only [Matrix.cons_val]
    simp only [mul_zero, zero_mul, mul_one, add_zero, norm_one, one_pow, one_mul]
    rw [Real.norm_of_nonneg this.le, pow_two]
  have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have wp : Q2.sp Q2.w = √2 := by unfold Q2.w; rw [Q2.sp_mk]; norm_num
  have wm : Q2.sm Q2.w = -√2 := by unfold Q2.w; rw [Q2.sm_mk]; norm_num
  obtain ⟨b1, b2⟩ := Q2.root_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, stdF_bw Q2.sp, key, map_add, map_one, wp]; congr 1; nlinarith
  · rw [e1, stdF_bw Q2.sp, key, map_one]; norm_num
  · rw [e1, stdF_bw Q2.sm, key, map_add, map_one, wm]; congr 1; nlinarith
  · rw [e1, stdF_bw Q2.sm, key, map_one]; norm_num
  · exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  · exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

end Herm

end ChainLaw
