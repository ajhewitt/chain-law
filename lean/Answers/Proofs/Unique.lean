import Mathlib.Analysis.Normed.Operator.Extend
import Answers.Proofs.Backward

/-!
# The space is unique

`Answers.unique`: two spaces for the same probabilities differ by a unitary or an antiunitary map that takes `e`
to `e₁` and every projection to the projection of the same answer.  The map is constructed, and Wigner's theorem
is not quoted, because the states are only dense among the rays.  In the coordinates in which the vector of a
state is `e + u`, with `u` orthogonal to `e`, the probabilities give the real part and the absolute value of all
inner products of the `u`.  So there is a real-linear map, and `i` goes to `i` or to `-i`.
-/

set_option autoImplicit false

open scoped InnerProductSpace
open Complex (I)

namespace ChainLaw

variable {H H₁ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]

section one

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]

theorem re_pol (v w : G) : (⟪v, w⟫_ℂ).re = (‖v + w‖ ^ 2 - ‖v‖ ^ 2 - ‖w‖ ^ 2) / 2 := by
  rw [norm_add_sq (𝕜 := ℂ)]
  show _ = (‖v‖ ^ 2 + 2 * (⟪v, w⟫_ℂ).re + ‖w‖ ^ 2 - ‖v‖ ^ 2 - ‖w‖ ^ 2) / 2
  ring

theorem norm_comb {ι : Type*} (v : ι → G) (c : ι →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ v c‖ ^ 2 =
      c.sum fun i a => c.sum fun j b => a * (b * (⟪v i, v j⟫_ℂ).re) := by
  have e1 : ‖Finsupp.linearCombination ℝ v c‖ ^ 2 =
      (⟪Finsupp.linearCombination ℝ v c, Finsupp.linearCombination ℝ v c⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [e1, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

/-- The numbers `‖Sv‖²` give the matrix elements of a projection. -/
theorem re_proj [CompleteSpace G] {S : G →L[ℂ] G} (hS : IsStarProjection S) (v w : G) :
    (⟪S v, w⟫_ℂ).re = (‖S (v + w)‖ ^ 2 - ‖S v‖ ^ 2 - ‖S w‖ ^ 2) / 2 := by
  have sa : ⟪S v, w⟫_ℂ = ⟪S v, S w⟫_ℂ := by
    have h1 := hS.isSelfAdjoint
    rw [ContinuousLinearMap.isSelfAdjoint_iff'] at h1
    have h2 : S (S v) = S v := congrArg (fun B : G →L[ℂ] G => B v) hS.isIdempotentElem.eq
    conv_lhs => rw [← h2]
    conv_lhs => rw [← ContinuousLinearMap.adjoint_inner_right S (S v) w, h1]
  rw [sa, map_add, re_pol]

theorem isom_re {G₁ : Type*} [NormedAddCommGroup G₁] [InnerProductSpace ℂ G₁] (T : G ≃ₗᵢ[ℝ] G₁)
    (v w : G) : (⟪T v, T w⟫_ℂ).re = (⟪v, w⟫_ℂ).re := by
  rw [re_pol, re_pol, ← map_add, T.norm_map, T.norm_map, T.norm_map]

end one

/-- Two dense families with the same real parts of their inner products differ by a real-linear
    isometry. -/
theorem gram {ι : Type*} (u : ι → H) (u₁ : ι → H₁)
    (h : ∀ i j, (⟪u i, u j⟫_ℂ).re = (⟪u₁ i, u₁ j⟫_ℂ).re)
    (d : DenseRange (Finsupp.linearCombination ℝ u))
    (d₁ : DenseRange (Finsupp.linearCombination ℝ u₁)) :
    ∃ T : H ≃ₗᵢ[ℝ] H₁, ∀ i, T (u i) = u₁ i := by
  have n : ∀ c : ι →₀ ℝ, ‖Finsupp.linearCombination ℝ u₁ c‖ = ‖Finsupp.linearCombination ℝ u c‖ := by
    intro c
    have : ‖Finsupp.linearCombination ℝ u₁ c‖ ^ 2 = ‖Finsupp.linearCombination ℝ u c‖ ^ 2 := by
      rw [norm_comb, norm_comb]; simp only [h]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  refine ⟨(LinearEquiv.refl ℝ (ι →₀ ℝ)).extendOfIsometry _ _ d d₁ n, fun i => ?_⟩
  have := (LinearEquiv.refl ℝ (ι →₀ ℝ)).extendOfIsometry_eq _ _ d d₁ n (Finsupp.single i 1)
  simpa using this

/-- A real-linear isometry that keeps the absolute values of the inner products takes `i` to `i`
    everywhere or to `-i` everywhere. -/
theorem sign (T : H ≃ₗᵢ[ℝ] H₁) (h : ∀ v w, ‖⟪T v, T w⟫_ℂ‖ = ‖⟪v, w⟫_ℂ‖) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ v, T (I • v) = (s * I : ℂ) • T v := by
  have re := isom_re T
  have each : ∀ v, T (I • v) = I • T v ∨ T (I • v) = -(I • T v) := by
    intro v
    have h1 : (⟪T v, T (I • v)⟫_ℂ).re = 0 := by
      rw [re, inner_smul_right, inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    have h2 : ‖⟪T v, T (I • v)⟫_ℂ‖ = ‖v‖ ^ 2 := by
      rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K]; simp
    have h3 : (⟪T v, T (I • v)⟫_ℂ).im ^ 2 = (‖v‖ ^ 2) ^ 2 := by
      rw [← h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, h1]; ring
    have h4 : ‖T (I • v)‖ ^ 2 = ‖v‖ ^ 2 := by rw [T.norm_map, norm_smul]; simp
    have h5 : ‖I • T v‖ ^ 2 = ‖v‖ ^ 2 := by rw [norm_smul, T.norm_map]; simp
    have h6 : (⟪T (I • v), I • T v⟫_ℂ).re = (⟪T v, T (I • v)⟫_ℂ).im := by
      rw [inner_smul_right, ← inner_conj_symm (T (I • v)) (T v)]
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
      ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with k | k
    · left
      rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq (𝕜 := ℂ), h4, h5]
      show ‖v‖ ^ 2 - 2 * (⟪T (I • v), I • T v⟫_ℂ).re + ‖v‖ ^ 2 = 0
      rw [h6, k]; ring
    · right
      rw [← sub_eq_zero, sub_neg_eq_add, ← norm_eq_zero, ← sq_eq_zero_iff, norm_add_sq (𝕜 := ℂ),
        h4, h5]
      show ‖v‖ ^ 2 + 2 * (⟪T (I • v), I • T v⟫_ℂ).re + ‖v‖ ^ 2 = 0
      rw [h6, k]; ring
  by_cases all : ∀ v, T (I • v) = I • T v
  · exact ⟨1, Or.inl rfl, fun v => by rw [all]; simp⟩
  refine ⟨-1, Or.inr rfl, fun w => ?_⟩
  push Not at all
  obtain ⟨v, hv⟩ := all
  have hv' := (each v).resolve_left hv
  have goal : T (I • w) = -(I • T w) := by
    rcases each w with hw | hw
    · have two : ∀ x : H₁, I • x = -(I • x) → x = 0 := by
        intro x hx
        have : (2 * I : ℂ) • x = 0 := by
          rw [mul_smul, two_smul]; nth_rewrite 1 [hx]; simp
        exact (smul_eq_zero.1 this).resolve_left (by simp)
      have s := each (v + w)
      rw [smul_add, map_add, map_add, smul_add, hv', hw, neg_add] at s
      rcases s with s | s
      · exact absurd (by rw [hv', two _ (add_right_cancel s).symm]; simp) hv
      · rw [hw, two _ (add_left_cancel s)]; simp
    · exact hw
  rw [goal]; simp

/-- Two projections with the same lengths are the same. -/
theorem inter (U : H ≃ₗᵢ[ℝ] H₁) {P : H →L[ℂ] H} {P₁ : H₁ →L[ℂ] H₁} (hP : IsStarProjection P)
    (hP₁ : IsStarProjection P₁) (h : ∀ v, ‖P₁ (U v)‖ = ‖P v‖) (v : H) : P₁ (U v) = U (P v) := by
  have key : ∀ w, (⟪P₁ (U v) - U (P v), U w⟫_ℂ).re = 0 := by
    intro w
    rw [inner_sub_left, Complex.sub_re, isom_re, re_proj hP₁, re_proj hP, ← map_add, h, h, h, sub_self]
  have := key (U.symm (P₁ (U v) - U (P v)))
  rw [U.apply_symm_apply, inner_self_eq_norm_sq_to_K] at this
  have h0 : ‖P₁ (U v) - U (P v)‖ ^ 2 = 0 := by
    rw [← this]; norm_cast
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0))

namespace World.Rep

variable {A : Type*} {W : World A} {e : H} {Qh : A → H →L[ℂ] H} {e₁ : H₁} {Qh₁ : A → H₁ →L[ℂ] H₁}

/-- The answer that one representation takes for a state is the projection on its ray in the
    other. -/
theorem op_ans' (R : Rep W e Qh) (R₁ : Rep W e₁ Qh₁) (x : W.State) (v : H₁) :
    Qh₁ (R.ans x) v = ⟪R₁.vec x, v⟫_ℂ • R₁.vec x := by
  have same : ∀ w, W.P (w ++ [R.ans x]) = W.P (w ++ [R₁.ans x]) := by
    intro w
    have c : x.prob [R.ans x] = 1 := (R.one.certain x x).2 rfl
    have c₁ : x.prob [R₁.ans x] = 1 := (R₁.one.certain x x).2 rfl
    have a := R.one.chain x _ c₁ w
    have b := R₁.one.chain x _ c w
    have m : ∀ Q Q' : A, W.P (w ++ [Q, Q']) ≤ W.P (w ++ [Q]) := fun Q Q' => by
      have := mono (W := W) (w ++ [Q]) [Q']
      simpa using this
    exact le_antisymm (a ▸ m _ _) (b ▸ m _ _)
  have norms : ∀ v, ‖Qh₁ (R.ans x) v‖ = ‖Qh₁ (R₁.ans x) v‖ := by
    refine fun v => R₁.dense.induction (P := fun v => ‖Qh₁ (R.ans x) v‖ = ‖Qh₁ (R₁.ans x) v‖) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) v
    rintro _ ⟨w, z, rfl⟩
    rw [map_smul, map_smul, norm_smul, norm_smul]
    congr 1
    have h := same w
    rw [R₁.born, R₁.born, apply_append, apply_append] at h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
  have := inter (LinearIsometryEquiv.refl ℝ H₁) (R₁.proj (R₁.ans x)) (R₁.proj (R.ans x)) norms v
  rw [← R₁.op_ans]; exact this

theorem own_ray (R : Rep W e Qh) : ∃ z : ℂ, z ≠ 0 ∧ ‖z‖ = 1 ∧ R.vec (own W) = z • e := by
  have e0 : e ≠ 0 := by
    intro h; have := R.unit; rw [h, norm_zero] at this; exact zero_ne_one this
  obtain ⟨z, z0, hz⟩ := R.ray_of (s := own W) (v := e) e0 (fun u => by
    rw [R.unit]
    show W.P u = _
    rw [R.born]; simp)
  have nz : ‖z‖ = 1 := by
    have := congrArg norm hz
    rw [norm_smul, R.unit, R.norm_vec, mul_one] at this; exact this.symm
  refine ⟨z⁻¹, inv_ne_zero z0, by rw [norm_inv, nz, inv_one], ?_⟩
  nth_rewrite 2 [hz]
  rw [smul_smul, inv_mul_cancel₀ z0, one_smul]

theorem own_proj (R : Rep W e Qh) (v : H) :
    ⟪R.vec (own W), v⟫_ℂ • R.vec (own W) = ⟪e, v⟫_ℂ • e := by
  obtain ⟨z, _, nz, hz⟩ := R.own_ray
  rw [hz, inner_smul_left, smul_smul]
  congr 1
  have : (starRingEnd ℂ) z * z = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, nz]; simp
  linear_combination ⟪e, v⟫_ℂ * this

/-- The probabilities of a yes, and of a no and a yes, in terms of the vectors. -/
theorem two_probs (R : Rep W e Qh) (R₁ : Rep W e₁ Qh₁) (x y : W.State) :
    ‖⟪R₁.vec x, R₁.vec y⟫_ℂ‖ ^ 2 = y.prob [R.ans x] ∧
    ‖⟪e₁, R₁.vec x⟫_ℂ‖ ^ 2 = x.prob [R.ans (own W)] ∧
    ‖⟪R₁.vec y, R₁.vec x - ⟪e₁, R₁.vec x⟫_ℂ • e₁⟫_ℂ‖ ^ 2 =
      x.prob [W.no (R.ans (own W)), R.ans y] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [R₁.prob_vec]
    show _ = ‖Qh₁ (R.ans x) (R₁.vec y)‖ ^ 2
    rw [op_ans' R R₁, norm_smul, R₁.norm_vec, mul_one]
  · rw [R₁.prob_vec]
    show _ = ‖Qh₁ (R.ans (own W)) (R₁.vec x)‖ ^ 2
    rw [op_ans' R R₁, R₁.own_proj, norm_smul, R₁.unit, mul_one]
  · rw [R₁.prob_vec]
    show _ = ‖Qh₁ (R.ans y) (Qh₁ (W.no (R.ans (own W))) (R₁.vec x))‖ ^ 2
    rw [op_ans' R R₁, norm_smul, R₁.norm_vec, mul_one, R₁.no]
    show _ = ‖⟪R₁.vec y, R₁.vec x - Qh₁ (R.ans (own W)) (R₁.vec x)⟫_ℂ‖ ^ 2
    rw [op_ans' R R₁, R₁.own_proj]

/-- The coordinates of a state that `e` does not exclude. -/
noncomputable def aff (R : Rep W e Qh) (x : W.State) : H := (⟪e, R.vec x⟫_ℂ)⁻¹ • R.vec x - e

theorem inner_aff (R : Rep W e Qh) {x : W.State} (hx : ⟪e, R.vec x⟫_ℂ ≠ 0) :
    ⟪e, R.aff x⟫_ℂ = 0 := by
  unfold aff
  rw [inner_sub_right, inner_smul_right, inv_mul_cancel₀ hx, inner_self_eq_norm_sq_to_K, R.unit]
  simp

/-- They are dense among the vectors orthogonal to `e`. -/
theorem dense_aff (R : Rep W e Qh) {v : H} (hv : ⟪e, v⟫_ℂ = 0) :
    v ∈ closure {u : H | ∃ x, ⟪e, R.vec x⟫_ℂ ≠ 0 ∧ u = R.aff x} := by
  have ee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, R.unit]; simp
  set g : H → H := fun u => (⟪e, u⟫_ℂ)⁻¹ • u - e with hg
  have g1 : g (e + v) = v := by
    simp only [hg, inner_add_right, ee, hv]; simp
  have c : ContinuousAt g (e + v) := by
    have : ⟪e, e + v⟫_ℂ ≠ 0 := by rw [inner_add_right, ee, hv]; simp
    have c1 : ContinuousAt (fun u : H => ⟪e, u⟫_ℂ) (e + v) := by fun_prop
    exact ((c1.inv₀ this).smul continuousAt_id).sub continuousAt_const
  rw [mem_closure_iff_nhds]
  intro t ht
  rw [← g1] at ht
  have n1 := c.preimage_mem_nhds ht
  have n2 : {u : H | ⟪e, u⟫_ℂ ≠ 0} ∈ nhds (e + v) := by
    refine IsOpen.mem_nhds (isOpen_ne_fun (by fun_prop) continuous_const) ?_
    show ⟪e, e + v⟫_ℂ ≠ 0
    rw [inner_add_right, ee, hv]; simp
  obtain ⟨u, ⟨h1, h2⟩, x, z, hu⟩ :=
    mem_closure_iff_nhds.1 (R.dense_vec (e + v)) _ (Filter.inter_mem n1 n2)
  have h2' : ⟪e, u⟫_ℂ ≠ 0 := h2
  rw [hu, inner_smul_right] at h2'
  have hx := right_ne_zero_of_mul h2'
  have hz := left_ne_zero_of_mul h2'
  refine ⟨_, h1, x, hx, ?_⟩
  show (⟪e, u⟫_ℂ)⁻¹ • u - e = _
  rw [hu, inner_smul_right, smul_smul, mul_inv, mul_comm z⁻¹, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  rfl

theorem vec_aff (R : Rep W e Qh) {x : W.State} (hx : ⟪e, R.vec x⟫_ℂ ≠ 0) :
    R.vec x = ⟪e, R.vec x⟫_ℂ • (e + R.aff x) := by
  unfold aff
  rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ hx, one_smul]

theorem aff_own (R : Rep W e Qh) : ⟪e, R.vec (own W)⟫_ℂ ≠ 0 ∧ R.aff (own W) = 0 := by
  obtain ⟨z, z0, _, hz⟩ := R.own_ray
  have ee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, R.unit]; simp
  have h : ⟪e, R.vec (own W)⟫_ℂ = z := by rw [hz, inner_smul_right, ee, mul_one]
  refine ⟨h ▸ z0, ?_⟩
  unfold aff
  rw [h, hz, smul_smul, inv_mul_cancel₀ z0, one_smul, sub_self]

theorem inner_aff_add (R : Rep W e Qh) {x y : W.State} (hx : ⟪e, R.vec x⟫_ℂ ≠ 0)
    (hy : ⟪e, R.vec y⟫_ℂ ≠ 0) :
    ⟪e + R.aff x, e + R.aff y⟫_ℂ = 1 + ⟪R.aff x, R.aff y⟫_ℂ := by
  have ee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, R.unit]; simp
  have h : ⟪R.aff x, e⟫_ℂ = 0 := by rw [← inner_conj_symm, R.inner_aff hx, map_zero]
  rw [inner_add_left, inner_add_right, inner_add_right, ee, h, R.inner_aff hy]; ring

/-- The probabilities give the absolute value and the real part of the inner products. -/
theorem coords (R : Rep W e Qh) (R₁ : Rep W e₁ Qh₁) {x y : W.State}
    (hx : ⟪e₁, R₁.vec x⟫_ℂ ≠ 0) (hy : ⟪e₁, R₁.vec y⟫_ℂ ≠ 0) :
    ‖⟪R₁.aff x, R₁.aff y⟫_ℂ‖ ^ 2 = x.prob [W.no (R.ans (own W)), R.ans y] /
      (x.prob [R.ans (own W)] * y.prob [R.ans (own W)]) ∧
    (⟪R₁.aff x, R₁.aff y⟫_ℂ).re = (y.prob [R.ans x] /
      (x.prob [R.ans (own W)] * y.prob [R.ans (own W)]) - 1 -
      x.prob [W.no (R.ans (own W)), R.ans y] /
      (x.prob [R.ans (own W)] * y.prob [R.ans (own W)])) / 2 := by
  obtain ⟨p1, p2, p3⟩ := two_probs R R₁ x y
  obtain ⟨-, p4, -⟩ := two_probs R R₁ y x
  have n1 : ‖⟪e₁, R₁.vec x⟫_ℂ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have n2 : ‖⟪e₁, R₁.vec y⟫_ℂ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hy)
  have a1 : ‖1 + ⟪R₁.aff x, R₁.aff y⟫_ℂ‖ ^ 2 = y.prob [R.ans x] /
      (x.prob [R.ans (own W)] * y.prob [R.ans (own W)]) := by
    rw [← p1, ← p2, ← p4, eq_div_iff (mul_ne_zero n1 n2), ← R₁.inner_aff_add hx hy]
    conv_rhs => rw [R₁.vec_aff hx, R₁.vec_aff hy]
    rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, RCLike.norm_conj]; ring
  have a2 : ‖⟪R₁.aff x, R₁.aff y⟫_ℂ‖ ^ 2 = x.prob [W.no (R.ans (own W)), R.ans y] /
      (x.prob [R.ans (own W)] * y.prob [R.ans (own W)]) := by
    rw [← p3, ← p2, ← p4, eq_div_iff (mul_ne_zero n1 n2)]
    have : R₁.vec x - ⟪e₁, R₁.vec x⟫_ℂ • e₁ = ⟪e₁, R₁.vec x⟫_ℂ • R₁.aff x := by
      unfold aff; rw [smul_sub, smul_smul, mul_inv_cancel₀ hx, one_smul]
    rw [this]
    conv_rhs => rw [R₁.vec_aff hy]
    have h : ⟪e₁, R₁.aff x⟫_ℂ = 0 := R₁.inner_aff hx
    rw [inner_smul_left, inner_smul_right, inner_add_left, h, zero_add, norm_mul, norm_mul,
      RCLike.norm_conj, ← inner_conj_symm (R₁.aff y), RCLike.norm_conj]; ring
  refine ⟨a2, ?_⟩
  rw [← a1, ← a2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  generalize ⟪R₁.aff x, R₁.aff y⟫_ℂ = g
  rw [Complex.normSq_apply, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im]
  ring

/-- The states that `e` does not exclude are dense as well. -/
theorem dense_pos (R : Rep W e Qh) :
    Dense {v : H | ∃ (x : W.State) (z : ℂ), ⟪e, R.vec x⟫_ℂ ≠ 0 ∧ v = z • R.vec x} := by
  have ee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, R.unit]; simp
  have o : IsOpen {v : H | ⟪e, v⟫_ℂ ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
  have d : Dense {v : H | ⟪e, v⟫_ℂ ≠ 0} := by
    intro v
    by_cases h : ⟪e, v⟫_ℂ = 0
    · have t : Filter.Tendsto (fun t : ℂ => v + t • e) (nhdsWithin 0 {0}ᶜ) (nhds v) := by
        have c : Continuous fun t : ℂ => v + t • e := by fun_prop
        have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        simpa using this
      refine mem_closure_of_tendsto t (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_)
      show ⟪e, v + t • e⟫_ℂ ≠ 0
      rw [inner_add_right, inner_smul_right, h, ee]; simpa using ht
    · exact subset_closure h
  refine (d.inter_of_isOpen_left R.dense_vec o).mono ?_
  rintro _ ⟨h, x, z, rfl⟩
  have h' : ⟪e, z • R.vec x⟫_ℂ ≠ 0 := h
  rw [inner_smul_right] at h'
  exact ⟨x, z, right_ne_zero_of_mul h', rfl⟩

/-- The family of vectors `e + u` and `±i(e + u)`. -/
noncomputable def fam (R : Rep W e Qh) (S : Set W.State) (s : ℝ) (q : S × Bool) : H :=
  match q.2 with
  | false => e + R.aff q.1
  | true => (s * I : ℂ) • (e + R.aff q.1)

theorem dense_fam (R : Rep W e Qh) {S : Set W.State} (hS : ∀ x, x ∈ S ↔ ⟪e, R.vec x⟫_ℂ ≠ 0)
    {s : ℝ} (hs : s = 1 ∨ s = -1) : DenseRange (Finsupp.linearCombination ℝ (R.fam S s)) := by
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine R.dense_pos.mono ?_
  rintro _ ⟨x, z, hx, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℂ, z • R.vec x = w • (e + R.aff x) :=
    ⟨z * ⟪e, R.vec x⟫_ℂ, by conv_lhs => rw [R.vec_aff hx, smul_smul]⟩
  let q : S := ⟨x, (hS x).2 hx⟩
  refine ⟨Finsupp.single (q, false) w.re + Finsupp.single (q, true) (s * w.im), ?_⟩
  rw [map_add, Finsupp.linearCombination_single, Finsupp.linearCombination_single, hw]
  show w.re • (e + R.aff x) + (s * w.im) • ((s * I : ℂ) • (e + R.aff x)) = _
  rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul]
  congr 1
  have ss' : (s : ℂ) * s = 1 := by exact_mod_cast ss
  conv_rhs => rw [← Complex.re_add_im w]
  push_cast
  linear_combination (w.im * I : ℂ) * ss'

theorem inner_fam (R : Rep W e Qh) {S : Set W.State} (hS : ∀ x, x ∈ S ↔ ⟪e, R.vec x⟫_ℂ ≠ 0)
    {s : ℝ} (hs : s = 1 ∨ s = -1) (x y : S) :
    (⟪R.fam S s (x, false), R.fam S s (y, false)⟫_ℂ).re = 1 + (⟪R.aff x, R.aff y⟫_ℂ).re ∧
    (⟪R.fam S s (x, false), R.fam S s (y, true)⟫_ℂ).re = - (s * (⟪R.aff x, R.aff y⟫_ℂ).im) ∧
    (⟪R.fam S s (x, true), R.fam S s (y, false)⟫_ℂ).re = s * (⟪R.aff x, R.aff y⟫_ℂ).im ∧
    (⟪R.fam S s (x, true), R.fam S s (y, true)⟫_ℂ).re = 1 + (⟪R.aff x, R.aff y⟫_ℂ).re := by
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have h := R.inner_aff_add ((hS x).1 x.2) ((hS y).1 y.2)
  have ss' : (s : ℂ) * s = 1 := by exact_mod_cast ss
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (⟪e + R.aff x, e + R.aff y⟫_ℂ).re = _
    rw [h]; simp only [Complex.add_re, Complex.one_re]
  · show (⟪e + R.aff x, (s * I : ℂ) • (e + R.aff y)⟫_ℂ).re = _
    rw [inner_smul_right, h]
    generalize ⟪R.aff x, R.aff y⟫_ℂ = g
    simp
  · show (⟪(s * I : ℂ) • (e + R.aff x), e + R.aff y⟫_ℂ).re = _
    rw [inner_smul_left, h]
    generalize ⟪R.aff x, R.aff y⟫_ℂ = g
    simp
  · show (⟪(s * I : ℂ) • (e + R.aff x), (s * I : ℂ) • (e + R.aff y)⟫_ℂ).re = _
    rw [inner_smul_left, inner_smul_right, h]
    generalize ⟪R.aff x, R.aff y⟫_ℂ = g
    have : (starRingEnd ℂ) (s * I) * (s * I * (1 + g)) = 1 + g := by
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      linear_combination (-(I * I) * (1 + g)) * ss' + (-(1 + g)) * Complex.I_mul_I
    rw [this]; simp

/-- **The space is unique.**  Two spaces for the same probabilities differ by a bijection that is
    real-linear, keeps lengths, commutes with `i` or takes `i` to `-i` everywhere, and takes `e` to
    `e₁` and each projection to the projection of the same answer. -/
theorem unique_real (R : Rep W e Qh) (R₁ : Rep W e₁ Qh₁) : ∃ U : H ≃ₗᵢ[ℝ] H₁,
    (∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ v, U (I • v) = (s * I : ℂ) • U v) ∧ U e = e₁ ∧
      ∀ Q v, Qh₁ Q (U v) = U (Qh Q v) := by
  classical
  let S : Set W.State := {x | ⟪e, R.vec x⟫_ℂ ≠ 0}
  have hS : ∀ x, x ∈ S ↔ ⟪e, R.vec x⟫_ℂ ≠ 0 := fun x => Iff.rfl
  have hS₁ : ∀ x, x ∈ S ↔ ⟪e₁, R₁.vec x⟫_ℂ ≠ 0 := by
    intro x
    obtain ⟨-, p, -⟩ := two_probs R R x x
    obtain ⟨-, p₁, -⟩ := two_probs R R₁ x x
    rw [hS, ← norm_ne_zero_iff, ← norm_ne_zero_iff (a := ⟪e₁, R₁.vec x⟫_ℂ),
      ← pow_ne_zero_iff (two_ne_zero), p, ← p₁, pow_ne_zero_iff (two_ne_zero)]
  -- the orthogonal complements of `e` and `e₁`
  let E := (Submodule.span ℂ {e})ᗮ
  let E₁ := (Submodule.span ℂ {e₁})ᗮ
  let u : S → E := fun x => ⟨R.aff x, Submodule.mem_orthogonal_singleton_iff_inner_right.2
    (R.inner_aff ((hS x).1 x.2))⟩
  let u₁ : S → E₁ := fun x => ⟨R₁.aff x, Submodule.mem_orthogonal_singleton_iff_inner_right.2
    (R₁.inner_aff ((hS₁ x).1 x.2))⟩
  have du : DenseRange u := by
    intro v
    rw [closure_subtype]
    refine closure_mono ?_ (R.dense_aff (Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨u ⟨x, hx⟩, ⟨_, rfl⟩, rfl⟩
  have du₁ : DenseRange u₁ := by
    intro v
    rw [closure_subtype]
    refine closure_mono ?_ (R₁.dense_aff (Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨u₁ ⟨x, (hS₁ x).2 hx⟩, ⟨_, rfl⟩, rfl⟩
  have ran : Set.range u ⊆ Set.range (Finsupp.linearCombination ℝ u) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨Finsupp.single x 1, by simp⟩
  have ran₁ : Set.range u₁ ⊆ Set.range (Finsupp.linearCombination ℝ u₁) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨Finsupp.single x 1, by simp⟩
  have c : ∀ x y : S, ‖⟪R₁.aff x, R₁.aff y⟫_ℂ‖ = ‖⟪R.aff x, R.aff y⟫_ℂ‖ ∧
      (⟪R₁.aff x, R₁.aff y⟫_ℂ).re = (⟪R.aff x, R.aff y⟫_ℂ).re := by
    intro x y
    obtain ⟨a, b⟩ := coords R R ((hS x).1 x.2) ((hS y).1 y.2)
    obtain ⟨a₁, b₁⟩ := coords R R₁ ((hS₁ x).1 x.2) ((hS₁ y).1 y.2)
    exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (a₁.trans a.symm), b₁.trans b.symm⟩
  obtain ⟨T, hT⟩ := gram u u₁ (fun x y => (c x y).2.symm) (du.mono ran) (du₁.mono ran₁)
  have abs : ∀ v w, ‖⟪T v, T w⟫_ℂ‖ = ‖⟪v, w⟫_ℂ‖ := by
    intro v w
    refine du.induction_on₂ (p := fun v w => ‖⟪T v, T w⟫_ℂ‖ = ‖⟪v, w⟫_ℂ‖)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y => ?_) v w
    rw [hT, hT]; exact (c x y).1
  obtain ⟨s, hs, hsT⟩ := sign T abs
  have ss : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have im : ∀ x y : S, (⟪R.aff x, R.aff y⟫_ℂ).im = s * (⟪R₁.aff x, R₁.aff y⟫_ℂ).im := by
    intro x y
    have h := isom_re T (u x) (I • u y)
    rw [hsT, hT, hT, inner_smul_right, inner_smul_right] at h
    have h1 : ⟪u₁ x, u₁ y⟫_ℂ = ⟪R₁.aff x, R₁.aff y⟫_ℂ := rfl
    have h2 : ⟪u x, u y⟫_ℂ = ⟪R.aff x, R.aff y⟫_ℂ := rfl
    rw [h1, h2] at h
    generalize ⟪R₁.aff x, R₁.aff y⟫_ℂ = g₁ at h ⊢
    generalize ⟪R.aff x, R.aff y⟫_ℂ = g at h ⊢
    simp at h
    exact h.symm
  -- the map
  obtain ⟨U, hU⟩ := gram (R.fam S 1) (R₁.fam S s) (by
    rintro ⟨x, i⟩ ⟨y, j⟩
    obtain ⟨f1, f2, f3, f4⟩ := R.inner_fam hS (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) x y
    obtain ⟨g1, g2, g3, g4⟩ := R₁.inner_fam hS₁ hs x y
    rw [im] at f2 f3
    cases i <;> cases j
    · rw [f1, g1, (c x y).2]
    · rw [f2, g2, one_mul]
    · rw [f3, g3, one_mul]
    · rw [f4, g4, (c x y).2]) (R.dense_fam hS (Or.inl rfl)) (R₁.dense_fam hS₁ hs)
  have hI : ∀ v, U (I • v) = (s * I : ℂ) • U v := by
    intro v
    refine (R.dense_fam hS (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1)).induction_on
      (p := fun v => U (I • v) = (s * I : ℂ) • U v) v
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun k => ?_)
    induction k using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, smul_add, map_add, map_add, hf, hg, smul_add]
    | single q r =>
      have ms : ∀ (r : ℝ) v, U (r • v) = r • U v := fun r v => map_smul U r v
      rw [Finsupp.linearCombination_single, smul_comm, ms, ms, smul_comm (s * I : ℂ) r]
      congr 1
      obtain ⟨x, i⟩ := q
      cases i
      · have e1 : I • R.fam S 1 (x, false) = R.fam S 1 (x, true) := by
          show I • (e + R.aff x) = ((1 : ℝ) * I : ℂ) • (e + R.aff x)
          rw [Complex.ofReal_one, one_mul]
        rw [e1, hU, hU]; rfl
      · have e1 : I • R.fam S 1 (x, true) = - R.fam S 1 (x, false) := by
          show I • (((1 : ℝ) * I : ℂ) • (e + R.aff x)) = -(e + R.aff x)
          rw [Complex.ofReal_one, one_mul, smul_smul, Complex.I_mul_I, neg_one_smul]
        rw [e1, map_neg, hU, hU]
        show -(e₁ + R₁.aff x) = (s * I : ℂ) • ((s * I : ℂ) • (e₁ + R₁.aff x))
        rw [smul_smul]
        have ss' : (s : ℂ) * s = 1 := by exact_mod_cast ss
        have : (s * I : ℂ) * (s * I) = -1 := by
          linear_combination (I * I) * ss' + Complex.I_mul_I
        rw [this, neg_one_smul]
  have hz : ∀ (z : ℂ) v, U (z • v) = (z.re + s * z.im * I : ℂ) • U v := by
    intro z v
    have : z • v = z.re • v + z.im • (I • v) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
    rw [this, map_add, map_smul, map_smul, hI, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul,
      ← add_smul]
    congr 1; ring
  refine ⟨U, ⟨s, hs, hI⟩, ?_, fun Q => inter U (R.proj Q) (R₁.proj Q) fun v => ?_⟩
  · obtain ⟨o1, o2⟩ := R.aff_own
    obtain ⟨-, o2₁⟩ := R₁.aff_own
    have h := hU (⟨own W, o1⟩, false)
    have h1 : R.fam S 1 (⟨own W, o1⟩, false) = e := by
      show e + R.aff (own W) = e; rw [o2, add_zero]
    have h2 : R₁.fam S s (⟨own W, o1⟩, false) = e₁ := by
      show e₁ + R₁.aff (own W) = e₁; rw [o2₁, add_zero]
    rwa [h1, h2] at h
  · refine R.dense_pos.induction (P := fun v => ‖Qh₁ Q (U v)‖ = ‖Qh Q v‖) ?_
      (isClosed_eq (by fun_prop) (by fun_prop)) v
    rintro _ ⟨x, z, hx, rfl⟩
    have hx₁ : ⟪e₁, R₁.vec x⟫_ℂ ≠ 0 := (hS₁ x).1 hx
    have nz : ∀ z : ℂ, ‖(z.re + s * z.im * I : ℂ)‖ = ‖z‖ := by
      intro z
      have : ‖(z.re + s * z.im * I : ℂ)‖ ^ 2 = ‖z‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
          Complex.normSq_apply]
        simp
        linear_combination z.im * z.im * ss
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
    have al : ‖⟪e₁, R₁.vec x⟫_ℂ‖ = ‖⟪e, R.vec x⟫_ℂ‖ := by
      obtain ⟨-, p, -⟩ := two_probs R R x x
      obtain ⟨-, p₁, -⟩ := two_probs R R₁ x x
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (p₁.trans p.symm)
    have h1 : U (e + R.aff x) = e₁ + R₁.aff x := hU (⟨x, hx⟩, false)
    have h2 : ‖Qh₁ Q (R₁.vec x)‖ = ‖Qh Q (R.vec x)‖ := by
      have a := R.prob_vec x [Q]
      have b := R₁.prob_vec x [Q]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (b.symm.trans a)
    have h3 : ‖Qh₁ Q (U (R.vec x))‖ = ‖Qh Q (R.vec x)‖ := by
      rw [← h2]
      conv_lhs => rw [R.vec_aff hx, hz, h1, map_smul, norm_smul, nz]
      conv_rhs => rw [R₁.vec_aff hx₁, map_smul, norm_smul, al]
    rw [hz, map_smul, map_smul, norm_smul, norm_smul, nz, h3]

/-- **`Answers.unique`**, with the map as a unitary (`≃ₗᵢ[ℂ]`) or an antiunitary (`≃ₗᵢ⋆[ℂ]`)
    one. -/
theorem unique (R : Rep W e Qh) (R₁ : Rep W e₁ Qh₁) :
    (∃ U : H ≃ₗᵢ[ℂ] H₁, U e = e₁ ∧ ∀ Q v, Qh₁ Q (U v) = U (Qh Q v)) ∨
      (∃ U : H ≃ₗᵢ⋆[ℂ] H₁, U e = e₁ ∧ ∀ Q v, Qh₁ Q (U v) = U (Qh Q v)) := by
  obtain ⟨U, ⟨s, hs, hI⟩, he, hQ⟩ := unique_real R R₁
  have hz : ∀ (z : ℂ) v, U (z • v) = (z.re + s * z.im * I : ℂ) • U v := by
    intro z v
    have : z • v = z.re • v + z.im • (I • v) := by
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
    rw [this, map_add, map_smul, map_smul, hI, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul,
      ← add_smul]
    congr 1; ring
  rcases hs with rfl | rfl
  · left
    refine ⟨{ toFun := U, invFun := U.symm, left_inv := U.symm_apply_apply,
              right_inv := U.apply_symm_apply, map_add' := map_add U,
              map_smul' := fun z v => ?_, norm_map' := U.norm_map }, he, hQ⟩
    rw [hz]; congr 1
    conv_rhs => rw [RingHom.id_apply, ← Complex.re_add_im z]
    push_cast; ring
  · right
    refine ⟨{ toFun := U, invFun := U.symm, left_inv := U.symm_apply_apply,
              right_inv := U.apply_symm_apply, map_add' := map_add U,
              map_smul' := fun z v => ?_, norm_map' := U.norm_map }, he, hQ⟩
    rw [hz]; congr 1
    apply Complex.ext <;> simp

end World.Rep

end ChainLaw
