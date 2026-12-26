import Mathlib.Analysis.InnerProductSpace.NormPow
import Geometry.Proofs.Spaces.BallModel
import Geometry.Proofs.Spaces.ModelEffects

/-!
# Balls of the spaces `ℓᵖ`

`Geometry.balls_of_lp`: for `1 < p < ∞` the norm of `ℓᵖ` on `ℝᵈ` is smooth and strictly convex, so its ball gives a
model, and for `p ≠ 2` and `d ≥ 2` the transition probability of the model is not symmetric.
-/

set_option autoImplicit false

noncomputable section

open scoped ENNReal

namespace ChainLaw

namespace BallLp

variable {p : ℝ} (hp : 1 < p) {ι : Type} [Fintype ι]

/-- `ℓᵖ` on `ℝᵈ` -/
abbrev Lp (p : ℝ) (ι : Type) : Type := PiLp (ENNReal.ofReal p) fun _ : ι => ℝ

include hp in
theorem fact : Fact (1 ≤ ENNReal.ofReal p) := ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩

/-- the unit vectors of the coordinates -/
def bv (p : ℝ) {ι : Type} [DecidableEq ι] (i : ι) : Lp p ι := PiLp.single (ENNReal.ofReal p) i (1 : ℝ)

omit [Fintype ι] in
theorem bv_apply [DecidableEq ι] (i j : ι) : (bv p i : Lp p ι) j = if j = i then 1 else 0 := by
  unfold bv; rw [PiLp.single_apply]

variable [Fact (1 ≤ ENNReal.ofReal p)]

include hp

theorem toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal (by linarith)

/-- `‖x‖ᵖ = ∑ |xᵢ|ᵖ` -/
theorem norm_pow (x : Lp p ι) : ‖x‖ ^ p = ∑ i, |x i| ^ p := by
  have h := PiLp.norm_eq_sum (p := ENNReal.ofReal p) (by rw [toReal hp]; linarith) x
  rw [toReal hp] at h
  have s0 : 0 ≤ ∑ i, ‖x i‖ ^ p := Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg _) _
  rw [h, ← Real.rpow_mul s0, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]
  rfl

theorem norm_one_iff (x : Lp p ι) : ‖x‖ = 1 ↔ ∑ i, |x i| ^ p = 1 := by
  rw [← norm_pow hp]
  constructor
  · intro h; rw [h, Real.one_rpow]
  · intro h
    have := congrArg (fun t : ℝ => t ^ (1 / p)) h
    beta_reduce at this
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div, div_self (by linarith), Real.rpow_one, Real.one_rpow] at this

omit [Fact (1 ≤ ENNReal.ofReal p)] in
/-- `|(a + b)/2|ᵖ < (|a|ᵖ + |b|ᵖ)/2` for `a ≠ b` -/
theorem mid_lt {a b : ℝ} (ab : a ≠ b) : |(a + b) / 2| ^ p < (|a| ^ p + |b| ^ p) / 2 := by
  have p0 : 0 < p := by linarith
  by_cases k : |a| = |b|
  · -- `b = -a`
    rcases abs_eq_abs.1 k with j | j
    · exact absurd j ab
    · have b0 : b ≠ 0 := fun e => ab (by rw [j, e, neg_zero])
      rw [j, neg_add_cancel, zero_div, abs_zero, Real.zero_rpow p0.ne', abs_neg]
      have := Real.rpow_pos_of_pos (abs_pos.2 b0) p
      linarith
  · have h := (strictConvexOn_rpow hp).2 (abs_nonneg a : |a| ∈ Set.Ici (0 : ℝ)) (abs_nonneg b : |b| ∈ Set.Ici (0 : ℝ)) k (show (0 : ℝ) < 1 / 2 by norm_num)
      (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h
    have h1 : |(a + b) / 2| ≤ 1 / 2 * |a| + 1 / 2 * |b| := by
      rw [abs_div, abs_two]; have := abs_add_le a b; linarith
    have := Real.rpow_le_rpow (abs_nonneg _) h1 p0.le
    linarith

omit [Fact (1 ≤ ENNReal.ofReal p)] in
theorem mid_le (a b : ℝ) : |(a + b) / 2| ^ p ≤ (|a| ^ p + |b| ^ p) / 2 := by
  by_cases h : a = b
  · rw [h, add_self_div_two]; linarith
  · exact (mid_lt hp h).le

/-- **the norm is strictly convex** -/
theorem strictConvex : StrictConvexSpace ℝ (Lp p ι) := by
  refine StrictConvexSpace.of_norm_add_ne_two fun x y hx hy xy h => ?_
  rw [norm_one_iff hp] at hx hy
  have hz : ‖(1 / 2 : ℝ) • (x + y)‖ = 1 := by rw [norm_smul, h]; norm_num
  rw [norm_one_iff hp] at hz
  have e : ∀ i, ((1 / 2 : ℝ) • (x + y)) i = (x i + y i) / 2 := fun i => by show 1 / 2 * (x i + y i) = _; ring
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra k
    push Not at k
    exact xy (PiLp.ext k)
  have : ∑ i, |((1 / 2 : ℝ) • (x + y)) i| ^ p < ∑ i, (|x i| ^ p + |y i| ^ p) / 2 :=
    Finset.sum_lt_sum (fun i _ => by rw [e]; exact mid_le hp _ _) ⟨i, Finset.mem_univ i, by rw [e]; exact mid_lt hp hi⟩
  rw [hz, ← Finset.sum_div, Finset.sum_add_distrib, hx, hy] at this
  norm_num at this

/-- **the coordinates of a norming functional**: `f(eᵢ) = |xᵢ|ᵖ⁻² xᵢ` -/
theorem coord [DecidableEq ι] {x : Lp p ι} (hx : ‖x‖ = 1) {f : Lp p ι →L[ℝ] ℝ} (hf : ‖f‖ = 1) (h1 : f x = 1) (i : ι) :
    f (bv p i) = |x i| ^ (p - 2) * x i := by
  have p0 : 0 < p := by linarith
  set c := f (bv p i) with hc
  have sx := (norm_one_iff hp x).1 hx
  -- `‖x + t eᵢ‖ᵖ - (1 + t c)ᵖ` has a minimum at zero
  let G : ℝ → ℝ := fun t => (|x i + t| ^ p - |x i| ^ p + 1) - (1 + t * c) ^ p
  have val : ∀ t, ‖x + t • bv p i‖ ^ p = |x i + t| ^ p - |x i| ^ p + 1 := by
    intro t
    rw [norm_pow hp, ← sx, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ (fun i => |x i| ^ p) (Finset.mem_univ i)]
    have e1 : (x + t • bv p i) i = x i + t := by
      show x i + t * bv p i i = _
      rw [bv_apply, if_pos rfl, mul_one]
    have e2 : ∀ j ∈ Finset.univ.erase i, |(x + t • bv p i) j| ^ p = |x j| ^ p := fun j hj => by
      have : (x + t • bv p i) j = x j := by
        show x j + t * bv p i j = _
        rw [bv_apply, if_neg (Finset.ne_of_mem_erase hj), mul_zero, add_zero]
      rw [this]
    rw [e1, Finset.sum_congr rfl e2]; ring
  have low : ∀ t, 1 + t * c ≤ ‖x + t • bv p i‖ := by
    intro t
    have := (le_abs_self _).trans (f.le_opNorm (x + t • bv p i))
    rwa [hf, one_mul, map_add, map_smul, h1, smul_eq_mul] at this
  have pos : ∀ᶠ t in nhds (0 : ℝ), 0 < 1 + t * c := by
    have : Continuous fun t : ℝ => 1 + t * c := by fun_prop
    have h := this.tendsto 0
    rw [zero_mul, add_zero] at h
    exact h.eventually (lt_mem_nhds one_pos)
  have G0 : G 0 = 0 := by show (|x i + 0| ^ p - |x i| ^ p + 1) - (1 + 0 * c) ^ p = 0; rw [add_zero, zero_mul, add_zero, Real.one_rpow]; ring
  have mn : IsLocalMin G 0 := by
    filter_upwards [pos] with t ht
    rw [G0]
    show 0 ≤ (|x i + t| ^ p - |x i| ^ p + 1) - (1 + t * c) ^ p
    rw [← val]
    have := Real.rpow_le_rpow ht.le (low t) p0.le
    linarith
  have d1 : HasDerivAt (fun t => |x i + t| ^ p) (p * |x i| ^ (p - 2) * x i) 0 := by
    have h := hasDerivAt_abs_rpow (x i + 0) hp
    have k : HasDerivAt (fun t : ℝ => x i + t) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add (x i)
    have := h.comp (0 : ℝ) k
    rw [add_zero, mul_one] at this
    exact this
  have d2 : HasDerivAt (fun t : ℝ => (1 + t * c) ^ p) (c * p * (1 + 0 * c) ^ (p - 1)) 0 := by
    have k : HasDerivAt (fun t : ℝ => 1 + t * c) c 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add 1
      rwa [one_mul] at this
    exact k.rpow_const (.inl (by rw [zero_mul, add_zero]; exact one_ne_zero))
  have d : HasDerivAt G (p * |x i| ^ (p - 2) * x i - c * p * (1 + 0 * c) ^ (p - 1)) 0 := ((d1.sub_const _).add_const _).sub d2
  have z := mn.hasDerivAt_eq_zero d
  rw [zero_mul, add_zero, Real.one_rpow, mul_one] at z
  have : p * (|x i| ^ (p - 2) * x i) = p * c := by linarith
  exact (mul_left_cancel₀ p0.ne' this).symm

/-- **the norm is smooth** -/
theorem smooth : IsSmoothNorm (Lp p ι) := by
  classical
  intro x hx f g hf hg h1 h2
  have : (f : Lp p ι →ₗ[ℝ] ℝ) = g := (PiLp.basisFun (ENNReal.ofReal p) ℝ ι).ext fun i => by
    rw [PiLp.basisFun_apply]
    show f (bv p i) = g (bv p i)
    rw [coord hp hx hf h1, coord hp hx hg h2]
  exact ContinuousLinearMap.ext fun y => LinearMap.congr_fun this y

/-! ### Two dimensions or more -/

omit hp in
theorem dim (two : 1 < Fintype.card ι) : 1 < Module.rank ℝ (Lp p ι) := by
  rw [rank_eq_card_basis (PiLp.basisFun (ENNReal.ofReal p) ℝ ι)]
  exact_mod_cast two

/-- `f_x(y) = ∑ |xᵢ|ᵖ⁻² xᵢ yᵢ` -/
theorem nf_eq (x : UnitVec (Lp p ι)) (y : Lp p ι) : NBall.nf x y = ∑ i, |x.1 i| ^ (p - 2) * x.1 i * y i := by
  classical
  have e : y = ∑ i, y i • (bv p i : Lp p ι) := by
    refine PiLp.ext fun j => ?_
    have : (∑ i, y i • (bv p i : Lp p ι)) j = ∑ i, y i * bv p i j := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]; rfl
    rw [this, Finset.sum_eq_single j]
    · rw [bv_apply, if_pos rfl, mul_one]
    · intro i _ ij; rw [bv_apply, if_neg (Ne.symm ij), mul_zero]
    · intro k; exact absurd (Finset.mem_univ j) k
  conv_lhs => rw [e]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, coord hp x.2 (NBall.nf_norm x) (NBall.nf_self x), smul_eq_mul, mul_comm]

section example'

variable {i j : ι} (ij : i ≠ j)

/-- the unit vector with number `0` -/
def xv [DecidableEq ι] (i : ι) : UnitVec (Lp p ι) := ⟨bv p i, by
  rw [norm_one_iff hp, Finset.sum_eq_single i]
  · rw [bv_apply, if_pos rfl, abs_one, Real.one_rpow]
  · intro k _ ki; rw [bv_apply, if_neg ki, abs_zero, Real.zero_rpow (by linarith)]
  · intro k; exact absurd (Finset.mem_univ i) k⟩

/-- `2^(-1/p) (eᵢ + eⱼ)` -/
def yv [DecidableEq ι] (ij : i ≠ j) : UnitVec (Lp p ι) := ⟨((2 : ℝ) ^ (-(1 / p))) • (bv p i + bv p j), by
  have p0 : p ≠ 0 := by linarith
  have c0 : (0 : ℝ) ≤ 2 ^ (-(1 / p)) := Real.rpow_nonneg (by norm_num) _
  have val : ∀ k, (((2 : ℝ) ^ (-(1 / p))) • (bv p i + bv p j) : Lp p ι) k = 2 ^ (-(1 / p)) * ((if k = i then 1 else 0) + if k = j then 1 else 0) := fun k => by
    rw [← bv_apply (p := p), ← bv_apply (p := p)]; rfl
  have half : ((2 : ℝ) ^ (-(1 / p))) ^ p = 1 / 2 := by
    rw [← Real.rpow_mul (by norm_num), neg_mul, one_div, inv_mul_cancel₀ p0, Real.rpow_neg_one]; norm_num
  rw [norm_one_iff hp, ← Finset.sum_subset (Finset.subset_univ {i, j}), Finset.sum_pair ij]
  · rw [val, val, if_pos rfl, if_neg ij, if_neg ij.symm, if_pos rfl, add_zero, zero_add, mul_one, abs_of_nonneg c0, half]; norm_num
  · intro k _ hk
    have k1 : k ≠ i := fun e => hk (by rw [e]; exact Finset.mem_insert_self _ _)
    have k2 : k ≠ j := fun e => hk (by rw [e]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [val, if_neg k1, if_neg k2, add_zero, mul_zero, abs_zero, Real.zero_rpow p0]⟩

theorem yv_apply [DecidableEq ι] : (yv hp ij).1 i = 2 ^ (-(1 / p)) := by
  show 2 ^ (-(1 / p)) * (bv p i i + bv p j i) = _
  rw [bv_apply, bv_apply, if_pos rfl, if_neg ij, add_zero, mul_one]

/-- `f_x(y) = 2^(-1/p)` -/
theorem value_xy [DecidableEq ι] : NBall.nf (xv hp i) (yv hp ij).1 = 2 ^ (-(1 / p)) := by
  rw [nf_eq hp, Finset.sum_eq_single i]
  · show |bv p i i| ^ (p - 2) * bv p i i * _ = _
    rw [bv_apply, if_pos rfl, abs_one, Real.one_rpow, one_mul, one_mul, yv_apply]
  · intro k _ ki
    show |bv p i k| ^ (p - 2) * bv p i k * _ = _
    rw [bv_apply, if_neg ki, mul_zero, zero_mul]
  · intro k; exact absurd (Finset.mem_univ i) k

/-- `f_y(x) = 2^(-(p-1)/p)` -/
theorem value_yx [DecidableEq ι] : NBall.nf (yv hp ij) (xv hp i).1 = 2 ^ (-((p - 1) / p)) := by
  have p0 : p ≠ 0 := by linarith
  have c0 : (0 : ℝ) < 2 ^ (-(1 / p)) := Real.rpow_pos_of_pos (by norm_num) _
  rw [nf_eq hp, Finset.sum_eq_single i]
  · show _ * bv p i i = _
    rw [bv_apply, if_pos rfl, mul_one, yv_apply, abs_of_pos c0]
    nth_rewrite 2 [← Real.rpow_one (2 ^ (-(1 / p)))]
    rw [← Real.rpow_add c0, ← Real.rpow_mul (by norm_num)]
    congr 1; field_simp; ring
  · intro k _ ki
    show _ * bv p i k = _
    rw [bv_apply, if_neg ki, mul_zero]
  · intro k; exact absurd (Finset.mem_univ i) k

/-- **the transition probability is not symmetric for `p ≠ 2`** -/
theorem not_symm [DecidableEq ι] (p2 : p ≠ 2) : NBall.nf (xv hp i) (yv hp ij).1 ≠ NBall.nf (yv hp ij) (xv hp i).1 := by
  have p0 : 0 < p := by linarith
  rw [value_xy, value_yx]
  intro k
  have := (Real.rpow_right_inj (by norm_num : (0 : ℝ) < 2) (by norm_num)).1 k
  have : 1 / p = (p - 1) / p := by linarith
  rw [div_left_inj' p0.ne'] at this
  exact p2 (by linarith)

end example'

/-- **`Geometry.balls_of_lp`**: for `1 < p < ∞`, `p ≠ 2` and at least two coordinates the ball of `ℓᵖ` gives a
    model of Axioms 2, 4 and 7 with (H) whose transition probability is not symmetric. -/
theorem lp_model (two : 1 < Fintype.card ι) (p2 : p ≠ 2) : ∃ (_ : StrictConvexSpace ℝ (Lp p ι)) (A : Postulate (NBall.states (Lp p ι)) (NBall.lat (Lp p ι))),
    A.H ∧ (NBall.lat (Lp p ι)).IsTransition A.p ∧ ∃ x y : Point (NBall.Lat (Lp p ι)), A.p x y.1 ≠ A.p y x.1 := by
  classical
  have sc : StrictConvexSpace ℝ (Lp p ι) := strictConvex hp
  obtain ⟨i, j, ij⟩ := Fintype.one_lt_card_iff.1 two
  refine ⟨sc, NBall.model (dim two) (smooth hp), ?_, NBall.transition _ _, NBall.atom (xv hp i), NBall.atom (yv hp ij), ?_⟩
  · exact Postulate.H_of_finite _
  · show (NBall.model _ _).p _ (.pt _) ≠ (NBall.model _ _).p _ (.pt _)
    rw [NBall.p_atom, NBall.p_atom]
    intro k
    exact not_symm hp ij p2 (by linarith)

end BallLp

end ChainLaw
