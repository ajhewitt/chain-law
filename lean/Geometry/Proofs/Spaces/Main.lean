import Geometry.Proofs.Spaces.Size
import Shared.Space.ScalarFacts
import Shared.Space.Weights

/-!
# The chain law fixes the scalars

`Geometry.spaces`.
-/

set_option autoImplicit false

open scoped RightActions Quaternion

namespace ChainLaw

/-! ### The scalars -/

namespace Scalars

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]

/-- `|1 + z|² - 1 - |z|²` is twice the real part -/
theorem two_re (z : K) : z + star z = algebraMap ℝ K (‖1 + z‖ ^ 2 - 1 - ‖z‖ ^ 2) := by
  have h := star_mul (1 + z)
  rw [star_add, star_one, add_mul, one_mul, mul_add, mul_one, star_mul] at h
  rw [map_sub, map_sub, ← h, map_one]
  abel

/-- If `k z` has no real part, for all `z` of a dense set, then `k = 0`. -/
theorem eq_zero_of_re {S : Type*} {f : S → K} (hf : DenseRange f) {k : K}
    (h : ∀ s, k * f s + star (k * f s) = 0) : k = 0 := by
  have all : ∀ z : K, k * z + star (k * z) = 0 := by
    intro z
    refine hf.induction_on z ?_ h
    have := star_cont (K := K)
    exact isClosed_eq (by fun_prop) continuous_const
  have h1 := all (star k)
  rw [mul_star, star_real, ← map_add, map_eq_zero] at h1
  have : ‖k‖ ^ 2 = 0 := by linarith
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

end Scalars

namespace Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
variable {H : Herm D V} [FiniteDimensional Dᵐᵒᵖ V]
variable {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ}

omit [FiniteDimensional Dᵐᵒᵖ V] in
theorem add_ne {u w : V} (uw : H.form u w = 0) (hu : u ≠ 0) : u + w ≠ 0 := fun k => by
  have : H.form u (u + w) = 0 := by rw [k, H.zero_right]
  rw [H.add_right, uw, add_zero] at this
  exact H.q_ne hu this

theorem _root_.ChainLaw.Ortho.IsTransition.weighting {L : Type*} [Lattice L] [BoundedOrder L]
    {O : Ortho L} {p : Point L → L → ℝ} (h : O.IsTransition p) : O.IsWeighting p :=
  ⟨h.nonneg, h.zero_iff, h.chain⟩

/-- (T2) says that the weight is additive for orthogonal vectors. -/
theorem weight_add (hp : H.ortho.IsTransition p) {N : V → ℝ} {c : D → ℝ} (W : H.IsWeight N c)
    (h : H.Reads N p) {u w : V} (uw : H.form u w = 0) : N (u + w) = N u + N w := by
  by_cases hu : u = 0
  · rw [hu, zero_add, (W.zero_iff 0).2 rfl, zero_add]
  have hs := add_ne uw hu
  have pu : H.IsProj (line D u hu).1 (u + w) u := ⟨Submodule.mem_span_singleton_self u, by
    rw [add_sub_cancel_left]; exact H.mem_perp_span.2 uw⟩
  have pw := pu.perp
  rw [add_sub_cancel_left] at pw
  have k := hp.add (line D _ hs) (line D u hu).1
  rw [h _ hs _ _ pu, H.ortho_perp, h _ hs _ _ pw, ← add_div, div_eq_one_iff_eq (W.pos hs).ne'] at k
  exact k.symm

section additive

variable {N : V → ℝ} {c : D → ℝ} (W : H.IsWeight N c)
  (add : ∀ u w, H.form u w = 0 → N (u + w) = N u + N w)

include W add

omit [FiniteDimensional Dᵐᵒᵖ V] in
/-- the defect `c(1 + y) - 1 - c(y)` along `κ = q(b)⁻¹ q(a)` -/
theorem defect {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (ab : H.form a b = 0) (y : D) :
    N b * (c (1 + -((H.q b)⁻¹ * H.q a * y)) - 1 - c (-((H.q b)⁻¹ * H.q a * y))) =
      -(N a * (c (1 + y) - 1 - c y)) := by
  have : Nontrivial V := ⟨a, 0, ha⟩
  set κ := (H.q b)⁻¹ * H.q a with hκ
  have ba := H.symm0 ab
  have uw : H.form (a + b) (a - b <• κ) = 0 := by
    rw [H.add_left, H.sub_right, H.sub_right, H.smul_right, H.smul_right, ab, ba, zero_mul, sub_zero,
      zero_sub, hκ, ← mul_assoc]
    change H.q a + -(H.q b * _ * _) = 0
    rw [mul_inv_cancel₀ (H.q_ne hb), one_mul, add_neg_cancel]
  have e : (a + b) + (a - b <• κ) <• y = a <• (1 + y) + b <• (1 - κ * y) := by
    have h1 : (a - b <• κ) <• y = a <• y - b <• (κ * y) := by rw [smul_sub, smul_mul b κ y]
    have h2 : a <• (1 + y) = a + a <• y := by rw [MulOpposite.op_add, add_smul, smul_one']
    have h3 : b <• (1 - κ * y) = b - b <• (κ * y) := by rw [MulOpposite.op_sub, sub_smul, smul_one']
    rw [h1, h2, h3]; abel
  have h1 := add (a + b) ((a - b <• κ) <• y) (by rw [H.smul_right, uw, zero_mul])
  have h2 := add (a <• (1 + y)) (b <• (1 - κ * y)) (by
    rw [H.smul_left, H.smul_right, ab, zero_mul, mul_zero])
  have h3 := add a (-(b <• κ)) (by rw [H.neg_right, H.smul_right, ab, zero_mul, neg_zero])
  have h4 : N (-(b <• κ)) = N b * c κ := by
    have : -(b <• κ) = b <• (-κ) := by rw [MulOpposite.op_neg, neg_smul]
    rw [this, W.scale, W.scale_neg]
  rw [e, h2, W.scale, W.scale, W.scale, add a b ab, sub_eq_add_neg a, h3, h4] at h1
  rw [W.scale_neg, W.scale_mul, ← sub_eq_add_neg]
  linear_combination h1

omit [FiniteDimensional Dᵐᵒᵖ V] in
/-- with three orthogonal vectors the defect is odd -/
theorem defect_odd {a b e : V} (ha : a ≠ 0) (hb : b ≠ 0) (he : e ≠ 0) (ab : H.form a b = 0)
    (ae : H.form a e = 0) (be : H.form b e = 0) (y : D) :
    c (1 + -y) - 1 - c (-y) = -(c (1 + y) - 1 - c y) := by
  have h1 := defect W add ha hb ab (-y)
  have h2 := defect W add hb he be ((H.q b)⁻¹ * H.q a * y)
  have h3 := defect W add ha he ae y
  have e1 : (H.q e)⁻¹ * H.q b * ((H.q b)⁻¹ * H.q a * y) = (H.q e)⁻¹ * H.q a * y := by
    rw [mul_assoc (H.q e)⁻¹, ← mul_assoc (H.q b), ← mul_assoc (H.q b),
      mul_inv_cancel₀ (H.q_ne hb), one_mul, mul_assoc]
  rw [e1, h3] at h2
  rw [mul_neg, neg_neg] at h1
  have pa := W.pos ha
  have pb := W.pos hb
  refine mul_left_cancel₀ pa.ne' ?_
  linear_combination h1 - h2

omit [FiniteDimensional Dᵐᵒᵖ V] in
/-- so the scale is a size -/
theorem isSize {a b e : V} (ha : a ≠ 0) (hb : b ≠ 0) (he : e ≠ 0) (ab : H.form a b = 0)
    (ae : H.form a e = 0) (be : H.form b e = 0) : IsSize c := by
  have : Nontrivial V := ⟨a, 0, ha⟩
  refine ⟨W.scale_zero, fun a ha => W.scale_pos ha, W.scale_mul, fun x y => ?_⟩
  by_cases hx : x = 0
  · rw [hx, zero_add, zero_sub, W.scale_neg, W.scale_zero]; ring
  have h := defect_odd W add ha hb he ab ae be (x⁻¹ * y)
  have e1 : x + y = x * (1 + x⁻¹ * y) := by rw [mul_add, mul_one, mul_inv_cancel_left₀ hx]
  have e2 : x - y = x * (1 + -(x⁻¹ * y)) := by
    rw [mul_add, mul_one, mul_neg, mul_inv_cancel_left₀ hx, sub_eq_add_neg]
  have e3 : c y = c x * c (x⁻¹ * y) := by rw [← W.scale_mul, mul_inv_cancel_left₀ hx]
  rw [W.scale_neg] at h
  rw [e1, e2, W.scale_mul, W.scale_mul, e3]
  linear_combination (c x) * h

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]

omit [FiniteDimensional Dᵐᵒᵖ V] in
/-- the quotients of the weights are the values of `φ` -/
theorem ratio_eq (big : H.Big) {φ : D →+* K} (hφ : ∀ a, ‖φ a‖ ^ 2 = c a) (dense : DenseRange φ)
    {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    φ ((H.q w)⁻¹ * H.q v) = algebraMap ℝ K (N v / N w) := by
  have re : ∀ y, φ y + star (φ y) = algebraMap ℝ K (c (1 + y) - 1 - c y) := by
    intro y
    rw [Scalars.two_re, hφ, ← hφ (1 + y), map_add, map_one]
  have perp : ∀ {a b : V}, a ≠ 0 → b ≠ 0 → H.form a b = 0 →
      φ ((H.q b)⁻¹ * H.q a) = algebraMap ℝ K (N a / N b) := by
    intro a b ha hb ab
    obtain ⟨e, he, ae, be⟩ := big a b
    set κ := (H.q b)⁻¹ * H.q a with hκ
    refine sub_eq_zero.1 (Scalars.eq_zero_of_re dense fun y => ?_)
    have h1 := defect W add ha hb ab (-y)
    rw [mul_neg, neg_neg, defect_odd W add ha hb he ab ae be y] at h1
    have h2 : c (1 + κ * y) - 1 - c (κ * y) = N a / N b * (c (1 + y) - 1 - c y) := by
      have pb := (W.pos hb).ne'
      field_simp
      linear_combination h1
    have h3 := re (κ * y)
    rw [h2, map_mul φ κ y, map_mul (algebraMap ℝ K), ← re y] at h3
    rw [sub_mul, star_sub, StarMul.star_mul (algebraMap ℝ K (N a / N b)), Scalars.star_real,
      ← Scalars.comm_real]
    rw [mul_add] at h3
    calc _ = (φ κ * φ y + star (φ κ * φ y)) - (algebraMap ℝ K (N a / N b) * φ y +
          algebraMap ℝ K (N a / N b) * star (φ y)) := by abel
      _ = 0 := by rw [h3, sub_self]
  obtain ⟨u, hu, vu, wu⟩ := big v w
  have e : (H.q w)⁻¹ * H.q v = ((H.q w)⁻¹ * H.q u) * ((H.q u)⁻¹ * H.q v) := by
    rw [mul_assoc, ← mul_assoc (H.q u), mul_inv_cancel₀ (H.q_ne hu), one_mul]
  rw [e, map_mul, perp hu hw (H.symm0 wu), perp hv hu vu, ← map_mul]
  congr 1
  have := (W.pos hu).ne'
  have := (W.pos hw).ne'
  field_simp

omit [FiniteDimensional Dᵐᵒᵖ V] in
theorem fits (big : H.Big) (h : H.Reads N p) {φ : D →+* K} (hφ : ∀ a, ‖φ a‖ ^ 2 = c a)
    (dense : DenseRange φ) : H.Fits p φ where
  inj := φ.injective
  dense := dense
  pos v w hv hw := ⟨N v / N w, div_pos (W.pos hv) (W.pos hw),
    ratio_eq W add big hφ dense hv hw⟩
  star v a hv := by
    by_cases ha : a = 0
    · rw [ha, star_zero, mul_zero, zero_mul, map_zero, star_zero]
    refine mul_right_cancel₀ (b := φ a) (by rwa [Ne, map_eq_zero]) ?_
    have h1 := ratio_eq W add big hφ dense (smul_ne hv ha) hv
    rw [H.q_smul, W.scale, mul_div_cancel_left₀ _ (W.pos hv).ne', ← hφ, ← Scalars.star_mul,
      mul_assoc (star a), ← mul_assoc, ← mul_assoc, map_mul] at h1
    exact h1
  born v hv P u hu := by
    rw [h v hv P u hu]
    by_cases h0 : u = 0
    · rw [h0, (W.zero_iff 0).2 rfl, zero_div, map_zero]
      have : H.q (0 : V) = 0 := H.zero_left _
      rw [this, mul_zero, map_zero]
    · exact (ratio_eq W add big hφ dense h0 hv).symm

end additive

/-- **`Geometry.spaces`.**  A transition probability on an anisotropic Hermitian space of finite dimension at
    least three embeds the scalars densely in `ℝ`, `ℂ` or `ℍ`, and it is the Born weight read through
    this embedding. -/
theorem main (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) (hp : H.ortho.IsTransition p) :
    CharZero D ∧ ((∃ φ : D →+* ℝ, H.Fits p φ) ∨ (∃ φ : D →+* ℂ, H.Fits p φ) ∨
      ∃ φ : D →+* ℍ, H.Fits p φ) := by
  obtain ⟨N, c, W, h⟩ := exists_weight hp.weighting dim
  have big := H.big_of_dim dim
  have add : ∀ u w, H.form u w = 0 → N (u + w) = N u + N w := fun u w => weight_add hp W h
  obtain ⟨a, ha, -⟩ := big 0 0
  obtain ⟨b, hb, ab, -⟩ := big a a
  obtain ⟨e, he, ae, be⟩ := big a b
  have S := isSize W add ha hb he ab ae be
  refine ⟨S.charZero, ?_⟩
  rcases S.embed with ⟨φ, h1, h2⟩ | ⟨φ, h1, h2⟩ | ⟨φ, h1, h2⟩
  · exact Or.inl ⟨φ, fits W add big h h1 h2⟩
  · exact Or.inr (Or.inl ⟨φ, fits W add big h h1 h2⟩)
  · exact Or.inr (Or.inr ⟨φ, fits W add big h h1 h2⟩)

end Herm

end ChainLaw
