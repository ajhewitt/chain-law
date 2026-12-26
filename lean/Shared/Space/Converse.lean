import Shared.Space.ScalarFacts
import Shared.Space.Weights

/-!
# The Born weight read through an embedding is a transition probability

`Geometry.born_weight`.  The proof that `φ` respects the conjugation holds in every dimension: a quadratic
polynomial that is positive at the rational numbers has no real zeros.
-/

set_option autoImplicit false

open scoped RightActions Quaternion

namespace ChainLaw

namespace Scalars

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]

/-- a number with a square that is not positive is purely imaginary -/
theorem star_of_sq {w : K} {d : ℝ} (hd : 0 ≤ d) (h : w * w = algebraMap ℝ K (-d)) : star w = -w := by
  by_cases h0 : w = 0
  · rw [h0, star_zero, neg_zero]
  have n : ‖w‖ ^ 2 = d := by
    have := congrArg norm h
    rwa [norm_mul, norm_algebraMap', Real.norm_eq_abs, abs_neg, abs_of_nonneg hd, ← pow_two] at this
  have h1 := star_mul w
  rw [n] at h1
  refine mul_right_cancel₀ h0 ?_
  rw [h1, neg_mul, h, map_neg, neg_neg]

/-- If `(z' + q)(z + q)` is a positive number for the rational numbers `q`, then `z'` is the conjugate
    of `z`. -/
theorem star_of_pos {z z' : K} (h : ∀ q : ℚ, ∃ r : ℝ, 0 ≤ r ∧
    (z' + algebraMap ℝ K q) * (z + algebraMap ℝ K q) = algebraMap ℝ K r) : z' = star z := by
  obtain ⟨s, hs, es⟩ := h 0
  obtain ⟨t, ht, et⟩ := h 1
  rw [Rat.cast_zero, map_zero, add_zero, add_zero] at es
  rw [Rat.cast_one, map_one] at et
  -- the sum is real
  set T := t - s - 1 with hT
  have sum : z' + z = algebraMap ℝ K T := by
    rw [hT, map_sub, map_sub, map_one, ← es, ← et]; noncomm_ring
  have quad : ∀ q : ℚ, 0 ≤ 1 * ((q : ℝ) * q) + T * q + s := by
    intro q
    obtain ⟨r, hr, er⟩ := h q
    have : algebraMap ℝ K r = algebraMap ℝ K (1 * ((q : ℝ) * q) + T * q + s) := by
      rw [← er, map_add, map_add, map_mul _ T, map_mul, map_mul, map_one, ← sum, ← es, one_mul,
        add_mul, add_mul, mul_add, mul_add, comm_real]
      abel
    rw [← real_inj this]; exact hr
  have real : ∀ r : ℝ, 0 ≤ 1 * (r * r) + T * r + s := by
    intro r
    refine Rat.denseRange_cast.induction_on (p := fun r : ℝ => 0 ≤ 1 * (r * r) + T * r + s) r ?_ quad
    exact isClosed_le continuous_const (by fun_prop)
  have disc := discrim_le_zero real
  unfold discrim at disc
  set w := z - algebraMap ℝ K (T / 2) with hw
  have two : algebraMap ℝ K T = algebraMap ℝ K (T / 2) + algebraMap ℝ K (T / 2) := by
    rw [← map_add]; congr 1; ring
  have e1 : z' = algebraMap ℝ K (T / 2) - w := by
    rw [hw, eq_sub_iff_add_eq, ← add_sub_assoc, sum, two]; abel
  have e2 : z = algebraMap ℝ K (T / 2) + w := by rw [hw]; abel
  have sq : w * w = algebraMap ℝ K (-(s - T ^ 2 / 4)) := by
    rw [e1, e2, sub_mul, mul_add, mul_add, comm_real (T / 2) w] at es
    have : algebraMap ℝ K (T ^ 2 / 4) = algebraMap ℝ K (T / 2) * algebraMap ℝ K (T / 2) := by
      rw [← map_mul]; congr 1; ring
    rw [neg_sub, map_sub, this, ← es]; abel
  have st := star_of_sq (by nlinarith) sq
  rw [e1, e2, star_add, star_real, st, sub_eq_add_neg]

end Scalars

namespace Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
variable {H : Herm D V}
variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
variable {φ : D →+* K}

omit [StarRing D] [StarRing K] [Scalars K] in
theorem charZero_of_hom (φ : D →+* K) : CharZero D :=
  have : CharZero K := RingHom.charZero_iff (algebraMap ℝ K).injective |>.1 inferInstance
  φ.charZero

/-- **`Geometry.born_weight_conjugation`.** -/
theorem Positive.star_eq (pos : H.Positive φ) {v : V} (hv : v ≠ 0) (a : D) :
    φ ((H.q v)⁻¹ * star a * H.q v) = star (φ a) := by
  have qv := H.q_ne hv
  have rat : ∀ q : ℚ, φ (q : D) = algebraMap ℝ K q := fun q => by
    rw [map_ratCast, map_ratCast]
  refine Scalars.star_of_pos fun q => ?_
  have st : star (q : D) = (q : D) := star_ratCast q
  have e : φ ((H.q v)⁻¹ * star a * H.q v) + algebraMap ℝ K q =
      φ ((H.q v)⁻¹ * star (a + (q : D)) * H.q v) := by
    rw [← rat, ← map_add]
    congr 1
    rw [star_add, st, mul_add, add_mul, mul_assoc _ (q : D), (Rat.cast_commute q (H.q v)).eq,
      ← mul_assoc, inv_mul_cancel₀ qv, one_mul]
  rw [e, ← rat, ← map_add, ← map_mul]
  have e2 : (H.q v)⁻¹ * star (a + (q : D)) * H.q v * (a + (q : D)) =
      (H.q v)⁻¹ * H.q (v <• (a + (q : D))) := by rw [H.q_smul]; noncomm_ring
  rw [e2]
  by_cases h0 : a + (q : D) = 0
  · refine ⟨0, le_rfl, ?_⟩
    rw [h0, smul_zero', map_zero]
    have : H.q (0 : V) = 0 := H.zero_left _
    rw [this, mul_zero, map_zero]
  · obtain ⟨r, hr, er⟩ := pos _ _ (smul_ne hv h0) hv
    exact ⟨r, hr.le, er⟩

/-- The weight of an embedding -/
theorem Positive.weight (pos : H.Positive φ) {e : V} (he : e ≠ 0) :
    ∃ N : V → ℝ, H.IsWeight N (fun a => ‖φ a‖ ^ 2) ∧
      (∀ v, φ ((H.q e)⁻¹ * H.q v) = algebraMap ℝ K (N v)) ∧
      ∀ u w, H.form u w = 0 → N (u + w) = N u + N w := by
  have q0 : H.q (0 : V) = 0 := H.zero_left _
  have ex : ∀ v, ∃ r : ℝ, 0 ≤ r ∧ (r = 0 ↔ v = 0) ∧ φ ((H.q e)⁻¹ * H.q v) = algebraMap ℝ K r := by
    intro v
    by_cases hv : v = 0
    · refine ⟨0, le_rfl, iff_of_true rfl hv, ?_⟩
      rw [hv, q0, mul_zero, map_zero, map_zero]
    · obtain ⟨r, hr, er⟩ := pos v e hv he
      exact ⟨r, hr.le, iff_of_false hr.ne' hv, er⟩
  choose N h1 h2 h3 using ex
  refine ⟨N, ⟨h1, h2, fun a => sq_nonneg _, fun v a => ?_⟩, h3, fun u w uw => ?_⟩
  · by_cases hv : v = 0
    · rw [hv, smul_zero, (h2 0).2 rfl, zero_mul]
    refine Scalars.real_inj (K := K) ?_
    rw [← h3, map_mul (algebraMap ℝ K), ← h3 v, ← Scalars.star_mul, ← pos.star_eq hv, ← map_mul,
      ← map_mul]
    congr 1
    rw [H.q_smul]
    have := H.q_ne hv
    calc _ = (H.q e)⁻¹ * (H.q v * (H.q v)⁻¹) * star a * H.q v * a := by
          rw [mul_inv_cancel₀ this]; noncomm_ring
      _ = _ := by noncomm_ring
  · refine Scalars.real_inj (K := K) ?_
    rw [map_add, ← h3, ← h3, ← h3, H.q_add uw, mul_add, map_add]

theorem Positive.reads_iff (pos : H.Positive φ) {e : V} (he : e ≠ 0) {N : V → ℝ}
    (hN : ∀ v, φ ((H.q e)⁻¹ * H.q v) = algebraMap ℝ K (N v)) {c : D → ℝ} (W : H.IsWeight N c)
    {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ} : H.Born φ p ↔ H.Reads N p := by
  have key : ∀ {v u : V}, v ≠ 0 → φ ((H.q v)⁻¹ * H.q u) = algebraMap ℝ K (N u / N v) := by
    intro v u hv
    have nv := (W.pos hv).ne'
    have e1 : (H.q v)⁻¹ * H.q u = ((H.q e)⁻¹ * H.q v)⁻¹ * ((H.q e)⁻¹ * H.q u) := by
      rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (H.q e), mul_inv_cancel₀ (H.q_ne he), one_mul]
    rw [e1, map_mul, map_inv₀, hN, hN, ← map_inv₀, ← map_mul]
    congr 1
    field_simp
  constructor
  · intro h v hv P u hu
    have := h v hv P u hu
    rw [key hv] at this
    exact Scalars.real_inj this
  · intro h v hv P u hu
    rw [h v hv P u hu, key hv]

/-- an additive weight gives a transition probability -/
theorem IsWeight.transition [FiniteDimensional Dᵐᵒᵖ V] {N : V → ℝ} {c : D → ℝ} (W : H.IsWeight N c)
    (add : ∀ u w, H.form u w = 0 → N (u + w) = N u + N w)
    {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ} (h : H.Reads N p) :
    H.ortho.IsTransition p := by
  obtain ⟨p', h', w⟩ := W.weighting
  rw [h'.ext (H := H) h] at w
  have T2 : ∀ x P, p x P + p x (H.ortho.perp P) = 1 := by
    intro x P
    obtain ⟨v, hv, rfl⟩ := exists_line x
    obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
    rw [H.ortho_perp, h v hv P u hu, h v hv _ _ hu.perp, ← add_div,
      ← add u (v - u) (hu.2 u hu.1), add_sub_cancel, div_self (W.pos hv).ne']
  have le : ∀ x P, p x P ≤ 1 := fun x P => by
    have := T2 x P; have := w.nonneg x (H.ortho.perp P); linarith
  refine ⟨w.nonneg, le, fun x P => ?_, w.zero_iff, T2, w.chain⟩
  have h1 := w.zero_iff x (H.ortho.perp P)
  rw [H.ortho.invol] at h1
  rw [← h1]
  have := T2 x P
  constructor <;> intro k <;> linarith

/-- **`Geometry.born_weight`.** -/
theorem Positive.exists_transition [FiniteDimensional Dᵐᵒᵖ V] [Nontrivial V] (pos : H.Positive φ) :
    ∃ p, H.Born φ p ∧ H.ortho.IsTransition p := by
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  obtain ⟨N, W, hN, add⟩ := pos.weight he
  obtain ⟨p, h, -⟩ := W.weighting
  exact ⟨p, (pos.reads_iff he hN W).2 h, W.transition add h⟩

/-- **`Geometry.born_weight_same`.** -/
theorem Positive.same_iff [FiniteDimensional Dᵐᵒᵖ V] (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V)
    {K' : Type*} [NormedDivisionRing K'] [NormedAlgebra ℝ K'] [StarRing K'] [Scalars K']
    (pos : H.Positive φ) {ψ : D →+* K'} (pos' : H.Positive ψ)
    {p p' : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ} (h : H.Born φ p) (h' : H.Born ψ p') :
    p = p' ↔ ∀ a, ‖φ a‖ = ‖ψ a‖ := by
  obtain ⟨e, he, -⟩ := H.big_of_dim dim 0 0
  have : Nontrivial V := ⟨e, 0, he⟩
  obtain ⟨N, W, hN, add⟩ := pos.weight he
  obtain ⟨N', W', hN', add'⟩ := pos'.weight he
  have r := (pos.reads_iff he hN W).1 h
  have r' := (pos'.reads_iff he hN' W').1 h'
  constructor
  · rintro rfl a
    obtain ⟨s, hs, k⟩ := IsWeight.unique dim W W' r r'
    have h1 := W'.scale e a
    rw [k, k, W.scale] at h1
    have h2 : ‖φ a‖ ^ 2 = ‖ψ a‖ ^ 2 := by
      have := (mul_pos hs (W.pos he)).ne'
      refine mul_left_cancel₀ this ?_
      linear_combination h1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2
  · intro k
    have : N = N' := by
      funext v
      have h1 := congrArg norm (hN v)
      have h2 := congrArg norm (hN' v)
      rw [norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg (W.nonneg v)] at h1
      rw [norm_algebraMap', Real.norm_eq_abs, abs_of_nonneg (W'.nonneg v)] at h2
      rw [← h1, ← h2, k]
    subst this
    exact r.ext r'

/-- The absolute value of the embedding is determined by the transition probability. -/
theorem Fits.norm_eq [FiniteDimensional Dᵐᵒᵖ V] (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V)
    {K' : Type*} [NormedDivisionRing K'] [NormedAlgebra ℝ K'] [StarRing K'] [Scalars K']
    {ψ : D →+* K'} {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ}
    (h : H.Fits p φ) (h' : H.Fits p ψ) (a : D) : ‖φ a‖ = ‖ψ a‖ :=
  (Positive.same_iff dim h.pos h'.pos h.born h'.born).1 rfl a

/-- The embedding is determined up to an isomorphism that keeps the absolute value: the larger ring is
    the completion of the scalars. -/
theorem completion_unique {D : Type*} [DivisionRing D] {K K' : Type*} [NormedDivisionRing K]
    [NormedDivisionRing K'] [CompleteSpace K] [CompleteSpace K'] {φ : D →+* K} {ψ : D →+* K'}
    (h : DenseRange φ) (h' : DenseRange ψ) (e : ∀ a, ‖φ a‖ = ‖ψ a‖) :
    ∃ σ : K ≃+* K', (∀ z, ‖σ z‖ = ‖z‖) ∧ ∀ a, σ (φ a) = ψ a := by
  let _ : NormedDivisionRing D := NormedDivisionRing.induced D K φ φ.injective
  have n : ∀ a : D, ‖a‖ = ‖φ a‖ := fun _ => rfl
  have i1 : Isometry φ := AddMonoidHomClass.isometry_of_norm φ fun a => (n a).symm
  have i2 : Isometry ψ := AddMonoidHomClass.isometry_of_norm ψ fun a => by rw [n, e]
  let f := IsDenseInducing.extendRingHom i1.isUniformInducing h i2.uniformContinuous
  let g := IsDenseInducing.extendRingHom i2.isUniformInducing h' i1.uniformContinuous
  have fc : Continuous f :=
    (uniformContinuous_uniformly_extend i1.isUniformInducing h i2.uniformContinuous).continuous
  have gc : Continuous g :=
    (uniformContinuous_uniformly_extend i2.isUniformInducing h' i1.uniformContinuous).continuous
  have fe : ∀ a, f (φ a) = ψ a := fun a =>
    IsDenseInducing.extend_eq (i1.isUniformInducing.isDenseInducing h) i2.continuous a
  have ge : ∀ a, g (ψ a) = φ a := fun a =>
    IsDenseInducing.extend_eq (i2.isUniformInducing.isDenseInducing h') i1.continuous a
  have gf : ∀ z, g (f z) = z := fun z =>
    h.induction_on z (isClosed_eq (gc.comp fc) continuous_id) fun a => by rw [fe, ge]
  have fg : ∀ z, f (g z) = z := fun z =>
    h'.induction_on z (isClosed_eq (fc.comp gc) continuous_id) fun a => by rw [ge, fe]
  refine ⟨RingEquiv.ofRingHom f g (RingHom.ext fg) (RingHom.ext gf), fun z => ?_, fe⟩
  refine h.induction_on z ?_ fun a => ?_
  · exact isClosed_eq fc.norm continuous_norm
  · show ‖f (φ a)‖ = _
    rw [fe, e]

end Herm

end ChainLaw
