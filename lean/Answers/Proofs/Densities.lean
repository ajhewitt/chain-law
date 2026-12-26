import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Operator.Extend
import Answers.Words.Densities
import Answers.Words.Notions

/-!
# Mixtures

`Answers.mixtures`: a question whose answer is not known takes the
density operator `ϱ` to `Q̂ ϱ Q̂ + Q̂' ϱ Q̂'`.  And `Answers.one_kinematics`: up to
names, there is exactly one `P` without gaps for every dimension.
-/

set_option autoImplicit false

open scoped InnerProductSpace
open InnerProductSpace

namespace ChainLaw.World

variable {A : Type*} {W : World A} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {e : H} {Qh : A → H →L[ℂ] H}

theorem ops_apply (w : List A) (v : H) : ops Qh w v = apply Qh w v := by
  induction w generalizing v with
  | nil => rfl
  | cons Q w ih => exact ih _

/-- Before any question the density operator is the projection on `e`. -/
theorem Rep.dens_own [FiniteDimensional ℂ H] (R : Rep W e Qh) (w : List A) :
    dens Qh (rankOne ℂ e e) w = W.P w := by
  have h : ops Qh w * rankOne ℂ e e * star (ops Qh w) = rankOne ℂ (ops Qh w e) (ops Qh w e) := by
    ext v
    show ops Qh w (⟪e, star (ops Qh w) v⟫_ℂ • e) = ⟪ops Qh w e, v⟫_ℂ • ops Qh w e
    rw [map_smul, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  unfold dens
  rw [h, trace_rankOne, inner_self_eq_norm_sq_to_K, ops_apply, R.born]
  push_cast; rfl

/-- **Mixtures.**  If the question of `Q` is put and its answer is not known, `ϱ` becomes
    `Q̂ ϱ Q̂ + Q̂' ϱ Q̂'`. -/
theorem Rep.dens_mix (R : Rep W e Qh) (ϱ : H →L[ℂ] H) (Q : A) (v : List A) :
    dens Qh (Qh Q * ϱ * Qh Q + Qh (W.no Q) * ϱ * Qh (W.no Q)) v =
      dens Qh ϱ (Q :: v) + dens Qh ϱ (W.no Q :: v) := by
  have s : ∀ Q, star (Qh Q) = Qh Q := fun Q => (R.proj Q).isSelfAdjoint
  have h : ∀ Q, ops Qh (Q :: v) * ϱ * star (ops Qh (Q :: v)) =
      ops Qh v * (Qh Q * ϱ * Qh Q) * star (ops Qh v) := by
    intro Q
    show ops Qh v * Qh Q * ϱ * star (ops Qh v * Qh Q) = _
    rw [star_mul, s]; simp only [mul_assoc]
  unfold dens
  rw [h, h, mul_add, add_mul]
  exact map_add (LinearMap.trace ℂ H) _ _

/-- So `P(uQv) + P(uQ'v)` is given by it. -/
theorem Rep.mixtures [FiniteDimensional ℂ H] (R : Rep W e Qh) (u : List A) (Q : A) :
    ∃ ϱ : H →L[ℂ] H, (∀ w, dens Qh ϱ w = W.P (u ++ w)) ∧
      ∀ v, dens Qh (Qh Q * ϱ * Qh Q + Qh (W.no Q) * ϱ * Qh (W.no Q)) v =
        W.P (u ++ Q :: v) + W.P (u ++ W.no Q :: v) := by
  have h : ∀ w, dens Qh (ops Qh u * rankOne ℂ e e * star (ops Qh u)) w = W.P (u ++ w) := by
    intro w
    rw [← R.dens_own]
    have : ops Qh (u ++ w) = ops Qh w * ops Qh u := by
      clear R
      induction u with
      | nil => exact (mul_one _).symm
      | cons Q u ih => show ops Qh (u ++ w) * Qh Q = _; rw [ih, mul_assoc]; rfl
    unfold dens
    rw [this, star_mul]; simp only [mul_assoc]
  exact ⟨_, h, fun v => by rw [R.dens_mix, h, h]⟩

/-! ### Exactly one `P` for every dimension -/

/-- Unitary maps carry every unit vector to every other. -/
theorem exists_unitary {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ∃ U : H ≃ₗᵢ[ℂ] H, U x = y := by
  -- a phase makes the inner product a positive number
  obtain ⟨z, hz, r, hr, e⟩ : ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ ⟪z • x, y⟫_ℂ = r := by
    by_cases h : ⟪x, y⟫_ℂ = 0
    · exact ⟨1, norm_one, 0, le_rfl, by rw [one_smul, h]; simp⟩
    · have n : ‖⟪x, y⟫_ℂ‖ ≠ 0 := norm_ne_zero_iff.2 h
      refine ⟨⟪x, y⟫_ℂ / ‖⟪x, y⟫_ℂ‖, by rw [norm_div, Complex.norm_real, norm_norm, div_self n],
        ‖⟪x, y⟫_ℂ‖, norm_nonneg _, ?_⟩
      rw [inner_smul_left, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div, mul_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      have : (‖⟪x, y⟫_ℂ‖ : ℂ) ≠ 0 := by exact_mod_cast n
      field_simp
  set u := z • x with hu
  have nu : ‖u‖ = 1 := by rw [hu, norm_smul, hz, hx, one_mul]
  have uu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, nu]; simp
  have yy : ⟪y, y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; simp
  have e' : ⟪y, u⟫_ℂ = r := by rw [← inner_conj_symm, e, Complex.conj_ofReal]
  -- a rotation by the phase, then a reflection
  have z0 : z ≠ 0 := by rintro rfl; rw [norm_zero] at hz; exact zero_ne_one hz
  let Z : H ≃ₗᵢ[ℂ] H :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℂ H z z0
      norm_map' := fun v => by
        show ‖z • v‖ = ‖v‖
        rw [norm_smul, hz, one_mul] }
  let M : Submodule ℂ H := (Submodule.span ℂ {u - y})ᗮ
  refine ⟨Z.trans M.reflection, ?_⟩
  show M.reflection u = y
  have a1 : (2⁻¹ : ℂ) • (u + y) ∈ M := by
    refine M.smul_mem _ ?_
    show u + y ∈ (Submodule.span ℂ {u - y})ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, inner_add_right,
      inner_add_right, uu, yy, e, e']; ring
  have a2 : (2⁻¹ : ℂ) • (u - y) ∈ Mᗮ :=
    Mᗮ.smul_mem _ (Submodule.le_orthogonal_orthogonal _ (Submodule.mem_span_singleton_self _))
  have dec : u = (2⁻¹ : ℂ) • (u + y) + (2⁻¹ : ℂ) • (u - y) := by module
  calc M.reflection u = M.reflection ((2⁻¹ : ℂ) • (u + y) + (2⁻¹ : ℂ) • (u - y)) :=
        congrArg M.reflection dec
    _ = (2⁻¹ : ℂ) • (u + y) + -((2⁻¹ : ℂ) • (u - y)) := by
        rw [map_add, Submodule.reflection_mem_subspace_eq_self a1,
          Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg a2]
    _ = y := by module

/-- A unitary map carries a projection to a projection. -/
theorem carry {K K' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K'] (U : K ≃ₗᵢ[ℂ] K')
    (P : K →L[ℂ] K) (hP : IsStarProjection P) :
    ∃ P' : K' →L[ℂ] K', IsStarProjection P' ∧ ∀ v, P' (U v) = U (P v) := by
  let P' : K' →L[ℂ] K' := (U : K →L[ℂ] K').comp (P.comp (U.symm : K' →L[ℂ] K))
  have hP' : ∀ v, P' v = U (P (U.symm v)) := fun v => rfl
  refine ⟨P', ⟨?_, ?_⟩, fun v => by rw [hP', U.symm_apply_apply]⟩
  · ext v
    show P' (P' v) = P' v
    rw [hP', hP', U.symm_apply_apply]
    exact congrArg U (congrArg (fun B : K →L[ℂ] K => B (U.symm v)) hP.isIdempotentElem.eq)
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro v w
    show ⟪P' v, w⟫_ℂ = ⟪v, P' w⟫_ℂ
    have sym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hP.isSelfAdjoint
    rw [hP', hP', ← U.apply_symm_apply w, U.inner_map_map, U.symm_apply_apply]
    conv_rhs => rw [← U.apply_symm_apply v]
    rw [U.inner_map_map]
    exact sym (U.symm v) (U.symm w)

/-- **Up to names there is exactly one `P` without gaps for every dimension.** -/
theorem Rep.one_kinematics {A' : Type*} {W' : World A'} {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {e' : H'} {Qh' : A' → H' →L[ℂ] H'}
    (R : Rep W e Qh) (g : Gapless Qh) (R' : Rep W' e' Qh') (g' : Gapless Qh') (U₀ : H ≃ₗᵢ[ℂ] H') :
    ∃ r : A → A' → Prop, (∀ Q, ∃ Q', r Q Q') ∧ (∀ Q', ∃ Q, r Q Q') ∧
      (∀ Q Q', r Q Q' → r (W.no Q) (W'.no Q')) ∧
      ∀ w w', List.Forall₂ r w w' → W.P w = W'.P w' := by
  obtain ⟨V, hV⟩ := exists_unitary (H := H') (x := U₀ e) (y := e') (by rw [U₀.norm_map, R.unit]) R'.unit
  let U : H ≃ₗᵢ[ℂ] H' := U₀.trans V
  have Ue : U e = e' := hV
  refine ⟨fun Q Q' => ∀ v, Qh' Q' (U v) = U (Qh Q v), fun Q => ?_, fun Q' => ?_, fun Q Q' h v => ?_,
    fun w w' h => ?_⟩
  · obtain ⟨P', p1, p2⟩ := carry U (Qh Q) (R.proj Q)
    obtain ⟨Q', rfl⟩ := g' P' p1
    exact ⟨Q', p2⟩
  · obtain ⟨P, p1, p2⟩ := carry U.symm (Qh' Q') (R'.proj Q')
    obtain ⟨Q, rfl⟩ := g P p1
    refine ⟨Q, fun v => ?_⟩
    have := p2 (U v)
    rw [U.symm_apply_apply] at this
    rw [this, U.apply_symm_apply]
  · rw [R'.no, R.no]
    show U v - Qh' Q' (U v) = U (v - Qh Q v)
    rw [h, map_sub]
  · rw [R.born, R'.born, ← Ue]
    have : ∀ v, apply Qh' w' (U v) = U (apply Qh w v) := by
      induction h with
      | nil => intro v; rfl
      | cons h1 _ ih =>
        intro v
        show apply Qh' _ (Qh' _ (U v)) = U (apply Qh _ (Qh _ v))
        rw [h1, ih]
    rw [this, U.norm_map]

end ChainLaw.World
