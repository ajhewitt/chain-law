import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Geometry.Proofs.Spaces.ModelFaces

/-!
# Tests for the pure states

A state space of finite dimension, in which every pure state `x` has a least test that it is sure to pass, with a no that leaves
alone every state that is sure to give it.  Then the no to `x` makes no difference to any test that `x` never passes (`forms`).
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

namespace StateSpace

universe w

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {M : StateSpace W}

/-! ### The cone, and the greatest value of a linear form -/

theorem span_cone : Submodule.span ℝ M.cone = ⊤ := by
  refine top_le_iff.1 fun w _ => ?_
  obtain ⟨a, ha, b, hb, rfl, -⟩ := M.norm_lt (w := w) (r := ‖w‖ + 1) (by linarith)
  exact Submodule.sub_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)

theorem ext_cone' {F : Type*} [AddCommGroup F] [Module ℝ F] {f g : W →ₗ[ℝ] F} (h : ∀ w ∈ M.cone, f w = g w) : f = g :=
  LinearMap.ext_on (span_cone (M := M)) h

theorem e_pos {w : W} (hw : w ∈ M.cone) (h : w ≠ 0) : 0 < M.e w :=
  lt_of_le_of_ne (e_nonneg hw) fun k => h (eq_zero hw k.symm)

theorem scale_state {w : W} (hw : w ∈ M.cone) (h : w ≠ 0) : (M.e w)⁻¹ • w ∈ M.states :=
  ⟨M.smul_mem (inv_nonneg.2 (e_nonneg hw)) hw, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (e_pos hw h).ne']⟩

theorem state_ne {x : W} (hx : x ∈ M.states) : x ≠ 0 := by rintro rfl; simpa using hx.2

variable [FiniteDimensional ℝ W]

variable (M) in
theorem isCompact_states : IsCompact M.states := by
  have : ProperSpace W := FiniteDimensional.proper_real W
  refine (isCompact_closedBall (0 : W) 1).of_isClosed_subset (M.closed.inter (isClosed_eq M.e.continuous continuous_const)) fun y hy => ?_
  rw [mem_closedBall_zero_iff]
  exact (norm_le_e hy.1).trans hy.2.le

/-- a linear form has its greatest value on the states at a pure state -/
theorem exists_max (h : W →ₗ[ℝ] ℝ) (hne : M.states.Nonempty) : ∃ y ∈ M.pure, ∀ v ∈ M.cone, h v ≤ h y * M.e v := by
  let l : W →L[ℝ] ℝ := LinearMap.toContinuousLinearMap h
  have hexp := ContinuousLinearMap.toExposed.isExposed (𝕜 := ℝ) (l := l) (A := M.states)
  obtain ⟨y₀, hy₀, hmax⟩ := (isCompact_states M).exists_isMaxOn hne l.continuous.continuousOn
  obtain ⟨y, hy⟩ := (hexp.isCompact (isCompact_states M)).extremePoints_nonempty ⟨y₀, hy₀, fun z hz => hmax hz⟩
  have hyB := extremePoints_subset hy
  refine ⟨y, hexp.isExtreme.extremePoints_subset_extremePoints hy, fun v hv => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hp := e_pos hv hv0
  have h1 : h ((M.e v)⁻¹ • v) ≤ h y := hyB.2 _ (scale_state hv hv0)
  rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ hp] at h1
  linarith

/-- the same for the absolute value -/
theorem exists_max_abs {h : W →ₗ[ℝ] ℝ} (hne : h ≠ 0) : ∃ y ∈ M.pure, h y ≠ 0 ∧ ∀ v ∈ M.cone, |h v| ≤ |h y| * M.e v := by
  obtain ⟨v, hv, hv0⟩ : ∃ v ∈ M.cone, h v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (ext_cone' (M := M) hcon)
  have hv1 : v ≠ 0 := by rintro rfl; simp at hv0
  have hst : M.states.Nonempty := ⟨_, scale_state hv hv1⟩
  obtain ⟨y, hy, hy1⟩ := exists_max h hst
  obtain ⟨z, hz, hz1⟩ := exists_max (-h) hst
  simp only [LinearMap.neg_apply] at hz1
  have fin : ∀ x ∈ M.pure, (∀ v ∈ M.cone, |h v| ≤ |h x| * M.e v) → ∃ y ∈ M.pure, h y ≠ 0 ∧ ∀ v ∈ M.cone, |h v| ≤ |h y| * M.e v :=
    fun x hx hx1 => ⟨x, hx, fun h0 => hv0 (by have := hx1 v hv; rwa [h0, abs_zero, zero_mul, abs_nonpos_iff] at this), hx1⟩
  rcases le_total (-h z) (h y) with hc | hc
  · refine fin y hy fun v hv => abs_le.2 ⟨?_, ?_⟩
    · nlinarith [hz1 v hv, e_nonneg hv, le_abs_self (h y), mul_le_mul_of_nonneg_right (hc.trans (le_abs_self (h y))) (e_nonneg hv)]
    · exact (hy1 v hv).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (e_nonneg hv))
  · refine fin z hz fun v hv => abs_le.2 ⟨?_, ?_⟩
    · nlinarith [hz1 v hv, mul_le_mul_of_nonneg_right (neg_le_abs (h z)) (e_nonneg hv)]
    · nlinarith [hy1 v hv, mul_le_mul_of_nonneg_right (hc.trans (neg_le_abs (h z))) (e_nonneg hv)]

theorem span_pure : ⊤ ≤ Submodule.span ℝ M.pure := by
  by_contra hcon
  obtain ⟨h, h0, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 fun h => hcon h.ge)
  obtain ⟨y, hy, hy0, -⟩ := exists_max_abs (M := M) h0
  exact hy0 (LinearMap.mem_ker.1 (hle (Submodule.subset_span hy)))

/-- linear maps that agree at the pure states are equal -/
theorem ext_pure {F : Type*} [AddCommGroup F] [Module ℝ F] {f g : W →ₗ[ℝ] F} (h : ∀ x ∈ M.pure, f x = g x) : f = g :=
  LinearMap.ext_on (top_le_iff.1 (span_pure (M := M))) h

/-- a linear form that is an effect on the cone, as an effect -/
theorem effect_of_form {b : W →ₗ[ℝ] ℝ} (h : ∀ v ∈ M.cone, 0 ≤ b v ∧ b v ≤ M.e v) : LinearMap.toContinuousLinearMap b ∈ M.effects := h

namespace Tests

variable (T : M.Tests)

omit [FiniteDimensional ℝ W] in
theorem test_nonneg {x v : W} (hx : x ∈ M.pure) (hv : v ∈ M.cone) : 0 ≤ T.test x v := (T.effect x hx v hv).1

/-- the span of the vectors of the cone at which `b` vanishes -/
def zeros (M : StateSpace W) (b : W →ₗ[ℝ] ℝ) : Submodule ℝ W := Submodule.span ℝ {v | v ∈ M.cone ∧ b v = 0}

omit [FiniteDimensional ℝ W] in
theorem zeros_apply {b : W →ₗ[ℝ] ℝ} {v : W} (h : v ∈ zeros M b) : b v = 0 := by
  have : zeros M b ≤ LinearMap.ker b := Submodule.span_le.2 fun v hv => LinearMap.mem_ker.2 hv.2
  exact LinearMap.mem_ker.1 (this h)

omit [FiniteDimensional ℝ W] in
/-- if `x` never passes the test for `z`, then `z` never passes the test for `x`; the symmetry is not needed for this -/
theorem excl {x z : W} (hx : x ∈ M.pure) (hz : z ∈ M.pure) (h : T.test z x = 0) : T.test x z = 0 := by
  have h1 := T.least x hx _ (compl_effect (T.effect z hz)) (by show M.e x - T.test z x = 1; rw [h, pure_e hx, sub_zero]) z (pure_cone hz)
  change T.test x z ≤ M.e z - T.test z z at h1
  rw [T.sure z hz, pure_e hz, sub_self] at h1
  exact le_antisymm h1 (T.test_nonneg hx (pure_cone hz))

/-- the no to `x` before a test that `x` never passes does not lower its probability -/
theorem raise {x : W} (hx : x ∈ M.pure) (n : ℕ) : ∀ b : W →ₗ[ℝ] ℝ, Module.finrank ℝ W ≤ Module.finrank ℝ (zeros M b) + n →
    (∀ v ∈ M.cone, 0 ≤ b v) → b x = 0 → ∀ v ∈ M.cone, b v ≤ b (T.no x v) := by
  induction n with
  | zero =>
    intro b hn _ _ v _
    have : zeros M b = ⊤ := Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by simpa using hn))
    have z : ∀ w, b w = 0 := fun w => zeros_apply (M := M) (by rw [this]; trivial)
    rw [z, z]
  | succ n ih =>
    intro b hn hb h0 v hv
    by_cases hall : ∀ w ∈ M.cone, b w = 0
    · rw [hall v hv, hall _ (T.maps x hx v hv)]
    push Not at hall
    obtain ⟨w, hw, hw0⟩ := hall
    -- the greatest value, at `z`
    obtain ⟨z, hz, hmax⟩ := exists_max b ⟨x, pure_state hx⟩
    have m0 : 0 < b z := by
      have h1 := hmax w hw
      have h2 := lt_of_le_of_ne (hb w hw) (Ne.symm hw0)
      by_contra hc
      have h3 := mul_nonneg (neg_nonneg.2 (not_lt.1 hc)) (e_nonneg hw)
      linarith
    have below : ∀ v ∈ M.cone, b z * T.test z v ≤ b v := fun v hv => by
      have := T.least z hz (LinearMap.toContinuousLinearMap ((b z)⁻¹ • b)) (effect_of_form fun v hv => by
        rw [LinearMap.smul_apply, smul_eq_mul]
        exact ⟨mul_nonneg (inv_nonneg.2 m0.le) (hb v hv), by rw [inv_mul_le_iff₀ m0]; exact hmax v hv⟩)
        (by show (b z)⁻¹ * b z = 1; rw [inv_mul_cancel₀ m0.ne']) v hv
      change _ ≤ (b z)⁻¹ * b v at this
      rwa [le_inv_mul_iff₀ m0] at this
    have zx : T.test z x = 0 := by
      have h1 := below x (pure_cone hx)
      rw [h0] at h1
      have h2 := T.test_nonneg hz (pure_cone hx)
      nlinarith
    have fix : T.no x z = z := T.alone x hx z (pure_state hz) (T.excl hx hz zx)
    have up : T.test z v ≤ T.test z (T.no x v) := by
      refine T.least z hz (LinearMap.toContinuousLinearMap ((T.test z).toLinearMap ∘ₗ T.no x)) (effect_of_form fun v hv => ?_)
        (by show T.test z (T.no x z) = 1; rw [fix, T.sure z hz]) v hv
      have h1 := T.effect z hz _ (T.maps x hx v hv)
      have h2 := T.weight x hx v hv
      have h3 := T.test_nonneg hx hv
      exact ⟨h1.1, by show T.test z (T.no x v) ≤ M.e v; linarith [h1.2]⟩
    -- the rest vanishes at `z`, too
    let c : W →ₗ[ℝ] ℝ := b - b z • (T.test z).toLinearMap
    have hc : ∀ v, c v = b v - b z * T.test z v := fun v => rfl
    have le : zeros M b ≤ zeros M c := Submodule.span_mono fun v hv => ⟨hv.1, by
      have h1 := below v hv.1
      have h2 := mul_nonneg m0.le (T.test_nonneg hz hv.1)
      rw [hv.2] at h1
      rw [hc, hv.2]; linarith⟩
    have zc : z ∈ zeros M c := Submodule.subset_span ⟨pure_cone hz, by rw [hc, T.sure z hz, mul_one, sub_self]⟩
    have lt : zeros M b < zeros M c := lt_of_le_of_ne le fun h => m0.ne' (zeros_apply (M := M) (h ▸ zc))
    have rk := Submodule.finrank_lt_finrank_of_lt lt
    have key := ih c (by omega) (fun v hv => by rw [hc]; linarith [below v hv]) (by rw [hc, h0, zx, mul_zero, sub_zero]) v hv
    rw [hc, hc] at key
    nlinarith [mul_le_mul_of_nonneg_left up m0.le]

/-- **The no to `x` before a test that `x` never passes makes no difference to it.** -/
theorem forms {x : W} (hx : x ∈ M.pure) {b : W →ₗ[ℝ] ℝ} (hb : ∀ v ∈ M.cone, 0 ≤ b v) (h0 : b x = 0) : b ∘ₗ T.no x = b := by
  refine ext_cone' (M := M) fun v hv => ?_
  rw [LinearMap.comp_apply]
  refine le_antisymm ?_ (T.raise hx _ b (Nat.le_add_left _ _) hb h0 v hv)
  obtain ⟨z, hz, hmax⟩ := exists_max b ⟨x, pure_state hx⟩
  rcases (hb z (pure_cone hz)).eq_or_lt with m0 | m0
  · have h1 := hmax _ (T.maps x hx v hv)
    rw [← m0, zero_mul] at h1
    exact h1.trans (hb v hv)
  have low : ∀ v ∈ M.cone, b v ≤ b z * (M.e v - T.test x v) := fun v hv => by
    have h1 := T.least x hx (LinearMap.toContinuousLinearMap (M.e.toLinearMap - (b z)⁻¹ • b)) (effect_of_form fun v hv => by
      have h1 : (b z)⁻¹ * b v ≤ M.e v := by rw [inv_mul_le_iff₀ m0]; exact hmax v hv
      have h2 := mul_nonneg (inv_nonneg.2 m0.le) (hb v hv)
      show 0 ≤ M.e v - (b z)⁻¹ * b v ∧ M.e v - (b z)⁻¹ * b v ≤ M.e v
      constructor <;> linarith) (by show M.e x - (b z)⁻¹ * b x = 1; rw [h0, mul_zero, sub_zero, pure_e hx]) v hv
    change _ ≤ M.e v - (b z)⁻¹ * b v at h1
    have h2 : (b z)⁻¹ * b v ≤ M.e v - T.test x v := by linarith
    rwa [inv_mul_le_iff₀ m0] at h2
  -- the same for the rest
  have h1 := T.raise hx _ (b z • (M.e.toLinearMap - (T.test x).toLinearMap) - b) (Nat.le_add_left _ _)
    (fun v hv => by show 0 ≤ b z * (M.e v - T.test x v) - b v; linarith [low v hv])
    (by show b z * (M.e x - T.test x x) - b x = 0; rw [h0, T.sure x hx, pure_e hx]; ring) v hv
  change b z * (M.e v - T.test x v) - b v ≤ b z * (M.e (T.no x v) - T.test x (T.no x v)) - b (T.no x v) at h1
  have h2 := T.weight x hx v hv
  have h3 := mul_nonneg m0.le (T.test_nonneg hx (T.maps x hx v hv))
  rw [h2] at h1
  linarith

/-- behind the no to `x` the test for `x` is never passed -/
theorem test_no {x : W} (hx : x ∈ M.pure) : (T.test x).toLinearMap ∘ₗ T.no x = 0 := ext_cone' (M := M) fun v hv => by
  have h1 := LinearMap.congr_fun (T.forms hx (b := M.e.toLinearMap - (T.test x).toLinearMap)
    (fun v hv => sub_nonneg.2 (T.effect x hx v hv).2) (by show M.e x - T.test x x = 0; rw [T.sure x hx, pure_e hx, sub_self])) v
  change M.e (T.no x v) - T.test x (T.no x v) = M.e v - T.test x v at h1
  rw [T.weight x hx v hv] at h1
  show T.test x (T.no x v) = 0
  linarith

theorem e_no {x : W} (hx : x ∈ M.pure) : M.e.toLinearMap ∘ₗ T.no x = M.e.toLinearMap - (T.test x).toLinearMap :=
  ext_cone' (M := M) fun v hv => T.weight x hx v hv

omit [FiniteDimensional ℝ W] in
theorem no_fix {x v : W} (hx : x ∈ M.pure) (hv : v ∈ M.cone) (h : T.test x v = 0) : T.no x v = v := by
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have h1 := T.alone x hx _ (scale_state hv hv0) (by rw [map_smul, h, smul_zero])
  rw [map_smul] at h1
  exact smul_right_injective W (inv_ne_zero (e_pos hv hv0).ne') h1

theorem no_twice {x : W} (hx : x ∈ M.pure) : T.no x ∘ₗ T.no x = T.no x := ext_cone' (M := M) fun v hv =>
  T.no_fix hx (T.maps x hx v hv) (LinearMap.congr_fun (T.test_no hx) v)

end Tests

end StateSpace

end ChainLaw
