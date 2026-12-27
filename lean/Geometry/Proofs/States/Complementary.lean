import Geometry.Proofs.States.Exposed
import Geometry.Words.Algebras

/-!
# Tests are the same as complementary filters

Filters in the sense of Alfsen and Shultz come in pairs: one stops exactly what the other lets pass as it is, for the states and
for the tests.  If every pure state has such a pair, whose one filter lets only this state pass, then it has a test as in
`StateSpace.Tests` (`exists_tests`).  And every test, with its no, is such a pair (`complementary`), and there is no other one
(`unique`).
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.StateSpace

universe w

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {M : StateSpace W} [FiniteDimensional ℝ W]

namespace IsComplementary

variable {P Q : W →ₗ[ℝ] W} {x : W}

theorem ray (hx : x ∈ M.pure) (hr : P '' M.cone = {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • x}) (v : W) : P v = M.e (P v) • x := by
  have : P = (M.e.toLinearMap ∘ₗ P).smulRight x := ext_cone' (M := M) fun v hv => by
    have h : P v ∈ P '' M.cone := ⟨v, hv, rfl⟩
    rw [hr] at h
    obtain ⟨r, -, hr⟩ := h
    show P v = M.e (P v) • x
    rw [hr, map_smul, pure_e hx, smul_eq_mul, mul_one]
  exact LinearMap.congr_fun this v

theorem self (C : M.IsComplementary P Q) (hr : P '' M.cone = {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • x}) : P x = x := by
  have : x ∈ P '' M.cone := by rw [hr]; exact ⟨1, zero_le_one, (one_smul _ _).symm⟩
  obtain ⟨v, -, hv⟩ := this
  have := C.left_twice v
  rwa [hv] at this

theorem keeps (C : M.IsComplementary P Q) (hx : x ∈ M.pure) (hr : P '' M.cone = {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • x}) (b : W →L[ℝ] ℝ)
    (hb : ∀ v ∈ M.cone, 0 ≤ b v) (h0 : b x = 0) : ∀ v, b (Q v) = b v :=
  (C.forms b hb).1.1 fun v => by rw [ray hx hr v, map_smul, h0, smul_zero]

/-- `P` after `Q` leaves nothing -/
theorem left_right (C : M.IsComplementary P Q) (v : W) : P (Q v) = 0 := by
  have : P ∘ₗ Q = 0 := ext_cone' (M := M) fun v hv => ((C.vectors _ (C.right.pos v hv)).1).2 (C.right_twice v)
  exact LinearMap.congr_fun this v

theorem weight (C : M.IsComplementary P Q) (hx : x ∈ M.pure) (hr : P '' M.cone = {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • x}) (v : W) :
    M.e (Q v) = M.e v - M.e (P v) := by
  have h := C.keeps hx hr (LinearMap.toContinuousLinearMap (M.e.toLinearMap - M.e.toLinearMap ∘ₗ P))
    (fun v hv => sub_nonneg.2 (C.left.le v hv)) (by show M.e x - M.e (P x) = 0; rw [C.self hr, sub_self]) v
  change M.e (Q v) - M.e (P (Q v)) = M.e v - M.e (P v) at h
  rwa [C.left_right, map_zero, sub_zero] at h

theorem least (C : M.IsComplementary P Q) (hx : x ∈ M.pure) (hr : P '' M.cone = {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • x}) {f : W →L[ℝ] ℝ}
    (hf : f ∈ M.effects) (h1 : f x = 1) {v : W} (hv : v ∈ M.cone) : M.e (P v) ≤ f v := by
  have h := C.keeps hx hr (M.e - f) (fun v hv => sub_nonneg.2 (hf v hv).2) (by show M.e x - f x = 0; rw [h1, pure_e hx, sub_self]) v
  change M.e (Q v) - f (Q v) = M.e v - f v at h
  have := (hf _ (C.right.pos v hv)).1
  rw [C.weight hx hr] at h
  linarith

end IsComplementary

open Classical in
/-- **Complementary filters give the tests.** -/
theorem exists_tests (F : ∀ x ∈ M.pure, ∃ P Q : W →ₗ[ℝ] W, M.IsComplementary P Q ∧ P '' M.cone = {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • x}) :
    Nonempty M.Tests := by
  choose P Q C hr using F
  exact ⟨{
    test := fun x => if hx : x ∈ M.pure then LinearMap.toContinuousLinearMap (M.e.toLinearMap ∘ₗ P x hx) else 0
    no := fun x => if hx : x ∈ M.pure then Q x hx else 0
    effect := fun x hx => by
      rw [dif_pos hx]
      exact fun v hv => ⟨e_nonneg ((C x hx).left.pos v hv), (C x hx).left.le v hv⟩
    sure := fun x hx => by
      rw [dif_pos hx]; show M.e (P x hx x) = 1; rw [(C x hx).self (hr x hx), pure_e hx]
    least := fun x hx f hf h1 v hv => by
      rw [dif_pos hx]; exact (C x hx).least hx (hr x hx) hf h1 hv
    maps := fun x hx v hv => by rw [dif_pos hx]; exact (C x hx).right.pos v hv
    weight := fun x hx v _ => by rw [dif_pos hx, dif_pos hx]; exact (C x hx).weight hx (hr x hx) v
    alone := fun x hx y hy h => by
      rw [dif_pos hx] at h ⊢
      change M.e (P x hx y) = 0 at h
      exact ((C x hx).vectors y hy.1).1.1 (by rw [IsComplementary.ray hx (hr x hx) y, h, zero_smul]) }⟩

namespace Tests

variable {T : M.Tests}

/-- a form that is not negative on the cone, and of which nothing is left behind the no to `x`, is a multiple of the test for `x` -/
theorem multiple {x : W} (hx : x ∈ M.pure) {b : W →ₗ[ℝ] ℝ} (hb : ∀ v ∈ M.cone, 0 ≤ b v) (h0 : ∀ v, b (T.no x v) = 0) (v : W) :
    b v = b x * T.test x v := by
  classical
  obtain ⟨z, hz, hmax⟩ := exists_max b ⟨x, pure_state hx⟩
  rcases (hb z (pure_cone hz)).eq_or_lt with m0 | m0
  · have : b = 0 := ext_cone' (M := M) fun v hv => le_antisymm (by have := hmax v hv; rwa [← m0, zero_mul] at this) (hb v hv)
    rw [this]; simp
  -- the test for `z` is below the form
  have below : ∀ v ∈ M.cone, b z * T.test z v ≤ b v := fun v hv => by
    have := T.least z hz (LinearMap.toContinuousLinearMap ((b z)⁻¹ • b)) (effect_of_form fun v hv => by
      rw [LinearMap.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg (inv_nonneg.2 m0.le) (hb v hv), by rw [inv_mul_le_iff₀ m0]; exact hmax v hv⟩)
      (by show (b z)⁻¹ * b z = 1; rw [inv_mul_cancel₀ m0.ne']) v hv
    change _ ≤ (b z)⁻¹ * b v at this
    rwa [le_inv_mul_iff₀ m0] at this
  -- so `z` excludes what `x` excludes, and it is `x`
  obtain ⟨t, sub, ht, sum⟩ := exists_frame (T := T) (s := {x}) ⟨by simpa using hx, by simp +contextual⟩
  have xt : x ∈ t := sub (Finset.mem_singleton_self x)
  have zero : ∀ y ∈ t.erase x, T.test y z = 0 := fun y hy => by
    have hyt := Finset.mem_of_mem_erase hy
    have hyp := ht.1 y hyt
    have h1 : T.no x y = y := T.no_fix hx (pure_cone hyp) (ht.2 x xt y hyt (Finset.ne_of_mem_erase hy).symm)
    have h2 := below y (pure_cone hyp)
    rw [show b y = 0 by rw [← h1]; exact h0 y] at h2
    have h3 := T.test_nonneg hz (pure_cone hyp)
    exact T.excl hyp hz (by nlinarith)
  have zx : z = x := T.only hx (pure_state hz) (by
    have h1 := LinearMap.congr_fun sum z
    rw [LinearMap.sum_apply, ← Finset.add_sum_erase t _ xt, Finset.sum_eq_zero (f := fun y => T.hat y z) fun y hy => zero y hy, add_zero] at h1
    exact h1.symm.trans (pure_e hz))
  subst zx
  -- the rest vanishes at `x` and behind the no to it
  have rest : b - b z • (T.test z).toLinearMap = 0 := by
    have h1 := T.forms hz (b := b - b z • (T.test z).toLinearMap) (fun v hv => sub_nonneg.2 (below v hv))
      (by show b z - b z * T.test z z = 0; rw [T.sure z hz, mul_one, sub_self])
    rw [← h1]
    refine LinearMap.ext fun v => ?_
    have h2 : T.test z (T.no z v) = 0 := LinearMap.congr_fun (T.test_no hz) v
    show b (T.no z v) - b z * T.test z (T.no z v) = 0
    rw [h0, h2, mul_zero, sub_zero]
  exact sub_eq_zero.1 (LinearMap.congr_fun rest v)

/-- the no to `x` leaves nothing of `x` -/
theorem no_same {x : W} (hx : x ∈ M.pure) : T.no x x = 0 := by
  by_contra k
  have := e_pos (T.maps x hx x (pure_cone hx)) k
  rw [T.weight x hx x (pure_cone hx), pure_e hx, T.sure x hx, sub_self] at this
  exact lt_irrefl _ this

/-- **A test and its no are complementary filters.** -/
theorem complementary {x : W} (hx : x ∈ M.pure) : M.IsComplementary ((T.test x).toLinearMap.smulRight x) (T.no x) where
  left_twice v := by
    show T.test x (T.test x v • x) • x = T.test x v • x
    rw [map_smul, T.sure x hx, smul_eq_mul, mul_one]
  right_twice v := LinearMap.congr_fun (T.no_twice hx) v
  left := ⟨fun v hv => M.smul_mem (T.test_nonneg hx hv) (pure_cone hx), fun v hv => by
    show M.e (T.test x v • x) ≤ M.e v
    rw [map_smul, pure_e hx, smul_eq_mul, mul_one]; exact (T.effect x hx v hv).2⟩
  right := ⟨fun v hv => T.maps x hx v hv, fun v hv => by
    rw [T.weight x hx v hv]; linarith [T.test_nonneg hx hv]⟩
  vectors v hv := by
    have x0 : x ≠ 0 := state_ne (pure_state hx)
    refine ⟨⟨fun h => T.no_fix hx hv ((smul_eq_zero.1 h).resolve_right x0), fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
    · show T.test x v • x = 0
      rw [← h, show T.test x (T.no x v) = 0 from LinearMap.congr_fun (T.test_no hx) v, zero_smul]
    · rcases eq_or_ne v 0 with rfl | v0
      · simp
      have h1 := T.weight x hx v hv
      rw [h, map_zero] at h1
      have h2 : (M.e v)⁻¹ • v = x := T.only hx (scale_state hv v0) (by
        rw [map_smul, smul_eq_mul, show T.test x v = M.e v by linarith, inv_mul_cancel₀ (e_pos hv v0).ne'])
      show T.test x v • x = v
      rw [show T.test x v = M.e v by linarith, ← h2, smul_smul, mul_inv_cancel₀ (e_pos hv v0).ne', one_smul]
    · rw [← h]; show T.no x (T.test x v • x) = 0
      rw [map_smul, T.no_same hx, smul_zero]
  forms b hb := by
    refine ⟨⟨fun h v => LinearMap.congr_fun (T.forms hx (b := b.toLinearMap) hb ?_) v, fun h v => ?_⟩, ⟨fun h v => ?_, fun h v => ?_⟩⟩
    · have := h x
      change b (T.test x x • x) = 0 at this
      rwa [T.sure x hx, one_smul] at this
    · show b (T.test x v • x) = 0
      rw [map_smul, ← h x, T.no_same hx, map_zero, smul_zero]
    · show b (T.test x v • x) = b v
      have := T.multiple hx (b := b.toLinearMap) hb h v
      change b v = b x * T.test x v at this
      rw [map_smul, this, smul_eq_mul, mul_comm]
    · have h1 := h (T.no x v)
      change b (T.test x (T.no x v) • x) = _ at h1
      rw [← h1, show T.test x (T.no x v) = 0 from LinearMap.congr_fun (T.test_no hx) v, zero_smul, map_zero]

theorem range_ray {x : W} (hx : x ∈ M.pure) : (T.test x).toLinearMap.smulRight x '' M.cone = {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • x} := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨T.test x w, T.test_nonneg hx hw, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r • x, M.smul_mem hr (pure_cone hx), ?_⟩
    show T.test x (r • x) • x = r • x
    rw [map_smul, T.sure x hx, smul_eq_mul, mul_one]

/-- **There is no other pair.** -/
theorem unique {x : W} (hx : x ∈ M.pure) {P Q : W →ₗ[ℝ] W} (C : M.IsComplementary P Q) (hr : P '' M.cone = {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • x}) :
    (∀ w, P w = T.test x w • x) ∧ Q = T.no x := by
  classical
  have test : ∀ v, M.e (P v) = T.test x v := by
    have : M.e.toLinearMap ∘ₗ P = (T.test x).toLinearMap := ext_cone' (M := M) fun v hv =>
      le_antisymm (C.least hx hr (T.effect x hx) (T.sure x hx) hv)
        (T.least x hx (LinearMap.toContinuousLinearMap (M.e.toLinearMap ∘ₗ P)) (effect_of_form fun v hv => ⟨e_nonneg (C.left.pos v hv), C.left.le v hv⟩)
          (by show M.e (P x) = 1; rw [C.self hr, pure_e hx]) v hv)
    exact fun v => LinearMap.congr_fun this v
  refine ⟨fun w => by rw [IsComplementary.ray hx hr w, test], ext_cone' (M := M) fun v hv => ?_⟩
  -- every form has the same value
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun h => ?_)
  rw [map_sub, sub_eq_zero]
  have k1 : (h ∘ₗ T.no x) ∘ₗ T.no x = h ∘ₗ T.no x := by rw [LinearMap.comp_assoc, T.no_twice hx]
  obtain ⟨t, c, sub, ht, hc, e⟩ := greedy (T := T) (Module.finrank ℝ W) {x} (h ∘ₗ T.no x) ⟨by simpa using hx, by simp +contextual⟩
    (by simpa using k1) (by simp)
  have xt : x ∈ t := sub (Finset.mem_singleton_self x)
  have k2 : (h ∘ₗ T.no x) (Q v) = (h ∘ₗ T.no x) v := by
    rw [e, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [LinearMap.smul_apply, LinearMap.smul_apply]
    by_cases yx : y = x
    · rw [yx, hc x (Finset.mem_singleton_self x), zero_smul, zero_smul]
    · congr 1
      exact C.keeps hx hr (T.test y) (fun v hv => T.test_nonneg (ht.1 y hy) hv) (ht.2 y hy x xt yx) v
  have k3 : T.no x (Q v) = Q v := T.no_fix hx (C.right.pos v hv) (by rw [← test, C.left_right, map_zero])
  rw [LinearMap.comp_apply, LinearMap.comp_apply, k3] at k2
  exact k2

end Tests

/-- **Tests are the same as complementary filters.** -/
theorem tests_iff_filters : ((∀ x ∈ M.pure, ∃ P Q : W →ₗ[ℝ] W, M.IsComplementary P Q ∧ P '' M.cone = {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • x}) ↔ Nonempty M.Tests) ∧
    ∀ T : M.Tests, ∀ x ∈ M.pure, ∀ P Q : W →ₗ[ℝ] W,
      (M.IsComplementary P Q ∧ P '' M.cone = {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • x}) ↔ (∀ w, P w = T.test x w • x) ∧ Q = T.no x := by
  refine ⟨⟨exists_tests, fun ⟨T⟩ x hx => ⟨_, _, T.complementary hx, T.range_ray hx⟩⟩, fun T x hx P Q => ⟨fun h => T.unique hx h.1 h.2, ?_⟩⟩
  rintro ⟨h1, rfl⟩
  obtain rfl : P = (T.test x).toLinearMap.smulRight x := LinearMap.ext h1
  exact ⟨T.complementary hx, T.range_ray hx⟩

end ChainLaw.StateSpace
