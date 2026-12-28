import Geometry.Proofs.States.ToPostulate

/-!
# With two exclusive states only, a ball

If two pure states exclude each other, and no three do, then the states with symmetric tests are the points of a ball in a
Euclidean space.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.StateSpace.Tests

universe w

open EuclideanJordan

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {M : StateSpace W} {T : M.Tests}

theorem ball (hS : T.Symmetric) (h2 : ∃ x ∈ M.pure, ∃ y ∈ M.pure, T.test x y = 0)
    (h3 : ¬ ∃ x ∈ M.pure, ∃ y ∈ M.pure, ∃ z ∈ M.pure, T.test x y = 0 ∧ T.test x z = 0 ∧ T.test y z = 0) :
    ∃ (V : Type w) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (φ : W ≃ₗ[ℝ] V) (c : W), c ∈ M.states ∧
      ∀ w, M.e w = 1 → (w ∈ M.states ↔ ‖φ (w - c)‖ ≤ 1) := by
  classical
  obtain ⟨V, _, _, _, J, φ, A, hA, hp, link⟩ := exists_postulate hS
  -- the pure state of a point, and its test
  let s : Point J.Idem → W := fun p => φ.symm p.1.1
  have φs : ∀ p, φ (s p) = p.1.1 := fun p => φ.apply_symm_apply _
  have sp : ∀ p, s p ∈ M.pure := fun p => (hp _).2 (by rw [φs]; exact Idem.point_minimal p)
  have test : ∀ p w, T.test (s p) w = ⟪φ w, p.1.1⟫_ℝ := fun p w => by
    obtain ⟨q, hq, -, h, -⟩ := link _ (sp p)
    rw [← h, hA.eff]
    show ⟪φ w, q.1.1⟫_ℝ = _
    rw [hq, φs]
  have e1 : ∀ w, M.e w = ⟪φ w, J.one⟫_ℝ := fun w => by
    rw [← A.eff_top, hA.eff]; rfl
  have tr : ∀ p : Point J.Idem, ⟪p.1.1, J.one⟫_ℝ = 1 := Idem.point_trace
  -- the unit has the square length two
  have two : 2 ≤ ⟪J.one, J.one⟫_ℝ := by
    obtain ⟨x, hx, y, hy, xy⟩ := h2
    obtain ⟨p, hp', -⟩ := link x hx
    obtain ⟨q, hq', -⟩ := link y hy
    have xp : s p = x := φ.injective (by rw [φs, hp'])
    have yq : s q = y := φ.injective (by rw [φs, hq'])
    have pq : ⟪q.1.1, p.1.1⟫_ℝ = 0 := by rw [← xp, ← yq, test, φs] at xy; exact xy
    have pq' : ⟪p.1.1, q.1.1⟫_ℝ = 0 := by rw [real_inner_comm]; exact pq
    have h := real_inner_self_nonneg (x := J.one - (p.1.1 + q.1.1))
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, tr, pq, pq', Idem.point_self,
      real_inner_comm p.1.1 J.one, real_inner_comm q.1.1 J.one] at h
    linarith
  -- every vector is a combination of two points that add to the unit
  have dec : ∀ v : V, ∃ p q : Point J.Idem, ⟪p.1.1, q.1.1⟫_ℝ = 0 ∧ p.1.1 + q.1.1 = J.one ∧
      ⟪v, p.1.1⟫_ℝ • p.1.1 + ⟪v, q.1.1⟫_ℝ • q.1.1 = v := by
    intro v
    obtain ⟨t, o, one, sum⟩ := Idem.exists_frame (J := J) v
    have orth : ∀ p ∈ t, ∀ q ∈ t, p ≠ q → ⟪p.1.1, q.1.1⟫_ℝ = 0 := fun p hp q hq pq => by
      rw [inner_one, o p hp q hq pq, inner_zero_left]
    have card : ⟪J.one, J.one⟫_ℝ = t.card := by
      conv_lhs => rw [← one, sum_inner]
      rw [Finset.sum_congr rfl fun p _ => show ⟪p.1.1, ∑ x ∈ t, x.1.1⟫_ℝ = 1 by rw [one, tr]]
      simp
    have le : t.card ≤ 2 := by
      by_contra k
      obtain ⟨p, hp, q, hq, r, hr, pq, pr, qr⟩ := Finset.two_lt_card.1 (not_le.1 k)
      exact h3 ⟨s p, sp p, s q, sp q, s r, sp r, by rw [test, φs]; exact orth q hq p hp pq.symm,
        by rw [test, φs]; exact orth r hr p hp pr.symm, by rw [test, φs]; exact orth r hr q hq qr.symm⟩
    have eq : t.card = 2 := le_antisymm le (by rw [card] at two; exact_mod_cast two)
    obtain ⟨p, q, pq, rfl⟩ := Finset.card_eq_two.1 eq
    refine ⟨p, q, orth p (by simp) q (by simp) pq, ?_, ?_⟩
    · rw [← one, Finset.sum_pair pq]
    · rw [Finset.sum_pair pq] at sum; exact sum
  let ψ : W ≃ₗ[ℝ] V := φ.trans (LinearEquiv.smulOfNeZero ℝ V (√2) (by positivity))
  have ψa : ∀ w, ψ w = √2 • φ w := fun _ => rfl
  -- the square of the distance from the centre
  have dist : ∀ (c : W), φ c = (1 / 2 : ℝ) • J.one → ∀ (w : W) (p q : Point J.Idem), ⟪p.1.1, q.1.1⟫_ℝ = 0 → p.1.1 + q.1.1 = J.one →
      ∀ a b : ℝ, a • p.1.1 + b • q.1.1 = φ w → ‖ψ (w - c)‖ ^ 2 = 2 * ((a - 1 / 2) ^ 2 + (b - 1 / 2) ^ 2) := by
    intro c hc w p q pq one a b hw
    have e : φ (w - c) = (a - 1 / 2) • p.1.1 + (b - 1 / 2) • q.1.1 := by
      rw [map_sub, hc, ← one, ← hw]; module
    have qp : ⟪q.1.1, p.1.1⟫_ℝ = 0 := by rw [real_inner_comm]; exact pq
    rw [ψa, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num), e, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, pq, qp, Idem.point_self]
    ring
  let c : W := φ.symm ((1 / 2 : ℝ) • J.one)
  have hc : φ c = (1 / 2 : ℝ) • J.one := φ.apply_symm_apply _
  have cone : ∀ (w : W) (p q : Point J.Idem) (a b : ℝ), 0 ≤ a → 0 ≤ b → a • p.1.1 + b • q.1.1 = φ w → w ∈ M.cone := by
    intro w p q a b ha hb hw
    have : w = a • s p + b • s q := φ.injective (by rw [map_add, map_smul, map_smul, φs, φs, hw])
    rw [this]
    exact M.add_mem (M.smul_mem ha (pure_cone (sp p))) (M.smul_mem hb (pure_cone (sp q)))
  have hc1 : M.e c = 1 := by
    obtain ⟨p, q, pq, one, -⟩ := dec J.one
    rw [e1, hc, real_inner_smul_left, ← one]
    have qp : ⟪q.1.1, p.1.1⟫_ℝ = 0 := by rw [real_inner_comm]; exact pq
    simp only [inner_add_left, inner_add_right, pq, qp, Idem.point_self]
    norm_num
  refine ⟨V, _, _, ψ, c, ⟨?_, hc1⟩, fun w hw => ?_⟩
  · obtain ⟨p, q, -, one, -⟩ := dec J.one
    exact cone c p q (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by rw [hc, ← one]; module)
  obtain ⟨p, q, pq, one, sum⟩ := dec (φ w)
  have ab : ⟪φ w, p.1.1⟫_ℝ + ⟪φ w, q.1.1⟫_ℝ = 1 := by rw [← inner_add_right, one, ← e1, hw]
  have d := dist c hc w p q pq one _ _ sum
  set a := ⟪φ w, p.1.1⟫_ℝ with ha
  set b := ⟪φ w, q.1.1⟫_ℝ with hb
  have b1 : b = 1 - a := by linarith
  constructor
  · intro h
    have a0 : 0 ≤ a := by rw [ha, ← test]; exact T.test_nonneg (sp p) h.1
    have b0 : 0 ≤ b := by rw [hb, ← test]; exact T.test_nonneg (sp q) h.1
    have : ‖ψ (w - c)‖ ^ 2 ≤ 1 := by rw [d, b1]; nlinarith
    exact (sq_le_one_iff₀ (norm_nonneg _)).1 this
  · intro h
    have h' : ‖ψ (w - c)‖ ^ 2 ≤ 1 := (sq_le_one_iff₀ (norm_nonneg _)).2 h
    rw [d, b1] at h'
    have a0 : 0 ≤ a := by nlinarith
    have b0 : 0 ≤ b := by rw [b1]; nlinarith
    exact ⟨cone w p q a b a0 b0 sum, hw⟩

end ChainLaw.StateSpace.Tests
