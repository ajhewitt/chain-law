import Shared.Grade.Midpoint

/-!
# The completion has unique midpoints

Continuation of `Midpoint`: the interpolation maps extend to the completion, and there they converge to
a midpoint map `M`, whose partial maps multiply all distances by `1/2` and are onto.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology UniformSpace

namespace ChainLaw

/-- **A midpoint map** in the only possible way, that halves all distances in each variable and is onto
    in the second -/
structure Flat (Z : Type*) [MetricSpace Z] where
  M : Z → Z → Z
  left : ∀ u u' v, dist (M u v) (M u' v) = dist u u' / 2
  right : ∀ u v v', dist (M u v) (M u v') = dist v v' / 2
  same : ∀ u, M u u = u
  uniq : ∀ {x y m}, dist x m = dist x y / 2 → dist m y = dist x y / 2 → m = M x y
  sur : ∀ u z, ∃ v, M u v = z

section extend

variable {Y : Type*} [MetricSpace Y]

theorem Ptolemy.completion (pt : Ptolemy Y) : Ptolemy (Completion Y) := by
  intro x y z w
  refine Completion.induction_on₂ x y ?_ fun a b => ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  refine Completion.induction_on₂ z w ?_ fun c d => ?_
  · exact isClosed_le (by fun_prop) (by fun_prop)
  simp only [Completion.dist_eq]
  exact pt a b c d

theorem Interp.uc {R S : ℝ} (T : Interp Y R S) : UniformContinuous₂ T.f := by
  refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
  have R0 := T.R0
  have S0 := T.S0
  refine ⟨ε / (R + S + 1), by positivity, fun {a b} h => ?_⟩
  have h1 : dist a.1 b.1 < ε / (R + S + 1) := (le_max_left _ _).trans_lt h
  have h2 : dist a.2 b.2 < ε / (R + S + 1) := (le_max_right _ _).trans_lt h
  have h3 := T.two a.1 a.2 b.1 b.2
  have h4 : R * dist a.1 b.1 ≤ R * (ε / (R + S + 1)) := mul_le_mul_of_nonneg_left h1.le R0
  have h5 : S * dist a.2 b.2 ≤ S * (ε / (R + S + 1)) := mul_le_mul_of_nonneg_left h2.le S0.le
  have h6 : R * (ε / (R + S + 1)) + S * (ε / (R + S + 1)) < ε := by
    rw [← add_mul, ← mul_div_assoc, div_lt_iff₀ (by positivity)]; nlinarith
  exact (h3.trans (add_le_add h4 h5)).trans_lt h6

/-- the extension of an interpolation map to the completion -/
def Interp.extend {R S : ℝ} (T : Interp Y R S) : Interp (Completion Y) R S :=
  have cc : ∀ a b : Y, Completion.map₂ T.f (a : Completion Y) b = (T.f a b : Completion Y) :=
    fun a b => Completion.map₂_coe_coe a b T.f T.uc
  have uc : UniformContinuous₂ (Completion.map₂ T.f) := Completion.uniformContinuous_map₂ T.f
  have co : Continuous fun p : Completion Y × Completion Y => Completion.map₂ T.f p.1 p.2 :=
    uc.continuous
  have left : ∀ u u' v, dist (Completion.map₂ T.f u v) (Completion.map₂ T.f u' v) = R * dist u u' := by
    intro u u' v
    refine Completion.induction_on₃ u u' v ?_ fun a b c => ?_
    · refine isClosed_eq ?_ (by fun_prop)
      exact Continuous.dist (co.comp (by fun_prop : Continuous fun p : Completion Y × Completion Y ×
        Completion Y => (p.1, p.2.2))) (co.comp (by fun_prop : Continuous fun p : Completion Y ×
        Completion Y × Completion Y => (p.2.1, p.2.2)))
    · rw [cc, cc, Completion.dist_eq, Completion.dist_eq, T.left]
  have right : ∀ u v v', dist (Completion.map₂ T.f u v) (Completion.map₂ T.f u v') = S * dist v v' := by
    intro u v v'
    refine Completion.induction_on₃ u v v' ?_ fun a b c => ?_
    · refine isClosed_eq ?_ (by fun_prop)
      exact Continuous.dist (co.comp (by fun_prop : Continuous fun p : Completion Y × Completion Y ×
        Completion Y => (p.1, p.2.1))) (co.comp (by fun_prop : Continuous fun p : Completion Y ×
        Completion Y × Completion Y => (p.1, p.2.2)))
    · rw [cc, cc, Completion.dist_eq, Completion.dist_eq, T.right]
  { f := Completion.map₂ T.f
    R0 := T.R0
    S0 := T.S0
    same := fun u => by
      refine Completion.induction_on u ?_ fun a => ?_
      · exact isClosed_eq (co.comp (by fun_prop : Continuous fun u : Completion Y => (u, u)))
          continuous_id
      · rw [cc, T.same]
    left := left
    right := right
    sur := fun u z => by
      -- the range is closed and dense
      have S0 := T.S0
      have cl : IsClosed (Set.range (Completion.map₂ T.f u)) := by
        refine AntilipschitzWith.isClosed_range (K := (S⁻¹).toNNReal) ?_
          (UniformContinuous.comp (g := Function.uncurry (Completion.map₂ T.f)) uc
            (uniformContinuous_const.prodMk uniformContinuous_id))
        refine AntilipschitzWith.of_le_mul_dist fun v v' => ?_
        rw [right, Real.coe_toNNReal _ (inv_pos.2 S0).le, inv_mul_cancel_left₀ S0.ne']
      have : z ∈ closure (Set.range (Completion.map₂ T.f u)) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        have R0 := T.R0
        obtain ⟨_, hu, ⟨u', rfl⟩⟩ := Metric.dense_iff.1 (Completion.denseRange_coe (α := Y)) u
          (ε / (2 * (R + 1))) (by positivity)
        obtain ⟨_, hz, ⟨z', rfl⟩⟩ := Metric.dense_iff.1 (Completion.denseRange_coe (α := Y)) z
          (ε / 2) (by positivity)
        obtain ⟨v, hv⟩ := T.sur u' z'
        refine ⟨_, ⟨(v : Completion Y), rfl⟩, ?_⟩
        rw [Metric.mem_ball] at hu hz
        have h1 : dist z (Completion.map₂ T.f u v) ≤ dist z z' + R * dist (u' : Completion Y) u := by
          have := dist_triangle z (z' : Completion Y) (Completion.map₂ T.f u v)
          have e : (z' : Completion Y) = Completion.map₂ T.f u' v := by rw [cc, hv]
          have h2 : dist (z' : Completion Y) (Completion.map₂ T.f u v) = R * dist (u' : Completion Y) u := by
            conv_lhs => rw [e]
            exact left _ _ _
          rwa [h2] at this
        have h3 : R * dist (u' : Completion Y) u ≤ R * (ε / (2 * (R + 1))) :=
          mul_le_mul_of_nonneg_left hu.le R0
        have h4 : R * (ε / (2 * (R + 1))) ≤ ε / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        rw [dist_comm z z'] at h1
        linarith
      rwa [cl.closure_eq] at this }

theorem HasInterp.completion (int : HasInterp Y) : HasInterp (Completion Y) := by
  intro n κ hn h0 h1
  obtain ⟨R, S, ⟨T⟩, h2, h3⟩ := int n κ hn h0 h1
  exact ⟨R, S, ⟨T.extend⟩, h2, h3⟩

end extend

section complete

variable {Z : Type*} [MetricSpace Z] [CompleteSpace Z]

/-- **In a complete space the interpolation maps converge to a midpoint map.** -/
theorem exists_flat (pt : Ptolemy Z) (int : HasInterp Z) : Nonempty (Flat Z) := by
  -- a sequence of maps with factors that tend to `1/2`
  have ex : ∀ n : ℕ, ∃ R S, Nonempty (Interp Z R S) ∧ S ≤ 1 / 2 + 1 / ((n : ℝ) + 32) ^ 2 ∧
      R ≤ 1 / 2 + 1 / ((n : ℝ) + 32) ^ 2 := by
    intro n
    set e : ℝ := 1 / ((n : ℝ) + 32) ^ 2
    have e0 : 0 < e := by positivity
    obtain ⟨R, S, T, hS, hR⟩ := int 2 (2 / (1 + 2 * e)) le_rfl (by positivity) (by
      rw [div_lt_iff₀ (by positivity)]; push_cast; linarith)
    rw [div_mul_eq_mul_div, div_le_one (by positivity)] at hS
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hR
    push_cast at hR
    exact ⟨R, S, T, by linarith, by linarith⟩
  choose R S T hS hR using ex
  have T : ∀ n, Interp Z (R n) (S n) := fun n => (T n).some
  let I : ℕ → Z → Z → Z := fun n => (T n).f
  have en : ∀ {N n : ℕ}, 32 ≤ N → N ≤ n → 1 / ((n : ℝ) + 32) ^ 2 ≤ 1 / (N : ℝ) ^ 2 := by
    intro N n hN h
    have h1 : (N : ℝ) ≤ n + 32 := by have : (N : ℝ) ≤ n := by exact_mod_cast h
                                     linarith
    have h0 : (0 : ℝ) < N := by have : (32 : ℝ) ≤ N := by exact_mod_cast hN
                                linarith
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ h0.le h1 2)
  -- they are almost midpoints
  have near : ∀ {N n : ℕ}, 32 ≤ N → N ≤ n → ∀ u v, dist u (I n u v) ≤
      dist u v / 2 * (1 + 2 / (N : ℝ) ^ 2) ∧ dist (I n u v) v ≤ dist u v / 2 * (1 + 2 / (N : ℝ) ^ 2) := by
    intro N n hN h u v
    have h1 := en hN h
    have e : dist u v / 2 * (1 + 2 / (N : ℝ) ^ 2) = (1 / 2 + 1 / (N : ℝ) ^ 2) * dist u v := by ring
    rw [e, dist_comm u (I n u v), show dist (I n u v) u = S n * dist u v from (T n).dist_left u v,
      show dist (I n u v) v = R n * dist u v from (T n).dist_right u v]
    exact ⟨mul_le_mul_of_nonneg_right (by linarith [hS n]) dist_nonneg,
      mul_le_mul_of_nonneg_right (by linarith [hR n]) dist_nonneg⟩
  have uniq : ∀ {N : ℕ}, 32 ≤ N → ∀ {u v x y : Z}, dist u x ≤ dist u v / 2 * (1 + 2 / (N : ℝ) ^ 2) →
      dist x v ≤ dist u v / 2 * (1 + 2 / (N : ℝ) ^ 2) → dist u y ≤ dist u v / 2 * (1 + 2 / (N : ℝ) ^ 2) →
      dist y v ≤ dist u v / 2 * (1 + 2 / (N : ℝ) ^ 2) → dist x y ^ 2 * N ≤ 51 * dist u v ^ 2 := by
    intro N hN u v x y h1 h2 h3 h4
    by_cases uv : u = v
    · subst uv
      rw [dist_self, zero_div, zero_mul] at h1 h3
      have e1 := dist_le_zero.1 h1
      have e2 := dist_le_zero.1 h3
      rw [← e1, ← e2, dist_self]; simp
    · have := almost_unique pt int hN (s := dist u v / 2) (half_pos (dist_pos.2 uv)) (by ring) h1 h2 h3 h4
      linarith [this]
  -- small squares give small distances
  have small : ∀ {a C : ℝ}, 0 ≤ C → ∀ ε > 0, ∃ N : ℕ, 32 ≤ N ∧ ∀ d : ℝ, 0 ≤ d →
      d ^ 2 * N ≤ C → d < ε := by
    intro _ C hC ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (C / ε ^ 2)
    refine ⟨N + 32, by omega, fun d d0 h => ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hN
    push_cast at h
    by_contra k
    push Not at k
    have h1 : ε ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ hε.le k 2
    have h2 : (N : ℝ) * ε ^ 2 ≤ N * d ^ 2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
    nlinarith [sq_nonneg d]
  have cauchy : ∀ u v, CauchySeq fun n => I n u v := by
    intro u v
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN, h⟩ := small (a := 0) (C := 51 * dist u v ^ 2) (by positivity) ε hε
    refine ⟨N, fun n hn => h _ dist_nonneg ?_⟩
    exact uniq hN (near hN hn u v).1 (near hN hn u v).2 (near hN le_rfl u v).1 (near hN le_rfl u v).2
  choose M hM using fun u v => cauchySeq_tendsto_of_complete (cauchy u v)
  have lim0 : Tendsto (fun n : ℕ => 1 / 2 + 1 / ((n : ℝ) + 32) ^ 2) atTop (𝓝 (1 / 2)) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 32) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 := (tendsto_pow_atTop two_ne_zero).comp h1
    have h3 := (tendsto_inv_atTop_zero.comp h2).const_add (1 / 2 : ℝ)
    simpa [Function.comp_def, one_div] using h3
  have lim1 : Tendsto (fun n : ℕ => 1 / 2 - 1 / ((n : ℝ) + 32) ^ 2) atTop (𝓝 (1 / 2)) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub lim0
    have e : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [e] at this
    refine this.congr fun n => ?_
    ring
  have facR : ∀ {u v : Z}, u ≠ v → Tendsto R atTop (𝓝 (1 / 2)) ∧ Tendsto S atTop (𝓝 (1 / 2)) := by
    intro u v uv
    have h1 : ∀ n, 1 ≤ R n + S n := fun n => (T n).one_le (dist_pos.2 uv)
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le lim1 lim0 (fun n => by
      show 1 / 2 - _ ≤ R n; linarith [h1 n, hS n]) hR,
      tendsto_of_tendsto_of_tendsto_of_le_of_le lim1 lim0 (fun n => by
      show 1 / 2 - _ ≤ S n; linarith [h1 n, hR n]) hS⟩
  have left : ∀ u u' v, dist (M u v) (M u' v) = dist u u' / 2 := by
    intro u u' v
    by_cases h : u = u'
    · rw [h, dist_self, dist_self, zero_div]
    refine tendsto_nhds_unique ((hM u v).dist (hM u' v)) ?_
    have := (facR h).1.mul_const (dist u u')
    rw [show 1 / 2 * dist u u' = dist u u' / 2 by ring] at this
    refine this.congr fun n => ?_
    exact ((T n).left u u' v).symm
  have right : ∀ u v v', dist (M u v) (M u v') = dist v v' / 2 := by
    intro u v v'
    by_cases h : v = v'
    · rw [h, dist_self, dist_self, zero_div]
    refine tendsto_nhds_unique ((hM u v).dist (hM u v')) ?_
    have := (facR h).2.mul_const (dist v v')
    rw [show 1 / 2 * dist v v' = dist v v' / 2 by ring] at this
    refine this.congr fun n => ?_
    exact ((T n).right u v v').symm
  have same : ∀ u, M u u = u := fun u => by
    refine tendsto_nhds_unique (hM u u) ?_
    refine tendsto_const_nhds.congr fun n => ?_
    exact ((T n).same u).symm
  refine ⟨⟨M, left, right, same, fun {x y m} h1 h2 => ?_, fun u z => ?_⟩⟩
  · -- a midpoint is the limit
    refine tendsto_nhds_unique ?_ (hM x y)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN, h⟩ := small (a := 0) (C := 51 * dist x y ^ 2) (by positivity) ε hε
    refine ⟨N, fun n hn => h _ dist_nonneg ?_⟩
    have le : dist x y / 2 ≤ dist x y / 2 * (1 + 2 / (N : ℝ) ^ 2) := by
      have : 0 ≤ dist x y / 2 * (2 / (N : ℝ) ^ 2) := by positivity
      linarith
    exact uniq hN (near hN hn x y).1 (near hN hn x y).2 (h1.le.trans le) (h2.le.trans le)
  · -- onto
    by_cases uz : u = z
    · exact ⟨u, by rw [same, uz]⟩
    choose v hv using fun n => (T n).sur u z
    have fac := (facR uz).2
    -- the points stay in a bounded set
    have dv : ∀ n, S n * dist u (v n) = dist u z := fun n => by
      have := (T n).dist_left u (v n)
      rw [hv n] at this; rw [← this, dist_comm]
    have Sn : ∀ n, 1 / 4 ≤ S n := fun n => by
      have h1 : 1 ≤ R n + S n := (T n).one_le (dist_pos.2 uz)
      have h2 : 1 / ((n : ℝ) + 32) ^ 2 ≤ 1 / 4 := by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        nlinarith
      linarith [hR n]
    have bd : ∀ n, dist u (v n) ≤ 4 * dist u z := fun n => by
      have := mul_le_mul_of_nonneg_right (Sn n) (dist_nonneg (x := u) (y := v n))
      rw [dv n] at this; linarith
    have cv : CauchySeq v := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN, h⟩ := small (a := 0) (C := 51 * (4 * dist u z) ^ 2) (by positivity) (ε / 4)
        (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      have h1 := uniq hN (near hN hn u (v N)).1 (near hN hn u (v N)).2 (near hN le_rfl u (v N)).1
        (near hN le_rfl u (v N)).2
      have h2 : dist u (v N) ^ 2 ≤ (4 * dist u z) ^ 2 := pow_le_pow_left₀ dist_nonneg (bd N) 2
      have h3 := h _ dist_nonneg (h1.trans (by linarith))
      have e : I N u (v N) = I n u (v n) := (hv N).trans (hv n).symm
      rw [e, dist_comm, show dist (I n u (v n)) (I n u (v N)) = S n * dist (v n) (v N) from
        (T n).right _ _ _] at h3
      have := mul_le_mul_of_nonneg_right (Sn n) (dist_nonneg (x := v n) (y := v N))
      linarith
    obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete cv
    refine ⟨w, ?_⟩
    -- `I n u w` is near to `z`
    refine tendsto_nhds_unique (hM u w) ?_
    rw [tendsto_iff_dist_tendsto_zero]
    have := fac.mul (tendsto_iff_dist_tendsto_zero.1 hw)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    show S n * dist (v n) w = dist (I n u w) z
    rw [← hv n, dist_comm (v n) w]
    exact ((T n).right u w (v n)).symm

end complete

end ChainLaw
