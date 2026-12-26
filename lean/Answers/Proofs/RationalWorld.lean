import Mathlib.Topology.Instances.RatLemmas
import Answers.Proofs.SecondPremise
import Answers.Words.AllProjections
import Answers.Words.Notions

/-!
# A world with rational probabilities

`Answers.rational_numbers`.  On `ℂ³` the answers are the projections whose matrices have
entries in `ℚ(i)`.  There are countably many of them, all probabilities are rational, and (1) and (2)
hold.  So the states need not be all rays.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ComplexConjugate

namespace ChainLaw.Rational

/-- The space `ℂ³`. -/
abbrev H3 : Type := EuclideanSpace ℂ (Fin 3)

/-- The numbers `a + b i` with rational `a` and `b`. -/
def G (z : ℂ) : Prop := ∃ a b : ℚ, z = a + b * Complex.I

theorem G.add {z w : ℂ} (hz : G z) (hw : G w) : G (z + w) := by
  obtain ⟨a, b, rfl⟩ := hz; obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a + c, b + d, by push_cast; ring⟩

theorem G.mul {z w : ℂ} (hz : G z) (hw : G w) : G (z * w) := by
  obtain ⟨a, b, rfl⟩ := hz; obtain ⟨c, d, rfl⟩ := hw
  refine ⟨a * c - b * d, a * d + b * c, ?_⟩
  push_cast
  linear_combination (b * d : ℂ) * Complex.I_mul_I

theorem G.conj {z : ℂ} (hz : G z) : G (conj z) := by
  obtain ⟨a, b, rfl⟩ := hz
  refine ⟨a, -b, ?_⟩
  simp

theorem G.rat (q : ℚ) : G (q : ℂ) := ⟨q, 0, by simp⟩

theorem G.sub {z w : ℂ} (hz : G z) (hw : G w) : G (z - w) := by
  have := hz.add ((G.rat (-1)).mul hw)
  have e : z + ((-1 : ℚ) : ℂ) * w = z - w := by push_cast; ring
  rwa [e] at this

/-- Vectors with entries in `ℚ(i)`. -/
def GV (v : H3) : Prop := ∀ i, G (v i)

theorem GV.inner {u v : H3} (hu : GV u) (hv : GV v) : G ⟪u, v⟫_ℂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  exact (((hv 0).mul (hu 0).conj).add ((hv 1).mul (hu 1).conj)).add ((hv 2).mul (hu 2).conj)

theorem GV.smul {z : ℂ} {v : H3} (hz : G z) (hv : GV v) : GV (z • v) := fun i => hz.mul (hv i)

theorem GV.sub {u v : H3} (hu : GV u) (hv : GV v) : GV (u - v) := fun i => (hu i).sub (hv i)

/-- The squared length of such a vector is rational. -/
theorem GV.sq {v : H3} (hv : GV v) : ∃ q : ℚ, ‖v‖ ^ 2 = q := by
  obtain ⟨a, b, h⟩ := hv.inner hv
  rw [inner_self_eq_norm_sq_to_K] at h
  refine ⟨a, ?_⟩
  have h' := congrArg Complex.re h
  have e : ((‖v‖ : ℂ) ^ 2).re = ‖v‖ ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have e2 : ((a : ℂ) + b * Complex.I).re = a := by simp
  rw [← e, ← e2]; exact h'

/-- The projections that take these vectors to such vectors. -/
def S : Set (Proj ℂ H3) := {P | ∀ v, GV v → GV (P.1 v)}

/-- The projection on the ray of such a vector is one of them. -/
theorem ray_mem {u : H3} (hu : GV u) (h0 : u ≠ 0) : onRay (𝕜 := ℂ) u ∈ S := by
  intro v hv
  obtain ⟨q, hq⟩ := hu.sq
  have : (onRay (𝕜 := ℂ) u).1 v = (((q⁻¹ : ℚ) : ℂ) * ⟪u, v⟫_ℂ) • u := by
    show (Submodule.span ℂ {u}).starProjection v = _
    rw [Submodule.starProjection_singleton, div_eq_inv_mul]
    congr 2
    have e : ((‖u‖ ^ 2 : ℝ) : ℂ) = (q : ℂ) := by rw [hq]; norm_cast
    rw [show ((‖u‖ ^ 2 : ℝ) : ℂ) = ((‖u‖ : ℂ) ^ 2) by push_cast; rfl] at e
    push_cast
    rw [← e]; rfl
  rw [this]
  exact GV.smul ((G.rat _).mul (hu.inner hv)) hu

/-- The vector `(1, 0, 0)`. -/
def e : H3 := EuclideanSpace.single 0 1

theorem e_norm : ‖e‖ = 1 := by
  show ‖EuclideanSpace.single 0 (1 : ℂ)‖ = 1
  rw [PiLp.norm_single]; simp

theorem single_mem (j : Fin 3) : GV (EuclideanSpace.single j (1 : ℂ)) := by
  intro i
  by_cases h : i = j
  · subst h; simpa using G.rat 1
  · have : (EuclideanSpace.single j (1 : ℂ) : H3) i = 0 := by simp [h]
    rw [this]; simpa using G.rat 0

/-- The world of these projections. -/
def world : World S := (allProj (𝕜 := ℂ) e e_norm).restrict S fun P hP v hv => hv.sub (hP v hv)

theorem apply_val (w : List S) (v : H3) : World.apply (fun Q : S => Q.1.1) w v =
    World.apply (fun Q : Proj ℂ H3 => Q.1) (w.map Subtype.val) v := by
  induction w generalizing v with
  | nil => rfl
  | cons Q w ih => exact ih _

theorem apply_mem (w : List S) {v : H3} (hv : GV v) : GV (World.apply (fun Q : S => Q.1.1) w v) := by
  induction w generalizing v with
  | nil => exact hv
  | cons Q w ih => exact ih (Q.2 v hv)

/-- The rational vectors that are not orthogonal to `e` are dense. -/
theorem dense : Dense {v : H3 | GV v ∧ v 0 ≠ 0} := by
  rw [Metric.dense_iff]
  intro v ε hε
  have δ : 0 < ε / 4 := by linarith
  -- one number
  have near : ∀ (z : ℂ), ∃ w, G w ∧ ‖z - w‖ < ε / 4 := by
    intro z
    obtain ⟨a, ha⟩ := Rat.denseRange_cast.exists_dist_lt z.re (half_pos δ)
    obtain ⟨b, hb⟩ := Rat.denseRange_cast.exists_dist_lt z.im (half_pos δ)
    refine ⟨a + b * Complex.I, ⟨a, b, rfl⟩, ?_⟩
    rw [Real.dist_eq] at ha hb
    refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
    have e1 : (z - (a + b * Complex.I)).re = z.re - a := by simp
    have e2 : (z - (a + b * Complex.I)).im = z.im - b := by simp
    rw [e1, e2]; linarith
  have near0 : ∀ (z : ℂ), ∃ w, G w ∧ w ≠ 0 ∧ ‖z - w‖ < ε / 2 := by
    intro z
    obtain ⟨w, w1, w2⟩ := near z
    by_cases h : w = 0
    · obtain ⟨q, q1, q2⟩ := exists_rat_btwn δ
      have q0 : (0 : ℝ) < q := q1
      refine ⟨q, G.rat q, by exact_mod_cast q0.ne', ?_⟩
      calc ‖z - q‖ ≤ ‖z - w‖ + ‖w - q‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε / 2 := by
          have : ‖w - q‖ = q := by
            rw [h, zero_sub, norm_neg]
            have : ((q : ℚ) : ℂ) = ((q : ℝ) : ℂ) := by push_cast; rfl
            rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos q0]
          rw [this]; linarith
    · exact ⟨w, w1, h, by linarith⟩
  obtain ⟨a, a1, a2, a3⟩ := near0 (v 0)
  obtain ⟨b, b1, b2⟩ := near (v 1)
  obtain ⟨c, c1, c2⟩ := near (v 2)
  refine ⟨!₂[a, b, c], ?_, fun i => ?_, a2⟩
  · rw [Metric.mem_ball, dist_comm, dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three,
      Real.sqrt_lt' hε]
    show ‖v 0 - a‖ ^ 2 + ‖v 1 - b‖ ^ 2 + ‖v 2 - c‖ ^ 2 < ε ^ 2
    have s1 : ‖v 0 - a‖ ^ 2 < (ε / 2) ^ 2 := pow_lt_pow_left₀ a3 (norm_nonneg _) two_ne_zero
    have s2 : ‖v 1 - b‖ ^ 2 < (ε / 4) ^ 2 := pow_lt_pow_left₀ b2 (norm_nonneg _) two_ne_zero
    have s3 : ‖v 2 - c‖ ^ 2 < (ε / 4) ^ 2 := pow_lt_pow_left₀ c2 (norm_nonneg _) two_ne_zero
    nlinarith
  · fin_cases i
    · exact a1
    · exact b1
    · exact c1

/-- The answers are projections of `ℂ³`, as in `Answers.hilbert_space`. -/
theorem rep : World.Rep world e fun Q : S => Q.1.1 where
  unit := e_norm
  proj Q := Q.1.2
  no _ := rfl
  born w := by
    show ‖World.apply (fun Q : Proj ℂ H3 => Q.1) (w.map Subtype.val) e‖ ^ 2 = _
    rw [apply_val]
  dense := by
    refine dense.mono ?_
    rintro v ⟨hv, h0⟩
    have v0 : v ≠ 0 := by rintro rfl; exact h0 rfl
    refine ⟨[⟨onRay v, ray_mem hv v0⟩], ((‖v‖ : ℂ) ^ 2 / ⟪v, e⟫_ℂ), ?_⟩
    have i0 : ⟪v, e⟫_ℂ ≠ 0 := by
      have : ⟪v, e⟫_ℂ = conj (v 0) := by
        show ⟪v, EuclideanSpace.single 0 (1 : ℂ)⟫_ℂ = _
        rw [EuclideanSpace.inner_single_right]; simp
      rw [this]; exact (map_ne_zero _).2 h0
    have n0 : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 v0
    show v = _ • (Submodule.span ℂ {v}).starProjection e
    rw [Submodule.starProjection_singleton, smul_smul]
    push_cast
    have : (‖v‖ : ℂ) ^ 2 / ⟪v, e⟫_ℂ * (⟪v, e⟫_ℂ / ((‖v‖ : ℂ)) ^ 2) = 1 := by field_simp
    exact ((congrArg (· • v) this).trans (one_smul _ _)).symm
  ray w hw := ⟨⟨onRay _, ray_mem (apply_mem w (single_mem 0)) hw⟩, rfl⟩

theorem countable : Countable S := by
  -- a projection is known from three rational vectors
  have cG : Countable {z : ℂ // G z} := by
    have : Function.Surjective fun p : ℚ × ℚ => (⟨p.1 + p.2 * Complex.I, p.1, p.2, rfl⟩ : {z : ℂ // G z}) := by
      rintro ⟨_, a, b, rfl⟩; exact ⟨(a, b), rfl⟩
    exact this.countable
  let f : S → Fin 3 → Fin 3 → {z : ℂ // G z} := fun P i j =>
    ⟨P.1.1 (EuclideanSpace.single i 1) j, P.2 _ (single_mem i) j⟩
  have inj : Function.Injective f := by
    intro P Q h
    have k : ∀ i, P.1.1 (EuclideanSpace.single i 1) = Q.1.1 (EuclideanSpace.single i 1) := by
      intro i; ext j
      exact congrArg Subtype.val (congrFun (congrFun h i) j)
    refine Subtype.ext (Subtype.ext (ContinuousLinearMap.ext fun v => ?_))
    have dec : v = ∑ i, v i • (EuclideanSpace.single i (1 : ℂ) : H3) := by
      ext j
      rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_three]
      fin_cases j <;> simp
    rw [dec, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, k]
  exact inj.countable

/-- **Countably many questions, and only rational probabilities.** -/
theorem rational_world : Countable S ∧ (∃ ans, world.Premise1 ans ∧ world.Premise2 ans) ∧
    ∀ w, ∃ q : ℚ, world.P w = q := by
  refine ⟨countable, ⟨_, rep.one, rep.two ?_⟩, fun w => ?_⟩
  · rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  · rw [rep.born]; exact (apply_mem w (single_mem 0)).sq

end ChainLaw.Rational
