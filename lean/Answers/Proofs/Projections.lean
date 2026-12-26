import Answers.Proofs.SecondPremise
import Answers.Words.AllProjections

/-!
# The world of all projections has (1) and (2)

So the premises are consistent, in every dimension from three on.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

theorem onRay_apply {v : H} (hv : ‖v‖ = 1) (u : H) : (onRay (𝕜 := 𝕜) v).1 u = ⟪v, u⟫_𝕜 • v :=
  Submodule.starProjection_unit_singleton 𝕜 hv u

/-- Every vector is reached, up to a factor. -/
theorem reached (e : H) (he : ‖e‖ = 1) (v : H) :
    ∃ (w : List (Proj 𝕜 H)) (z : 𝕜), v = z • World.apply (fun Q : Proj 𝕜 H => Q.1) w e := by
  have ee : ⟪e, e⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
  by_cases h0 : v = 0
  · exact ⟨[], 0, by rw [h0, zero_smul]⟩
  have key : ∀ u : H, u ≠ 0 → ∀ w : H, (onRay (𝕜 := 𝕜) u).1 w = (⟪u, w⟫_𝕜 / ((‖u‖ ^ 2 : ℝ) : 𝕜)) • u :=
    fun u _ w => Submodule.starProjection_singleton 𝕜 w
  have nz : ∀ u : H, u ≠ 0 → ((‖u‖ ^ 2 : ℝ) : 𝕜) ≠ 0 := fun u hu => by
    have := pow_ne_zero 2 (norm_ne_zero_iff.2 hu); exact_mod_cast this
  by_cases h1 : ⟪v, e⟫_𝕜 = 0
  · -- go by way of `v + e`
    have s1 : ⟪v + e, e⟫_𝕜 = 1 := by rw [inner_add_left, h1, ee, zero_add]
    have s0 : v + e ≠ 0 := by intro k; rw [k, inner_zero_left] at s1; exact zero_ne_one s1
    have s2 : ⟪v, v + e⟫_𝕜 = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
      rw [inner_add_right, h1, add_zero, inner_self_eq_norm_sq_to_K]; norm_cast
    refine ⟨[onRay (v + e), onRay v], ((‖v + e‖ ^ 2 : ℝ) : 𝕜), ?_⟩
    show v = _ • (onRay (𝕜 := 𝕜) v).1 ((onRay (𝕜 := 𝕜) (v + e)).1 e)
    rw [key _ s0, s1, map_smul, key _ h0, s2, div_self (nz v h0), one_smul, smul_smul, one_div,
      mul_inv_cancel₀ (nz _ s0), one_smul]
  · refine ⟨[onRay v], ((‖v‖ ^ 2 : ℝ) : 𝕜) / ⟪v, e⟫_𝕜, ?_⟩
    show v = _ • (onRay (𝕜 := 𝕜) v).1 e
    rw [key _ h0, smul_smul, div_mul_div_comm, mul_comm, div_self, one_smul]
    exact mul_ne_zero h1 (nz v h0)

theorem allProj_rep (e : H) (he : ‖e‖ = 1) :
    World.Rep (allProj (𝕜 := 𝕜) e he) e (fun Q : Proj 𝕜 H => Q.1) where
  unit := he
  proj Q := Q.2
  no Q := rfl
  born w := rfl
  dense := by
    have : {v : H | ∃ (w : List (Proj 𝕜 H)) (z : 𝕜),
        v = z • World.apply (fun Q : Proj 𝕜 H => Q.1) w e} = Set.univ := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact reached e he v
    rw [this]; exact dense_univ
  ray w _ := ⟨onRay (World.apply (fun Q : Proj 𝕜 H => Q.1) w e), rfl⟩

/-- **The premises are consistent**: in every complex Hilbert space of dimension at least three
    the world of all projections has (1) and (2). -/
theorem allProj_has {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : H) (he : ‖e‖ = 1) (hr : 3 ≤ Module.rank ℂ H) :
    ∃ ans, (allProj (𝕜 := ℂ) e he).Premise1 ans ∧ (allProj (𝕜 := ℂ) e he).Premise2 ans :=
  ⟨_, (allProj_rep e he).one, (allProj_rep e he).two hr⟩

end ChainLaw
