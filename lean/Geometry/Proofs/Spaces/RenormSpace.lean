import Geometry.Proofs.Spaces.Balls
import Geometry.Proofs.Spaces.Renorm

/-!
# The renormed space

A part of `Geometry.smooth_norm`: `E` with the norm `|||x||| = (η(x)² + ‖T x‖²)^(1/2)`.  The norm is equivalent to the
given one, smooth and strictly convex.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology

universe u v w

namespace ChainLaw

namespace Renorm

variable {E : Type u} {H : Type v} {G : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] (j : H →L[ℝ] E) (T : E →L[ℝ] G)

/-- the space with the new norm -/
def Ren (_ : H →L[ℝ] E) (_ : E →L[ℝ] G) : Type u := E

instance : AddCommGroup (Ren j T) := inferInstanceAs (AddCommGroup E)
instance : Module ℝ (Ren j T) := inferInstanceAs (Module ℝ E)

/-- a vector in the renormed space -/
def up : E ≃ₗ[ℝ] Ren j T := LinearEquiv.refl ℝ E

/-- **`|||x|||`** -/
def nrm (x : E) : ℝ := √(eta j x ^ 2 + ‖T x‖ ^ 2)

theorem nrm_sq (x : E) : nrm j T x ^ 2 = eta j x ^ 2 + ‖T x‖ ^ 2 := Real.sq_sqrt (by positivity)
theorem nrm_nonneg (x : E) : 0 ≤ nrm j T x := Real.sqrt_nonneg _

theorem eta_smul (r : ℝ) (x : E) : eta j (r • x) = |r| * eta j x := by
  have : (Submodule.Quotient.mk (WithLp.toLp 2 (r • x, 0)) : WithLp 2 (E × H) ⧸ ker j) = r • Submodule.Quotient.mk (WithLp.toLp 2 (x, 0)) := by
    rw [← Submodule.Quotient.mk_smul]; congr 1
    show WithLp.toLp 2 (r • x, (0 : H)) = WithLp.toLp 2 (r • x, r • (0 : H))
    rw [smul_zero]
  unfold eta; rw [this, norm_smul, Real.norm_eq_abs]

theorem nrm_smul (r : ℝ) (x : E) : nrm j T (r • x) = |r| * nrm j T x := by
  refine (sq_eq_sq₀ (nrm_nonneg _ _ _) (mul_nonneg (abs_nonneg _) (nrm_nonneg _ _ _))).1 ?_
  rw [nrm_sq, eta_smul, map_smul, norm_smul, Real.norm_eq_abs, mul_pow |r| (nrm j T x), nrm_sq]; ring

theorem nrm_add (x y : E) : nrm j T (x + y) ≤ nrm j T x + nrm j T y := by
  have a0 := eta_nonneg j x
  have b0 := eta_nonneg j y
  have c0 := norm_nonneg (T x)
  have d0 := norm_nonneg (T y)
  refine (sq_le_sq₀ (nrm_nonneg _ _ _) (add_nonneg (nrm_nonneg _ _ _) (nrm_nonneg _ _ _))).1 ?_
  have h1 : eta j (x + y) ^ 2 ≤ (eta j x + eta j y) ^ 2 := pow_le_pow_left₀ (eta_nonneg _ _) (eta_add j x y) 2
  have h2 : ‖T (x + y)‖ ^ 2 ≤ (‖T x‖ + ‖T y‖) ^ 2 := by rw [map_add]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  -- the inequality of Cauchy and Schwarz
  have cs : eta j x * eta j y + ‖T x‖ * ‖T y‖ ≤ nrm j T x * nrm j T y := by
    refine (sq_le_sq₀ (by positivity) (mul_nonneg (nrm_nonneg _ _ _) (nrm_nonneg _ _ _))).1 ?_
    rw [mul_pow, nrm_sq, nrm_sq]
    nlinarith [sq_nonneg (eta j x * ‖T y‖ - ‖T x‖ * eta j y)]
  rw [nrm_sq, add_sq, nrm_sq, nrm_sq]
  nlinarith

/-- `|||x||| ≤ (1 + ‖T‖²)^(1/2) ‖x‖` -/
theorem nrm_le (x : E) : nrm j T x ≤ (1 + ‖T‖) * ‖x‖ := by
  refine (sq_le_sq₀ (nrm_nonneg _ _ _) (by positivity)).1 ?_
  rw [nrm_sq]
  have h1 := pow_le_pow_left₀ (eta_nonneg _ _) (eta_le_norm j x) 2
  have h2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm x) 2
  have t0 := norm_nonneg T
  nlinarith [mul_nonneg t0 (sq_nonneg ‖x‖)]

/-- `‖x‖ ≤ (1 + ‖j‖) |||x|||` -/
theorem le_nrm (x : E) : ‖x‖ ≤ (1 + ‖j‖) * nrm j T x := by
  refine (norm_le_eta j x).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (sq_le_sq₀ (eta_nonneg _ _) (nrm_nonneg _ _ _)).1 ?_
  rw [nrm_sq]; have := sq_nonneg ‖T x‖; linarith

/-- the norm of the renormed space -/
instance : NormedAddCommGroup (Ren j T) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x => nrm j T ((up j T).symm x)
      map_zero' := by
        have := nrm_smul j T 0 0
        rw [abs_zero, zero_mul, smul_zero] at this
        exact this
      add_le' := fun x y => nrm_add j T _ _
      neg' := fun x => by
        have := nrm_smul j T (-1) ((up j T).symm x)
        rw [abs_neg, abs_one, one_mul, neg_one_smul] at this
        exact this
      eq_zero_of_map_eq_zero' := fun x h => by
        have h : nrm j T ((up j T).symm x) = 0 := h
        have := le_nrm j T ((up j T).symm x)
        rw [h, mul_zero] at this
        exact (norm_le_zero_iff.1 this : (up j T).symm x = 0) }

theorem norm_up (x : E) : ‖up j T x‖ = nrm j T x := rfl

instance : NormedSpace ℝ (Ren j T) where
  norm_smul_le r x := (nrm_smul j T r ((up j T).symm x)).le

/-- **the norms are equivalent**: the identity is a homeomorphism -/
def equiv : E ≃L[ℝ] Ren j T :=
  (up j T).toContinuousLinearEquivOfBounds (1 + ‖T‖) (1 + ‖j‖) (fun x => nrm_le j T x) (fun x => le_nrm j T ((up j T).symm x))

theorem equiv_apply (x : E) : equiv j T x = up j T x := rfl

/-- if the space is complete, so is the renormed space -/
theorem complete [CompleteSpace E] : CompleteSpace (Ren j T) :=
  (completeSpace_congr (e := (equiv j T).toEquiv) (equiv j T).isUniformEmbedding).1 inferInstance

/-- **the norm is strictly convex** if `T` is injective -/
theorem strictConvex (inj : Function.Injective T) : StrictConvexSpace ℝ (Ren j T) := by
  refine StrictConvexSpace.of_norm_add_ne_two fun x y hx hy xy h => xy ?_
  obtain ⟨x, rfl⟩ := (up j T).surjective x
  obtain ⟨y, rfl⟩ := (up j T).surjective y
  rw [← map_add] at h
  rw [norm_up] at hx hy h
  have hx2 := nrm_sq j T x
  have hy2 := nrm_sq j T y
  have h2 := nrm_sq j T (x + y)
  rw [hx] at hx2
  rw [hy] at hy2
  rw [h, map_add] at h2
  have e := pow_le_pow_left₀ (eta_nonneg _ _) (eta_add j x y) 2
  have par := parallelogram_law_with_norm ℝ (T x) (T y)
  have z : ‖T x - T y‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg (eta j x - eta j y)]
  have z0 : T x - T y = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm z (sq_nonneg _)))
  rw [inj (sub_eq_zero.1 z0)]

/-- the bound on the second differences -/
theorem nrm_second (x : E) (h : H) (t : ℝ) :
    nrm j T (x + t • j h) ^ 2 + nrm j T (x - t • j h) ^ 2 ≤ 2 * nrm j T x ^ 2 + 2 * t ^ 2 * (‖h‖ ^ 2 + ‖T (j h)‖ ^ 2) := by
  have e := eta_second j x h t
  have par := parallelogram_law_with_norm ℝ (T x) (t • T (j h))
  have n : ‖t • T (j h)‖ ^ 2 = t ^ 2 * ‖T (j h)‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [nrm_sq, nrm_sq, nrm_sq, map_add, map_sub, map_smul]
  nlinarith

/-- **the norm is smooth** if `j` has dense range -/
theorem smooth (dense : DenseRange j) : IsSmoothNorm (Ren j T) := by
  intro x hx f g hf hg h1 h2
  obtain ⟨x, rfl⟩ := (up j T).surjective x
  rw [norm_up] at hx
  -- one inequality in the directions of `j`
  have key : ∀ f g : Ren j T →L[ℝ] ℝ, ‖f‖ = 1 → ‖g‖ = 1 → f (up j T x) = 1 → g (up j T x) = 1 → ∀ h, f (up j T (j h)) ≤ g (up j T (j h)) := by
    intro f g hf hg h1 h2 h
    set a := f (up j T (j h)) with ha
    set b := g (up j T (j h)) with hb
    set K := 2 * (‖h‖ ^ 2 + ‖T (j h)‖ ^ 2) with hK
    have K0 : 0 ≤ K := by positivity
    have bd : ∀ (f : Ren j T →L[ℝ] ℝ), ‖f‖ = 1 → ∀ y, f (up j T y) ^ 2 ≤ nrm j T y ^ 2 := fun f hf y => by
      have := f.le_opNorm (up j T y)
      rw [hf, one_mul, Real.norm_eq_abs, norm_up] at this
      exact sq_le_sq' (by have := neg_abs_le (f (up j T y)); linarith) ((le_abs_self _).trans this)
    have step : ∀ t : ℝ, 0 < t → 2 * (a - b) ≤ t * K := by
      intro t ht
      have e1 : f (up j T (x + t • j h)) = 1 + t * a := by rw [map_add, map_smul, map_add, map_smul, h1, smul_eq_mul]
      have e2 : g (up j T (x - t • j h)) = 1 - t * b := by rw [map_sub, map_smul, map_sub, map_smul, h2, smul_eq_mul]
      have b1 := bd f hf (x + t • j h)
      have b2 := bd g hg (x - t • j h)
      have b3 := nrm_second j T x h t
      rw [e1] at b1
      rw [e2] at b2
      rw [hx] at b3
      have : t * (2 * (a - b)) ≤ t * (t * K) := by nlinarith [sq_nonneg (t * a), sq_nonneg (t * b)]
      exact le_of_mul_le_mul_left this ht
    by_contra k
    push Not at k
    have d : 0 < a - b := by linarith
    have := step ((a - b) / (K + 1)) (by positivity)
    have : (a - b) / (K + 1) * K ≤ a - b := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have on : ∀ h, f (up j T (j h)) = g (up j T (j h)) := fun h => le_antisymm (key f g hf hg h1 h2 h) (key g f hg hf h2 h1 h)
  -- the range is dense
  have cont : ∀ f : Ren j T →L[ℝ] ℝ, Continuous fun y => f (up j T y) := fun f => f.continuous.comp (equiv j T).continuous
  have eq := dense.equalizer (cont f) (cont g) (funext on)
  refine ContinuousLinearMap.ext fun y => ?_
  obtain ⟨y, rfl⟩ := (up j T).surjective y
  exact congrFun eq y

end Renorm

end ChainLaw
