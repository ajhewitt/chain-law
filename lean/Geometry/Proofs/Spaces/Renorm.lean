import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Quaternion
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# An equivalent norm that is smooth and strictly convex

`Geometry.smooth_norm`, for a general
normed space `E`.  Let `j : H → E` be a bounded linear map of an inner product space with dense range and
`T : E → G` a bounded injective linear map into one.  Then

* `η(x)² = inf { ‖y‖² + ‖z‖² : x = y + j z }` is the square of an equivalent norm, with the dual norm
  `η*(f)² = ‖f‖² + ‖f ∘ j‖²`,
* `|||x|||² = η(x)² + ‖T x‖²` is the square of an equivalent norm that is smooth and strictly convex.

For `Geometry.smooth_norm` take `E = c₀`, `‖j⁻¹ z‖² = ∑ 4ᵏ z_k²` and `‖T x‖² = ∑ 4⁻ᵏ x_k²`.  It defines `η` by
its dual norm; here `η` is a quotient norm, and the bound `η(x + t j h)² + η(x - t j h)² ≤ 2 η(x)² + 2 t² ‖h‖²`
gives the smoothness at once.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology

universe u v w

namespace ChainLaw

namespace Renorm

variable {E : Type u} {H : Type v} {G : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- the norm of a functional is nearly attained on the unit ball -/
theorem exists_near_norm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : F →L[ℝ] ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ x : F, ‖x‖ ≤ 1 ∧ ‖g‖ - ε ≤ |g x| := by
  by_contra k
  push Not at k
  by_cases neg : ‖g‖ - ε < 0
  · exact absurd (k 0 (by rw [norm_zero]; exact zero_le_one)) (by rw [map_zero, abs_zero]; exact not_lt.2 neg.le)
  · have : ‖g‖ ≤ ‖g‖ - ε := g.opNorm_le_bound (not_lt.1 neg) fun x => by
      by_cases x0 : x = 0
      · rw [x0, map_zero, norm_zero, norm_zero, mul_zero]
      · have n := norm_pos_iff.2 x0
        have := (k ((‖x‖)⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])).le
        rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm, inv_mul_le_iff₀ n] at this
        rw [Real.norm_eq_abs]; linarith
    linarith

/-! ### The norm `η` -/

section eta

variable (j : H →L[ℝ] E)

/-- the pairs `(y, z)` with `y + j z = 0` -/
def ker : Submodule ℝ (WithLp 2 (E × H)) where
  carrier := {m | m.fst + j m.snd = 0}
  add_mem' {a b} ha hb := by
    show a.fst + b.fst + j (a.snd + b.snd) = 0
    have ha : a.fst + j a.snd = 0 := ha
    have hb : b.fst + j b.snd = 0 := hb
    rw [map_add, add_add_add_comm, ha, hb, add_zero]
  zero_mem' := by show (0 : E) + j 0 = 0; rw [map_zero, add_zero]
  smul_mem' r a ha := by
    show r • a.fst + j (r • a.snd) = 0
    have ha : a.fst + j a.snd = 0 := ha
    rw [map_smul, ← smul_add, ha, smul_zero]

theorem mem_ker {m : WithLp 2 (E × H)} : m ∈ ker j ↔ m.fst + j m.snd = 0 := Iff.rfl

/-- **`η(x)`**, the quotient norm: the infimum of `(‖y‖² + ‖z‖²)^(1/2)` over all `y`, `z` with `x = y + j z` -/
def eta (x : E) : ℝ := ‖(Submodule.Quotient.mk (WithLp.toLp 2 (x, 0)) : WithLp 2 (E × H) ⧸ ker j)‖

theorem eta_nonneg (x : E) : 0 ≤ eta j x := norm_nonneg _

theorem mk_eq (y : E) (z : H) : (Submodule.Quotient.mk (WithLp.toLp 2 (y, z)) : WithLp 2 (E × H) ⧸ ker j) = Submodule.Quotient.mk (WithLp.toLp 2 (y + j z, 0)) := by
  rw [Submodule.Quotient.eq, mem_ker]
  show y - (y + j z) + j (z - 0) = 0
  rw [sub_zero]; abel

/-- `η(y + j z)² ≤ ‖y‖² + ‖z‖²` -/
theorem eta_le (y : E) (z : H) : eta j (y + j z) ^ 2 ≤ ‖y‖ ^ 2 + ‖z‖ ^ 2 := by
  unfold eta
  rw [← mk_eq]
  have h := Submodule.Quotient.norm_mk_le (S := ker j) (WithLp.toLp 2 (y, z))
  have := pow_le_pow_left₀ (norm_nonneg _) h 2
  rwa [WithLp.prod_norm_sq_eq_of_L2] at this

/-- `η(x)` is nearly attained -/
theorem exists_near (x : E) {ε : ℝ} (hε : 0 < ε) : ∃ (y : E) (z : H), x = y + j z ∧ ‖y‖ ^ 2 + ‖z‖ ^ 2 < (eta j x + ε) ^ 2 := by
  obtain ⟨m, h1, h2⟩ := Submodule.Quotient.norm_mk_lt (S := ker j) (Submodule.Quotient.mk (WithLp.toLp 2 (x, 0))) hε
  refine ⟨m.fst, m.snd, ?_, ?_⟩
  · rw [Submodule.Quotient.eq, mem_ker] at h1
    have h1 : m.fst - x + j (m.snd - 0) = 0 := h1
    rw [sub_zero] at h1
    have : m.fst + j m.snd - x = 0 := by rw [← h1]; abel
    exact (sub_eq_zero.1 this).symm
  · rw [← WithLp.prod_norm_sq_eq_of_L2]
    exact pow_lt_pow_left₀ h2 (norm_nonneg _) two_ne_zero

/-- a bound for all `ε > 0` passes to the limit -/
theorem le_of_near {a b c : ℝ} (h : ∀ ε : ℝ, 0 < ε → a ≤ 2 * (b + ε) ^ 2 + c) : a ≤ 2 * b ^ 2 + c := by
  have cont : Tendsto (fun ε : ℝ => 2 * (b + ε) ^ 2 + c) (𝓝[>] 0) (𝓝 (2 * (b + 0) ^ 2 + c)) := by
    have : Continuous fun ε : ℝ => 2 * (b + ε) ^ 2 + c := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [add_zero] at cont
  exact ge_of_tendsto cont (eventually_nhdsWithin_of_forall fun ε hε => h ε hε)

/-- **the bound on the second differences** in the directions of `j` -/
theorem eta_second (x : E) (h : H) (t : ℝ) : eta j (x + t • j h) ^ 2 + eta j (x - t • j h) ^ 2 ≤ 2 * eta j x ^ 2 + 2 * t ^ 2 * ‖h‖ ^ 2 := by
  refine le_of_near fun ε hε => ?_
  obtain ⟨y, z, rfl, hyz⟩ := exists_near j x hε
  have e1 : y + j z + t • j h = y + j (z + t • h) := by rw [map_add, map_smul, add_assoc]
  have e2 : y + j z - t • j h = y + j (z - t • h) := by rw [map_sub, map_smul, add_sub_assoc]
  have h1 := eta_le j y (z + t • h)
  have h2 := eta_le j y (z - t • h)
  rw [e1, e2]
  have par := parallelogram_law_with_norm ℝ z (t • h)
  have n : ‖t • h‖ ^ 2 = t ^ 2 * ‖h‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith

theorem eta_add (x y : E) : eta j (x + y) ≤ eta j x + eta j y := by
  have : (Submodule.Quotient.mk (WithLp.toLp 2 (x + y, 0)) : WithLp 2 (E × H) ⧸ ker j) = Submodule.Quotient.mk (WithLp.toLp 2 (x, 0)) + Submodule.Quotient.mk (WithLp.toLp 2 (y, 0)) := by
    rw [← Submodule.Quotient.mk_add]; congr 1
    show WithLp.toLp 2 (x + y, (0 : H)) = WithLp.toLp 2 (x + y, (0 : H) + 0)
    rw [add_zero]
  unfold eta; rw [this]; exact norm_add_le _ _

/-- `η(x) ≤ ‖x‖` -/
theorem eta_le_norm (x : E) : eta j x ≤ ‖x‖ := by
  have := eta_le j x 0
  rw [map_zero, add_zero, norm_zero, zero_pow two_ne_zero, add_zero] at this
  exact (sq_le_sq₀ (eta_nonneg j x) (norm_nonneg x)).1 this

/-- `‖x‖ ≤ (1 + ‖j‖) η(x)` -/
theorem norm_le_eta (x : E) : ‖x‖ ≤ (1 + ‖j‖) * eta j x := by
  have c0 : 0 < 1 + ‖j‖ := by have := norm_nonneg j; linarith
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨y, z, e, hyz⟩ := exists_near j x (show 0 < δ / (1 + ‖j‖) from div_pos hδ c0)
  set s := eta j x + δ / (1 + ‖j‖) with hs
  have s0 : 0 ≤ s := by have := eta_nonneg j x; positivity
  have h1 : ‖y‖ ≤ s := by nlinarith [norm_nonneg y, norm_nonneg z, sq_nonneg ‖z‖]
  have h2 : ‖z‖ ≤ s := by nlinarith [norm_nonneg y, norm_nonneg z, sq_nonneg ‖y‖]
  calc ‖x‖ ≤ ‖y‖ + ‖j z‖ := by rw [e]; exact norm_add_le _ _
    _ ≤ ‖y‖ + ‖j‖ * ‖z‖ := by gcongr; exact j.le_opNorm z
    _ ≤ s + ‖j‖ * s := by gcongr
    _ = (1 + ‖j‖) * eta j x + δ := by rw [hs]; field_simp

/-- **the dual norm of `η`** is `η*(f) = (‖f‖² + ‖f ∘ j‖²)^(1/2)`: that is the least `C ≥ 0` with
    `|f(x)| ≤ C η(x)` for all `x` -/
theorem dual_eta (f : E →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) : (∀ x, |f x| ≤ C * eta j x) ↔ √(‖f‖ ^ 2 + ‖f.comp j‖ ^ 2) ≤ C := by
  rw [Real.sqrt_le_left hC]
  constructor
  · intro h
    -- the bound on pairs
    have pair : ∀ (y : E) (z : H), |f y| + |f (j z)| ≤ C * √(‖y‖ ^ 2 + ‖z‖ ^ 2) := by
      intro y z
      -- choose the signs
      obtain ⟨s, hs, es⟩ : ∃ s : ℝ, |s| = 1 ∧ s * f y = |f y| := by
        rcases le_total 0 (f y) with k | k
        · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg k]⟩
        · exact ⟨-1, by rw [abs_neg, abs_one], by rw [neg_one_mul, abs_of_nonpos k]⟩
      obtain ⟨r, hr, er⟩ : ∃ r : ℝ, |r| = 1 ∧ r * f (j z) = |f (j z)| := by
        rcases le_total 0 (f (j z)) with k | k
        · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg k]⟩
        · exact ⟨-1, by rw [abs_neg, abs_one], by rw [neg_one_mul, abs_of_nonpos k]⟩
      have h1 := (le_abs_self _).trans (h (s • y + j (r • z)))
      have e : f (s • y + j (r • z)) = |f y| + |f (j z)| := by rw [map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, es, er]
      rw [e] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC)
      refine Real.le_sqrt_of_sq_le ((eta_le j _ _).trans_eq ?_)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hs, hr, one_mul, one_mul]
    -- near the norms
    set a := ‖f‖ with ha
    set b := ‖f.comp j‖ with hb
    have a0 : 0 ≤ a := norm_nonneg _
    have b0 : 0 ≤ b := norm_nonneg _
    have near : ∀ ε : ℝ, 0 < ε → a * (a - ε) + b * (b - ε) ≤ C * √(a ^ 2 + b ^ 2) := by
      intro ε hε
      obtain ⟨y, y1, hy⟩ := exists_near_norm f hε
      obtain ⟨z, z1, hz⟩ := exists_near_norm (f.comp j) hε
      have hz : b - ε ≤ |f (j z)| := hz
      have p := pair (a • y) (b • z)
      rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg b0] at p
      have q : √(‖a • y‖ ^ 2 + ‖b • z‖ ^ 2) ≤ √(a ^ 2 + b ^ 2) := by
        refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg a0]
          exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right a0 y1) 2
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b0]
          exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right b0 z1) 2
      calc a * (a - ε) + b * (b - ε) ≤ a * |f y| + b * |f (j z)| := by gcongr
        _ ≤ C * √(‖a • y‖ ^ 2 + ‖b • z‖ ^ 2) := p
        _ ≤ _ := mul_le_mul_of_nonneg_left q hC
    have lim : a ^ 2 + b ^ 2 ≤ C * √(a ^ 2 + b ^ 2) := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      have := near (δ / (a + b + 1)) (by positivity)
      have k : (a + b) * (δ / (a + b + 1)) ≤ δ := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
      nlinarith
    have s0 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
    rcases s0.eq_or_lt with k | k
    · rw [← k]; positivity
    · have r0 := Real.sqrt_pos.2 k
      have : √(a ^ 2 + b ^ 2) ≤ C := by
        have e := Real.mul_self_sqrt s0
        by_contra n
        push Not at n
        nlinarith
      calc a ^ 2 + b ^ 2 = √(a ^ 2 + b ^ 2) ^ 2 := (Real.sq_sqrt s0).symm
        _ ≤ C ^ 2 := pow_le_pow_left₀ r0.le this 2
  · intro h x
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨y, z, e, hyz⟩ := exists_near j x (show 0 < δ / (C + 1) by positivity)
    set s := eta j x + δ / (C + 1) with hs
    have s0 : 0 ≤ s := by have := eta_nonneg j x; positivity
    have h1 : |f x| ≤ ‖f‖ * ‖y‖ + ‖f.comp j‖ * ‖z‖ := by
      rw [e, map_add]
      refine (abs_add_le _ _).trans (add_le_add (f.le_opNorm y) ((f.comp j).le_opNorm z))
    -- the inequality of Cauchy and Schwarz
    have cs : (‖f‖ * ‖y‖ + ‖f.comp j‖ * ‖z‖) ^ 2 ≤ (C * s) ^ 2 := by
      have : (‖f‖ * ‖y‖ + ‖f.comp j‖ * ‖z‖) ^ 2 ≤ (‖f‖ ^ 2 + ‖f.comp j‖ ^ 2) * (‖y‖ ^ 2 + ‖z‖ ^ 2) := by nlinarith [sq_nonneg (‖f‖ * ‖z‖ - ‖f.comp j‖ * ‖y‖)]
      rw [mul_pow]
      exact this.trans (mul_le_mul h hyz.le (by positivity) (by positivity))
    have h2 := (sq_le_sq₀ (by positivity) (by positivity)).1 cs
    have k : C * (δ / (C + 1)) ≤ δ := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    calc |f x| ≤ C * s := h1.trans h2
      _ = C * eta j x + C * (δ / (C + 1)) := by rw [hs, mul_add]
      _ ≤ _ := by linarith

end eta

end Renorm

end ChainLaw
