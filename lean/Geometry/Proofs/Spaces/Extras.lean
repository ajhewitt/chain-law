import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Ostrowski
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.HahnSeries.Lex
import Mathlib.RingTheory.LaurentSeries
import Geometry.Proofs.Spaces.Main
import Geometry.Proofs.Spaces.Symmetry
import Shared.Space.Converse
import Shared.Space.Many

/-!
# The scale of a symmetric possibility, and spaces with only one transition probability

The scale of a symmetric transition possibility (`Geometry.symmetric_possibilities`), and the only transition
probability of a positive definite space over `ℚ` (`Geometry.three_rational_forms`).
-/

set_option autoImplicit false

open scoped RightActions Quaternion

namespace ChainLaw

/-- (the instance is found through the general one only with a longer search) -/
instance finiteQuat (ι : Type*) [Fintype ι] : Module.Finite ℍᵐᵒᵖ (ι → ℍ) := Herm.finite_vecs ι

namespace Herm

section scale

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V]
variable {H : Herm D V} {N : V → ℝ} {c : D → ℝ} {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ}

theorem _root_.ChainLaw.IsNonarch.neg {c : D → ℝ} (A : IsNonarch c) (a : D) : c (-a) = c a := by
  have h : c (-1) * c (-1) = 1 := by rw [← A.mul, neg_mul_neg, one_mul, A.one]
  have h1 : c (-1) = 1 := by nlinarith [A.nonneg (-1)]
  rw [neg_eq_neg_one_mul, A.mul, h1, one_mul]

/-- **The scale of a possibility that reads the size `c₀` of `q(v)⁻¹ q(v_P)` is `c₀²`**
    (`Geometry.symmetric_possibilities`) -/
theorem IsSizeOf.scale (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) {c₀ : D → ℝ} (S : H.IsSizeOf p c₀) (G : H.IsGauge N c) (h : H.Reads N p) (a : D) : c a = c₀ a ^ 2 := by
  obtain ⟨A, val⟩ := S
  obtain ⟨e, -, -, e0, -⟩ := exists_three (H := H) dim
  -- `c₀ ∘ q` is a weight of `p` with the scale `c₀(a*) c₀(a)`
  have W : H.IsWeight (fun v => c₀ (H.q v)) fun a => c₀ (star a) * c₀ a :=
    { nonneg := fun v => A.nonneg _
      zero_iff := fun v => by rw [A.zero_iff]; exact ⟨fun k => H.aniso v k, fun k => by rw [k]; exact H.zero_right 0⟩
      scale_nonneg := fun a => mul_nonneg (A.nonneg _) (A.nonneg _)
      scale := fun v a => by show c₀ (H.q (v <• a)) = _; rw [H.q_smul, A.mul, A.mul]; ring }
  have R : H.Reads (fun v => c₀ (H.q v)) p := fun v hv P u hu => by
    rw [val v hv P u hu, A.mul, A.inv (H.q_ne hv)]; exact (div_eq_inv_mul _ _).symm
  obtain ⟨r, r0, hr⟩ := G.toIsWeight.unique dim W h R
  have cc : ∀ a, c a = c₀ (star a) * c₀ a := by
    intro a
    have h1 := hr (e <• a)
    have h2 : c₀ (H.q (e <• a)) = c₀ (H.q e) * (c₀ (star a) * c₀ a) := W.scale e a
    have h3 : c₀ (H.q e) = r * N e := hr e
    have h1 : c₀ (H.q (e <• a)) = r * N (e <• a) := h1
    rw [h2, G.scale, h3] at h1
    have ne : r * N e ≠ 0 := mul_ne_zero r0.ne' (fun k => e0 ((G.zero_iff e).1 k))
    have : r * N e * (c₀ (star a) * c₀ a) = r * N e * c a := by rw [h1]; ring
    exact (mul_left_cancel₀ ne this).symm
  have B := (G.scale_props dim).1
  -- `c₀` is preserved by the involution
  have key : ∀ a : D, ¬ c₀ a < c₀ (star a) := by
    intro a lt
    have a0 : a ≠ 0 := fun k => by rw [k, star_zero] at lt; exact lt_irrefl _ lt
    have s0 : star a ≠ 0 := star_ne_zero.2 a0
    have p0 : 0 < c₀ a := lt_of_le_of_ne (A.nonneg _) fun k => a0 ((A.zero_iff _).1 k.symm)
    have ps : 0 < c₀ (star a) := p0.trans lt
    set b := a * (star a)⁻¹ with hb
    have b1 : c₀ b < 1 := by rw [hb, A.mul, A.inv s0, ← div_eq_mul_inv, div_lt_one ps]; exact lt
    have sb : star b = a⁻¹ * star a := by rw [hb, star_mul, star_inv₀, star_star]
    have b2 : 1 < c₀ (star b) := by rw [sb, A.mul, A.inv a0, ← div_eq_inv_mul, one_lt_div p0]; exact lt
    have h1 : c (1 + b) ≤ 1 := by
      refine (B.add 1 b).trans (max_le B.one.le ?_)
      rw [cc, sb, hb, A.mul, A.mul, A.inv a0, A.inv s0]; field_simp; exact le_rfl
    have h2 : 1 ≤ c₀ (1 + b) := by
      have := A.add (1 + b) (-b)
      rw [add_neg_cancel_right, A.one, A.neg] at this
      rcases le_max_iff.1 this with k | k
      · exact k
      · linarith
    have h3 : c₀ (star b) ≤ c₀ (1 + star b) := by
      have := A.add (1 + star b) (-1)
      rw [add_neg_cancel_comm, A.neg, A.one] at this
      rcases le_max_iff.1 this with k | k
      · exact k
      · linarith
    rw [cc, star_add, star_one] at h1
    nlinarith
  have eq : c₀ (star a) = c₀ a := le_antisymm (not_lt.1 (key a)) (by have := not_lt.1 (key (star a)); rwa [star_star] at this)
  rw [cc, eq, pow_two]

end scale

/-- **On a space of dimension at least three over `ℚ` with a positive definite form the Born weight is the only
    transition probability.** -/
theorem rational_unique {V : Type*} [AddCommGroup V] [Module ℚᵐᵒᵖ V] [FiniteDimensional ℚᵐᵒᵖ V] (H : Herm ℚ V) (dim : 3 ≤ Module.finrank ℚᵐᵒᵖ V)
    (pos : ∀ v, v ≠ 0 → 0 < H.q v) : ∃! p, H.ortho.IsTransition p := by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℚᵐᵒᵖ) (by omega)
  have P : H.Positive (Rat.castHom ℝ) := fun v w hv hw => ⟨((H.q w)⁻¹ * H.q v : ℚ), by exact_mod_cast mul_pos (inv_pos.2 (pos w hw)) (pos v hv), rfl⟩
  obtain ⟨p, born, tr⟩ := P.exists_transition
  refine ⟨p, tr, fun p' tr' => ?_⟩
  have key : ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] (φ : ℚ →+* K), H.Fits p' φ → p' = p := by
    intro K _ _ _ _ φ F
    refine ((P.same_iff dim F.pos born F.born).2 fun a => ?_).symm
    have e : φ a = algebraMap ℝ K (a : ℝ) := by rw [map_ratCast, eq_ratCast]
    rw [e, norm_algebraMap']; rfl
  obtain ⟨-, ⟨φ, F⟩ | ⟨φ, F⟩ | ⟨φ, F⟩⟩ := Herm.main dim tr'
  · exact key φ F
  · exact key φ F
  · exact key φ F

end Herm

end ChainLaw
