import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.NumberTheory.Real.Irrational
import Geometry.Proofs.Spaces.Ratio
import Geometry.Proofs.Spaces.RationalExamples
import Shared.Space.Functions

/-!
# Scalars that carry no transition probability, and scalars that carry several

`Geometry.no_numbers` and `Geometry.two_embeddings`.
-/

set_option autoImplicit false

open scoped RightActions Quaternion

namespace ChainLaw

namespace Herm

/-! ### None -/

/-- **(a)**: `ℚ³` with `v₁² + v₂² - 3v₃²` carries no transition probability. -/
theorem none_rational : ¬ ∃ p, Q11m3.ortho.IsTransition p := by
  rintro ⟨p, hp⟩
  obtain ⟨φ, pos, -⟩ := transition_ratio (by rw [diag_dim]) hp
  have n0 : (Pi.single 0 1 : Fin 3 → ℚ) ≠ 0 := fun k => by
    have := congrFun k 0; rw [Pi.single_eq_same] at this; exact one_ne_zero this
  have n2 : (Pi.single 2 1 : Fin 3 → ℚ) ≠ 0 := fun k => by
    have := congrFun k 2; rw [Pi.single_eq_same] at this; exact one_ne_zero this
  have h := pos _ _ n2 n0
  have q0 : Q11m3.q (Pi.single 0 1) = 1 := diag_q_single (F := ℚ) 0
  have q2 : Q11m3.q (Pi.single 2 1) = -3 := diag_q_single (F := ℚ) 2
  rw [q0, q2, inv_one, one_mul, map_neg, map_ofNat] at h
  norm_num at h

/-- **(b)**: if `-1` is a sum of squares in a field with the identity as involution, no anisotropic space of
    dimension at least three over it carries a transition probability. -/
theorem none_sum {F V : Type*} [Field F] [StarRing F] [TrivialStar F] [AddCommGroup V] [Module Fᵐᵒᵖ V] [FiniteDimensional Fᵐᵒᵖ V]
    (H : Herm F V) (dim : 3 ≤ Module.finrank Fᵐᵒᵖ V) (h : IsSumSq (-1 : F)) : ¬ ∃ p, H.ortho.IsTransition p := by
  rintro ⟨p, hp⟩
  obtain ⟨φ, -, -⟩ := transition_ratio dim hp
  have key : ∀ a : F, IsSumSq a → 0 ≤ φ a := by
    intro a ha
    induction ha with
    | zero => rw [map_zero]
    | sq_add a _ ih => rw [map_add, map_mul]; exact add_nonneg (mul_self_nonneg _) ih
  have := key _ h
  rw [map_neg, map_one] at this
  norm_num at this

open Polynomial in
/-- `-7` is a square in `ℚ₂` -/
theorem root_two_adic : ∃ s : ℤ_[2], s * s = -7 := by
  let G : Polynomial ℤ_[2] := X ^ 2 + C 7
  have e1 : G.aeval (1 : ℤ_[2]) = 8 := by simp [G]; norm_num
  have e2 : G.derivative.aeval (1 : ℤ_[2]) = 2 := by simp [G]; norm_num
  have n2 : ‖(2 : ℤ_[2])‖ = 2⁻¹ := by have := PadicInt.norm_p (p := 2); push_cast at this; exact this
  have hn : ‖G.aeval (1 : ℤ_[2])‖ < ‖G.derivative.aeval (1 : ℤ_[2])‖ ^ 2 := by
    rw [e1, e2, show (8 : ℤ_[2]) = 2 * 2 * 2 by norm_num, norm_mul, norm_mul, n2]; norm_num
  obtain ⟨z, hz, -⟩ := hensels_lemma hn
  refine ⟨z, ?_⟩
  have : z ^ 2 + 7 = 0 := by simpa [G] using hz
  rw [← pow_two]; exact eq_neg_of_add_eq_zero_left this

/-- **(b)**: in every field `ℚ_ℓ` the number `-1` is a sum of squares. -/
theorem padic_sum_sq (ℓ : ℕ) [Fact ℓ.Prime] : IsSumSq (-1 : ℚ_[ℓ]) := by
  by_cases odd : ℓ = 2
  · subst odd
    obtain ⟨s, hs⟩ := root_two_adic
    have h : (s : ℚ_[2]) * s = -7 := by exact_mod_cast congrArg (fun z : ℤ_[2] => (z : ℚ_[2])) hs
    have e : (-1 : ℚ_[2]) = (s : ℚ_[2]) * s + (2 * 2 + (1 * 1 + 1 * 1)) := by rw [h]; norm_num
    rw [e]
    exact (IsSumSq.mul_self _).add ((IsSumSq.mul_self _).add ((IsSumSq.mul_self _).add (IsSumSq.mul_self _)))
  · obtain ⟨x, y, z, h0, h⟩ := exists_zero_units (ℓ := ℓ) odd 1 1 1 norm_one norm_one norm_one
    have h : (x : ℚ_[ℓ]) * x + y * y + z * z = 0 := by
      have := congrArg (fun z : ℤ_[ℓ] => (z : ℚ_[ℓ])) h
      push_cast at this; linear_combination this
    have key : ∀ {a b c : ℚ_[ℓ]}, a ≠ 0 → a * a + b * b + c * c = 0 → IsSumSq (-1 : ℚ_[ℓ]) := by
      intro a b c ha e
      have : (-1 : ℚ_[ℓ]) = b / a * (b / a) + c / a * (c / a) := by field_simp; linear_combination -e
      rw [this]; exact (IsSumSq.mul_self _).add (IsSumSq.mul_self _)
    rcases h0 with k | k | k
    · exact key (a := (x : ℚ_[ℓ])) (fun e => k (Subtype.ext e)) h
    · exact key (a := (y : ℚ_[ℓ])) (b := x) (c := z) (fun e => k (Subtype.ext e)) (by linear_combination h)
    · exact key (a := (z : ℚ_[ℓ])) (b := x) (c := y) (fun e => k (Subtype.ext e)) (by linear_combination h)

/-- So no anisotropic space of dimension at least three over `ℚ_ℓ`, with the identity as involution, carries a
    transition probability. -/
theorem none_padic (ℓ : ℕ) [Fact ℓ.Prime] [StarRing ℚ_[ℓ]] [TrivialStar ℚ_[ℓ]] {V : Type*} [AddCommGroup V] [Module ℚ_[ℓ]ᵐᵒᵖ V]
    [FiniteDimensional ℚ_[ℓ]ᵐᵒᵖ V] (H : Herm ℚ_[ℓ] V) (dim : 3 ≤ Module.finrank ℚ_[ℓ]ᵐᵒᵖ V) : ¬ ∃ p, H.ortho.IsTransition p :=
  none_sum H dim (padic_sum_sq ℓ)

/-- the sum of three squares over an ordered field -/
theorem sum3_zero {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E] {a b c : E} (h : a * a + b * b + c * c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have := mul_self_nonneg a; have := mul_self_nonneg b; have := mul_self_nonneg c
  exact ⟨mul_self_eq_zero.1 (by linarith), mul_self_eq_zero.1 (by linarith), mul_self_eq_zero.1 (by linarith)⟩

/-- `v₁² + v₂² + v₃²` over a field that embeds in an ordered field -/
def threeSquares {F E : Type*} [Field F] [StarRing F] [TrivialStar F] [Field E] [LinearOrder E] [IsStrictOrderedRing E] (f : F →+* E) :
    Herm F (Fin 3 → F) := diag ![1, 1, 1] fun v h => by
  rw [Fin.sum_univ_three] at h
  simp only [Matrix.cons_val, one_mul] at h
  have h := congrArg f h
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_zero] at h
  obtain ⟨h0, h1, h2⟩ := sum3_zero h
  funext i; fin_cases i
  · exact (map_eq_zero f).1 h0
  · exact (map_eq_zero f).1 h1
  · exact (map_eq_zero f).1 h2

section
variable {F E : Type*} [Field F] [StarRing F] [TrivialStar F] [Field E] [LinearOrder E] [IsStrictOrderedRing E] {f : F →+* E}

theorem threeSquares_form (u v : Fin 3 → F) : (threeSquares f).form u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  show ∑ i, (![1, 1, 1] : Fin 3 → F) i * (u i * v i) = _; rw [Fin.sum_univ_three]; simp

theorem threeSquares_q (v : Fin 3 → F) : (threeSquares f).q v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := threeSquares_form v v

/-- the form is positive for every ordering of the field -/
theorem threeSquares_pos {E' : Type*} [Field E'] [LinearOrder E'] [IsStrictOrderedRing E'] (g : F →+* E') {v : Fin 3 → F} (hv : v ≠ 0) :
    0 < g ((threeSquares f).q v) := by
  refine lt_of_le_of_ne ?_ fun k => (threeSquares f).q_ne hv ((map_eq_zero g).1 k.symm)
  rw [threeSquares_q, map_add, map_add, map_mul, map_mul, map_mul]
  have := mul_self_nonneg (g (v 0)); have := mul_self_nonneg (g (v 1)); have := mul_self_nonneg (g (v 2))
  linarith
end

/-- **(c)**: `ℝ(t)³` with `v₁² + v₂² + v₃²` carries no transition probability, although the form is positive for every
    ordering of `ℝ(t)`. -/
theorem none_functions : (∀ {E : Type*} [Field E] [LinearOrder E] [IsStrictOrderedRing E] (g : Rt →+* E) (v : Fin 3 → Rt), v ≠ 0 →
      0 < g ((threeSquares (RingHom.id Rt)).q v)) ∧ ¬ ∃ p, (threeSquares (RingHom.id Rt)).ortho.IsTransition p := by
  refine ⟨fun g v hv => threeSquares_pos g hv, ?_⟩
  rintro ⟨p, hp⟩
  obtain ⟨φ, -, -⟩ := transition_ratio (by rw [diag_dim]) hp
  have id : ∀ r : ℝ, φ (algebraMap ℝ Rt r) = r := fun r => by
    have : φ.comp (algebraMap ℝ Rt) = RingHom.id ℝ := Subsingleton.elim _ _
    exact congrArg (fun g : ℝ →+* ℝ => g r) this
  have t : Rt.t = algebraMap ℝ Rt (φ Rt.t) := φ.injective (id (φ Rt.t)).symm
  have p0 : 0 < φ Rt.t := by
    have h := Rt.t_pos
    rw [t] at h
    by_contra k
    push Not at k
    have : algebraMap ℝ Rt (φ Rt.t) ≤ 0 := by
      rcases k.lt_or_eq with k | k
      · have h1 := (Rt.t_pos.trans (Rt.t_lt (neg_pos.2 k)))
        rw [map_neg] at h1; exact (neg_pos.1 h1).le
      · rw [k, map_zero]
    exact absurd h (not_lt.2 this)
  have := Rt.t_lt p0
  rw [← t] at this
  exact lt_irrefl _ this

end Herm

end ChainLaw
