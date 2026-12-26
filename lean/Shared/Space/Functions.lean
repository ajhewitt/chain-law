import Mathlib.RingTheory.HahnSeries.Lex
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.NoncommRing

/-!
# The ordered field `ℝ(t)`

The field `ℝ(t)` is ordered so that `t` is positive and smaller than every positive real number.  A
rational function is positive if the lowest term of its Laurent series at `0` is positive.
-/

set_option autoImplicit false

noncomputable section

open scoped LaurentSeries RatFunc

namespace ChainLaw

/-- **The field `ℝ(t)`** -/
def Rt : Type := RatFunc ℝ

namespace Rt

instance : Field Rt := inferInstanceAs (Field (RatFunc ℝ))
instance : Algebra ℝ Rt := inferInstanceAs (Algebra ℝ (RatFunc ℝ))
/-- the involution is the identity -/
instance : StarRing Rt := starRingOfComm
instance : TrivialStar Rt := ⟨fun _ => rfl⟩

/-- `t` -/
def t : Rt := (RatFunc.X : RatFunc ℝ)

/-- the Laurent series at `0`, ordered by the lowest term -/
def lau : Rt →+* Lex ℝ⸨X⸩ :=
  RingHom.comp { toFun := toLex, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    (algebraMap (RatFunc ℝ) ℝ⸨X⸩)

theorem lau_inj : Function.Injective lau := lau.injective

instance : LinearOrder Rt := LinearOrder.lift' lau lau_inj
instance : IsStrictOrderedRing Rt :=
  Function.Injective.isStrictOrderedRing lau (map_zero _) (map_one _) (fun _ _ => map_add _ _ _) (fun _ _ => map_mul _ _ _)
    Iff.rfl Iff.rfl

theorem lau_lt {a b : Rt} : a < b ↔ lau a < lau b := Iff.rfl

theorem lau_t : lau t = toLex (HahnSeries.single (1 : ℤ) (1 : ℝ)) := by
  show toLex (algebraMap (RatFunc ℝ) ℝ⸨X⸩ RatFunc.X) = _
  rw [RatFunc.coe_X]

theorem lau_real (r : ℝ) : lau (algebraMap ℝ Rt r) = toLex (HahnSeries.C r) := by
  show toLex (algebraMap (RatFunc ℝ) ℝ⸨X⸩ (algebraMap ℝ (RatFunc ℝ) r)) = _
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, ← IsScalarTower.algebraMap_apply (Polynomial ℝ) (RatFunc ℝ) ℝ⸨X⸩]
  congr 1
  simp

/-- `t` is positive -/
theorem t_pos : 0 < t := by
  rw [lau_lt, map_zero, lau_t, HahnSeries.lt_iff]
  refine ⟨1, fun j hj => ?_, ?_⟩
  · simp [HahnSeries.coeff_single_of_ne hj.ne]
  · simp

/-- and smaller than every positive real number -/
theorem t_lt {r : ℝ} (h : 0 < r) : t < algebraMap ℝ Rt r := by
  rw [lau_lt, lau_t, lau_real, HahnSeries.lt_iff]
  refine ⟨0, fun j hj => ?_, ?_⟩
  · simp [HahnSeries.coeff_single_of_ne (show j ≠ 1 by omega), HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hj.ne]
  · simp [HahnSeries.C_apply, h]

theorem t_small (n : ℕ) : (n : Rt) * t < 1 := by
  by_cases h : n = 0
  · rw [h, Nat.cast_zero, zero_mul]; exact one_pos
  have h0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h
  have h1 := t_lt (inv_pos.2 h0)
  have h2 : (0 : Rt) < n := by exact_mod_cast Nat.pos_of_ne_zero h
  have h3 := mul_lt_mul_of_pos_left h1 h2
  rwa [map_inv₀, map_natCast, mul_inv_cancel₀ h2.ne'] at h3

end Rt

end ChainLaw
