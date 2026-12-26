import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Composition division algebras over a field

A vector space `C` over a field `F` of characteristic not two, with a bilinear product that has a unit,
and a quadratic form `n` with `n(xy) = n(x) n(y)` that vanishes only at zero.  The form is given by the
symmetric bilinear form `B` with `n(x) = B(x, x)`.  The product need not be associative, and the
dimension is not restricted.  An octonion division algebra is such an algebra of dimension eight.
-/

set_option autoImplicit false

universe u v

namespace ChainLaw

/-- **A composition algebra over `F` with anisotropic norm** `n(x) = B(x, x)` -/
structure CompAlg (F : Type u) (C : Type v) [Field F] [AddCommGroup C] [Module F C] where
  mul : C →ₗ[F] C →ₗ[F] C
  one : C
  B : C →ₗ[F] C →ₗ[F] F
  symm : ∀ x y, B x y = B y x
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  norm_mul : ∀ x y, B (mul x y) (mul x y) = B x x * B y y
  aniso : ∀ x, B x x = 0 → x = 0
  one_ne : one ≠ 0
  two : (2 : F) ≠ 0

namespace CompAlg

variable {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C] (A : CompAlg F C)

/-- the norm -/
def n (x : C) : F := A.B x x

theorem n_ne {x : C} (h : x ≠ 0) : A.n x ≠ 0 := fun k => h (A.aniso x k)

theorem n_zero : A.n 0 = 0 := by unfold n; rw [map_zero]

theorem n_iff {x : C} : A.n x = 0 ↔ x = 0 := ⟨A.aniso x, fun h => by rw [h, A.n_zero]⟩

theorem n_smul (r : F) (x : C) : A.n (r • x) = r ^ 2 * A.n x := by
  unfold n; rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]; ring

theorem n_add (x y : C) : A.n (x + y) = A.n x + 2 * A.B x y + A.n y := by
  unfold n
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, A.symm y x]; ring

theorem n_mul (x y : C) : A.n (A.mul x y) = A.n x * A.n y := A.norm_mul x y

theorem one_one : A.B A.one A.one = 1 := by
  have h : A.B A.one A.one ≠ 0 := fun k => A.one_ne (A.aniso _ k)
  have := A.norm_mul A.one A.one
  rw [A.one_mul] at this
  exact (mul_left_cancel₀ h (by rw [_root_.mul_one]; exact this)).symm

theorem n_one : A.n A.one = 1 := A.one_one

/-- the form is not degenerate -/
theorem ext {x y : C} (h : ∀ z, A.B x z = A.B y z) : x = y := by
  refine sub_eq_zero.1 (A.aniso _ ?_)
  have := h (x - y)
  rw [LinearMap.map_sub₂, this, sub_self]

/-- the conjugate -/
def conj (x : C) : C := (2 * A.B x A.one) • A.one - x

theorem conj_conj (x : C) : A.conj (A.conj x) = x := by
  unfold conj
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, A.one_one, smul_eq_mul]
  module

theorem B_left (x y z : C) : A.B (A.mul x y) (A.mul x z) = A.n x * A.B y z := by
  have h := A.norm_mul x (y + z)
  rw [map_add] at h
  have h1 := A.n_add (A.mul x y) (A.mul x z)
  have h2 := A.n_add y z
  have h3 := A.n_mul x y
  have h4 := A.n_mul x z
  unfold n at h1 h2 h3 h4 ⊢
  refine mul_left_cancel₀ A.two ?_
  linear_combination h - h1 + (A.B x x) * h2 - h3 - h4

theorem exch (x y w z : C) :
    A.B (A.mul x y) (A.mul w z) + A.B (A.mul w y) (A.mul x z) = 2 * A.B x w * A.B y z := by
  have h := A.B_left (x + w) y z
  simp only [map_add, LinearMap.add_apply, A.n_add] at h
  rw [A.B_left, A.B_left] at h
  linear_combination h

theorem B_right (x w y : C) : A.B (A.mul x y) (A.mul w y) = A.n y * A.B x w := by
  have h := A.exch x y w y
  rw [A.symm (A.mul w y) (A.mul x y)] at h
  refine mul_left_cancel₀ A.two ?_
  unfold n
  linear_combination h

theorem adj_left (x y z : C) : A.B (A.mul x y) z = A.B y (A.mul (A.conj x) z) := by
  have h := A.exch x y A.one z
  rw [A.one_mul, A.one_mul] at h
  unfold conj
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, A.one_mul, map_sub, map_smul, smul_eq_mul]
  linear_combination h

theorem adj_right (x y z : C) : A.B (A.mul x y) z = A.B x (A.mul z (A.conj y)) := by
  have h := A.exch x y z A.one
  rw [A.mul_one, A.mul_one, A.symm (A.mul z y) x] at h
  unfold conj
  rw [map_sub, map_smul, A.mul_one, map_sub, map_smul, smul_eq_mul]
  linear_combination h

theorem alt_left (x y z : C) :
    A.mul (A.conj x) (A.mul y z) + A.mul (A.conj y) (A.mul x z) = (2 * A.B x y) • z := by
  refine A.ext fun w => ?_
  rw [map_add, LinearMap.add_apply, A.adj_left, A.adj_left (A.conj y), A.conj_conj, A.conj_conj,
    map_smul, LinearMap.smul_apply, A.exch y z x w, A.symm x y, smul_eq_mul]

theorem alt_right (x y z : C) :
    A.mul (A.mul z x) (A.conj y) + A.mul (A.mul z y) (A.conj x) = (2 * A.B x y) • z := by
  refine A.ext fun w => ?_
  rw [map_add, LinearMap.add_apply, A.adj_right, A.adj_right _ (A.conj x), A.conj_conj, A.conj_conj,
    map_smul, LinearMap.smul_apply, smul_eq_mul]
  have := A.exch z x w y
  rw [A.symm (A.mul w x) (A.mul z y)] at this
  linear_combination this

theorem conj_B (x y : C) : A.B (A.conj x) y = A.B x (A.conj y) := by
  unfold conj
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, map_sub, map_smul, smul_eq_mul, smul_eq_mul, A.symm A.one y]
  ring

theorem conj_mul (x y : C) : A.conj (A.mul x y) = A.mul (A.conj y) (A.conj x) := by
  refine A.ext fun z => ?_
  rw [A.conj_B, A.adj_left (A.conj y), A.conj_conj, A.adj_left x y,
    A.symm (A.conj x) (A.mul y z), A.adj_right y z, A.symm]

theorem conj_one : A.conj A.one = A.one := by
  unfold conj; rw [A.one_one]; module

theorem conj_smul (r : F) (x : C) : A.conj (r • x) = r • A.conj x := by
  unfold conj; rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; module

theorem conj_add (x y : C) : A.conj (x + y) = A.conj x + A.conj y := by
  unfold conj; rw [map_add, LinearMap.add_apply]; module

theorem conj_zero : A.conj 0 = 0 := by
  have := A.conj_smul 0 0
  rwa [zero_smul, zero_smul] at this

theorem conj_neg (x : C) : A.conj (-x) = -A.conj x := by
  have := A.conj_smul (-1) x
  rwa [neg_one_smul, neg_one_smul] at this

theorem conj_BB (x y : C) : A.B (A.conj x) (A.conj y) = A.B x y := by rw [A.conj_B, A.conj_conj]

theorem n_conj (x : C) : A.n (A.conj x) = A.n x := A.conj_BB x x

theorem conj_inj {x y : C} (h : A.conj x = A.conj y) : x = y := by
  rw [← A.conj_conj x, h, A.conj_conj]

theorem conj_ne {x : C} (h : x ≠ 0) : A.conj x ≠ 0 := fun k => h (A.conj_inj (k.trans A.conj_zero.symm))

/-- `x̄(xy) = n(x) y` -/
theorem inv_left (x y : C) : A.mul (A.conj x) (A.mul x y) = A.n x • y := by
  refine A.ext fun z => ?_
  rw [A.adj_left, A.conj_conj, A.B_left, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem inv_left' (x y : C) : A.mul x (A.mul (A.conj x) y) = A.n x • y := by
  have := A.inv_left (A.conj x) y
  rwa [A.conj_conj, A.n_conj] at this

theorem inv_right (x y : C) : A.mul (A.mul y x) (A.conj x) = A.n x • y := by
  refine A.ext fun z => ?_
  rw [A.adj_right, A.conj_conj, A.B_right, map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem inv_right' (x y : C) : A.mul (A.mul y (A.conj x)) x = A.n x • y := by
  have := A.inv_right (A.conj x) y
  rwa [A.conj_conj, A.n_conj] at this

theorem conj_mul_self (x : C) : A.mul (A.conj x) x = A.n x • A.one := by
  have := A.inv_left x A.one
  rwa [A.mul_one] at this

theorem mul_conj_self (x : C) : A.mul x (A.conj x) = A.n x • A.one := by
  have := A.inv_right x A.one
  rwa [A.one_mul] at this

theorem mul_ne {x y : C} (hx : x ≠ 0) (hy : y ≠ 0) : A.mul x y ≠ 0 := fun k => by
  have := A.n_mul x y
  rw [k, A.n_zero] at this
  exact mul_ne_zero (A.n_ne hx) (A.n_ne hy) this.symm

theorem mul_left_cancel {x y z : C} (hx : x ≠ 0) (h : A.mul x y = A.mul x z) : y = z := by
  have := A.inv_left x y
  rw [h, A.inv_left] at this
  exact (smul_right_injective C (A.n_ne hx) this).symm

theorem mul_right_cancel {x y z : C} (hx : x ≠ 0) (h : A.mul y x = A.mul z x) : y = z := by
  have := A.inv_right x y
  rw [h, A.inv_right] at this
  exact (smul_right_injective C (A.n_ne hx) this).symm

/-- the inverse -/
def inv (x : C) : C := (A.n x)⁻¹ • A.conj x

theorem mul_inv {x : C} (h : x ≠ 0) : A.mul x (A.inv x) = A.one := by
  unfold inv; rw [map_smul, A.mul_conj_self, smul_smul, inv_mul_cancel₀ (A.n_ne h), one_smul]

theorem inv_mul {x : C} (h : x ≠ 0) : A.mul (A.inv x) x = A.one := by
  unfold inv; rw [map_smul, LinearMap.smul_apply, A.conj_mul_self, smul_smul, inv_mul_cancel₀ (A.n_ne h), one_smul]

theorem inv_ne {x : C} (h : x ≠ 0) : A.inv x ≠ 0 := smul_ne_zero (inv_ne_zero (A.n_ne h)) (A.conj_ne h)

/-- `(y x⁻¹) x = y` -/
theorem mul_inv_mul {x : C} (h : x ≠ 0) (y : C) : A.mul (A.mul y (A.inv x)) x = y := by
  unfold inv
  rw [map_smul, map_smul, LinearMap.smul_apply, A.inv_right', smul_smul, inv_mul_cancel₀ (A.n_ne h), one_smul]

theorem mul_mul_inv {x : C} (h : x ≠ 0) (y : C) : A.mul (A.mul y x) (A.inv x) = y := by
  unfold inv
  rw [map_smul, A.inv_right, smul_smul, inv_mul_cancel₀ (A.n_ne h), one_smul]

theorem inv_mul_mul {x : C} (h : x ≠ 0) (y : C) : A.mul (A.inv x) (A.mul x y) = y := by
  unfold inv
  rw [map_smul, LinearMap.smul_apply, A.inv_left, smul_smul, inv_mul_cancel₀ (A.n_ne h), one_smul]

theorem mul_inv_mul' {x : C} (h : x ≠ 0) (y : C) : A.mul x (A.mul (A.inv x) y) = y := by
  unfold inv
  rw [map_smul, LinearMap.smul_apply, map_smul, A.inv_left', smul_smul, inv_mul_cancel₀ (A.n_ne h), one_smul]

theorem smul_mul (r : F) (x y : C) : A.mul (r • x) y = r • A.mul x y := by rw [map_smul, LinearMap.smul_apply]
theorem mul_smul (r : F) (x y : C) : A.mul x (r • y) = r • A.mul x y := by rw [map_smul]
theorem add_mul (x y z : C) : A.mul (x + y) z = A.mul x z + A.mul y z := by rw [map_add, LinearMap.add_apply]
theorem mul_add (x y z : C) : A.mul x (y + z) = A.mul x y + A.mul x z := by rw [map_add]
theorem sub_mul (x y z : C) : A.mul (x - y) z = A.mul x z - A.mul y z := by rw [map_sub, LinearMap.sub_apply]
theorem mul_sub (x y z : C) : A.mul x (y - z) = A.mul x y - A.mul x z := by rw [map_sub]
theorem neg_mul (x y : C) : A.mul (-x) y = -A.mul x y := by rw [map_neg, LinearMap.neg_apply]
theorem mul_neg (x y : C) : A.mul x (-y) = -A.mul x y := by rw [map_neg]
theorem zero_mul (y : C) : A.mul 0 y = 0 := by rw [map_zero, LinearMap.zero_apply]
theorem mul_zero (x : C) : A.mul x 0 = 0 := map_zero _
theorem B_smul (r : F) (x y : C) : A.B (r • x) y = r * A.B x y := by rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
theorem B_smul' (r : F) (x y : C) : A.B x (r • y) = r * A.B x y := by rw [map_smul, smul_eq_mul]
theorem B_add (x y z : C) : A.B (x + y) z = A.B x z + A.B y z := by rw [map_add, LinearMap.add_apply]
theorem B_add' (x y z : C) : A.B x (y + z) = A.B x y + A.B x z := by rw [map_add]
theorem B_zero (x : C) : A.B x 0 = 0 := map_zero _
theorem zero_B (x : C) : A.B 0 x = 0 := by rw [map_zero, LinearMap.zero_apply]

/-- the trace of a triple product does not depend on the brackets -/
theorem B_assoc (x y z : C) : A.B (A.mul (A.mul x y) z) A.one = A.B (A.mul x (A.mul y z)) A.one := by
  rw [A.adj_right, A.one_mul, A.adj_left x, A.adj_left x, A.mul_one, A.adj_right y z]

/-- the real part of a product does not depend on the order -/
theorem B_comm (x y : C) : A.B (A.mul x y) A.one = A.B (A.mul y x) A.one := by
  rw [A.adj_right, A.one_mul, A.adj_left y, A.mul_one]

/-- `x + x̄ = 2 B(x, 1)` -/
theorem add_conj (x : C) : x + A.conj x = (2 * A.B x A.one) • A.one := by unfold conj; module

theorem smul_one_inj {r s : F} (h : r • A.one = s • A.one) : r = s := by
  have := congrArg (A.B A.one) h
  rwa [A.B_smul', A.B_smul', A.one_one, _root_.mul_one, _root_.mul_one] at this

/-- the elements fixed by the conjugation are the scalars -/
theorem conj_fix {x : C} (h : A.conj x = x) : x = A.B x A.one • A.one := by
  have := A.add_conj x
  rw [h, ← two_smul F x, ← smul_smul] at this
  exact smul_right_injective C A.two this

end CompAlg

end ChainLaw
