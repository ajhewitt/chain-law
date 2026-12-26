import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Euclidean Jordan algebras

The setting of `Geometry.jordan_lattice` and `Geometry.jordan_model`.  This file holds definitions only.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw

/-- **A Euclidean Jordan algebra** on a real inner product space `V`, with the inner product
    `⟨a, b⟩ = tr(a ∘ b)`: a commutative bilinear product `a ∘ b` with a unit and with
    `a ∘ (a² ∘ b) = a² ∘ (a ∘ b)`, for which `⟨a ∘ b, c⟩ = ⟨b, a ∘ c⟩`.  The field on idempotents says that
    `tr a = ⟨a, 1⟩` is the trace of the algebra: it is one at every minimal idempotent. -/
structure EuclideanJordan (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  mul : V →ₗ[ℝ] V →ₗ[ℝ] V
  one : V
  comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  jordan : ∀ a b, mul a (mul (mul a a) b) = mul (mul a a) (mul a b)
  assoc : ∀ a b c, ⟪mul a b, c⟫_ℝ = ⟪b, mul a c⟫_ℝ
  trace : ∀ c, mul c c = c → c ≠ 0 → (∀ d, mul d d = d → mul c d = d → d = 0 ∨ d = c) → ⟪c, one⟫_ℝ = 1

namespace EuclideanJordan

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : EuclideanJordan V)

/-- **the idempotents** -/
def Idem : Type _ := {P : V // J.mul P P = P}

/-- **a minimal idempotent**: it is not zero, and `c ∘ d = d` for an idempotent `d` only if `d = 0` or `d = c` -/
structure IsMinimal (c : V) : Prop where
  idem : J.mul c c = c
  ne : c ≠ 0
  min : ∀ d, J.mul d d = d → J.mul c d = d → d = 0 ∨ d = c

/-- **`U_P = 2 L_P² - L_P`**, where `L_P a = P ∘ a` -/
def U (P : V) : V →ₗ[ℝ] V := (2 : ℝ) • (J.mul P ∘ₗ J.mul P) - J.mul P

theorem U_apply (P v : V) : J.U P v = (2 : ℝ) • J.mul P (J.mul P v) - J.mul P v := rfl

end EuclideanJordan

end ChainLaw
