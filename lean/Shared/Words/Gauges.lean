import Shared.Words.Spaces

/-!
# Weights, gauges and transition possibilities

What
is asked of a map `p'` without the sum, and the maps `N` on the vectors that give such maps.  This file
holds definitions only.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

section
variable {L : Type*} [Lattice L] [BoundedOrder L] (O : Ortho L)

/-- (T1') and (T3), with values in `[0, ∞)`: `p'(x, P) = 0` exactly for `x ⊥ P`, and the chain law. -/
structure Ortho.IsWeighting (p : Point L → L → ℝ) : Prop where
  nonneg : ∀ x P, 0 ≤ p x P
  zero_iff : ∀ x P, p x P = 0 ↔ x.1 ≤ O.perp P
  chain : O.Chain p

/-- **A transition possibility**: (T1'), the maximum (T2') in place of the sum, and
    the chain law (T3). -/
structure Ortho.IsPossibility (p : Point L → L → ℝ) : Prop where
  nonneg : ∀ x P, 0 ≤ p x P
  le_one : ∀ x P, p x P ≤ 1
  zero_iff : ∀ x P, p x P = 0 ↔ x.1 ≤ O.perp P
  max : ∀ x P, max (p x P) (p x (O.perp P)) = 1
  chain : O.Chain p

/-- **The support**: `0` for `x ⊥ P`, and `1` otherwise -/
def Ortho.IsSupport (p : Point L → L → ℝ) : Prop :=
  ∀ x P, (x.1 ≤ O.perp P → p x P = 0) ∧ (¬ x.1 ≤ O.perp P → p x P = 1)

end

namespace Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
variable (H : Herm D V)

/-- (N1) and (N3): `N(v) = 0` only for `v = 0`, and `N(v a) = N(v) c(a)`, where `c` is the *scale*. -/
structure IsWeight (_ : Herm D V) (N : V → ℝ) (c : D → ℝ) : Prop where
  nonneg : ∀ v, 0 ≤ N v
  zero_iff : ∀ v, N v = 0 ↔ v = 0
  scale_nonneg : ∀ a, 0 ≤ c a
  scale : ∀ v a, N (v <• a) = N v * c a

/-- **A gauge**: (N1), (N3), and (N2) `N(u + w) = max (N u) (N w)` for `u ⊥ w`. -/
structure IsGauge (N : V → ℝ) (c : D → ℝ) : Prop extends H.IsWeight N c where
  max : ∀ u w, H.form u w = 0 → N (u + w) = max (N u) (N w)

/-- `p' = p_N`, that is, `p'(⟨v⟩, P) = N(v_P)/N(v)` -/
def Reads (N : V → ℝ) (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ) : Prop :=
  ∀ (v : V) (hv : v ≠ 0) (P : Submodule Dᵐᵒᵖ V) (u : V), H.IsProj P v u →
    p (line D v hv) P = N u / N v

/-- `c` is a non-archimedean absolute value, possibly trivial. -/
structure _root_.ChainLaw.IsNonarch {D : Type*} [DivisionRing D] (c : D → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ c a
  zero_iff : ∀ a, c a = 0 ↔ a = 0
  mul : ∀ a b, c (a * b) = c a * c b
  add : ∀ a b, c (a + b) ≤ Max.max (c a) (c b)

/-- The scale is trivial: one at every number other than zero. -/
def _root_.ChainLaw.IsTrivialScale {D : Type*} [DivisionRing D] (c : D → ℝ) : Prop :=
  ∀ a, a ≠ 0 → c a = 1

end Herm

end ChainLaw
