import Geometry.Proofs.Grades.VanishingExample
import Geometry.Proofs.Spaces.Average
import Geometry.Proofs.Spaces.RenormC0
import Geometry.Results
import Geometry.Words.Moufang

/-!
# Geometry: the limits

Where the results end.  Below dimension three the chain law says little.  The rule for sums and the chain law do
not follow from each other.  Some geometries carry no such numbers, and one carries two kinds.  Without the rule
for sums each of the three cases occurs, and in one of them the plane need not be classical.  These are
statements, and `Geometry/Proofs.lean` has their proofs.
-/

set_option autoImplicit false

universe u v w

open scoped RightActions Quaternion InnerProductSpace ENNReal

namespace Geometry

open ChainLaw ChainLaw.Herm

/-! ### Below dimension three -/

/-- **Dimension two.**  In dimension two every map with (T1) and (T2) has (T3); so `1` for `x ≤ P`, `0` for
    `x ⊥ P` and `1/2` otherwise is a transition probability on every anisotropic plane.  On `𝔽₃²`, of
    characteristic `3`, there is another one with `p(x, y) = 1/3` and `p(y, x) = 1/2`. -/
def dimension_two : Prop :=
  (∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V), Module.finrank Dᵐᵒᵖ V = 2 →
    (∀ p, H.ortho.IsT1 p → (∀ x P, p x P + p x (H.ortho.perp P) = 1) → H.ortho.IsTransition p) ∧
      H.ortho.IsTransition H.ortho.half) ∧
  Module.finrank F3ᵐᵒᵖ (Fin 2 → F3) = 2 ∧ ¬ CharZero F3 ∧ three.ortho.IsTransition three.ortho.half ∧
    ∃ p, three.ortho.IsTransition p ∧ ∃ x y : Point (Submodule F3ᵐᵒᵖ (Fin 2 → F3)), p x y.1 = 1 / 3 ∧ p y x.1 = 1 / 2

/-- **Lattices of rank two.**  In a lattice of rank two every map that is `1` on `x` itself and on the whole,
    and vanishes exactly at orthogonal pairs, is a grade. -/
def rank_two : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (g : Point L → L → ℝ),
    (∀ P : L, P = ⊥ ∨ P = ⊤ ∨ IsAtom P) → (∀ x P, 0 ≤ g x P) → (∀ x P, g x P ≤ 1) →
    (∀ x P, g x P = 0 ↔ x.1 ≤ O.perp P) →
  (∀ x : Point L, g x x.1 = 1) → (∀ x, g x ⊤ = 1) → O.IsGrade g

/-! ### The sums and the chain law -/

/-- **The sums and the chain law are independent.**  On `ℚ³` with the standard form: (a) `1/2` between lines
    that are neither equal nor orthogonal has (T1), (T2) and not (T3); (b) so has `f(t) = t²/(t² + (1-t)²)`
    applied to the Born weight; (c) the square of the Born weight has (T1), (T3) and not (T2), with
    `(2/3)² + (1/3)² = 5/9`. -/
def sums_and_chain_law : Prop :=
  (Q111.ortho.IsT1 Q111.ortho.half ∧ (∀ x P, Q111.ortho.half x P + Q111.ortho.half x (Q111.ortho.perp P) = 1) ∧
    ¬ Q111.ortho.Chain Q111.ortho.half) ∧
  (Q111.ortho.IsT1 (fun x P => bornStd x P ^ 2 / (bornStd x P ^ 2 + (1 - bornStd x P) ^ 2)) ∧
    (∀ x P, bornStd x P ^ 2 / (bornStd x P ^ 2 + (1 - bornStd x P) ^ 2) +
      bornStd x (Q111.ortho.perp P) ^ 2 / (bornStd x (Q111.ortho.perp P) ^ 2 + (1 - bornStd x (Q111.ortho.perp P)) ^ 2) = 1) ∧
    ¬ Q111.ortho.Chain (fun x P => bornStd x P ^ 2 / (bornStd x P ^ 2 + (1 - bornStd x P) ^ 2))) ∧
  (Q111.ortho.IsT1 (fun x P => bornStd x P ^ 2) ∧ Q111.ortho.Chain (fun x P => bornStd x P ^ 2) ∧
    ∃ x P, bornStd x P ^ 2 + bornStd x (Q111.ortho.perp P) ^ 2 = 5 / 9)

/-- the lattice of the subspaces of `ℚ(√2)³` -/
abbrev L3 : Type := Submodule Q2ᵐᵒᵖ (Fin 3 → Q2)

/-- **The average of two transition probabilities.**  On `ℚ(√2)³` let `p = (p₊ + p₋)/2`.  It has (T1) and (T2),
    it is additive on orthogonal subspaces and symmetric, and it violates (T3): the difference
    `p(x, Q) - p(x, P) p(x_P, Q)` is `2bb'`, and for `v = (1, 1 + √2, 1)`, `P = ⟨e₁, e₂⟩`, `Q = ⟨e₁⟩` the two
    numbers are `5/17` and `6/17`. -/
def average : Prop :=
  R2.ortho.IsT1 pAvg ∧ (∀ x P, pAvg x P + pAvg x (R2.ortho.perp P) = 1) ∧
    (∀ x P Q, P ≤ R2.ortho.perp Q → pAvg x (P ⊔ Q) = pAvg x P + pAvg x Q) ∧
  (∀ x y, pAvg x y.1 = pAvg y x.1) ∧
  (∀ (x : Point L3) (P Q : L3), Q ≤ P → ¬ x.1 ≤ R2.ortho.perp P → ∀ y : Point L3, y.1 = R2.ortho.foot x.1 P →
    pAvg x Q - pAvg x P * pAvg y Q = 2 * (R2.ratio x P).irr * (R2.ratio y Q).irr) ∧
  (∃ (x y : Point L3) (P Q : L3), Q ≤ P ∧ y.1 = R2.ortho.foot x.1 P ∧ pAvg x Q = 5 / 17 ∧
    pAvg x P * pAvg y Q = 6 / 17) ∧ ¬ R2.ortho.Chain pAvg

/-- **The states of the average.**  Let `S` be the set of the `σ`-convex combinations of the states `p(x, ·)`.
    `p(x, ·)` is the only state in `S` that is `1` at the atom `x`, the pure states are exactly the `p(x, ·)`,
    they correspond to the atoms, `S` determines the order, and minimal disturbance holds,
    `p(x, x_P) = p(x, P)`. -/
def average_states : Prop :=
  (∀ s ∈ Mixtures pAvg, ∀ x : Point L3, s x.1 = 1 → s = pAvg x) ∧
    (Mixtures pAvg).extremePoints ℝ = Set.range pAvg ∧ Function.Injective pAvg ∧
  (∀ P Q : L3, P ≤ Q ↔ ∀ s ∈ Mixtures pAvg, s P = 1 → s Q = 1) ∧
  ∀ (x y : Point L3) (P : L3), y.1 = R2.ortho.foot x.1 P → pAvg x y.1 = pAvg x P

/-- **The average has no filters.**  For the plane `A = ⟨(1, √2, 1)⟩^⊥` no linear map takes every `p(x, ·)` with
    `x` not orthogonal to `A` to `p(x, A) p(y, ·)` for an atom `y ≤ A` with `p(x, y) = p(x, A)`, as a filter
    would. -/
def average_no_filter : Prop := ∃ A : L3, ¬ ∃ θ : (L3 → ℝ) →ₗ[ℝ] (L3 → ℝ), ∀ x : Point L3, ¬ x.1 ≤ R2.ortho.perp A →
  ∃ y : Point L3, y.1 ≤ A ∧ pAvg x y.1 = pAvg x A ∧ θ (pAvg x) = pAvg x A • pAvg y

/-! ### Geometries that carry no such numbers, or two -/

/-- **Scalars that carry none.**  (a) `ℚ³` with `v₁² + v₂² - 3v₃²` carries no transition probability.  (b) If
    `-1` is a sum of squares in a field with the identity as involution, no anisotropic space of dimension at
    least three over it does; in `ℚ_ℓ` it is one, for every prime `ℓ`.  (c) `ℝ(t)³` with `v₁² + v₂² + v₃²`
    carries none, although the form is positive for every ordering of `ℝ(t)`. -/
def no_numbers : Prop :=
  (¬ ∃ p, Q11m3.ortho.IsTransition p) ∧
  (∀ {F : Type u} {V : Type v} [Field F] [StarRing F] [TrivialStar F] [AddCommGroup V] [Module Fᵐᵒᵖ V]
    [FiniteDimensional Fᵐᵒᵖ V] (H : Herm F V),
    3 ≤ Module.finrank Fᵐᵒᵖ V → IsSumSq (-1 : F) → ¬ ∃ p, H.ortho.IsTransition p) ∧
  (∀ (ℓ : ℕ) [Fact ℓ.Prime], IsSumSq (-1 : ℚ_[ℓ])) ∧
  (∀ {E : Type u} [Field E] [LinearOrder E] [IsStrictOrderedRing E] (g : Rt →+* E) (v : Fin 3 → Rt), v ≠ 0 →
    0 < g ((threeSquares (RingHom.id Rt)).q v)) ∧
  ¬ ∃ p, (threeSquares (RingHom.id Rt)).ortho.IsTransition p

/-- **No rational space.**  No space of infinite dimension over `ℚ` with a positive definite symmetric form is
    orthomodular, for instance the finite sequences with the standard form. -/
def no_rational_space : Prop := ∀ {V : Type v} [AddCommGroup V] [Module ℚᵐᵒᵖ V] (H : Herm ℚ V),
    (∀ v, v ≠ 0 → 0 < H.q v) → ¬ FiniteDimensional ℚᵐᵒᵖ V → ¬ H.IsOrthomodular

/-- **Scalars that carry two.**  On `ℚ(√2)³` with the standard form there are exactly two transition
    probabilities, from the two embeddings of `ℚ(√2)` in `ℝ`; an automorphism of the lattice that commutes with
    `⊥` exchanges them; for `v = (1, 1 + √2, 0)` and `P = ⟨e₁⟩` they are `1/(4 + 2√2)` and `1/(4 - 2√2)`.  For
    `v₁² + √2 v₂² + v₃²` there is exactly one. -/
def two_embeddings : Prop :=
  (∀ p, R2.ortho.IsTransition p ↔ p = pPlus ∨ p = pMinus) ∧
  (∃ E : L3 ≃o L3, (∀ P, E (R2.ortho.perp P) = R2.ortho.perp (E P)) ∧ ∀ x P, pPlus (ptMap E x) (E P) = pMinus x P) ∧
  (∃ x P, pPlus x P = 1 / (4 + 2 * √2) ∧ pMinus x P = 1 / (4 - 2 * √2)) ∧ ∃! p, R2'.ortho.IsTransition p

/-! ### All three cases occur -/

open Herm in
/-- **Case (M).**  On every orthocomplemented projective plane the support is a grade in case (M).  So is every
    transition possibility; on the rational plane of `v₁² + v₂² + 3v₃²` there is one with the value `1/3`. -/
def maximum_occurs : Prop := (∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}, O.IsPlane →
    O.IsGrade O.supp ∧ O.CaseM O.supp ∧ ∀ x P, (x.1 ≤ O.perp P → O.supp x P = 0) ∧
    (¬ x.1 ≤ O.perp P → O.supp x P = 1)) ∧
  (∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (g : Point L → L → ℝ), O.IsPlane →
    O.IsPossibility g → O.IsGrade g ∧ O.CaseM g) ∧
  ∃ g, Q113.ortho.IsPlane ∧ Q113.ortho.IsGrade g ∧ Q113.ortho.CaseM g ∧ ∃ x P, g x P = 1 / 3

open Vanishing Herm in
/-- **Case (V) on a classical plane.**  On `ℚ³` with `q(v) = v₁² + v₂² + 3v₃²` let `p` be the Born weight and
    `g = p |p|₃²`.  Then `g` is a strict grade; for the point `a` of `e₁`, the line `l` of `e₁` and `e₂`, and
    the orthogonal points `y_k = ⟨(1, 3ᵏ, 0)⟩`, `y_k' = ⟨(-3ᵏ, 1, 0)⟩` of `l`, `g(a, y_k) = 1/(1 + 9ᵏ)` and
    `g(a, y_k') = 9⁻ᵏ/(1 + 9ᵏ)`; so `h(a, l) = 0`, and `g` is in case (V), on a plane that carries the
    transition probability `p`. -/
def vanishing_occurs : Prop := Q113.ortho.IsPlane ∧ (Q113.ortho.IsTransition fun x P => ((bornQ x P : ℚ) : ℝ)) ∧
  (∀ x P, Vanishing.g x P = ((bornQ x P : ℚ) : ℝ) * ((padicNorm 3 (bornQ x P) : ℚ) : ℝ) ^ 2) ∧
    Q113.ortho.IsGrade Vanishing.g ∧ (∀ x P, Vanishing.g x P = 1 → x.1 ≤ P) ∧
  (∀ k : ℕ, 1 ≤ k → (y k).1 ≤ l ∧ (y' k).1 = l ⊓ Q113.ortho.perp (y k).1 ∧
    Vanishing.g a (y k).1 = 1 / (1 + 9 ^ k) ∧ Vanishing.g a (y' k).1 = (9 ^ k)⁻¹ / (1 + 9 ^ k)) ∧
  Q113.ortho.hRow Vanishing.g a l = 0 ∧ Q113.ortho.CaseV Vanishing.g

open Cardinal in
/-- **Case (V) on a plane that is not classical.**  There is an orthocomplemented projective plane with as many
    points as there are real numbers that is not a Moufang plane, with a symmetric strict grade `g`, such that
    for `K = ℝ, ℂ, ℍ, 𝕆` and every `γ > 0` the plane `KP²` embeds in it so that `∨`, `∧` and `⊥` are kept and
    `g` restricts to the `γ`-th power of the standard weight.  Its grade is in case (V). -/
def not_classical : Prop := ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L) (O : Ortho L) (g : Point L → L → ℝ),
    O.IsPlane ∧ #(Point L) = 𝔠 ∧ ¬ IsMoufang L ∧
  O.IsGrade g ∧ (∀ x y : Point L, g x y.1 = g y x.1) ∧ (∀ x P, g x P = 1 → x.1 ≤ P) ∧
  (∀ γ : ℝ, 0 < γ → (std ℝ (Fin 3)).ortho.Restricts (fun x P => stdProb ℝ (Fin 3) x P ^ γ) O g ∧
    (std ℂ (Fin 3)).ortho.Restricts (fun x P => stdProb ℂ (Fin 3) x P ^ γ) O g ∧
    (std ℍ (Fin 3)).ortho.Restricts (fun x P => stdProb ℍ (Fin 3) x P ^ γ) O g ∧
      OP2.plane.lat.Restricts (fun x P => OP2.std x P ^ γ) O g) ∧
  (∀ a l, IsLine l → a.1 ≤ l → O.hRow g a l = 0) ∧ ∀ a b : Point L, a.1 ≤ O.perp b.1 → O.mPair g a b = 0

/-- **Products.**  On the product of two lattices there is a grade that is the `γ₁`-th power of a transition
    probability on the points of the factor on the left and the `γ₂`-th power of one on those of the second.
    (An example are two copies of the subspaces of `ℂ³`.) -/
def products : Prop := ∀ {L₁ : Type u} {L₂ : Type v} [Lattice L₁] [BoundedOrder L₁] [Lattice L₂]
    [BoundedOrder L₂] {O₁ : Ortho L₁} {O₂ : Ortho L₂} (p₁ : Point L₁ → L₁ → ℝ)
  (p₂ : Point L₂ → L₂ → ℝ), O₁.IsTransition p₁ → O₂.IsTransition p₂ → ∀ γ₁ γ₂ : ℝ, 0 < γ₁ → 0 < γ₂ →
    ∃ g : Point (L₁ × L₂) → L₁ × L₂ → ℝ, (O₁.prod O₂).IsGrade g ∧
    (∀ a P, g (Ortho.inl a) P = p₁ a P.1 ^ γ₁) ∧ ∀ b P, g (Ortho.inr b) P = p₂ b P.2 ^ γ₂

/-! ### A test for every pure state -/

/-- **The symmetry is needed.**  There is a state space of dimension four in which every pure state has a test as in
    `StateSpace.Tests`, while the probabilities are not symmetric, and some no leaves of a pure state a state that is not
    pure.  The convex body is a triangle that is thickened to a pillow. -/
def symmetry_needed : Prop := ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (M : StateSpace W),
    Module.finrank ℝ W = 4 ∧ Nonempty M.Tests ∧ ∀ T : M.Tests, ¬ T.Symmetric ∧
  ∃ x ∈ M.pure, ∃ y ∈ M.pure, x ≠ y ∧ ¬ ∃ r : ℝ, ∃ z ∈ M.pure, T.no x y = r • z

/-! ### Conditions -/

/-- **(H) can fail.**  Axioms 2, 4 and 7 do not imply (H): on `c₀` with the norm of `smooth_norm` the pure
    states span `W`, and (H) fails. -/
def H_can_fail : Prop := ∃ A : Postulate (NBall.states C0.X) (NBall.lat C0.X),
    Submodule.span ℝ (NBall.states C0.X).pure = ⊤ ∧ ¬ A.H

open TestSpace in
/-- **Condition (a) of `test_spaces` cannot be dropped**: the tests `{a, b, c}` and `{a, b, d}` form an
    algebraic test space whose logic is the Boolean algebra with eight elements, a product of three two-element
    lattices, but `c ≤ [{d}]`, and there is no family with (S) and (C). -/
def condition_a_needed : Prop := ∃ (S : TestSpace (Fin 4)) (h : S.Algebraic), S.tests = {{0, 1, 2}, {0, 1, 3}} ∧
    out h 2 ≤ out h 3 ∧ (¬ ∃ δ, IsFamily h δ) ∧
  ∃ (F : Fin 3 → Type) (_ : ∀ i, Lattice (F i)) (_ : ∀ i, BoundedOrder (F i)) (O : ∀ i, Ortho (F i)),
    (∀ i, (O i).IsTwo) ∧ Nonempty (Rep h F O)

end Geometry
