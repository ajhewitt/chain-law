import Geometry.Proofs.Grades.Lattices
import Geometry.Proofs.Grades.Orthogeometry
import Geometry.Proofs.Planes.ModelPlanes
import Geometry.Proofs.Planes.ProductLattice
import Geometry.Proofs.Planes.TestProduct
import Geometry.Proofs.Spaces.Diag
import Geometry.Proofs.Spaces.Extras
import Geometry.Proofs.Spaces.InfiniteStates
import Geometry.Proofs.Spaces.StandardStates
import Geometry.Words.Algebras
import Geometry.Words.Jordan

/-!
# Geometry: the results

* **With the rule for sums.**  A plane that carries a transition probability is a part of the real, complex,
  quaternionic or octonion plane, and the numbers are those of that plane (`planes`).  The scalars of a space that
  carries one can be embedded densely in `ℝ`, `ℂ` or `ℍ`, and the numbers are the Born weight (`spaces`).
* **Without the rule for sums** there are exactly three cases (`three_cases`): the maximum takes the place of the sum,
  or a power of the numbers is a transition probability, or on every line there are orthogonal points that both have
  numbers as small as you like.
* **The premises as results.**  If every pure state has a test, with symmetric probabilities, then what a no leaves of a
  pure state is pure (`purity`), the states are those of a Euclidean Jordan algebra (`jordan_algebra`), and von
  Neumann's projection postulate comes out (`postulate_from_tests`).  The chain law comes out of the postulate
  (`postulate`).  With three exclusive states and no separate parts there is a list of these algebras (`algebras`).
  And the geometry comes out of tests alone (`test_spaces`).

This file holds statements: `Geometry/Proofs.lean` has a proof for each, and prints the axioms on which it
rests.  More results are in `Geometry/Further.lean`, and `Geometry/Limits.lean` shows where these end.

Where the words are: the numbers that tell the three cases apart, `h(a, l)`, which is the infimum of the larger
of `g(a, y)` and `g(a, y')` for orthogonal points `y`, `y'` of the line `l`, and its companion `m(a, b)`, are
`O.hRow` and `O.mPair` in `Shared/Words/Grades.lean`; the lattice of subspaces `Herm.ortho` in
`Shared/Space/Basic.lean`; the standard spaces `std` in `Shared/Space/Standard.lean`; `Ortho.Classical`, that
is, a part of one of the four classical planes, and `Ortho.IsStandard` in `Shared/Plane/Main.lean`; the octonion
plane `OP2.plane` in `Shared/Plane/OctPlane.lean`; and the planes of matrices over a composition algebra,
`JData` and `JIdem`, in `Geometry/Proofs/Planes/JPlane.lean` and `Geometry/Proofs/Planes/JIdem.lean`.
-/

set_option autoImplicit false

universe u v w

open scoped RightActions Quaternion InnerProductSpace ENNReal

namespace Geometry

open ChainLaw ChainLaw.Herm

/-! ### With the rule for sums: planes -/

/-- **The four classical planes.**  An orthocomplemented projective plane carries a transition probability if
    and only if it is classical.  Every transition probability on it is then symmetric, and it is the
    restriction of the standard one along an embedding onto a subplane of `ℝP²`, `ℂP²`, `ℍP²` or `𝕆P²` closed
    under `∨`, `∧` and `⊥`. -/
def planes : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}, O.IsPlane →
    ((∃ p, O.IsTransition p) ↔ O.Classical) ∧ ∀ p, O.IsTransition p → (∀ x y : Point L, p x y.1 = p y x.1) ∧
    O.IsStandard p

/-- **Coordinates.**  Let `p` be a transition probability on an orthocomplemented projective plane `L`.  There
    are a subfield `F` of `ℝ`, a composition algebra `C` of finite dimension over `F` with positive definite
    norm and `Γ = diag(1, γ₂, γ₃)`, `γ₂, γ₃ > 0`, such that `L` is the lattice of idempotents of `H₃(C, Γ)`,
    with `p(x, P) = tr(x ∘ P)`.  (a) If `C` is associative, `L` is the lattice of subspaces of `V = C³` with
    `⟨u, v⟩ = ∑ γᵢ ūᵢ vᵢ` (`D` is `C` as a division ring).  (b) If it is not, `C` is an octonion division
    algebra: its dimension is `8`. -/
def coordinates : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (p : Point L → L → ℝ),
    O.IsPlane → O.IsTransition p →
  ∃ (F : Subfield ℝ) (C : Type) (_ : AddCommGroup C) (_ : Module F C) (J : JData F C), Module.Finite F C ∧
    (∀ c, c ≠ 0 → 0 < ((J.n c : F) : ℝ)) ∧ J.g 0 = 1 ∧
    (∀ i, 0 < ((J.g i : F) : ℝ)) ∧
    (∃ e : L ≃o JIdem J, (∀ P, e (O.perp P) = (JIdem.ortho J).perp (e P)) ∧
      ∀ x P, p x P = ((J.tr (J.jordan (e x.1).x (e P).x) : F) : ℝ)) ∧
    ((∀ x y z, J.mul (J.mul x y) z = J.mul x (J.mul y z)) → ∃ (D : Type) (_ : DivisionRing D) (_ : StarRing D)
      (c : C ≃ D) (H : Herm D (Fin 3 → D)),
      (∀ x y, c (x + y) = c x + c y) ∧ (∀ x y, c (J.mul x y) = c x * c y) ∧ (∀ x, c (J.conj x) = star (c x)) ∧
      (∀ u v, H.form u v = ∑ i, c (J.g i • J.one) * (star (u i) * v i)) ∧ ∃ e : L ≃o Submodule Dᵐᵒᵖ (Fin 3 → D),
        ∀ P, e (O.perp P) = H.ortho.perp (e P)) ∧
    ((¬ ∀ x y z, J.mul (J.mul x y) z = J.mul x (J.mul y z)) → Module.finrank F C = 8)

/-- **Octonion planes.**  Let `φ : F → ℝ` be admissible, that is, `φ ∘ n` is positive on `C ∖ {0}` and the
    `φ(γᵢ)` have one sign.  Then `p_φ(x, P) = φ(tr(x ∘ P))` is a transition probability, and it is the
    restriction of that of `𝕆P²` along an embedding.  (`C` is any composition algebra of finite dimension.) -/
def octonion_weight : Prop := ∀ {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C] [Module.Finite F C]
    (J : JData F C) (φ : F →+* ℝ),
  (∀ c, c ≠ 0 → 0 < φ (J.n c)) → ((∀ i, 0 < φ (J.g i)) ∨ ∀ i, φ (J.g i) < 0) →
    (JIdem.ortho J).IsTransition (fun x P => φ (J.tr (J.jordan x.1.x P.x))) ∧
      (JIdem.ortho J).Restricts (fun x P => φ (J.tr (J.jordan x.1.x P.x))) OP2.plane.lat OP2.std

/-- **Octonion planes have no other numbers.**  Every transition probability on the plane is `p_φ` for exactly
    one admissible `φ`.  In particular the plane carries one if and only if `F` has an admissible embedding in
    `ℝ`. -/
def octonion_weight_only : Prop := ∀ {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C]
    [Module.Finite F C]
    (J : JData F C),
  (∀ p, (JIdem.ortho J).IsTransition p ↔ ∃! φ : F →+* ℝ, J.Admissible φ ∧ p = fun x P =>
    φ (J.tr (J.jordan x.1.x P.x))) ∧
  ((∃ p, (JIdem.ortho J).IsTransition p) ↔ ∃ φ : F →+* ℝ, J.Admissible φ)

/-! ### With the rule for sums: spaces -/

/-- **Real, complex and quaternionic spaces.**  Let `n ≥ 3`, and let `p` be a transition probability on `V`.
    Then `D` has characteristic `0`, and for `K = ℝ`, `ℂ` or `ℍ` there is an injective ring homomorphism
    `φ : D → K` with dense image with (i) `φ(q(w)⁻¹ q(v)) > 0`, (ii) `φ(q(v)⁻¹ a* q(v))` is the conjugate of
    `φ(a)`, (iii) `p(⟨v⟩, P) = φ(q(v)⁻¹ q(v_P))`.  (`H.Fits p φ` holds all of this.) -/
def spaces : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)
  (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ), 3 ≤ Module.finrank Dᵐᵒᵖ V → H.ortho.IsTransition p →
    CharZero D ∧ ((∃ φ : D →+* ℝ, H.Fits p φ) ∨ (∃ φ : D →+* ℂ, H.Fits p φ) ∨ ∃ φ : D →+* ℍ, H.Fits p φ)

/-- **The scalars are unique.**  The absolute value `a ↦ |φ(a)|` is determined by `p`, and `K` is, up to an
    isomorphism that keeps the absolute value, the completion of `D` for it: two such homomorphisms differ by
    one. -/
def spaces_unique : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)
  (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ) {K K' : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K]
    [StarRing K] [Scalars K] [CompleteSpace K]
  [NormedDivisionRing K'] [NormedAlgebra ℝ K'] [StarRing K'] [Scalars K'] [CompleteSpace K'] (φ : D →+* K)
    (ψ : D →+* K'), 3 ≤ Module.finrank Dᵐᵒᵖ V →
    H.Fits p φ → H.Fits p ψ → (∀ a, ‖φ a‖ = ‖ψ a‖) ∧ ∃ σ : K ≃+* K', (∀ z, ‖σ z‖ = ‖z‖) ∧ ∀ a, σ (φ a) = ψ a

/-- **The Born weight.**  If `φ(q(w)⁻¹ q(v)) > 0` for all nonzero `v`, `w`, then
    `p_φ(⟨v⟩, P) = φ(q(v)⁻¹ q(v_P))` is well defined, and it is a transition probability.  `K` stands for `ℝ`,
    `ℂ` and `ℍ`, which have the instances that are asked here.  The dimension does not matter. -/
def born_weight : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] [Nontrivial V] (H : Herm D V)
  {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] (φ : D →+* K), H.Positive φ →
    ∃ p, H.Born φ p ∧ H.ortho.IsTransition p ∧ ∀ p', H.Born φ p' → p' = p

/-- **The Born weight and the conjugation.**  For such a `φ` the number `φ(q(v)⁻¹ a* q(v))` is the conjugate of
    `φ(a)`, (ii) of `spaces`.  The dimension of `V` may be infinite. -/
def born_weight_conjugation : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V]
    (H : Herm D V)
  {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] (φ : D →+* K), H.Positive φ →
    ∀ (v : V) (a : D), v ≠ 0 → φ ((H.q v)⁻¹ * star a * H.q v) = star (φ a)

/-- **When two Born weights agree.**  For two such homomorphisms, `p_φ = p_ψ` if and only if `|φ| = |ψ|`. -/
def born_weight_same : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)
  {K K' : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] [NormedDivisionRing K']
    [NormedAlgebra ℝ K'] [StarRing K'] [Scalars K']
  (φ : D →+* K) (ψ : D →+* K') (p p' : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ),
    3 ≤ Module.finrank Dᵐᵒᵖ V → H.Positive φ → H.Positive ψ →
    H.Born φ p → H.Born ψ p' → (p = p' ↔ ∀ a, ‖φ a‖ = ‖ψ a‖)

/-- **Into the standard space.**  In the situation of `spaces` fix `e ≠ 0` and an orthogonal basis `e₁, …, eₙ`,
    and put `dᵢ = φ(q(e)⁻¹ q(eᵢ)) > 0`.  The map `Φ(∑ eᵢ aᵢ) = (√dᵢ φ(aᵢ))` into `Kⁿ` is injective and additive,
    `Φ(v a) = Φ(v) φ(a)`, it carries the form `q(e)⁻¹⟨u, w⟩` to the standard one, `Φ(v_P)` is the orthogonal
    projection of `Φ(v)` on the span of `Φ(P)`, and `p(⟨v⟩, P) = ‖Φ(v_P)‖²/‖Φ(v)‖²`.  If `φ` is onto, `Φ` is a
    bijection and carries the lattice of subspaces of `V` onto that of `Kⁿ`. -/
def into_the_standard_space : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)
  {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] (φ : D →+* K)
    (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ), H.Fits p φ →
  ∀ {ι : Type} [Fintype ι] (b : ι → V) (e : V), H.OrthoBasis b → e ≠ 0 → ∃ d : ι →
    ℝ, (∀ i, 0 < d i ∧ φ ((H.q e)⁻¹ * H.q (b i)) = algebraMap ℝ K (d i)) ∧
    let Φ : V → ι → K := H.toStd φ b d
    (∀ l : ι → D, Φ (∑ i, b i <• l i) = fun i => algebraMap ℝ K (√(d i)) * φ (l i)) ∧ Function.Injective Φ ∧
      (∀ u v, Φ (u + v) = Φ u + Φ v) ∧
      (∀ v a, Φ (v <• a) = Φ v <• φ a) ∧ (∀ u w, ∑ i, star (Φ u i) * Φ w i = φ ((H.q e)⁻¹ * H.form u w)) ∧
      (∀ P v u, H.IsProj P v u → (std K ι).IsProj (Submodule.span Kᵐᵒᵖ (Φ '' P)) (Φ v) (Φ u)) ∧
      (∀ v (hv : v ≠ 0) P u, H.IsProj P v u → p (line D v hv) P = (∑ i, ‖Φ u i‖ ^ 2) / ∑ i, ‖Φ v i‖ ^ 2) ∧
      (Function.Surjective φ → Function.Surjective Φ ∧
        ∃ E : Submodule Dᵐᵒᵖ V ≃o Submodule Kᵐᵒᵖ (ι → K), (∀ P, E P = Submodule.span Kᵐᵒᵖ (Φ '' P)) ∧
          ∀ P, E (H.ortho.perp P) = (std K ι).ortho.perp (E P))

/-- **Transition probabilities are symmetric**: `p(x, y) = p(y, x)` for all lines. -/
def symmetric : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)
  (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ), 3 ≤ Module.finrank Dᵐᵒᵖ V → H.ortho.IsTransition p →
    ∀ x y, p x y.1 = p y x.1

/-! ### Without the rule for sums: three cases -/

/-- **Three cases.**  A grade on an orthocomplemented projective plane is in one of three cases.  (M)
    `h = m = 1` throughout and `g(x, P ∨ Q) = max{g(x, P), g(x, Q)}` for `P ⊥ Q`.  (A) `g^α` is a transition
    probability for one `α > 0`; then `h = m = 2^(-1/α)` throughout, the grade is symmetric and strict, and the
    plane is classical, with `g^α` the standard weight.  (V) `h = m = 0` throughout. -/
def three_cases : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (g : Point L → L → ℝ),
    O.IsPlane → O.IsGrade g →
  ((∀ a l, IsLine l → a.1 ≤ l → O.hRow g a l = 1) ∧ (∀ a b : Point L, a.1 ≤ O.perp b.1 → O.mPair g a b = 1) ∧
      ∀ x P Q, P ≤ O.perp Q → g x (P ⊔ Q) = max (g x P) (g x Q)) ∨
  (∃! α : ℝ, 0 < α ∧ O.IsTransition fun x P => g x P ^ α) ∧ (∀ α : ℝ, 0 < α → O.IsTransition (fun x P => g x P ^ α) →
      (∀ a l, IsLine l → a.1 ≤ l → O.hRow g a l = 2 ^ (-1 / α)) ∧
        (∀ a b : Point L, a.1 ≤ O.perp b.1 → O.mPair g a b = 2 ^ (-1 / α)) ∧
      (∀ x y : Point L, g x y.1 = g y x.1) ∧ (∀ x P, g x P = 1 → x.1 ≤ P) ∧ O.Classical ∧ O.IsStandard fun x P =>
        g x P ^ α) ∨
  ((∀ a l, IsLine l → a.1 ≤ l → O.hRow g a l = 0) ∧ ∀ a b : Point L, a.1 ≤ O.perp b.1 → O.mPair g a b = 0)

/-- **One line decides.**  One point `a` and one line `l` through it decide the case: it is (M), (A) or (V)
    according as `h(a, l) = 1`, `0 < h(a, l) < 1` or `h(a, l) = 0`; so exactly one of them holds. -/
def one_line_decides : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (g : Point L → L → ℝ),
    O.IsPlane → O.IsGrade g → ∀ (a : Point L) (l : L), IsLine l → a.1 ≤ l →
  (O.CaseM g ↔ O.hRow g a l = 1) ∧ ((∃ α : ℝ, 0 < α ∧ O.IsTransition fun x P => g x P ^ α) ↔ 0 < O.hRow g a l ∧
    O.hRow g a l < 1) ∧ (O.CaseV g ↔ O.hRow g a l = 0)

/-- **Strict grades.**  A strict grade is not in case (M).  If `h(a, l) > 0` for one point and one line through
    it, or `m(a, b) > 0` for one orthogonal pair, it is in case (A). -/
def strict_grades : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (g : Point L → L → ℝ),
    O.IsPlane → O.IsGrade g → (∀ x P, g x P = 1 → x.1 ≤ P) → ¬ O.CaseM g ∧
  (((∃ a l, IsLine l ∧ a.1 ≤ l ∧ 0 < O.hRow g a l) ∨ ∃ a b : Point L, a.1 ≤ O.perp b.1 ∧ 0 < O.mPair g a b) →
    ∃ α : ℝ, 0 < α ∧ O.IsTransition fun x P => g x P ^ α)

/-- **One half.**  A grade is a transition probability if and only if `h(a, l) = 1/2` for one point `a` and one
    line `l` through it (and then for all). -/
def one_half : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (g : Point L → L → ℝ),
    O.IsPlane → O.IsGrade g →
  (O.IsTransition g ↔ ∃ a l, IsLine l ∧ a.1 ≤ l ∧ O.hRow g a l = 1 / 2) ∧
    (O.IsTransition g ↔ ∀ a l, IsLine l → a.1 ≤ l → O.hRow g a l = 1 / 2)

/-- **The order of the numbers is enough.**  Case (A) can be read off the order of the readings of one point
    along one line: for one `a ≤ l` (and then for all) some point `y₀ ≤ l` has `0 < g(a, y₀), g(a, y₀') < 1`,
    and no point `y ≤ l` has both `g(a, y) < g(a, y₀)` and `g(a, y') < g(a, y₀')`. -/
def order_decides : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (g : Point L → L → ℝ),
    O.IsPlane → O.IsGrade g → ∀ (a : Point L) (l : L), IsLine l → a.1 ≤ l →
  ((∃ α : ℝ, 0 < α ∧ O.IsTransition fun x P => g x P ^ α) ↔ ∃ y₀ : Point L, y₀.1 ≤ l ∧ 0 < g a y₀.1 ∧
    g a y₀.1 < 1 ∧ 0 < g a (l ⊓ O.perp y₀.1) ∧ g a (l ⊓ O.perp y₀.1) < 1 ∧
    ¬ ∃ y : Point L, y.1 ≤ l ∧ g a y.1 < g a y₀.1 ∧ g a (l ⊓ O.perp y.1) < g a (l ⊓ O.perp y₀.1))

/-- **Three cases in every height.**  Let `L` be a complete, irreducible, atomistic orthomodular lattice with
    the covering property and three mutually orthogonal atoms (`IsHigh`), and let `g` be a grade on `L`.  Then
    one of the cases holds for all lines at once: (M) with the maximum at orthogonal joins; (A) with one
    exponent, `g(x, P ∨ Q)^α = g(x, P)^α + g(x, Q)^α` for `P ⊥ Q` and `g^α` strict; or (V). -/
def three_cases_high : Prop := ∀ {L : Type u} [CompleteLattice L] {O : Ortho L} (g : Point L → L → ℝ), O.IsHigh →
    O.IsGrade g →
  ((∀ a l, IsLine l → a.1 ≤ l → O.hRow g a l = 1) ∧ (∀ a b : Point L, a.1 ≤ O.perp b.1 → O.mPair g a b = 1) ∧
      ∀ x P Q, P ≤ O.perp Q → g x (P ⊔ Q) = max (g x P) (g x Q)) ∨
  (∃ α : ℝ, 0 < α ∧ (∀ a l, IsLine l → a.1 ≤ l → O.hRow g a l = 2 ^ (-1 / α)) ∧
    (∀ a b : Point L, a.1 ≤ O.perp b.1 → O.mPair g a b = 2 ^ (-1 / α)) ∧
      (∀ x P Q, P ≤ O.perp Q → g x (P ⊔ Q) ^ α = g x P ^ α + g x Q ^ α) ∧ ∀ x P, g x P ^ α = 1 → x.1 ≤ P) ∨
  ((∀ a l, IsLine l → a.1 ≤ l → O.hRow g a l = 0) ∧ ∀ a b : Point L, a.1 ≤ O.perp b.1 → O.mPair g a b = 0)

/-- **A table is enough: the geometry.**  `IsGTable g` collects the hypotheses on the table
    `g : X × X → [0, 1]`: `g(x, x) > 0`; `g(x, y) = 0` if and only if `g(y, x) = 0`; the graph of `x ⊥̸ y` is
    connected; there are three mutually orthogonal elements; and (R).  Then `X` with the lines `{x, y}^⊥⊥` is an
    orthogeometry, `g(x, x) = 1`, and any three points not on one line lie in the plane of three mutually
    orthogonal points, whose points are those of the lines from one of the three to the line of the other two.
    This plane, `OSpace.plane T`, is an orthocomplemented projective plane with the orthogonality of `X`, and
    `h.ext T` is a grade on it that extends `g`. -/
def table_geometry : Prop := ∀ {X : Type u} (g : X → X → ℝ) (h : IsGTable g),
  IsOrthogeometry (fun x y => g x y = 0) (fun x y => {z | ∀ t, g t x = 0 → g t y = 0 → g t z = 0}) ∧
    (∀ x, g x x = 1) ∧
  (∀ x y z, y ≠ z → x ∉ h.space.ln y z → ∃ (a b c : X) (_ : h.space.Tri a b c), ∀ w, h.space.Span3 a b c w ↔
    ∃ v ∈ h.space.ln y z, w ∈ h.space.ln x v) ∧
  ∀ {a b c : X} (T : h.space.Tri a b c), (OSpace.plane T).lat.IsPlane ∧
    (∀ x y, (OSpace.plane T).orth x y ↔ g x.1 y.1 = 0) ∧ (OSpace.plane T).lat.IsGrade (h.ext T) ∧
    ∀ {x y : X} (hx : h.space.Span3 a b c x) (hy : h.space.Span3 a b c y), h.ext T (h.pt T x hx)
      (h.pt T y hy).1 = g x y

/-- **A table is enough: the three cases.**  One of (M), (A), (V) holds for all planes at once, with one
    exponent.  In case (A), `p = g^α` is symmetric, `p(x, y) = 1` only for `x = y`, every plane is classical
    with `p` as its standard weight, and `p(x, y) = (1 - p(x, a)) p(z, y)` for `y ⊥ a`, with `z` as in (R). -/
def table_cases : Prop := ∀ {X : Type u} (g : X → X → ℝ) (h : IsGTable g),
  (∀ {a b c : X} (T : h.space.Tri a b c), (OSpace.plane T).lat.CaseM (h.ext T)) ∨
  (∃ α : ℝ, 0 < α ∧ (∀ {a b c : X} (T : h.space.Tri a b c), (OSpace.plane T).lat.CaseA (h.ext T) α ∧
    (OSpace.plane T).lat.Classical ∧
        (OSpace.plane T).lat.IsStandard fun x P => h.ext T x P ^ α) ∧
      (∀ x y, g x y ^ α = g y x ^ α) ∧ (∀ x y, g x y ^ α = 1 → x = y) ∧
      ∀ x a z, x ≠ a → g z a = 0 → 0 < g x z → (∀ y, g y a = 0 → g x y = g x z * g z y) → ∀ y, g y a = 0 →
        g x y ^ α = (1 - g x a ^ α) * g z y ^ α) ∨
  ∀ {a b c : X} (T : h.space.Tri a b c), (OSpace.plane T).lat.CaseV (h.ext T)

/-! ### The maximum in the place of the sum, on spaces -/

/-- **A gauge gives a transition possibility.**  If `N` is a gauge with scale `c`, `Π_N(⟨v⟩, P) = N(v_P)/N(v)`
    is well defined, and it is a transition possibility.  (The dimension does not matter.) -/
def gauge_gives_possibility : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (N : V → ℝ) (c : D → ℝ), H.IsGauge N c → ∃ p, H.Reads N p ∧
    H.ortho.IsPossibility p ∧ ∀ p', H.Reads N p' → p' = p

/-- **Every transition possibility comes from a gauge.**  Let `n ≥ 3`.  Every transition possibility is `Π_N`
    for a gauge `N`, which it determines up to a positive factor. -/
def possibility_has_gauge : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ),
    3 ≤ Module.finrank Dᵐᵒᵖ V → H.ortho.IsPossibility p →
  ∃ (N : V → ℝ) (c : D → ℝ), H.IsGauge N c ∧ H.Reads N p ∧ ∀ N' c', H.IsGauge N' c' → H.Reads N' p → ∃ r, 0 < r ∧
    ∀ v, N' v = r * N v

/-- **The scale of a gauge.**  Let `n ≥ 3`.  The scale `c` of a gauge `N` is a non-archimedean absolute value,
    `c(a*) = c(a)`, `c(⟨u, w⟩)² ≤ c(q(u)) c(q(w))`, and `N(u + w) ≤ max(N(u), N(w))` for all `u`, `w`. -/
def scale_of_a_gauge : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (N : V → ℝ) (c : D → ℝ), 3 ≤ Module.finrank Dᵐᵒᵖ V → H.IsGauge N c →
  IsNonarch c ∧ (∀ a, c (star a) = c a) ∧ (∀ u w, c (H.form u w) ^ 2 ≤ c (H.q u) * c (H.q w)) ∧
    ∀ u w, N (u + w) ≤ max (N u) (N w)

/-- **The trivial scale.**  Let `n ≥ 3`.  If the scale is trivial, the gauge is constant on `V ∖ {0}`, and `Π_N`
    is the support. -/
def trivial_scale : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (N : V → ℝ) (c : D → ℝ)
    (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ), 3 ≤ Module.finrank Dᵐᵒᵖ V → H.IsGauge N c →
    IsTrivialScale c → H.Reads N p →
  (∀ u w, u ≠ 0 → w ≠ 0 → N u = N w) ∧ H.ortho.IsSupport p

/-! ### The chain law alone, on spaces -/

/-- **A size gives a map with the chain law.**  If `N` has (N1) and (N3), then `p_N(⟨v⟩, P) = N(v_P)/N(v)` is
    well defined and satisfies (T1') and (T3). -/
def size_gives_map : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (N : V → ℝ) (c : D → ℝ), H.IsWeight N c → ∃ p, H.Reads N p ∧
    H.ortho.IsWeighting p ∧ ∀ p', H.Reads N p' → p' = p

/-- **Every map with the chain law comes from a size.**  Let `n ≥ 3`.  Every map into `[0, ∞)` with (T1') and
    (T3) is `p_N` for such an `N`, which it determines up to a positive factor. -/
def map_has_size : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ),
    3 ≤ Module.finrank Dᵐᵒᵖ V → H.ortho.IsWeighting p →
  ∃ (N : V → ℝ) (c : D → ℝ), H.IsWeight N c ∧ H.Reads N p ∧ ∀ N' c', H.IsWeight N' c' → H.Reads N' p →
    ∃ r, 0 < r ∧ ∀ v, N' v = r * N v

/-- **Numbers up to one.**  `p_N ≤ 1` if and only if `N(u) ≤ N(u + w)` for `u ⊥ w`.  Then
    `N(u + w) c(q(u + w)⁻¹ q(u)) ≤ N(u)` and `c(q(u)) ≤ c(q(u + w))` for `u ⊥ w`, `u ≠ 0`. -/
def at_most_one : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (N : V → ℝ) (c : D → ℝ)
    (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ), H.IsWeight N c → H.Reads N p →
  ((∀ x P, p x P ≤ 1) ↔ ∀ u w, H.form u w = 0 → N u ≤ N (u + w)) ∧
  ((∀ x P, p x P ≤ 1) → ∀ u w, H.form u w = 0 → u ≠ 0 → N (u + w) * c ((H.q (u + w))⁻¹ * H.q u) ≤ N u ∧
    c (H.q u) ≤ c (H.q (u + w)))

/-! ### A test for every pure state: the purity comes out -/

section
open StateSpace

/-- **What a no leaves of a pure state is pure.**  Let the state space have finite dimension, and let every pure state
    have a least test that it is sure to pass, with a no that leaves alone every state that is sure to give it
    (`StateSpace.Tests`).  If the probabilities are symmetric, then the no to `x` takes every other pure state to a
    positive multiple of a pure state. -/
def purity : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {M : StateSpace W} (T : M.Tests), T.Symmetric →
  ∀ x ∈ M.pure, ∀ y ∈ M.pure, x ≠ y → ∃ r : ℝ, 0 < r ∧ ∃ z ∈ M.pure, T.no x y = r • z

/-- **The states are those of a Euclidean Jordan algebra.**  The cone is the set of its squares, the intensity is its
    trace, and the probabilities are its inner product.  The product with a pure state `x` comes from the test for `x`:
    `x ∘ v` is half of `v`, with what the yes to `x` leaves of `v` and without what the no leaves. -/
def jordan_algebra : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {M : StateSpace W} (T : M.Tests), T.Symmetric →
  ∃ (V : Type w) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (J : EuclideanJordan V) (φ : W ≃ₗ[ℝ] V),
    (∀ v, v ∈ M.cone ↔ ∃ a, φ v = J.mul a a) ∧ (∀ v, M.e v = ⟪φ v, J.one⟫_ℝ) ∧
    ∀ x ∈ M.pure, ∀ v, T.test x v = ⟪φ x, φ v⟫_ℝ ∧
      J.mul (φ x) (φ v) = (1 / 2 : ℝ) • φ (v + T.test x v • x - T.no x v)

/-- **The projection postulate comes out**, with its lattice and with the purity.  The test for a pure state is the
    proposition of an atom, and what its no leaves is the filter of the complement (`PostulateOn.Gives`).  So `postulate`
    applies, and the chain law holds. -/
def postulate_from_tests : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {M : StateSpace W} (T : M.Tests), T.Symmetric →
  ∃ (L : Type w) (_ : Lattice L) (_ : BoundedOrder L) (O : Ortho L) (A : Postulate M O), A.Gives T

/-- **The list of the algebras.**  Let there be three pure states that exclude one another (`Tests.Three`), and for any
    two pure states a pure state that excludes neither of them (`Tests.Whole`).  Then the states are the density
    matrices of a size `n ≥ 3` over `ℝ`, `ℂ` or `ℍ`, or they are the states of `H₃(𝕆)`. -/
def algebras : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {M : StateSpace W} (T : M.Tests), T.Symmetric → T.Whole → T.Three →
  ∃ n : ℕ, 3 ≤ n ∧ ((∃ Θ : W ≃ₗ[ℝ] HermMat ℝ (Fin n), T.IsMatrices Θ) ∨
    (∃ Θ : W ≃ₗ[ℝ] HermMat ℂ (Fin n), T.IsMatrices Θ) ∨ (∃ Θ : W ≃ₗ[ℝ] HermMat ℍ (Fin n), T.IsMatrices Θ) ∨
    n = 3 ∧ ∃ Θ : W ≃ₗ[ℝ] HO, T.IsOctonions Θ)

/-- **All of them occur.**  For every size `n ≥ 3` the density matrices over `ℝ`, `ℂ` and `ℍ` have such tests, and so have
    the states of `H₃(𝕆)`. -/
def algebras_occur : Prop :=
  (∀ n : ℕ, 3 ≤ n →
    (∃ T : (stdStates ℝ (Fin n)).Tests, T.Symmetric ∧ T.Whole ∧ T.Three ∧ T.IsMatrices (matL (K := ℝ) (ι := Fin n))) ∧
    (∃ T : (stdStates ℂ (Fin n)).Tests, T.Symmetric ∧ T.Whole ∧ T.Three ∧ T.IsMatrices (matL (K := ℂ) (ι := Fin n))) ∧
    ∃ T : (stdStates ℍ (Fin n)).Tests, T.Symmetric ∧ T.Whole ∧ T.Three ∧ T.IsMatrices (matL (K := ℍ) (ι := Fin n))) ∧
  ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W) (M : StateSpace W)
    (T : M.Tests), T.Symmetric ∧ T.Whole ∧ T.Three ∧ ∃ Θ : W ≃ₗ[ℝ] HO, T.IsOctonions Θ

/-- **The symmetry and the purity say the same, if no part has two exclusive states only** (`Tests.NoTwo`): the
    probabilities are symmetric if and only if every no leaves of every pure state a multiple of a pure state.  Nothing
    but the tests for the pure states is needed for this, no filter for a larger face and no lattice.  With three
    exclusive states and no separate parts the condition holds. -/
def symmetric_or_pure : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {M : StateSpace W} (T : M.Tests),
  (T.NoTwo → (T.Symmetric ↔ ∀ x ∈ M.pure, ∀ y ∈ M.pure, ∃ r : ℝ, ∃ z ∈ M.pure, T.no x y = r • z)) ∧
  (T.Symmetric → T.Whole → T.Three → T.NoTwo)

end

/-! ### States and tests: the chain law comes out -/

/-- **The postulate gives the chain law.**  Let a state space, its effects and its filters satisfy the axioms
    `Postulate`, so that the propositions form an atomistic orthomodular lattice.  Then `p` is a transition
    probability.  For `b ≤ a` the filter of `a` does not disturb `b`: `b ∘ Φ(a) = b`, and this is the chain law.
    The proof is short: `b ∘ Φ(a)` is an effect that is `1` where `b` is certain and `0` where `b^⊥` is certain,
    and by `effects_are_determined` the only such effect is `b`. -/
def postulate : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
    {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O),
  (∀ a b, b ≤ a → ∀ w, A.eff b (A.Φ a w) = A.eff b w) ∧ (∀ a b, b ≤ a → A.ChainAt a b) ∧ O.IsTransition A.p

open StateSpace in
/-- **States are additive.**  Every state is additive on orthogonal propositions, `a ∨ b = a + b`; `p(x, a) = 1`
    exactly for `x ≤ a`, and `p(x, a) = 0` exactly for `x ≤ a^⊥`. -/
def states_add : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type u}
    [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O),
    (∀ a b, a ≤ O.perp b → A.eff (a ⊔ b) = A.eff a + A.eff b) ∧
  ∀ x a, (A.p x a = 1 ↔ x.1 ≤ a) ∧ (A.p x a = 0 ↔ x.1 ≤ O.perp a)

/-- **What a filter does to a point.**  For an atom `x` not orthogonal to `a`, `x_a` is an atom `y`,
    `p(x, y) = p(x, a)` and `Φ(a) α_x = p(x, a) α_y`; for `x ≤ a^⊥`, `Φ(a) α_x = 0`.  The lattice has the
    covering property. -/
def filters_of_points : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
    {L : Type u}
    [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O),
  (∀ x a, ¬ x.1 ≤ O.perp a → ∃ y : Point L, y.1 = O.foot x.1 a ∧ A.p x y.1 = A.p x a ∧
    A.Φ a (A.st x) = A.p x a • A.st y) ∧
  (∀ (x : Point L) (a : L), x.1 ≤ O.perp a → A.Φ a (A.st x) = 0) ∧ ∀ (x : Point L) (a : L), ¬ x.1 ≤ a → a ⋖ a ⊔ x.1

open StateSpace Postulate in
/-- **The postulate on a plane.**  Let the propositions of a model of Axioms 2, 4 and 7 form an
    orthocomplemented projective plane; `W` may have any dimension.  Then `p` is a transition probability
    (`postulate`).  So the plane is classical, that is, one of those of `planes`, `p` is symmetric, and `p` is
    the restriction of a standard one. -/
def postulate_planes : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
    {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O), O.IsPlane →
  O.IsTransition A.p ∧ O.Classical ∧ (∀ x y : Point L, A.p x y.1 = A.p y x.1) ∧ O.IsStandard A.p

/-- **The postulate on a space.**  Let `W` be complete, and let the propositions be the subspaces of an
    anisotropic Hermitian space `V` of dimension `n ≥ 3` over `D`.  Then `W` has finite dimension, (H) holds,
    `p` is a transition probability, `D` is isomorphic to `ℝ`, `ℂ` or `ℍ`, and the model is the standard one: a
    linear isomorphism of `W` onto the Hermitian `n × n` matrices over `K` carries the states onto the density
    matrices, the proposition `P` to `ρ ↦ Re tr(ρ P̂)` and its filter to `ρ ↦ P̂ ρ P̂` (`IsStandard`). -/
def postulate_spaces : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) {W : Type w} [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace W] {M : StateSpace W} (A : Postulate M H.ortho), 3 ≤ Module.finrank Dᵐᵒᵖ V →
  FiniteDimensional ℝ W ∧ A.H ∧ H.ortho.IsTransition A.p ∧
  ((∃ φ : D →+* ℝ, Function.Bijective φ ∧ ∃ (F : Submodule Dᵐᵒᵖ V →
    Submodule ℝᵐᵒᵖ (Fin (Module.finrank Dᵐᵒᵖ V) → ℝ)) (Θ : W ≃ₗ[ℝ] HermMat ℝ _), IsStandard A F Θ) ∨
   (∃ φ : D →+* ℂ, Function.Bijective φ ∧ ∃ (F : Submodule Dᵐᵒᵖ V →
     Submodule ℂᵐᵒᵖ (Fin (Module.finrank Dᵐᵒᵖ V) → ℂ)) (Θ : W ≃ₗ[ℝ] HermMat ℂ _), IsStandard A F Θ) ∨
   ∃ φ : D →+* ℍ, Function.Bijective φ ∧ ∃ (F : Submodule Dᵐᵒᵖ V →
     Submodule ℍᵐᵒᵖ (Fin (Module.finrank Dᵐᵒᵖ V) → ℍ)) (Θ : W ≃ₗ[ℝ] HermMat ℍ _), IsStandard A F Θ)

/-- **The postulate in finite height.**  Let `W` be complete, and let the propositions of a model of Axioms 2, 4
    and 7 form an irreducible lattice of finite height `n ≥ 4`.  Then `W` has finite dimension, and (H) holds.
    So `standard_models_only` applies. -/
def postulate_height : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {M : StateSpace W} {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O), O.IsIrred →
  ∀ n : ℕ, 4 ≤ n → Order.height (⊤ : L) = n → FiniteDimensional ℝ W ∧ A.H

/-- **The postulate in infinite dimension.**  Let `W` be complete. If the propositions are isomorphic to the
    orthoclosed subspaces of an orthomodular space `V` of infinite dimension, then **(H) holds**: the pure
    states span a dense subspace, and the faces of the planes are weakly compact.  So `V` is a real, complex or
    quaternionic Hilbert space, the probabilities are its Born weight, and for every plane `T` the face `S_T`
    spans a subspace of dimension `3`, `4` or `6`. -/
def postulate_infinite : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] (H : Herm D V) {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {M : StateSpace W} {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O)
    (E : L ≃o H.Closed),
  (∀ P, E (O.perp P) = (Closed.ortho H).perp (E P)) → H.IsOrthomodular → ¬ FiniteDimensional Dᵐᵒᵖ V →
    A.H ∧ (((∃ φ : D →+* ℝ, Postulate.IsHilbertModel H ℝ A E φ) ∧ A.FacesHave 3) ∨
      ((∃ φ : D →+* ℂ, Postulate.IsHilbertModel H ℂ A E φ) ∧ A.FacesHave 4) ∨
      ((∃ φ : D →+* ℍ, Postulate.IsHilbertModel H ℍ A E φ) ∧ A.FacesHave 6))

/-- **Finite dimension leaves only the standard models.**  In finite dimension the models whose propositions
    form an irreducible lattice of height `n ≥ 3` are the standard models of `H_n(ℝ)`, `H_n(ℂ)`, `H_n(ℍ)` and,
    for `n = 3`, `H₃(𝕆)`. -/
def standard_models_only : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {M : StateSpace W} {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O), O.IsIrred →
  ∀ n : ℕ, 3 ≤ n → Order.height (⊤ : L) = n → O.IsTransition A.p ∧
  ((∃ (F : L → Submodule ℝᵐᵒᵖ (Fin n → ℝ)) (Θ : W ≃ₗ[ℝ] HermMat ℝ (Fin n)), ChainLaw.IsStandard A F Θ) ∨
   (∃ (F : L → Submodule ℂᵐᵒᵖ (Fin n → ℂ)) (Θ : W ≃ₗ[ℝ] HermMat ℂ (Fin n)), ChainLaw.IsStandard A F Θ) ∨
   (∃ (F : L → Submodule ℍᵐᵒᵖ (Fin n → ℍ)) (Θ : W ≃ₗ[ℝ] HermMat ℍ (Fin n)), ChainLaw.IsStandard A F Θ) ∨
   n = 3 ∧ ∃ (e : L ≃o JIdem octData) (Θ : W ≃ₗ[ℝ] HO), Postulate.IsOctonionic A e Θ)

/-- **The standard models have the postulate.**  For `K = ℝ`, `ℂ`, `ℍ` the Hermitian `n × n` matrices, with the
    positive ones as cone, the trace as intensity and the subspaces of `Kⁿ` as propositions, satisfy Axioms 2, 4
    and 7 and (H), and they are the standard model.  (`HM K` is the space of the Hermitian matrices with the
    base norm.) -/
def standard_models : Prop := ∀ (n : ℕ),
  (∃ A : Postulate (stdStates ℝ (Fin n)) (std ℝ (Fin n)).ortho, A.H ∧ IsStandard A (fun P => P)
    (matL (K := ℝ) (ι := Fin n))) ∧
  (∃ A : Postulate (stdStates ℂ (Fin n)) (std ℂ (Fin n)).ortho, A.H ∧ IsStandard A (fun P => P)
    (matL (K := ℂ) (ι := Fin n))) ∧
  ∃ A : Postulate (stdStates ℍ (Fin n)) (std ℍ (Fin n)).ortho, A.H ∧ IsStandard A (fun P => P)
    (matL (K := ℍ) (ι := Fin n))

/-- **The model of `H₃(𝕆)` has the postulate, too**, with a state space of finite dimension.  (For `H₃(ℝ)`,
    `H₃(ℂ)` and `H₃(ℍ)` see `standard_models`.) -/
def octonion_model : Prop := ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W)
    (_ : FiniteDimensional ℝ W) (M : StateSpace W)
  (A : Postulate M (JIdem.ortho octData)) (Θ : W ≃ₗ[ℝ] HO), Postulate.IsOctonionic A (OrderIso.refl _) Θ

/-! ### Tests alone: the geometry comes out -/

open TestSpace in
/-- **Test spaces.**  An algebraic test space with finite tests carries a family of weights with (S) and (C) if
    and only if (a) no outcome `x` satisfies `x ≤ [{y}]` for an outcome `y ≠ x`, and (b) the logic is a finite
    product of lattices each of which is the two-element lattice, an `MO_κ`, a classical plane, or `L(V)` for an
    anisotropic Hermitian space `V` of finite dimension at least four that carries a transition probability
    (`IsFactor`). -/
def test_spaces : Prop := ∀ {X : Type u} [Nonempty X] (S : TestSpace X) (h : S.Algebraic), (∃ δ, IsFamily h δ) ↔
    (∀ x y, out h x ≤ out h y → x = y) ∧
  ∃ (r : ℕ) (F : Fin r → Type u) (_ : ∀ i, Lattice (F i)) (_ : ∀ i, BoundedOrder (F i)) (O : ∀ i, Ortho (F i)),
    (∀ i, (O i).IsFactor) ∧ Nonempty (Rep h F O)

open TestSpace in
/-- **The family of weights.**  Let the logic be a product as in (b).  For a family with (S) and (C) the map
    `y ↦ [{y}]` is a bijection onto the atoms, every test has `h` outcomes, where `h` is the height of the
    logic, the update `z` in (C) is `(x ∨ P') ∧ P`, and `p(x, P) = δ_x(P)` is a transition probability on the
    product, which vanishes for elements of a factor that does not hold `x` and is a transition probability on
    every factor. -/
def test_space_family : Prop := ∀ {X : Type u} (S : TestSpace X) (h : S.Algebraic) (r : ℕ) (F : Fin r → Type u)
    [∀ i, Lattice (F i)] [∀ i, BoundedOrder (F i)] (O : ∀ i, Ortho (F i))
  (R : Rep h F O) (δ : X → X → ℝ), (∀ i, (O i).IsFactor) → IsFamily h δ →
    (∃ e : X ≃ Point (∀ i, F i), (∀ x, (e x).1 = R.e (out h x)) ∧
      ∃ p, (Ortho.pi O).IsTransition p ∧ (∀ x (A : Finset X) (hA : S.IsEvent A), p (e x)
        (R.e (cls h A hA)) = val δ x A) ∧
        (∀ (i : Fin r), (O i).IsTransition fun x P => p (Ortho.incl i x) (Function.update ⊥ i P)) ∧
        ∀ (i j : Fin r) (x : Point (F i)) (P : F j), i ≠ j → p (Ortho.incl i x) (Function.update ⊥ j P) = 0) ∧
    (∀ E ∈ S.tests, Order.height (⊤ : ∀ i, F i) = E.card) ∧
    ∀ (x z : X) (A : Finset X) (hA : S.IsEvent A), 0 < val δ x A → out h z ≤ cls h A hA →
      (∀ y, out h y ≤ cls h A hA → δ x y = val δ x A * δ z y) →
      R.e (out h z) = (Ortho.pi O).foot (R.e (out h x)) (R.e (cls h A hA))

open TestSpace in
/-- **From a product back to the tests.**  If (a) holds and the logic is a product of lattices `F i`, then a
    transition probability on each of them gives a family with (S) and (C): `δ_x(y)` is that of the factor that
    holds `x`.  On an `MO_κ` every choice of numbers with (S) and `δ_x(y) + δ_x(y') = 1` gives a transition
    probability. -/
def test_space_converse : Prop :=
  (∀ {X : Type u} (S : TestSpace X) (h : S.Algebraic) (r : ℕ) (F : Fin r → Type u) [∀ i, Lattice (F i)]
    [∀ i, BoundedOrder (F i)] (O : ∀ i, Ortho (F i)) (R : Rep h F O),
    (∀ i, (O i).IsFactor) → (∀ x y, out h x ≤ out h y → x = y) → ∀ w : ∀ i, Point (F i) → F i → ℝ,
      (∀ i, (O i).IsTransition (w i)) →
      ∃ δ, IsFamily h δ ∧ ∀ (x y : X) (i : Fin r) (a : Point (F i)), R.e (out h x) = (Ortho.incl i a).1 →
        δ x y = w i a (R.e (out h y) i)) ∧
  ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}, O.IsMO → ∀ g : Point L → Point L → ℝ,
    (∀ x y, 0 ≤ g x y) → (∀ x y, g x y = 1 ↔ x = y) → (∀ x y y', y'.1 = O.perp y.1 → g x y + g x y' = 1) →
    ∃ p, O.IsTransition p ∧ ∀ x y, p x y.1 = g x y

open TestSpace in
/-- **Finite test spaces.**  If `X` is finite, only the two-element lattice and the `MO_n` occur. -/
def finite_test_spaces : Prop := ∀ {X : Type u} [Finite X] (S : TestSpace X) (h : S.Algebraic) (r : ℕ)
    (F : Fin r → Type u) [∀ i, Lattice (F i)] [∀ i, BoundedOrder (F i)]
  (O : ∀ i, Ortho (F i)), Nonempty (Rep h F O) → (∀ x y, out h x ≤ out h y → x = y) → (∀ i, (O i).IsFactor) →
    ∀ i, (O i).IsTwo ∨ (O i).IsMO

end Geometry
