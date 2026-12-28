import Geometry.Proofs.Grades.Returns
import Geometry.Proofs.Planes.InfiniteTestSpace
import Geometry.Proofs.Planes.LineProps
import Geometry.Proofs.Planes.RationalPlane
import Geometry.Proofs.Spaces.BallLp
import Geometry.Proofs.Spaces.Bohnenblust
import Geometry.Proofs.Spaces.JordanModel
import Geometry.Proofs.Spaces.LawExample
import Geometry.Proofs.Spaces.Limit
import Geometry.Proofs.Spaces.RenormC0
import Geometry.Results

/-!
# Geometry: further results

More on numbers on spaces and planes, on grades and gauges, on states and filters, and on test spaces.  These are
statements, and `Geometry/Proofs.lean` has their proofs.

`O : Ortho L` is an orthocomplementation `P ↦ P^⊥` of the lattice `L`, `O.IsPlane` says that `L` is a projective
plane, and a point is an atom.  `O.IsGrade g` and `O.IsTransition p` say that `g` is a grade and `p` a
transition probability, (T1)–(T3).  `D` is a division ring with an involution, `V` a right vector space over `D`
(in Mathlib a module over `Dᵐᵒᵖ`, with `v <• a` for the vector `v a`), `H : Herm D V` an anisotropic Hermitian
form, and `H.ortho` the lattice of subspaces with `P ↦ P^⊥`.  `O.foot x P = (x ∨ P^⊥) ∧ P` is the Sasaki
projection, `IsLine l` says that `l` is the join of two distinct points, `O.hRow g a l` is
`h(a, l) = inf max{g(a, y), g(a, l ∧ y^⊥)}` over the points `y ≤ l`, and `O.mPair g a b` is
`m(a, b) = inf max{g(x, a), g(x, b)}` over the points `x ≤ a ∨ b`.
-/

set_option autoImplicit false

universe u v w

open scoped RightActions Quaternion InnerProductSpace ENNReal

namespace Geometry

open ChainLaw ChainLaw.Herm

/-! ### Numbers on spaces -/

/-- **Sums.**  `p(x, P ⊕ Q) = p(x, P) + p(x, Q)` for `P ⊥ Q`. -/
def sums : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
    [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)
  (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ), H.ortho.IsTransition p → ∀ x P Q, Q ≤ H.ortho.perp P →
    p x (P ⊔ Q) = p x P + p x Q

/-- **The standard spaces carry only one.**  On `ℝⁿ`, `ℂⁿ` and `ℍⁿ` with the standard forms, `n ≥ 3`, the Born
    weight is the only transition probability. -/
def standard_spaces : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {ι : Type} [Fintype ι] [Nonempty ι], 3 ≤ Fintype.card ι →
  ∀ p, (std K ι).ortho.IsTransition p ↔ ∀ v (hv : v ≠ 0) P u, (std K ι).IsProj P v u →
    p (line K v hv) P = (∑ i, ‖u i‖ ^ 2) / ∑ i, ‖v i‖ ^ 2

/-- **Lattices.**  Let `L` be an irreducible orthomodular lattice of finite height `n ≥ 4` in which every
    element is a join of atoms and the covering property holds, with a transition probability `p`.  Then `L` is
    the lattice of subspaces of an anisotropic Hermitian space of dimension `n`, and `p` is the image of a
    transition probability on it.  (That a lattice without `p` comes from a space is the coordinatization
    theorem, which is not proved here.) -/
def lattices : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (p : Point L → L → ℝ),
    O.IsTransition p → O.Modular → O.IsAtomistic → O.IsCovering → O.IsIrred →
  ∀ n : ℕ, 4 ≤ n → Order.height (⊤ : L) = n →
    ∃ (D : Type) (V : Type u) (_ : DivisionRing D) (_ : StarRing D) (_ : AddCommGroup V) (_ : Module Dᵐᵒᵖ V)
      (_ : FiniteDimensional Dᵐᵒᵖ V) (H : Herm D V)
      (E : L ≃o Submodule Dᵐᵒᵖ V) (p' : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ),
        Module.finrank Dᵐᵒᵖ V = n ∧ (∀ P, E (O.perp P) = H.ortho.perp (E P)) ∧
        H.ortho.IsTransition p' ∧ ∀ x P, p x P = p' (ptMap E x) (E P)

/-- **Automorphisms.**  An automorphism that commutes with `⊥` carries a transition probability to one, and
    where there is only one, it keeps it. -/
def automorphisms : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}
    (p : Point L → L → ℝ), O.IsTransition p →
  ∀ e : L ≃o L, (∀ P, e (O.perp P) = O.perp (e P)) →
    O.IsTransition (fun x P => p (ptMap e x) (e P)) ∧
      ((∀ p', O.IsTransition p' → p' = p) → ∀ x P, p (ptMap e x) (e P) = p x P)

/-- **Infinite dimension.**  Let `V` be a Hermitian space of any dimension `≥ 3`, and let `p` be defined on the
    lines and the orthoclosed subspaces, with (T1)–(T3).  Then `D` has characteristic `0`, and there is a `φ`
    into `ℝ`, `ℂ` or `ℍ` with dense image and (i)–(iii).  (That `V` is orthomodular is not needed.) -/
def infinite_dimension : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V]
    (H : Herm D V) (p : Point H.Closed → H.Closed → ℝ),
  3 ≤ Module.rank Dᵐᵒᵖ V → (Closed.ortho H).IsTransition p →
    CharZero D ∧ ((∃ φ : D →+* ℝ, H.FitsAll p φ) ∨ (∃ φ : D →+* ℂ, H.FitsAll p φ) ∨ ∃ φ : D →+* ℍ, H.FitsAll p φ)

/-- **Orthomodular spaces are Hilbert spaces.**  If `V` is orthomodular, that is, `V = P ⊕ P^⊥` for every
    orthoclosed `P`, and of infinite dimension, it is then a Hilbert space: `φ` is an isomorphism onto `K`, and
    with the inner product `φ(q(e)⁻¹⟨u, w⟩)` the space is complete.  This holds for every `φ` with dense image
    and (i). -/
def orthomodular_spaces : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] (H : Herm D V)
  {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] [FiniteDimensional ℝ K]
    (φ : D →+* K), H.IsOrthomodular → ¬ FiniteDimensional Dᵐᵒᵖ V →
    H.Positive φ → DenseRange φ → H.IsHilbert φ

/-! ### Numbers on planes -/

/-- **Sums.**  `p(x, P ∨ Q) = p(x, P) + p(x, Q)` for `Q ≤ P^⊥`. -/
def plane_sums : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (p : Point L → L → ℝ), O.IsPlane →
    O.IsTransition p → ∀ x P Q, Q ≤ O.perp P → p x (P ⊔ Q) = p x P + p x Q

/-- **Subplanes.**  (T1)–(T3) pass to a subplane closed under `∨`, `∧` and `⊥`. -/
def subplanes : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} {L' : Type v} [Lattice L']
    [BoundedOrder L'] {O' : Ortho L'} (F : L → L') (p' : Point L' → L' → ℝ),
  O.IsPlane → O'.IsPlane → O.Emb O' F → O'.IsTransition p' → ∃ f : Point L → Point L', (∀ x, (f x).1 = F x.1) ∧
    O.IsTransition fun x P => p' (f x) (F P)

/-- **Translation lines.**  A transition probability on an orthocomplemented projective plane makes every line a
    translation line; so the plane is Moufang, and classical.  (That it is symmetric is a part of `planes`.) -/
def translation_lines : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (p : Point L → L → ℝ),
    O.IsPlane → O.IsTransition p → (∀ l : L, IsCoatom l → IsTranslationLine l) ∧ IsMoufang L ∧ O.Classical

/-- **A positive kernel.**  (a) Every transition probability on an orthocomplemented projective plane is a
    positive semidefinite kernel on the points.  (b) A plane that is not Moufang carries none. -/
def positive_kernel : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}, O.IsPlane →
  (∀ p, O.IsTransition p → ∀ (n : ℕ) (x : Fin n → Point L) (r : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, r i * r j * p (x i)
    (x j).1) ∧ (¬ IsMoufang L → ¬ ∃ p, O.IsTransition p)

/-- **Planes of idempotents.**  The idempotents of `H₃(C, Γ)`, with `P ≤ R` when `P ∘ R = P` and `P^⊥ = 1 - P`,
    form an orthocomplemented projective plane; the points are those of trace `1`, and the lines those of trace
    `2`.  (For every composition algebra `C`; an octonion division algebra is one of dimension `8`.) -/
def idempotent_planes : Prop := ∀ {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C] (J : JData F C),
    (JIdem.ortho J).IsPlane ∧
  (∀ P R : JIdem J, P ≤ R ↔ J.jordan P.x R.x = P.x) ∧ (∀ P : JIdem J, ((JIdem.ortho J).perp P).x = J.id3 - P.x) ∧
  (∀ P : JIdem J, IsAtom P ↔ J.tr P.x = 1) ∧ ∀ P : JIdem J, IsCoatom P ↔ J.tr P.x = 2

/-- **The octonion plane.**  On the lattice of idempotents of `H₃(𝕆)` the map `p(x, P) = tr(x ∘ P)` satisfies
    (T1)–(T3), and no other map does.  (`octData` is `𝕆` with `Γ = 1`.) -/
def octonion_plane : Prop := (JIdem.ortho octData).IsPlane ∧ ∀ p, (JIdem.ortho octData).IsTransition p ↔
    p = fun x P => octData.tr (octData.jordan x.1.x P.x)

/-- **Octonions over a field.**  Let `F` have an embedding in `ℝ`, and let `𝕆_F` be the octonions over `F`.  On
    the plane of the idempotents of `H₃(𝕆_F)` the transition probabilities are the maps `φ(tr(x ∘ P))` for the
    embeddings `φ` of `F` in `ℝ`; for `F = ℚ` there is only one.  The plane is not the lattice of subspaces of a
    Hermitian space of dimension three. -/
def octonions_over_a_field : Prop := (∀ {F : Type u} [Field F] (φ₀ : F →+* ℝ), Module.finrank F (OctOver.Pair F) = 8 ∧
    (JIdem.ortho (OctOver.data φ₀)).IsPlane ∧
    (∀ p, (JIdem.ortho (OctOver.data φ₀)).IsTransition p ↔ ∃! φ : F →+* ℝ, p = fun x P =>
      φ ((OctOver.data φ₀).tr ((OctOver.data φ₀).jordan x.1.x P.x))) ∧
    ∀ {D : Type v} {V : Type w} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
      [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V), Module.finrank Dᵐᵒᵖ V = 3 →
      ¬ ∃ e : JIdem (OctOver.data φ₀) ≃o Submodule Dᵐᵒᵖ V,
        ∀ P, e ((JIdem.ortho (OctOver.data φ₀)).perp P) = H.ortho.perp (e P)) ∧
  ∃! p, (JIdem.ortho (OctOver.data (Rat.castHom ℝ))).IsTransition p

/-- **The octonion planes are not spaces**: the octonion planes with a transition probability are not lattices
    of subspaces of Hermitian spaces, and they are not parts of `ℝP²`, `ℂP²` or `ℍP²`. -/
def octonions_apart : Prop := ∀ {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C]
    [Module.Finite F C] (J : JData F C) (p : Point (JIdem J) → JIdem J → ℝ),
  Module.finrank F C = 8 → (JIdem.ortho J).IsTransition p →
    (¬ (JIdem.ortho J).Restricts p (std ℝ (Fin 3)).ortho (stdProb ℝ (Fin 3)) ∧
      ¬ (JIdem.ortho J).Restricts p (std ℂ (Fin 3)).ortho (stdProb ℂ (Fin 3)) ∧
      ¬ (JIdem.ortho J).Restricts p (std ℍ (Fin 3)).ortho (stdProb ℍ (Fin 3))) ∧
    ∀ {D : Type u} {V : Type w} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
      [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V), Module.finrank Dᵐᵒᵖ V = 3 →
      ¬ ∃ e : JIdem J ≃o Submodule Dᵐᵒᵖ V, ∀ P, e ((JIdem.ortho J).perp P) = H.ortho.perp (e P)

/-! ### Lines and foot maps -/

/-- **Two lines through a point.**  Let `g ≠ m` be lines through `c` that are not perpendicular, with the
    partners `a` and `b` of `c`.  Then `p(c, x) + p(a, x) = 1` for every point `x` of `g`, `p(a, b) = p(b, a)`,
    and `λ(x) = p(b, a)` for every point `x ≠ a, c` of `g`, where `λ(x) = σ_m(φ x)/σ_g(x)`,
    `σ_g(x) = p(c, x')/p(c, x)` with the partner `x'` of `x` on `g`, and `φ` is the foot map from `g` to `m`. -/
def two_lines : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (p : Point L → L → ℝ),
    O.IsPlane → O.IsTransition p → ∀ {g m : L} {c a b : Point L}, O.TwoLines g m c a b →
  (∀ x : On g, p c x.1.1 + p a x.1.1 = 1) ∧ p a b.1 = p b a.1 ∧
    ∀ x : On g, x.1 ≠ a → x.1 ≠ c →
      (p c (m ⊓ O.perp (O.foot x.1.1 m)) / p c (O.foot x.1.1 m)) / (p c (g ⊓ O.perp x.1.1) / p c x.1.1) = p b a.1

/-- **The space `E_ℓ` of a line**: a real vector space with a symmetric bilinear form that is not degenerate,
    spanned by vectors `β(x)`, one for each point `x` of the line, with `p(x, y) = (1 + ⟨β(x), β(y)⟩)/2`
    (`IsLineSpace`).  It exists, and it is unique up to a linear isometry that respects the `β(x)`. -/
def line_space : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (p : Point L → L → ℝ),
    O.IsPlane → O.IsTransition p → ∀ l : L,
  (∃ (E : Type u) (_ : AddCommGroup E) (_ : Module ℝ E) (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (β : On l → E),
    Ortho.IsLineSpace p l B β) ∧
  ∀ {E₁ : Type v} {E₂ : Type w} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {B₁ : E₁ →ₗ[ℝ] E₁ →ₗ[ℝ] ℝ} {β₁ : On l → E₁} {B₂ : E₂ →ₗ[ℝ] E₂ →ₗ[ℝ] ℝ} {β₂ : On l → E₂},
    Ortho.IsLineSpace p l B₁ β₁ → Ortho.IsLineSpace p l B₂ β₂ → ∃ A : E₁ ≃ₗ[ℝ] E₂, (∀ x, A (β₁ x) = β₂ x) ∧
      ∀ e f, B₂ (A e) (A f) = B₁ e f

/-- **Foot maps.**  In the configuration of `two_lines` let `φ` and `ψ` be the foot maps from `g` to `m` and
    back, `K = p(a, b)`, and `z_g`, `z_m` the charts with centre `c`.  For points `x, y ≠ a` of `g`: (a)
    `|z_m(φ x)|² = K |z_g(x)|²`; (b) `⟨z_m(φ x), z_m(φ y)⟩ = ⟨z_g(x), z_g(ψ φ y)⟩`; (c) `z_g(ψ φ x) = K z_g(x)`;
    (d) there is a linear bijection `A` of `F_{g,c}` onto `F_{m,c}` that preserves the forms, with
    `z_m(φ x) = √K A z_g(x)`.  Here `F_{ℓ,u} = lineF B (β u)` is the space of the vectors orthogonal to `β(u)`,
    and `z_{ℓ,u}(x) = lineZ B β u x`. -/
def foot_maps : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (p : Point L → L → ℝ),
    O.IsPlane → O.IsTransition p → ∀ {g m : L} {c a b : Point L} (T : O.TwoLines g m c a b)
  (φ : On g → On m) (ψ : On m → On g), (∀ x, (φ x).1.1 = O.foot x.1.1 m) → (∀ y, (ψ y).1.1 = O.foot y.1.1 g) →
  ∀ {E₁ : Type v} {E₂ : Type w} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {B₁ : E₁ →ₗ[ℝ] E₁ →ₗ[ℝ] ℝ} {β₁ : On g → E₁} {B₂ : E₂ →ₗ[ℝ] E₂ →ₗ[ℝ] ℝ} {β₂ : On m → E₂},
    Ortho.IsLineSpace p g B₁ β₁ → Ortho.IsLineSpace p m B₂ β₂ →
    (∀ x, x.1 ≠ a → B₂ (Ortho.lineZ B₂ β₂ ⟨c, T.cm⟩ (φ x))
      (Ortho.lineZ B₂ β₂ ⟨c, T.cm⟩ (φ x)) = p a b.1 * B₁ (Ortho.lineZ B₁ β₁ ⟨c, T.cg⟩ x)
      (Ortho.lineZ B₁ β₁ ⟨c, T.cg⟩ x)) ∧
    (∀ x y, x.1 ≠ a → y.1 ≠ a → B₂ (Ortho.lineZ B₂ β₂ ⟨c, T.cm⟩ (φ x))
      (Ortho.lineZ B₂ β₂ ⟨c, T.cm⟩ (φ y)) = B₁ (Ortho.lineZ B₁ β₁ ⟨c, T.cg⟩ x)
      (Ortho.lineZ B₁ β₁ ⟨c, T.cg⟩ (ψ (φ y)))) ∧
    (∀ x, x.1 ≠ a → Ortho.lineZ B₁ β₁ ⟨c, T.cg⟩ (ψ (φ x)) = p a b.1 • Ortho.lineZ B₁ β₁ ⟨c, T.cg⟩ x) ∧
    ∃ A : Ortho.lineF B₁ (β₁ ⟨c, T.cg⟩) ≃ₗ[ℝ] Ortho.lineF B₂ (β₂ ⟨c, T.cm⟩),
      (∀ e f, B₂ (A e).1 (A f).1 = B₁ e.1 f.1) ∧
      ∀ x, x.1 ≠ a → ∃ e, e.1 = Ortho.lineZ B₁ β₁ ⟨c, T.cg⟩ x ∧
        Ortho.lineZ B₂ β₂ ⟨c, T.cm⟩ (φ x) = √(p a b.1) • (A e).1

/-- **Compositions of foot maps.**  Let `f` be a composition of foot maps, and of inverses of foot maps, along
    lines each of which is different from the next and not perpendicular to it (`O.FootChain l m f`).  Let `u`
    and `w` be points of the line `l` at the beginning and of the line `m` at the end, with the partners `u'`
    and `w'`, and let `f(u') = w'`.  Then `z_{m,w}(f(x)) = e₀ + A z_{l,u}(x)` for every point `x ≠ u'` of `l`,
    with a vector `e₀` of `F_{m,w}` and a linear map `A`; and
    `z_{m,w}(f(u)) = p(u, x) z_{m,w}(f(x)) + p(u, x') z_{m,w}(f(x'))` for a point `x ≠ u, u'` of `l` with
    partner `x'`. -/
def foot_chains : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (p : Point L → L → ℝ),
    O.IsPlane → O.IsTransition p → ∀ {l m : L} {f : On l → On m}, O.FootChain l m f →
  ∀ (u u' : On l) (w w' : On m), u'.1.1 = l ⊓ O.perp u.1.1 → w'.1.1 = m ⊓ O.perp w.1.1 → f u' = w' →
  ∀ {E₁ : Type v} {E₂ : Type w} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]
    {B₁ : E₁ →ₗ[ℝ] E₁ →ₗ[ℝ] ℝ} {β₁ : On l → E₁} {B₂ : E₂ →ₗ[ℝ] E₂ →ₗ[ℝ] ℝ} {β₂ : On m → E₂},
    Ortho.IsLineSpace p l B₁ β₁ → Ortho.IsLineSpace p m B₂ β₂ → (∀ x, x ≠ u' → f x ≠ w') ∧
    ∃ (e₀ : Ortho.lineF B₂ (β₂ w)) (A : Ortho.lineF B₁ (β₁ u) →ₗ[ℝ] Ortho.lineF B₂ (β₂ w)),
      (∀ x, x ≠ u' → ∃ e, e.1 = Ortho.lineZ B₁ β₁ u x ∧ Ortho.lineZ B₂ β₂ w (f x) = (e₀ + A e).1) ∧
      ∀ x x', x ≠ u' → x ≠ u → x'.1.1 = l ⊓ O.perp x.1.1 →
        Ortho.lineZ B₂ β₂ w (f u) = p u.1 x.1.1 • Ortho.lineZ B₂ β₂ w (f x) + p u.1 x'.1.1 • Ortho.lineZ B₂ β₂ w (f x')

/-! ### Grades -/

/-- **Rules for grades.**  (a) `g(x, P) = 1` for `x ≤ P`.  (b) `g(x, y) = 0` if and only if `g(y, x) = 0`, if
    and only if `x ⊥ y`.  (c) `g(x, x_P) = g(x, P)` unless `x ⊥ P`. -/
def grade_rules : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (g : Point L → L → ℝ), O.IsPlane →
    O.IsGrade g → (∀ (x : Point L) P, x.1 ≤ P → g x P = 1) ∧
  (∀ x y : Point L, (g x y.1 = 0 ↔ g y x.1 = 0) ∧ (g x y.1 = 0 ↔ x.1 ≤ O.perp y.1)) ∧
  ∀ (x : Point L) (P : L), ¬ x.1 ≤ O.perp P → ∃ y : Point L, y.1 = O.foot x.1 P ∧ g x y.1 = g x P

/-- **Powers.**  With `g` also `g^γ`, `γ > 0`, is a grade. -/
def powers_of_grades : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (g : Point L → L → ℝ),
    O.IsGrade g → ∀ γ : ℝ, 0 < γ → O.IsGrade fun x P => g x P ^ γ

/-- **The chain constant.**  The chain constant is finite if and only if `h(a, l) > 0` for one point and one
    line, if and only if for all, if and only if `m(a, b) > 0` for one orthogonal pair, if and only if for all.
    -/
def chain_constant : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (g : Point L → L → ℝ),
    O.IsPlane → O.IsGrade g → ∀ (l : L) (c : Point L), IsLine l → c.1 ≤ l →
  (O.chainF g l c ≠ ⊤ ↔ ∃ a m, IsLine m ∧ a.1 ≤ m ∧ 0 < O.hRow g a m) ∧
    (O.chainF g l c ≠ ⊤ ↔ ∀ a m, IsLine m → a.1 ≤ m → 0 < O.hRow g a m) ∧
  (O.chainF g l c ≠ ⊤ ↔ ∃ a b : Point L, a.1 ≤ O.perp b.1 ∧ 0 < O.mPair g a b) ∧
    (O.chainF g l c ≠ ⊤ ↔ ∀ a b : Point L, a.1 ≤ O.perp b.1 → 0 < O.mPair g a b)

/-- **The inequality of Ptolemy and interpolation.**  Let `Y` be a metric space with the inequality of Ptolemy
    and with interpolation maps, as a line without a point is.  Then `Y` is a dense part of a real Hilbert space
    whose norm gives the distance, and any point of `Y` can be its origin. -/
def ptolemy : Prop := ∀ {Y : Type u} [MetricSpace Y], Ptolemy Y → HasInterp Y → ∀ o : Y, ∃ (E : Type u)
    (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E) (ι : Y → E),
  (∀ x y, ‖ι x - ι y‖ = dist x y) ∧ DenseRange ι ∧ ι o = 0

/-- **A line is a part of a Hilbert space.**  Let `1 < F(2) < ∞` and `F(2)^e = 2`, and let `o` be a point of the
    line `l` other than `b`.  The points of `l` other than `b` form a dense additive subgroup `X` of a real
    Hilbert space `E` with origin `o` and the distance `q_b^e`.  For `k` in `X` the map `x ↦ x + k` of `X` onto
    `X` is the restriction of a projectivity of `l` that fixes `b`.  A similarity of `X` onto itself extends to
    a map `x ↦ κ A x + c` of `E`, with `A` linear and isometric and `κ > 0`, and this is its only continuous
    extension. -/
def line_as_space : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (g : Point L → L → ℝ),
    O.IsPlane → O.IsGrade g → ∀ (l : L) (b : Point L), IsLine l → b.1 ≤ l →
  ∀ o : {x : Point L // x.1 ≤ l ∧ x ≠ b}, 1 < O.chainF g l b → O.chainF g l b ≠ ⊤ → ∃ e : ℝ, 0 < e ∧
    O.chainF g l b = ENNReal.ofReal (2 ^ (1 / e)) ∧
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (ι : {x : Point L // x.1 ≤ l ∧ x ≠ b} → E), DenseRange ι ∧
      (∀ x y, ‖ι x - ι y‖ = O.qK g b x.1 y.1 ^ e) ∧ ι o = 0 ∧ ((∀ x y, ∃ z, ι z = ι x + ι y) ∧ ∀ x, ∃ z, ι z = -ι x) ∧
      (∀ k, ∃ T, IsProjectivity l l T ∧ T b.1 = b.1 ∧ ∀ x, ∃ y, y.1.1 = T x.1.1 ∧ ι y = ι x + ι k) ∧
      ∀ (σ : {x : Point L // x.1 ≤ l ∧ x ≠ b} ≃ {x : Point L // x.1 ≤ l ∧ x ≠ b}) (r : ℝ), 0 < r →
        (∀ x y, O.qK g b (σ x).1 (σ y).1 = r * O.qK g b x.1 y.1) →
        ∃ (κ : ℝ) (A : E →ₗᵢ[ℝ] E) (c : E), 0 < κ ∧ (∀ x, ι (σ x) = κ • A (ι x) + c) ∧ ∀ F : E → E, Continuous F →
          (∀ x, F (ι x) = ι (σ x)) → ∀ z, F z = κ • A z + c

/-- **One line makes the plane a Moufang plane.**  If `1 < F(2) < ∞` for one line and one point of it, the plane
    is a Moufang plane.  (The proof goes through the classification of the planes with a transition
    probability.) -/
def moufang : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (g : Point L → L → ℝ),
    O.IsPlane → O.IsGrade g → ∀ (l : L) (b : Point L), IsLine l → b.1 ≤ l → 1 < O.chainF g l b →
    O.chainF g l b ≠ ⊤ → IsMoufang L

/-- **The partner is the origin.**  Let `1 < F(2) < ∞` and `F(2)^e = 2`.  The points of a line other than `b`
    form a dense part of a real Hilbert space, with the distance `q_b^e`, whose origin is the partner `a` of
    `b`.  In it the partner map is `x ↦ -x/|x|²`, and `g(x, a)^(2e) = 1/(1 + |x|²)`. -/
def partner_as_origin : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (g : Point L → L → ℝ),
    O.IsPlane → O.IsGrade g → ∀ (l : L) (a b : Point L), IsLine l → b.1 ≤ l → a.1 = l ⊓ O.perp b.1 →
    1 < O.chainF g l b → O.chainF g l b ≠ ⊤ →
  ∃ e : ℝ, 0 < e ∧ O.chainF g l b = ENNReal.ofReal (2 ^ (1 / e)) ∧
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (ι : {x : Point L // x.1 ≤ l ∧ x ≠ b} → E), DenseRange ι ∧
      (∀ x y, ‖ι x - ι y‖ = O.qK g b x.1 y.1 ^ e) ∧ (∀ x, ι x = 0 ↔ x.1 = a) ∧
      (∀ x y, x.1 ≠ a → y.1.1 = l ⊓ O.perp x.1.1 → ι y = -(1 / ‖ι x‖ ^ 2) • ι x) ∧
        ∀ x, g x.1 a.1 ^ (2 * e) * (1 + ‖ι x‖ ^ 2) = 1

/-- **The larger of two returns.**  For a point `a` of a line `l` and its partner `b`, the infimum of the larger
    of the returns `R_a(y) = g(a, y) g(y, a)` and `R_a(y')` is `h(a, l)² = m(a, b)² = 1/F(2)`; `F(2)` is the
    chain constant of any line and any point of it. -/
def larger_return : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (g : Point L → L → ℝ),
    O.IsPlane → O.IsGrade g → ∀ (l : L) (a b : Point L), IsLine l → a.1 ≤ l → b.1 = l ⊓ O.perp a.1 →
  O.returns g a l = O.hRow g a l ^ 2 ∧ O.hRow g a l ^ 2 = O.mPair g a b ^ 2 ∧
    ∀ (m : L) (c : Point L), IsLine m → c.1 ≤ m → ENNReal.ofReal (O.hRow g a l ^ 2) = (O.chainF g m c)⁻¹

/-! ### Gauges -/

/-- **The lemma of Bohnenblust.**  A homogeneous, symmetric, associative and monotone `F` on `[0, ∞)²` with
    `F(0, 1) = 1` is `(a^s + b^s)^(1/s)` for some `s > 0`, or it is the maximum.  No continuity is assumed. -/
def bohnenblust : Prop := ∀ F : ℝ → ℝ → ℝ, IsLaw F →
  (∃ s : ℝ, 0 < s ∧ ∀ a b, 0 ≤ a → 0 ≤ b → F a b = (a ^ s + b ^ s) ^ (1 / s)) ∨ ∀ a b, 0 ≤ a → 0 ≤ b → F a b = max a b

/-- **Another law of the whole.**  Let `p'` have values in `[0, 1]`, with `p'(x, P) = 0` exactly for `x ⊥ P`,
    `p'(x, V) = 1`, (T3), and `p'(x, P ⊕ Q) = F(p'(x, P), p'(x, Q))` for such an `F`.  Then a power `(p')^s` is
    a transition probability, or `p'` is a transition possibility. -/
def law_of_the_whole : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)
    (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ) (F : ℝ → ℝ → ℝ), IsLaw F →
  (∀ x P, 0 ≤ p x P ∧ p x P ≤ 1) → (∀ x P, p x P = 0 ↔ x.1 ≤ H.ortho.perp P) → (∀ x, p x ⊤ = 1) → H.ortho.Chain p →
    (∀ x P Q, P ≤ H.ortho.perp Q → p x (P ⊔ Q) = F (p x P) (p x Q)) →
      (∃ s : ℝ, 0 < s ∧ H.ortho.IsTransition fun x P => p x P ^ s) ∨ H.ortho.IsPossibility p

/-- **Spaces with another law of the whole**: `spaces` with (T2) replaced by any such law, for a power of the
    map. -/
def spaces_with_a_law : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)
    (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ) (F : ℝ → ℝ → ℝ), 3 ≤ Module.finrank Dᵐᵒᵖ V → IsLaw F →
    H.ortho.IsT1 p → H.ortho.Chain p →
    (∀ x P Q, P ≤ H.ortho.perp Q → p x (P ⊔ Q) = F (p x P) (p x Q)) →
      ∃ s : ℝ, 0 < s ∧ CharZero D ∧ ((∃ φ : D →+* ℝ, H.Fits (fun x P => p x P ^ s) φ) ∨
        (∃ φ : D →+* ℂ, H.Fits (fun x P => p x P ^ s) φ) ∨
        ∃ φ : D →+* ℍ, H.Fits (fun x P => p x P ^ s) φ)

/-- **What the chain law gives of the conditions in `bohnenblust`**, for any law of the whole: homogeneity and
    `F(a, b) ≥ max(a, b)` at the values that occur, and `p'(x, P) ≤ p'(x, R)` for `P ≤ R`. -/
def chain_law_gives : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)
    (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ) (F : ℝ → ℝ → ℝ), (∀ x P, 0 ≤ p x P ∧ p x P ≤ 1) →
    (∀ x P, p x P = 0 ↔ x.1 ≤ H.ortho.perp P) → H.ortho.Chain p →
  (∀ x P Q, P ≤ H.ortho.perp Q → p x (P ⊔ Q) = F (p x P) (p x Q)) →
    (∀ (x : Point (Submodule Dᵐᵒᵖ V)) (P P₁ P₂ : Submodule Dᵐᵒᵖ V), P₁ ≤ P → P₂ ≤ P → P₁ ≤ H.ortho.perp P₂ →
      ¬ x.1 ≤ H.ortho.perp P → ∀ y, y.1 = H.ortho.foot x.1 P →
      F (p x P * p y P₁) (p x P * p y P₂) = p x P * F (p y P₁) (p y P₂)) ∧
    (∀ x P R, P ≤ R → p x P ≤ p x R) ∧ ∀ x P Q, P ≤ H.ortho.perp Q → max (p x P) (p x Q) ≤ F (p x P) (p x Q)

/-- **The involution keeps the scale.**  An absolute value that the involution does not preserve is not the
    scale of a gauge.  (An example is the absolute value of a prime factor of `ℓ ≡ 1` modulo `4` on `ℚ(i)ⁿ` with
    complex conjugation.) -/
def scale_preserved : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (c : D → ℝ) (a : D), 3 ≤ Module.finrank Dᵐᵒᵖ V →
    c (star a) ≠ c a → ¬ ∃ N, H.IsGauge N c

/-- **Scales over the rational numbers.**  Let `D = ℚ` and `n ≥ 3`, with an orthogonal basis `b`.  (i)–(iii) If
    the scale of a gauge is not trivial, it is `|·|_ℓ^σ` for an odd prime `ℓ` and some `σ > 0`, and the form has
    no nonzero zero in `ℚ_ℓⁿ`.  (iv) If `ℓ` is odd and the form has no nonzero zero in `ℚ_ℓⁿ`, then `|q|_ℓ^τ` is
    a gauge with scale `|·|_ℓ^(2τ)` for every `τ > 0`.  (The form on `ℚ_ℓⁿ` is written in the coordinates of
    `b`; `lad ℓ` is `|·|_ℓ`.) -/
def rational_scales : Prop := ∀ {V : Type v} [AddCommGroup V] [Module ℚᵐᵒᵖ V] [FiniteDimensional ℚᵐᵒᵖ V]
    (H : Herm ℚ V) {ι : Type} [Fintype ι] (b : ι → V), 3 ≤ Module.finrank ℚᵐᵒᵖ V → H.OrthoBasis b →
  (∀ N c, H.IsGauge N c → ¬ IsTrivialScale c → ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (σ : ℝ), 0 < σ ∧
    (∀ a, c a = lad ℓ a ^ σ) ∧ ℓ ≠ 2 ∧
    ∀ x : ι → ℚ_[ℓ], ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * (x i * x i) = 0 → x = 0) ∧
  ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 2 → (∀ x : ι → ℚ_[ℓ], ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * (x i * x i) = 0 → x = 0) →
    ∀ τ : ℝ, 0 < τ → H.IsGauge (fun v => lad ℓ (H.q v) ^ τ) fun a => lad ℓ a ^ (2 * τ)

/-- **Two types.**  On `ℚ³` with `q(v) = v₁² + v₂² + 3v₃²` let `N_t(v)` be `|q(v)|₃` if `q(v)` has even `3`-adic
    valuation, and `t |q(v)|₃` otherwise.  `N_t` is a gauge if and only if `1/3 ≤ t ≤ 3`; then
    `Π(⟨(1,0,1)⟩, ⟨e₃⟩) = t/3` and `Π(⟨e₃⟩, ⟨(1,0,1)⟩) = 1/(3t)`, so different `t` give different possibilities;
    and the `N_t` are, up to positive factors, all the gauges with scale `|·|₃²`. -/
def two_types : Prop :=
  (∀ v, Nt 1 v = lad 3 (Q113.q v)) ∧ (∀ t : ℝ, 0 < t → ((∃ c, Q113.IsGauge (Nt t) c) ↔ 1 / 3 ≤ t ∧ t ≤ 3)) ∧
  (∀ t : ℝ, 1 / 3 ≤ t → t ≤ 3 → ∀ p : Point (Submodule ℚᵐᵒᵖ (Fin 3 → ℚ)) → Submodule ℚᵐᵒᵖ (Fin 3 → ℚ) → ℝ,
    Q113.Reads (Nt t) p →
    p (line ℚ _ v13_ne) (line ℚ _ v3_ne).1 = t / 3 ∧ p (line ℚ _ v3_ne) (line ℚ _ v13_ne).1 = 1 / (3 * t)) ∧
  ∀ N, Q113.IsGauge N (fun a => lad 3 a ^ (2 : ℝ)) ↔ ∃ a t, 0 < a ∧ 1 / 3 ≤ t ∧ t ≤ 3 ∧ ∀ v, N v = a * Nt t v

/-- **Three rational forms.**  (a) For `v₁² + v₂² + v₃²` the support is the only transition possibility, and
    there is one transition probability.  (b) For `v₁² + v₂² + 3v₃²` there is one transition probability, and a
    scale that is not trivial is a power of `|·|₃`; `|q|₃` is a gauge.  (c) For `v₁² + v₂² - 3v₃²` there is no
    transition probability, `|q|₃` is a gauge, and a scale that is not trivial is a power of `|·|₃`. -/
def three_rational_forms : Prop :=
  ((∀ p, Q111.ortho.IsPossibility p → Q111.ortho.IsSupport p) ∧ ∃! p, Q111.ortho.IsTransition p) ∧
  ((∃! p, Q113.ortho.IsTransition p) ∧ (∀ N c, Q113.IsGauge N c → ¬ IsTrivialScale c → ∃ σ : ℝ, 0 < σ ∧
    ∀ a, c a = lad 3 a ^ σ) ∧
    ∃ c, Q113.IsGauge (fun v => lad 3 (Q113.q v)) c) ∧
  ((¬ ∃ p, Q11m3.ortho.IsTransition p) ∧ (∀ N c, Q11m3.IsGauge N c → ¬ IsTrivialScale c → ∃ σ : ℝ, 0 < σ ∧
    ∀ a, c a = lad 3 a ^ σ) ∧
    ∃ c, Q11m3.IsGauge (fun v => lad 3 (Q11m3.q v)) c)

/-- **The values of a scale.**  The values of a scale that is not trivial are dense in `(0, ∞)`, or they are the
    powers of one number `γ > 1`. -/
def dense_or_power : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (N : V → ℝ) (c : D → ℝ), 3 ≤ Module.finrank Dᵐᵒᵖ V →
    H.IsGauge N c → ¬ IsTrivialScale c → DenseScale c ∨ ∃ γ, PowerScale c γ

/-- **The gauges of a scale.**  Let `N` be a gauge with scale `c`, and `N_c(v) = c(q(v))^(1/2)`.  (a) `N_c` is a
    gauge with scale `c`.  (b) If the values of `c` are dense, `N = a N_c`.  (c) If they are the powers of
    `γ > 1`, there are `a > 0` and `γ^(-1/2) ≤ t ≤ γ^(1/2)` with `N = a N_c` at the even vectors and
    `N = a t N_c` at the odd ones; and for each such `t` this defines a gauge `N_{c,t}` with scale `c`. -/
def gauges_of_a_scale : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (N : V → ℝ) (c : D → ℝ), 3 ≤ Module.finrank Dᵐᵒᵖ V →
    H.IsGauge N c →
  H.IsGauge (H.formGauge c) c ∧ (DenseScale c → ∃ a, 0 < a ∧ ∀ v, N v = a * H.formGauge c v) ∧
  ∀ γ, PowerScale c γ → (∃ a t, 0 < a ∧ (√γ)⁻¹ ≤ t ∧ t ≤ √γ ∧ (∀ v, H.Even c γ v → N v = a * H.formGauge c v) ∧
    ∀ v, ¬ H.Even c γ v → N v = a * t * H.formGauge c v) ∧
    ∀ t, (√γ)⁻¹ ≤ t → t ≤ √γ → H.IsGauge (H.typeGauge c γ t) c

/-- **When the types differ.**  If `V` has even and odd vectors, the possibilities of the `N_{c,t}` are all
    different.  Otherwise every gauge with scale `c` is a positive multiple of `N_c`. -/
def types_differ : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (N : V → ℝ) (c : D → ℝ) (γ : ℝ),
    3 ≤ Module.finrank Dᵐᵒᵖ V → H.IsGauge N c → PowerScale c γ →
  ((∃ u, u ≠ 0 ∧ H.Even c γ u) → (∃ w, w ≠ 0 ∧ ¬ H.Even c γ w) → ∀ (t t' : ℝ)
    (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ), (√γ)⁻¹ ≤ t → t ≤ √γ → (√γ)⁻¹ ≤ t' → t' ≤ √γ →
    H.Reads (H.typeGauge c γ t) p → H.Reads (H.typeGauge c γ t') p → t = t') ∧
  (((∀ v, v ≠ 0 → H.Even c γ v) ∨ ∀ v, v ≠ 0 → ¬ H.Even c γ v) → ∃ a, 0 < a ∧ ∀ v, N v = a * H.formGauge c v)

/-- **Rational dimension five.**  Over `ℚ`, in dimension `n ≥ 5`, the support is the only transition
    possibility. -/
def rational_dimension_five : Prop := ∀ {V : Type v} [AddCommGroup V] [Module ℚᵐᵒᵖ V] [FiniteDimensional ℚᵐᵒᵖ V]
    (H : Herm ℚ V) (p : Point (Submodule ℚᵐᵒᵖ V) → Submodule ℚᵐᵒᵖ V → ℝ), 5 ≤ Module.finrank ℚᵐᵒᵖ V →
    H.ortho.IsPossibility p → H.ortho.IsSupport p

/-- **Odd primes.**  Over `ℚ`, let `n ≥ 3`, and let `ℓ` be an odd prime at which the form has no nonzero zero in
    `ℚ_ℓⁿ`.  Then the `ℓ`-adic valuation of `q(v)` takes even and odd values, and for `σ > 0` the gauges with
    scale `|·|_ℓ^σ` are the positive multiples of the maps `N_t`, `ℓ^(-σ/2) ≤ t ≤ ℓ^(σ/2)`, with
    `N_t = |q|_ℓ^(σ/2)` where the valuation is even and `t |q|_ℓ^(σ/2)` where it is odd. -/
def rational_primes : Prop := ∀ {V : Type v} [AddCommGroup V] [Module ℚᵐᵒᵖ V] [FiniteDimensional ℚᵐᵒᵖ V]
    (H : Herm ℚ V) {ι : Type} [Fintype ι] (b : ι → V) (ℓ : ℕ) [Fact ℓ.Prime] (σ : ℝ), 3 ≤ Module.finrank ℚᵐᵒᵖ V →
    H.OrthoBasis b → ℓ ≠ 2 → 0 < σ →
  (∀ x : ι → ℚ_[ℓ], ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * (x i * x i) = 0 → x = 0) →
    (∃ v, v ≠ 0 ∧ ∃ n : ℤ, lad ℓ (H.q v) = (ℓ : ℝ) ^ (2 * n)) ∧
      (∃ v, v ≠ 0 ∧ ∃ n : ℤ, lad ℓ (H.q v) = (ℓ : ℝ) ^ (2 * n + 1)) ∧
      ∀ N : V → ℝ, H.IsGauge N (fun a => lad ℓ a ^ σ) ↔ ∃ a t, 0 < a ∧ (√((ℓ : ℝ) ^ σ))⁻¹ ≤ t ∧ t ≤ √((ℓ : ℝ) ^ σ) ∧
        ∀ v, N v = a * H.typeGauge (fun a => lad ℓ a ^ σ) ((ℓ : ℝ) ^ σ) t v

/-- **Non-archimedean scales.**  Let `p'` have values in `[0, 1]`, (T1') and (T3), and a non-archimedean scale.
    Then every weight of `p'` is a gauge, and `p'` is a transition possibility.  If the scale is trivial, `p'`
    is the support. -/
def non_archimedean : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (N : V → ℝ) (c : D → ℝ)
    (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ), 3 ≤ Module.finrank Dᵐᵒᵖ V → H.IsWeight N c →
    H.Reads N p → (∀ x P, p x P ≤ 1) → IsNonarch c →
  H.IsGauge N c ∧ H.ortho.IsPossibility p ∧ (IsTrivialScale c → H.ortho.IsSupport p)

/-- **Between sum and maximum.**  On `ℚ³` with `v₁² + v₂² + 3v₃²` let `p` be the Born weight, `h(r) = r |r|₃²`
    and `p' = h ∘ p`.  (i) `p' ≤ p`, the values are in `[0, 1]`, and `p'` has (T1) and (T3).  (ii) It has the
    law of the whole `F(a, b) = h(h(a) + h(b))`, which is symmetric, associative and homogeneous on `ℚ`, with
    `F(a, 0) = a`.  (iii) From `⟨(1,1,1)⟩` its values are `1/5, 1/5, 1/15` at the coordinate lines and `2/5`,
    `4/5` at two planes, so `F` is no power sum and not the maximum on the values that occur. -/
def another_law : Prop :=
  (∀ x P, lawQ x P ≤ bornQ x P) ∧ Q113.ortho.IsGrade (fun x P => ((lawQ x P : ℚ) : ℝ)) ∧
    (∀ x P, lawQ x P = 1 ↔ x.1 ≤ P) ∧
  (∀ x P Q, P ≤ Q113.ortho.perp Q → lawQ x (P ⊔ Q) = lawF (lawQ x P) (lawQ x Q)) ∧
  ((∀ a b, lawF a b = lawF b a) ∧ (∀ a b c, lawF (lawF a b) c = lawF a (lawF b c)) ∧ (∀ a, lawF a 0 = a) ∧
    ∀ r a b, lawF (r * a) (r * b) = r * lawF a b) ∧
  (let x := line ℚ _ v111_ne;
    lawQ x (line ℚ _ v1_ne).1 = 1 / 5 ∧ lawQ x (line ℚ _ v2_ne).1 = 1 / 5 ∧ lawQ x (line ℚ _ v3_ne).1 = 1 / 15 ∧
    lawQ x ((line ℚ _ v1_ne).1 ⊔ (line ℚ _ v2_ne).1) = 2 / 5 ∧
      lawQ x ((line ℚ _ v1_ne).1 ⊔ (line ℚ _ v3_ne).1) = 4 / 5) ∧
  (¬ ∃ s : ℝ, 0 < s ∧ ((lawF (1 / 5) (1 / 5) : ℚ) : ℝ) ^ s = ((1 / 5 : ℚ) : ℝ) ^ s + ((1 / 5 : ℚ) : ℝ) ^ s ∧
      ((lawF (1 / 5) (1 / 15) : ℚ) : ℝ) ^ s = ((1 / 5 : ℚ) : ℝ) ^ s + ((1 / 15 : ℚ) : ℝ) ^ s) ∧ lawF (1 / 5)
        (1 / 5) ≠ max (1 / 5) (1 / 5)

/-- **That law is of neither kind.**  No power of `p'` is a transition probability, and `p'` is not a transition
    possibility.  A weight of `p'` is `q |q|₃²`, with the scale `a² |a|₃⁴`, and `p' = p Π²` for the transition
    possibility `Π` of the gauge `|q|₃`. -/
def another_law_kinds : Prop :=
  (¬ ∃ s : ℝ, 0 < s ∧ Q113.ortho.IsTransition fun x P => ((lawQ x P : ℚ) : ℝ) ^ s) ∧
    (¬ Q113.ortho.IsPossibility fun x P => ((lawQ x P : ℚ) : ℝ)) ∧
  (Q113.IsWeight (fun v => (Q113.q v : ℝ) * lad 3 (Q113.q v) ^ 2) (fun a => (a : ℝ) ^ 2 * lad 3 a ^ 4) ∧
    Q113.Reads (fun v => (Q113.q v : ℝ) * lad 3 (Q113.q v) ^ 2) fun x P => ((lawQ x P : ℚ) : ℝ)) ∧
  ∀ p, Q113.Reads (fun v => lad 3 (Q113.q v)) p → ∀ x P, ((lawQ x P : ℚ) : ℝ) = bornQ x P * p x P ^ 2

/-- **The symmetric part.**  Let `N` be a gauge with scale `c`, and `g(⟨v⟩) = N(v)/N_c(v)`.  Then
    `Π_N(x, y) = Π_{N_c}(x, y) g(y)/g(x)` with the symmetric
    `Π_{N_c}(x, y) = c(⟨v, w⟩)/(c(q(v)) c(q(w)))^(1/2)`; hence `Π_N(x, y) g(x)² = Π_N(y, x) g(y)²`, and the
    product along a cycle is the product along the reversed cycle. -/
def symmetric_part : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (N : V → ℝ) (c : D → ℝ)
    (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ), 3 ≤ Module.finrank Dᵐᵒᵖ V → H.IsGauge N c → H.Reads N p →
  (∀ (v w : V) (hv : v ≠ 0) (hw : w ≠ 0), p (line D v hv) (line D w hw).1 =
      c (H.form v w) / (√(c (H.q v)) * √(c (H.q w))) * ((N w / H.formGauge c w) / (N v / H.formGauge c v)) ∧
    p (line D v hv) (line D w hw).1 * (N v / H.formGauge c v) ^ 2 = p (line D w hw)
      (line D v hv).1 * (N w / H.formGauge c w) ^ 2) ∧
  ∀ (x : ℕ → Point (Submodule Dᵐᵒᵖ V)) (n : ℕ), x n = x 0 → ∏ i ∈ Finset.range n, p (x i)
    (x (i + 1)).1 = ∏ i ∈ Finset.range n, p (x (i + 1)) (x i).1

/-- **Symmetric, or of two types.**  Let the scale not be trivial.  If `N` is a positive multiple of `N_c`,
    `Π_N` is symmetric.  Otherwise the values of `c` are the powers of some `γ`, both types occur, `N` is a
    positive multiple of `N_{c,t}` for some `t ≠ 1`, the values in the two directions between an even line `x`
    and an odd line `y` satisfy `Π_N(x, y) = t² Π_N(y, x)`, those between lines of one type agree, and `Π_N` is
    not symmetric. -/
def symmetric_or_two_types : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (N : V → ℝ) (c : D → ℝ)
    (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ), 3 ≤ Module.finrank Dᵐᵒᵖ V → H.IsGauge N c →
    ¬ IsTrivialScale c → H.Reads N p →
  ((∃ a, 0 < a ∧ ∀ v, N v = a * H.formGauge c v) ∧ ∀ x y : Point (Submodule Dᵐᵒᵖ V), p x y.1 = p y x.1) ∨
  ∃ γ, PowerScale c γ ∧ (∃ u, u ≠ 0 ∧ H.Even c γ u) ∧ (∃ w, w ≠ 0 ∧ ¬ H.Even c γ w) ∧
    ∃ a t, 0 < a ∧ (√γ)⁻¹ ≤ t ∧ t ≤ √γ ∧ t ≠ 1 ∧ (∀ v, N v = a * H.typeGauge c γ t v) ∧
      (∀ (v w : V) (hv : v ≠ 0) (hw : w ≠ 0), H.Even c γ v → ¬ H.Even c γ w → p (line D v hv)
        (line D w hw).1 = t ^ 2 * p (line D w hw) (line D v hv).1) ∧
      (∀ (v w : V) (hv : v ≠ 0) (hw : w ≠ 0), (H.Even c γ v ↔ H.Even c γ w) → p (line D v hv)
        (line D w hw).1 = p (line D w hw) (line D v hv).1) ∧
      ¬ ∀ x y : Point (Submodule Dᵐᵒᵖ V), p x y.1 = p y x.1

/-- **The types are exchanged by reversal.**  `Π_{N_{c,1/t}}(x, y) = Π_{N_{c,t}}(y, x)`. -/
def type_reversed : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V) (N : V → ℝ) (c : D → ℝ) (γ t : ℝ)
    (p p' : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ), 3 ≤ Module.finrank Dᵐᵒᵖ V → H.IsGauge N c →
    PowerScale c γ →
  (√γ)⁻¹ ≤ t → t ≤ √γ → H.Reads (H.typeGauge c γ t) p → H.Reads (H.typeGauge c γ t⁻¹) p' →
    ∀ x y : Point (Submodule Dᵐᵒᵖ V), p' x y.1 = p y x.1

/-- **Symmetric possibilities.**  Let `n ≥ 3`.  A transition possibility `Π` is symmetric if and only if
    `Π(⟨v⟩, P) = c₀(q(v)⁻¹ q(v_P))` for a non-archimedean absolute value `c₀`; the scale of `Π` is then `c₀²`.
    If the values of the scale are dense, `Π` is symmetric. -/
def symmetric_possibilities : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)
    (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ), 3 ≤ Module.finrank Dᵐᵒᵖ V → H.ortho.IsPossibility p →
  ((∀ x y : Point (Submodule Dᵐᵒᵖ V), p x y.1 = p y x.1) ↔ ∃ c₀, IsNonarch c₀ ∧ ∀ v (hv : v ≠ 0) P u,
    H.IsProj P v u → p (line D v hv) P = c₀ ((H.q v)⁻¹ * H.q u)) ∧
  (∀ c₀ N c, IsNonarch c₀ → (∀ v (hv : v ≠ 0) P u, H.IsProj P v u → p (line D v hv) P = c₀ ((H.q v)⁻¹ * H.q u)) →
    H.IsGauge N c → H.Reads N p → ∀ a, c a = c₀ a ^ 2) ∧
  ∀ N c, H.IsGauge N c → H.Reads N p → DenseScale c → ∀ x y : Point (Submodule Dᵐᵒᵖ V), p x y.1 = p y x.1

/-- **The product formula.**  On `ℚ³` with `q(v) = v₁² + v₂² + 3v₃²` let `Π` be the transition possibility of
    the gauge `|q|₃`.  For lines `x` and `y` that are not orthogonal the Born weight `r = p(x, y)` is a positive
    rational number, `Π(x, y) = |r|₃`, and `p(x, y) Π(x, y) ∏_{ℓ ≠ 3} |r|_ℓ = 1`, the product being over the
    primes `ℓ ≠ 3`.  No other transition possibility on this space has this property. -/
def product_formula : Prop := ∃ p : Point (Submodule ℚᵐᵒᵖ (Fin 3 → ℚ)) → Submodule ℚᵐᵒᵖ (Fin 3 → ℚ) → ℝ,
    Q113.Reads (fun v => lad 3 (Q113.q v)) p ∧ Q113.ortho.IsPossibility p ∧
  (∀ x y : Point (Submodule ℚᵐᵒᵖ (Fin 3 → ℚ)), ¬ x.1 ≤ Q113.ortho.perp y.1 → 0 < bornQ x y.1 ∧
    p x y.1 = ((padicNorm 3 (bornQ x y.1) : ℚ) : ℝ) ∧
    ((bornQ x y.1 : ℚ) : ℝ) * p x y.1 * (((∏ᶠ ℓ ∈ {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ 3},
      padicNorm ℓ (bornQ x y.1)) : ℚ) : ℝ) = 1) ∧
  ∀ p', Q113.ortho.IsPossibility p' → (∀ x y : Point (Submodule ℚᵐᵒᵖ (Fin 3 → ℚ)), ¬ x.1 ≤ Q113.ortho.perp y.1 →
    ((bornQ x y.1 : ℚ) : ℝ) * p' x y.1 * (((∏ᶠ ℓ ∈ {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ 3},
      padicNorm ℓ (bornQ x y.1)) : ℚ) : ℝ) = 1) → p' = p

/-- **Orders of magnitude.**  Let `D = ℚ(t)` and `q(v) = ∑ aᵢ vᵢ²` with `aᵢ ∈ ℚ[t]` whose coefficients at the
    lowest power of `t` are positive.  For `σ > 0`, `Π(⟨v⟩, P) = e^(-σν(q(v)⁻¹ q(v_P)))` is a symmetric
    transition possibility.  For a transcendental `s > 0` with `aᵢ(s) > 0` the values `p_s(⟨v⟩, P)` of
    `q(v)⁻¹ q(v_P)` at `s` are a transition probability, and `p_s(x, P)^(σ/ln(1/s))` tends to `Π(x, P)` as `s`
    tends to zero through the positive transcendental numbers. -/
def orders_of_magnitude : Prop := ∀ (n : ℕ) [NeZero n] (a : Fin n → Polynomial ℚ)
    (ha : ∀ i, 0 < Qt.lc (Qt.of (a i))) (σ : ℝ),
    0 < σ →
  (functionForm a ha).ortho.IsPossibility (fun x P => Qt.size σ ((functionForm a ha).ratio x P)) ∧
  (∀ x y : Point (Submodule Qtᵐᵒᵖ (Fin n → Qt)),
    Qt.size σ ((functionForm a ha).ratio x y.1) = Qt.size σ ((functionForm a ha).ratio y x.1)) ∧
  (∀ s : ℝ, Transcendental ℚ s → (∀ i, 0 < Polynomial.aeval s (a i)) →
    (functionForm a ha).ortho.IsTransition fun x P => Qt.ev s ((functionForm a ha).ratio x P)) ∧
  ∀ x P, ¬ x.1 ≤ (functionForm a ha).ortho.perp P →
    Filter.Tendsto (fun s => Qt.ev s ((functionForm a ha).ratio x P) ^ (σ / Real.log (1 / s)))
    (nhdsWithin 0 {s | 0 < s ∧ Transcendental ℚ s}) (nhds (Qt.size σ ((functionForm a ha).ratio x P)))

/-! ### States, effects and filters -/

/-- **The chain law and the filters.**  Let `b ≤ a`.  The chain law `p(x, b) = p(x, a) p(x_a, b)` holds for all
    atoms `x` not orthogonal to `a` if and only if `b ∘ Φ(a) = b`, and if and only if `Φ(b) Φ(a)` is a filter;
    then `Φ(b) Φ(a) = Φ(b)`.  (Of (H) only the density of the span of the pure states is used.) -/
def chain_law_of_filters : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
    {L : Type u}
    [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O), Dense (Submodule.span ℝ M.pure : Set W) →
    ∀ a b, b ≤ a →
  (A.ChainAt a b ↔ ∀ w, A.eff b (A.Φ a w) = A.eff b w) ∧ (A.ChainAt a b ↔ M.IsFilter A.fil (A.Φ b ∘ₗ A.Φ a)) ∧
    (A.ChainAt a b → A.Φ b ∘ₗ A.Φ a = A.Φ b)

open StateSpace Postulate in
/-- **Planes in finite dimension.**  Let a model of Axioms 2, 4 and 7 have a state space of finite dimension and
    propositions that form an orthocomplemented projective plane.  Then it is the standard model of `H₃(ℝ)`,
    `H₃(ℂ)`, `H₃(ℍ)` or `H₃(𝕆)`: a linear isomorphism carries the states onto the elements of trace one of the
    cone of squares, the proposition `P` to `ρ ↦ tr(ρ ∘ P)` and its filter to `U_P` (`IsStandard`, where
    `U_P ρ = P ρ P`, and `IsOctonionic`, where `U_P = 2 L_P² - L_P`). -/
def standard_models_planes : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {M : StateSpace W} {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O), O.IsPlane →
    O.IsTransition A.p ∧
  ((∃ (F : L → Submodule ℝᵐᵒᵖ (Fin 3 → ℝ)) (Θ : W ≃ₗ[ℝ] HermMat ℝ (Fin 3)), ChainLaw.IsStandard A F Θ) ∨
   (∃ (F : L → Submodule ℂᵐᵒᵖ (Fin 3 → ℂ)) (Θ : W ≃ₗ[ℝ] HermMat ℂ (Fin 3)), ChainLaw.IsStandard A F Θ) ∨
   (∃ (F : L → Submodule ℍᵐᵒᵖ (Fin 3 → ℍ)) (Θ : W ≃ₗ[ℝ] HermMat ℍ (Fin 3)), ChainLaw.IsStandard A F Θ) ∨
   ∃ (e : L ≃o JIdem octData) (Θ : W ≃ₗ[ℝ] HO), Postulate.IsOctonionic A e Θ)

/-- **Effects are determined.**  An effect that is `1` at the pure states where `a` is `1`, and `0` at those
    where `a^⊥` is `1`, is `a`.  So no nonzero effect vanishes at all pure states, and the state space has no
    direct summand without pure states. -/
def effects_are_determined : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
    {L : Type u}
    [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O),
  (∀ (a : L), ∀ f ∈ M.effects, (∀ α ∈ M.pure, A.eff a α = 1 → f α = 1) →
    (∀ α ∈ M.pure, A.eff (O.perp a) α = 1 → f α = 0) → f = A.eff a) ∧
  (∀ f ∈ M.effects, (∀ α ∈ M.pure, f α = 0) → f = 0) ∧
  ∀ Q : W →L[ℝ] W, (∀ w ∈ M.cone, Q w ∈ M.cone) → (∀ w ∈ M.cone, w - Q w ∈ M.cone) → (∀ α ∈ M.pure, Q α = 0) → Q = 0

/-- **A maximum on a face.**  Let the pure states span a dense subspace, and let `g` be a continuous linear
    functional that attains its maximum `m` on the face `S_T` at two pure states.  Then `g = m` at the states
    `α` of `S_T` with `Φ(T) α = α`, and on all of `S_T` if `S_T` is the closed convex hull of its pure states,
    as it is under (H). -/
def maximum_on_a_face : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
    {L : Type u}
    [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O), Dense (Submodule.span ℝ M.pure : Set W) →
    ∀ (T : L), IsHeightTwo T → ∀ v w : Point L, v.1 ≤ T → w.1 ≤ T → v ≠ w →
  ∀ (g : W →L[ℝ] ℝ) (m : ℝ), (∀ α ∈ A.face T, g α ≤ m) → g (A.st v) = m → g (A.st w) = m →
    (∀ α ∈ A.face T, A.Φ T α = α → g α = m) ∧ (A.face T ⊆ closure (convexHull ℝ {α | ∃ x : Point L, x.1 ≤ T ∧
      α = A.st x}) → ∀ α ∈ A.face T, g α = m)

/-- **Functionals on a face, with (H).**  Assume (H).  For every plane `T` and atom `w ≤ T`, a continuous linear
    functional on the closed span of `S_T` that is nonnegative on `S_T` and vanishes at `α_w` is a multiple of
    the restriction of `T ∧ w^⊥`. -/
def functionals_on_a_face : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
    {L : Type u}
    [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O), A.H → ∀ (T : L), IsHeightTwo T →
    ∀ w : Point L, w.1 ≤ T → ∀ g : A.spanFace T →L[ℝ] ℝ,
  (∀ v : A.spanFace T, (v : W) ∈ A.face T → 0 ≤ g v) → (∀ v : A.spanFace T, (v : W) = A.st w → g v = 0) →
    ∃ c : ℝ, ∀ v : A.spanFace T, g v = c * A.eff (T ⊓ O.perp w.1) v

/-- **Functionals on a face, with less than (H).**  The weak compactness of the faces is not needed: it is
    enough that the pure states span a dense subspace and that the filter `Φ(T)` does not change the states of
    `S_T`.  Under (H) this is so. -/
def functionals_on_a_face_weaker : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
    {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O),
  (A.H → Dense (Submodule.span ℝ M.pure : Set W) ∧ ∀ T, IsHeightTwo T → ∀ α ∈ A.face T, A.Φ T α = α) ∧
  (Dense (Submodule.span ℝ M.pure : Set W) → ∀ T : L, IsHeightTwo T → (∀ α ∈ A.face T, A.Φ T α = α) →
    ∀ w : Point L, w.1 ≤ T → ∀ g : A.spanFace T →L[ℝ] ℝ,
    (∀ v : A.spanFace T, (v : W) ∈ A.face T → 0 ≤ g v) → (∀ v : A.spanFace T, (v : W) = A.st w → g v = 0) →
      ∃ c : ℝ, ∀ v : A.spanFace T, g v = c * A.eff (T ⊓ O.perp w.1) v)

/-- **Faces that are the closed convex hull of their pure states.**  Let the pure states span a dense subspace,
    let each `S_T` be the closed convex hull of its pure states, and let every `R` with `R ∧ T = 0` have
    `sup p(y, R) < 1` over the atoms `y ≤ T` (`A.Good T`).  Then `functionals_on_a_face`, `postulate` and, apart
    from the dimension of the faces, `postulate_infinite` hold.  Under (H) this is so. -/
def faces_of_pure_states : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
    {L : Type u}
    [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O), (A.H → ∀ T, IsHeightTwo T → A.Good T) ∧
    (Dense (Submodule.span ℝ M.pure : Set W) → (∀ T, IsHeightTwo T → A.Good T) →
  (∀ (T : L), IsHeightTwo T → ∀ w : Point L, w.1 ≤ T → ∀ g : A.spanFace T →L[ℝ] ℝ,
    (∀ v : A.spanFace T, (v : W) ∈ A.face T → 0 ≤ g v) →
    (∀ v : A.spanFace T, (v : W) = A.st w → g v = 0) → ∃ c : ℝ, ∀ v : A.spanFace T,
      g v = c * A.eff (T ⊓ O.perp w.1) v) ∧ O.IsTransition A.p ∧
  ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] (H : Herm D V)
    (E : L ≃o H.Closed), (∀ P, E (O.perp P) = (Closed.ortho H).perp (E P)) → H.IsOrthomodular →
    ¬ FiniteDimensional Dᵐᵒᵖ V →
    (∃ φ : D →+* ℝ, Postulate.IsHilbertModel H ℝ A E φ) ∨ (∃ φ : D →+* ℂ, Postulate.IsHilbertModel H ℂ A E φ) ∨
      ∃ φ : D →+* ℍ, Postulate.IsHilbertModel H ℍ A E φ)

/-- **Infinite dimension with (H)**, if `W` need not be complete.  Assume (H), and let the propositions be
    isomorphic to the orthoclosed subspaces of an orthomodular space `V` of infinite dimension.  Then `V` is a
    real, complex or quaternionic Hilbert space, the probabilities are its Born weight, and for every plane `T`
    the face `S_T` spans a subspace of dimension `3`, `4` or `6`, as `K = ℝ`, `ℂ` or `ℍ`. -/
def postulate_infinite_H : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] (H : Herm D V) {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
    {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O) (E : L ≃o H.Closed), A.H →
    (∀ P, E (O.perp P) = (Closed.ortho H).perp (E P)) →
  H.IsOrthomodular → ¬ FiniteDimensional Dᵐᵒᵖ V →
    ((∃ φ : D →+* ℝ, Postulate.IsHilbertModel H ℝ A E φ) ∧ A.FacesHave 3) ∨
      ((∃ φ : D →+* ℂ, Postulate.IsHilbertModel H ℂ A E φ) ∧ A.FacesHave 4) ∨
      ((∃ φ : D →+* ℍ, Postulate.IsHilbertModel H ℍ A E φ) ∧ A.FacesHave 6)

/-- **Fewer effects.**  Two conditions can take the place of the axiom that all effects belong to the model.
    Let `E` be a weak* compact convex set of effects, let `L` be the propositions defined from its extreme
    points, and let Axiom 7 hold (`PostulateBase M O E`).  Assume that `e - a - b` belongs to `E` for orthogonal
    `a` and `b` (not to pass either of two orthogonal tests is a test), and that `h ∘ Φ(T)` belongs to `E` for
    every plane `T` and every continuous linear functional `h` with values in `[0, 1]` on `S_T` (to filter onto
    the face of a plane and then to perform a test there is a test).  Then `postulate`, `states_add`,
    `filters_of_points`, `chain_law_of_filters` and `functionals_on_a_face` hold, the latter two under (H). -/
def fewer_effects : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type u}
    [Lattice L] [BoundedOrder L] {O : Ortho L} {E : Set (W →L[ℝ] ℝ)} (B : PostulateBase M O E),
  (∀ a b, a ≤ O.perp b → M.e - B.eff a - B.eff b ∈ E) →
  (∀ T, IsHeightTwo T → ∀ h : W →L[ℝ] ℝ, (∀ α ∈ M.states, B.eff T α = 1 → 0 ≤ h α ∧ h α ≤ 1) → ∀ f : W →L[ℝ] ℝ,
    (∀ w, f w = h (B.Φ T w)) → f ∈ E) →
  ∃ A : PostulateOn M O E, A.toPostulateBase = B ∧
    -- (a)
    ((∀ a b, a ≤ O.perp b → A.eff (a ⊔ b) = A.eff a + A.eff b) ∧ ∀ x a, (A.p x a = 1 ↔ x.1 ≤ a) ∧
      (A.p x a = 0 ↔ x.1 ≤ O.perp a)) ∧
    -- (b)
    ((∀ x a, ¬ x.1 ≤ O.perp a → ∃ y : Point L, y.1 = O.foot x.1 a ∧ A.p x y.1 = A.p x a ∧
      A.Φ a (A.st x) = A.p x a • A.st y) ∧
      (∀ (x : Point L) (a : L), x.1 ≤ O.perp a → A.Φ a (A.st x) = 0) ∧ ∀ (x : Point L) (a : L), ¬ x.1 ≤ a →
        a ⋖ a ⊔ x.1) ∧
    -- (c)
    (Dense (Submodule.span ℝ M.pure : Set W) → ∀ a b, b ≤ a → (A.ChainAt a b ↔ ∀ w, A.eff b (A.Φ a w) = A.eff b w) ∧
      (A.ChainAt a b ↔ M.IsFilter A.fil (A.Φ b ∘ₗ A.Φ a)) ∧ (A.ChainAt a b → A.Φ b ∘ₗ A.Φ a = A.Φ b)) ∧
    -- (d) and (e)
    (A.H → (∀ (T : L), IsHeightTwo T → ∀ w : Point L, w.1 ≤ T → ∀ g : A.spanFace T →L[ℝ] ℝ,
      (∀ v : A.spanFace T, (v : W) ∈ A.face T → 0 ≤ g v) →
        (∀ v : A.spanFace T, (v : W) = A.st w → g v = 0) → ∃ c : ℝ, ∀ v : A.spanFace T,
          g v = c * A.eff (T ⊓ O.perp w.1) v) ∧
      (∀ a b, b ≤ a → A.ChainAt a b) ∧ O.IsTransition A.p)

/-- **Fewer effects, without (H).**  Two other conditions can take the place of this axiom, and then (H) is not
    needed.  Let `E` be a weak* compact convex set of effects, let `L` be the propositions defined from its
    extreme points, and let Axiom 7 hold.  Assume that `e - a - b` belongs to `E` for orthogonal `a` and `b`,
    and that `b ∘ Φ(a)` belongs to `E` for `b ≤ a`: to filter by `a` and then to perform the test `b` is a test.
    Then the filter of `a` does not disturb `b ≤ a`, and `p` is a transition probability. -/
def fewer_effects_free : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
    {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} {E : Set (W →L[ℝ] ℝ)} (B : PostulateBase M O E),
  (∀ a b, a ≤ O.perp b → M.e - B.eff a - B.eff b ∈ E) →
    (∀ a b, b ≤ a → ∀ f : W →L[ℝ] ℝ, (∀ w, f w = B.eff b (B.Φ a w)) → f ∈ E) →
  ∃ A : PostulateRest M O E, A.toPostulateBase = B ∧ (∀ a b, b ≤ a → ∀ w, A.eff b (A.Φ a w) = A.eff b w) ∧
    O.IsTransition A.p

/-- **What a filter needs for the chain law.**  Let `φ` be an operation with the intensity of the proposition `a`, and
    let it leave every pure state as it is in which `a` is certain (F1).  Then `b ∘ φ = b` for all `b ≤ a`: to filter by
    `φ` before the test `b` makes no difference to it.  The purity (P1) is not needed for this.  With the purity, `φ`
    takes the state of `x` to `p(x, a)` times the state of the foot of `x`, and the conditions (F2) and (I1) hold; so
    these two need not be assumed. -/
def filters_compose : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type u}
    [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O) (a : L) (φ : W →ₗ[ℝ] W), M.IsOperation φ →
    (∀ α ∈ M.pure, M.e (φ α) = A.eff a α) → (∀ α ∈ M.pure, A.eff a α = 1 → φ α = α) →
  (∀ b, b ≤ a → ∀ w ∈ M.cone, A.eff b (φ w) = A.eff b w) ∧
  ((∀ α ∈ M.pure, ∃ r : ℝ, 0 ≤ r ∧ ∃ β ∈ M.pure, φ α = r • β) →
    (∀ x : Point L, ¬ x.1 ≤ O.perp a → ∃ y : Point L, y.1 = O.foot x.1 a ∧ φ (A.st x) = A.p x a • A.st y) ∧
    (∀ α ∈ M.pure, M.e (φ (φ α)) = M.e (φ α)) ∧
    ∀ α ∈ M.pure, φ α ≠ 0 → M.e (φ α) = M.e (A.fil ((M.e (φ α))⁻¹ • φ α) α))

/-- **Balls.**  Let `X` be a real normed space of dimension at least two whose norm is smooth and strictly
    convex, and `W = ℝ ⊕ X` with the cone `‖y‖ ≤ t`, the intensity `t` and the norm `max(|t|, ‖y‖)`.  For a unit
    vector `x` let `f_x` be its norming functional (`NBall.nf x`) and `a_x(t, y) = (t + f_x(y))/2`.  The pure
    states are the `(1, x)` with `‖x‖ = 1`, and they span `W`; the propositions are `0`, `e` and the `a_x`.
    (Completeness of `X` is not needed.) -/
def balls : Prop := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X],
    1 < Module.rank ℝ X → IsSmoothNorm X →
  (∀ w : ℝ × X, w ∈ (NBall.states X).cone ↔ ‖w.2‖ ≤ w.1) ∧ (∀ w : ℝ × X, (NBall.states X).e w = w.1) ∧
    (∀ w : ℝ × X, ‖w‖ = max |w.1| ‖w.2‖) ∧
  (∀ (x : UnitVec X), ‖NBall.nf x‖ = 1 ∧ NBall.nf x x.1 = 1) ∧
  (∀ w, w ∈ (NBall.states X).pure ↔ w.1 = 1 ∧ ‖w.2‖ = 1) ∧ Submodule.span ℝ (NBall.states X).pure = ⊤ ∧
  ∀ f, f ∈ (NBall.states X).props ↔ f = 0 ∨ f = (NBall.states X).e ∨ ∃ x : UnitVec X,
    ∀ w, f w = 1 / 2 * (w.1 + NBall.nf x w.2)

/-- **Balls as models.**  The filters are `0`, the identity and the `φ_x(w) = a_x(w) (1, x)`.  The propositions
    form an irreducible lattice in which `1` is the only plane, Axiom 7 holds, `p` is a transition probability
    with `p((1, x), a_y) = (1 + f_y(x))/2`, a continuous linear functional that is nonnegative on the states and
    vanishes at `(1, x)` is a multiple of `a_{-x}`, and (H) holds exactly if the unit ball of `X` is weakly
    compact. -/
def balls_as_models : Prop := ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [StrictConvexSpace ℝ X],
    1 < Module.rank ℝ X → IsSmoothNorm X →
  (∀ φ : ℝ × X →ₗ[ℝ] ℝ × X, (NBall.states X).IsFilter NBall.fil φ ↔ φ = 0 ∨ φ = LinearMap.id ∨ ∃ x : UnitVec X,
    ∀ w, φ w = (1 / 2 * (w.1 + NBall.nf x w.2)) • ((1, x.1) : ℝ × X)) ∧
  ∃ A : Postulate (NBall.states X) (NBall.lat X), (NBall.lat X).IsIrred ∧
    (∀ T : NBall.Lat X, IsHeightTwo T ↔ T = ⊤) ∧ (NBall.lat X).IsTransition A.p ∧
    (∀ x y : UnitVec X, A.p (NBall.atom x) (NBall.atom y).1 = 1 / 2 * (1 + NBall.nf y x.1)) ∧
    (∀ h : ℝ × X →L[ℝ] ℝ, (∀ w ∈ (NBall.states X).states, 0 ≤ h w) → ∀ x : UnitVec X, h (1, x.1) = 0 →
      ∃ c : ℝ, h = c • A.eff ((NBall.lat X).perp (NBall.atom x).1)) ∧
    (A.H ↔ IsCompact (toWeakSpace ℝ X '' Metric.closedBall 0 1))

/-- **The balls of `ℓᵖ`.**  For `1 < p < ∞`, `p ≠ 2`, on `ℝ^ι` with the `ℓᵖ` norm and at least two coordinates
    this is a model with (H) whose transition probability is not symmetric. -/
def balls_of_lp : Prop := ∀ (p : ℝ) (ι : Type) [Fintype ι], 1 < p → 1 < Fintype.card ι → p ≠ 2 →
    ∃ (_ : Fact (1 ≤ ENNReal.ofReal p)) (_ : StrictConvexSpace ℝ (BallLp.Lp p ι))
  (A : Postulate (NBall.states (BallLp.Lp p ι)) (NBall.lat (BallLp.Lp p ι))), A.H ∧
    (NBall.lat (BallLp.Lp p ι)).IsTransition A.p ∧ ∃ x y : Point (NBall.Lat (BallLp.Lp p ι)), A.p x y.1 ≠ A.p y x.1

/-- **A smooth norm on `c₀`.**  On `c₀` there is an equivalent norm that is smooth and strictly convex, with a
    unit ball that is not weakly compact (`C0.X` is `c₀` with this norm).  Its square is `η(x)² + ∑ 4⁻ᵏ x_k²`,
    `k ≥ 1`, and the dual norm of `η` is `(‖f‖₁² + ∑ 4⁻ᵏ f_k²)^(1/2)`. -/
def smooth_norm : Prop := Nonempty (C0.Seq0 ≃L[ℝ] C0.X) ∧ IsSmoothNorm C0.X ∧ StrictConvexSpace ℝ C0.X ∧
    ¬ IsCompact (toWeakSpace ℝ C0.X '' Metric.closedBall 0 1) ∧
  (∀ x : C0.Seq0, ‖Renorm.up C0.j C0.T x‖ ^ 2 = Renorm.eta C0.j x ^ 2 + ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) * x k ^ 2) ∧
  ∀ (f : C0.Seq0 →L[ℝ] ℝ) (C : ℝ), 0 ≤ C → ((∀ x, |f x| ≤ C * Renorm.eta C0.j x) ↔
    √((∑' k : ℕ, |f (C0.e k)|) ^ 2 + ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) * f (C0.e k) ^ 2) ≤ C)

/-! ### A test for every pure state -/

/-- **Only `x` itself is sure to pass the test for `x`.**  The symmetry of the probabilities is not needed for this. -/
def only_itself : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {M : StateSpace W} (T : M.Tests), ∀ x ∈ M.pure, ∀ y ∈ M.states, T.test x y = 1 → y = x

/-- **Tests are the same as complementary filters.**  Filters in the sense of Alfsen and Shultz come in pairs, and one
    stops exactly what the other lets pass as it is (`StateSpace.IsComplementary`).  Every pure state `x` has such a
    pair, whose one filter lets only `x` pass, if and only if every pure state has a test as in `StateSpace.Tests`.  And
    there is just one such pair for `x`: `w ↦ (test x w) x`, and what the no to `x` leaves. -/
def complementary_filters : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {M : StateSpace W},
  ((∀ x ∈ M.pure, ∃ P Q : W →ₗ[ℝ] W, M.IsComplementary P Q ∧
      P '' M.cone = {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • x}) ↔ Nonempty M.Tests) ∧
  ∀ T : M.Tests, ∀ x ∈ M.pure, ∀ P Q : W →ₗ[ℝ] W,
    (M.IsComplementary P Q ∧ P '' M.cone = {v | ∃ r : ℝ, 0 ≤ r ∧ v = r • x}) ↔
      (∀ w, P w = T.test x w • x) ∧ Q = T.no x

/-- **The postulate gives such tests**, in finite dimension (`PostulateOn.Gives`), and every no leaves of every pure state a
    multiple of a pure state. -/
def postulate_has_tests : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {M : StateSpace W} {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O),
  ∃ T : M.Tests, A.Gives T ∧ ∀ x ∈ M.pure, ∀ y ∈ M.pure, ∃ r : ℝ, ∃ z ∈ M.pure, T.no x y = r • z

/-- **Every convex body is a state space.**  A closed cone in a space of finite dimension, with a weight that is positive on
    it, is the cone of a state space, whose norm is the base norm.  So in finite dimension the norm of a state space is no
    restriction, and the states can be the points of any compact convex set. -/
def every_body : Prop := ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (B : WeightedCone V), ∃ (W : Type v) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (M : StateSpace W)
    (Θ : W ≃ₗ[ℝ] V), (∀ w, w ∈ M.cone ↔ Θ w ∈ B.cone) ∧ ∀ w, M.e w = B.u (Θ w)

/-- **Two exclusive states only: a ball.**  Let the probabilities be symmetric, let two pure states exclude each other,
    and let no three pure states exclude one another.  Then the states are the points of a ball of radius one in a
    Euclidean space, in the plane `e = 1`. -/
def two_states : Prop := ∀ {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {M : StateSpace W} (T : M.Tests), T.Symmetric → (∃ x ∈ M.pure, ∃ y ∈ M.pure, T.test x y = 0) → ¬ T.Three →
  ∃ (V : Type w) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (φ : W ≃ₗ[ℝ] V) (c : W), c ∈ M.states ∧
    ∀ w, M.e w = 1 → (w ∈ M.states ↔ ‖φ (w - c)‖ ≤ 1)

/-- **Every Euclidean Jordan algebra has such tests**, with the squares as the cone and the trace as the intensity.  The
    pure states are the minimal idempotents, the probabilities are the inner product, and what the no to `x` leaves is
    `U_{1 - x}`. -/
def jordan_has_tests : Prop := ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (J : EuclideanJordan V), ∃ (W : Type v) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (M : StateSpace W)
    (Θ : W ≃ₗ[ℝ] V) (T : M.Tests), T.Symmetric ∧ (∀ w, w ∈ M.cone ↔ ∃ b, Θ w = J.mul b b) ∧
    (∀ w, M.e w = ⟪Θ w, J.one⟫_ℝ) ∧ (∀ w, w ∈ M.pure ↔ J.IsMinimal (Θ w)) ∧
    ∀ x ∈ M.pure, ∀ w, T.test x w = ⟪Θ x, Θ w⟫_ℝ ∧ Θ (T.no x w) = J.U (J.one - Θ x) (Θ w)

/-! ### Jordan algebras -/

/-- **Filters in a Euclidean Jordan algebra.**  Let `P` be an idempotent and `x` a minimal idempotent with
    `⟨x, P⟩ ≠ 0`.  Then `U_P x = ⟨x, P⟩ c` for a minimal idempotent `c ≤ P`, and `⟨x, y⟩ < ⟨x, P⟩` for every
    other minimal idempotent `y ≤ P`. -/
def jordan_filters : Prop := ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (J : EuclideanJordan V) {P x : V}, J.mul P P = P → J.IsMinimal x → ⟪x, P⟫_ℝ ≠ 0 →
  ∃ c, J.IsMinimal c ∧ J.mul P c = c ∧ J.U P x = ⟪x, P⟫_ℝ • c ∧ ∀ y, J.IsMinimal y → J.mul P y = y → y ≠ c → ⟪x,
    y⟫_ℝ < ⟪x, P⟫_ℝ

/-- **The lattice of the idempotents of a Jordan algebra.**  The idempotents, with `P ≤ Q` for `P ∘ Q = P` and
    `P^⊥ = 1 - P`, form an atomistic orthomodular lattice, whose atoms are the minimal idempotents.  With the
    cone of squares and `e = tr` they are the propositions of a model of Axioms 2, 4 and 7 (`J.IsModel A e Θ`,
    where `Φ(P) = U_P`).  In it the effects are the `a` with `0 ≤ a ≤ 1`, the pure states are the minimal
    idempotents, and the maps `U_P` are all the filters. -/
def jordan_lattice : Prop := ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (J : EuclideanJordan V),
  (∀ P Q : J.Idem, (P ≤ Q ↔ J.mul P.1 Q.1 = P.1) ∧ (EuclideanJordan.Idem.ortho.perp P).1 = J.one - P.1) ∧
    (EuclideanJordan.Idem.ortho (J := J)).Modular ∧
  (∀ P Q : J.Idem, (∀ x : Point J.Idem, x.1 ≤ P → x.1 ≤ Q) → P ≤ Q) ∧
    (∀ c, J.IsMinimal c ↔ ∃ x : Point J.Idem, x.1.1 = c) ∧
  ∃ (W : Type v) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (M : StateSpace W)
    (A : Postulate M (EuclideanJordan.Idem.ortho (J := J))) (Θ : W ≃ₗ[ℝ] V), J.IsModel A (OrderIso.refl _) Θ ∧
    (∀ w, w ∈ M.cone ↔ ∃ b, Θ w = J.mul b b) ∧ (∀ f : W →L[ℝ] ℝ, f ∈ M.effects ↔ ∃ X, (∃ b, X = J.mul b b) ∧
      (∃ b, J.one - X = J.mul b b) ∧ ∀ w, f w = ⟪Θ w, X⟫_ℝ) ∧
    (∀ w, w ∈ M.pure ↔ J.IsMinimal (Θ w)) ∧ ∀ φ, M.IsFilter A.fil φ ↔ ∃ P : J.Idem, ∀ w, Θ (φ w) = J.U P.1 (Θ w)

/-- **The model is that of the algebra.**  Let `W` have finite dimension, and let `e` be an isomorphism of the
    propositions onto the idempotents of a Euclidean Jordan algebra `J`, with `e(a^⊥) = 1 - e(a)` and
    `p(x, a) = ⟨e(x), e(a)⟩`.  Then `α_x ↦ e(x)` extends to a linear isomorphism `Θ` of `W` onto `J` that maps
    the states of `W` onto those of `J`, under which every proposition `a` is the effect `ρ ↦ ⟨ρ, e(a)⟩` and its
    filter is `U_{e(a)}`.  (Since the `α_x` span `W`, there is only one such map.) -/
def jordan_model : Prop := ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (J : EuclideanJordan V) {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {M : StateSpace W} {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}
    (A : Postulate M O) (e : L ≃o J.Idem), (∀ a, (e (O.perp a)).1 = J.one - (e a).1) →
  (∀ x a, A.p x a = ⟪(e x.1).1, (e a).1⟫_ℝ) → ∃ Θ, J.IsModel A e Θ ∧ ∀ Θ' : W →ₗ[ℝ] V,
    (∀ x, Θ' (A.st x) = (e x.1).1) → Θ' = Θ.toLinearMap

/-- **Cones.**  Let `C` be a closed convex cone in a Euclidean space of finite dimension, no two vectors of which have a
    negative inner product.  Let every vector of the space be a combination of orthonormal vectors of `C` whose sum is a
    fixed vector `one`.  Then `C` is the cone of the squares of a Euclidean Jordan algebra with the unit `one` and with
    the given inner product. -/
def cones : Prop := ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : Set V) (one : V), IsClosed C → (0 : V) ∈ C → (∀ v ∈ C, ∀ w ∈ C, v + w ∈ C) →
    (∀ r : ℝ, 0 ≤ r → ∀ v ∈ C, r • v ∈ C) → (∀ v ∈ C, ∀ w ∈ C, 0 ≤ ⟪v, w⟫_ℝ) →
    (∀ v, ∃ (t : Finset V) (c : V → ℝ), (∀ x ∈ t, x ∈ C ∧ ⟪x, x⟫_ℝ = 1) ∧
      (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ⟪x, y⟫_ℝ = 0) ∧ ∑ x ∈ t, x = one ∧ v = ∑ x ∈ t, c x • x) →
  ∃ J : EuclideanJordan V, J.one = one ∧ ∀ v, v ∈ C ↔ ∃ a, v = J.mul a a

/-- **The Hermitian matrices** over `ℝ`, `ℂ` and `ℍ`, with `a ∘ b = (a b + b a)/2` and `⟨a, b⟩ = Re tr(a b)`,
    are Euclidean Jordan algebras. -/
def matrices_jordan : Prop := ∀ n : ℕ,
  (∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (J : EuclideanJordan V) (φ : V ≃ₗ[ℝ] HermMat ℝ (Fin n)),
    (∀ a b, ⟪a, b⟫_ℝ = inn (φ a) (φ b)) ∧
      ∀ a b, (φ (J.mul a b)).1 = (1 / 2 : ℝ) • ((φ a).1 * (φ b).1 + (φ b).1 * (φ a).1)) ∧
  (∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (J : EuclideanJordan V) (φ : V ≃ₗ[ℝ] HermMat ℂ (Fin n)),
    (∀ a b, ⟪a, b⟫_ℝ = inn (φ a) (φ b)) ∧
      ∀ a b, (φ (J.mul a b)).1 = (1 / 2 : ℝ) • ((φ a).1 * (φ b).1 + (φ b).1 * (φ a).1)) ∧
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V)
    (J : EuclideanJordan V) (φ : V ≃ₗ[ℝ] HermMat ℍ (Fin n)),
    (∀ a b, ⟪a, b⟫_ℝ = inn (φ a) (φ b)) ∧
      ∀ a b, (φ (J.mul a b)).1 = (1 / 2 : ℝ) • ((φ a).1 * (φ b).1 + (φ b).1 * (φ a).1)

/-- **`H₃(𝕆)` is a Euclidean Jordan algebra**, with the product `X ∘ Y = (X Y + Y X)/2` of the matrices, the
    unit matrix as unit and the inner product `⟨X, Y⟩ = tr(X ∘ Y)`.  So `jordan_lattice` and `jordan_model` hold
    for it. -/
def octonions_jordan : Prop := ∃ J : EuclideanJordan HO, (∀ X Y, J.mul X Y = jo X Y) ∧ J.one = EO ⊤

/-! ### Test spaces -/

open TestSpace in
/-- **The tests of a plane or a space.**  A transition probability on a plane, or on an anisotropic Hermitian
    space of finite dimension `≥ 4`, gives such a family on the test space whose outcomes are the points and
    whose tests are the maximal orthogonal sets of points, and the logic is the lattice. -/
def tests_of_a_lattice : Prop := ∀ {L : Type} [Lattice L] [BoundedOrder L] {O : Ortho L} (p : Point L → L → ℝ),
    (O.IsPlane ∨ O.IsHermitian) → O.IsTransition p →
  ∃ (S : TestSpace (Point L)) (h : S.Algebraic), (∀ A : Finset (Point L), S.IsEvent A ↔ ∀ a ∈ A, ∀ b ∈ A, a ≠ b →
    a.1 ≤ O.perp b.1) ∧
    (∀ A : Finset (Point L), A ∈ S.tests ↔ (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.1 ≤ O.perp b.1) ∧ A.sup (fun a => a.1) = ⊤) ∧
    IsFamily h (fun x y => p x y.1) ∧ Nonempty (Rep h (fun _ : PUnit.{1} => L) fun _ => O)

open TestSpace in
/-- **Zero and one.**  `δ_x(P) = 0` exactly for `x ⊥ P`, and `δ_x(P) = 1` exactly for `x ≤ P`; the outcome `z`
    of (C) is the only outcome `y ≤ P` with `δ_x(y) = δ_x(P)`. -/
def zero_and_one : Prop := ∀ {X : Type u} (S : TestSpace X) (h : S.Algebraic) (δ : X → X → ℝ), IsFamily h δ →
    ∀ (x : X)
    (A : Finset X) (hA : S.IsEvent A),
  (val δ x A = 1 ↔ out h x ≤ cls h A hA) ∧ (val δ x A = 0 ↔ out h x ≤ compl h (cls h A hA)) ∧
  (0 < val δ x A → ∃! z, out h z ≤ cls h A hA ∧ δ x z = val δ x A)

/-- **Height three is a plane.**  An irreducible atomistic orthomodular lattice of height `3` with the covering
    property is an orthocomplemented projective plane.  (Orthomodularity is not used.) -/
def height_three : Prop := ∀ {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}, O.IsIrred → O.IsAtomistic →
    O.IsCovering → Order.height (⊤ : L) = 3 → O.IsPlane

/-- **Infinite tests occur.**  Let `H` be a Hilbert space over `K`, with `K = ℝ`, `ℂ` or `ℍ`: a real Hilbert
    space whose vectors can be multiplied by the numbers of `K` from the right, so that lengths multiply
    (`RightMul`).  Its rays, with the maximal sets of orthogonal rays as tests, form an algebraic test space
    (`BigTestSpace`), and `δ_x(y) = |⟨w, v⟩|²`, for unit vectors `v ∈ x` and `w ∈ y`, is a family of weights
    with (S) and (C).  (`R.Part w v m` says that `w m` is the part of `v` along `w`, that is, `m = ⟨w, v⟩`.)  In
    infinite dimension every test is infinite. -/
def infinite_tests : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [FiniteDimensional ℝ K]
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
  (R : RightMul K H), (∀ E : Set R.Rays, E ∈ R.testSpace.tests ↔
    Maximal (fun E : Set R.Rays => ∀ x ∈ E, ∀ y ∈ E, x ≠ y → x.1 ⟂ y.1) E) ∧ R.testSpace.Algebraic ∧
    (∀ {x y : R.Rays} {v w : H} {m : K}, v ∈ x.1 → w ∈ y.1 → ‖v‖ = 1 → ‖w‖ = 1 → R.Part w v m →
      R.weight x y = ‖m‖ ^ 2) ∧ R.testSpace.IsFamily R.weight ∧
    (¬ FiniteDimensional ℝ H → ∀ E ∈ R.testSpace.tests, E.Infinite)

/-- **Compact outcomes have finite tests.**  Infinite tests cannot occur when the outcomes carry a compact
    topology in which every weight `δ_x` is continuous: the tests are then finite, and there is a bound for
    their size.  Here a test is any set of outcomes on which every `δ_x` has the sum one, and of (S) only
    `δ_x(x) = 1` is used. -/
def compact_outcomes : Prop := ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] (tests : Set (Set X))
    (δ : X → X → ℝ),
    (∀ x y, 0 ≤ δ x y) →
  (∀ x, ∀ E ∈ tests, HasSum (fun y : E => δ x y) 1) → (∀ x, δ x x = 1) → (∀ x, Continuous (δ x)) →
    ∃ N : ℕ, ∀ E ∈ tests, E.Finite ∧ E.ncard ≤ N

end Geometry
