import Geometry.Proofs.Planes.Isotope
import Geometry.Proofs.Planes.JTransition
import Geometry.Proofs.Planes.SubPlane

/-!
# The planes with a transition probability in coordinates

`Geometry.coordinates`: an
orthocomplemented projective plane with a transition probability is, as an orthocomplemented lattice, the
lattice of idempotents of `H₃(C, Γ)` for a composition algebra `C` over a subfield `F` of `ℝ`, with a positive
definite norm and `Γ = diag(1, γ₂, γ₃)`, `γ₂, γ₃ > 0`.  If `C` is associative this is the lattice of subspaces of a
Hermitian space `C³`; if not, `C` is an octonion division algebra.

The proof starts from the embedding of `Geometry.planes`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

universe u v w

namespace ChainLaw

/-! ### The dimension -/

/-- **A family that is independent over the smaller field is independent over the larger one**, if the values of an
    anisotropic form on it lie in the smaller field. -/
theorem independent_of_form {K : Type u} {E : Type v} [Field K] [AddCommGroup E] [Module K E] (B : E →ₗ[K] E →ₗ[K] K)
    (aniso : ∀ x, B x x = 0 → x = 0) {F : Subfield K} {ι : Type*} {b : ι → E} (hb : LinearIndependent F b)
    (val : ∀ i j, B (b i) (b j) ∈ F) : LinearIndependent K b := by
  classical
  rw [linearIndependent_iff'] at hb ⊢
  intro s g hg i hi
  let M : Matrix s s F := fun i j => ⟨B (b i) (b j), val _ _⟩
  -- the matrix of the form is invertible over the smaller field
  have det : M.det ≠ 0 := by
    intro k
    obtain ⟨v, v0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 k
    have e1 : ∀ i : s, B (b i) (∑ j : s, (v j : K) • b j) = 0 := by
      intro i
      have : ((M.mulVec v i : F) : K) = 0 := by rw [hv]; rfl
      rw [map_sum, ← this]
      show _ = (Subfield.subtype F) (∑ j, M i j * v j)
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
    have e2 : (∑ j : s, (v j : K) • b j) = 0 := by
      refine aniso _ ?_
      conv_lhs => rw [LinearMap.map_sum₂]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [LinearMap.map_smul₂, e1, smul_zero]
    have e3 : ∑ j ∈ s, (if h : j ∈ s then v ⟨j, h⟩ else 0) • b j = 0 := by
      rw [← Finset.sum_attach, ← e2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos j.2]; rfl
    refine v0 (funext fun j => ?_)
    have := hb s _ e3 j j.2
    rwa [dif_pos j.2] at this
  have det' : (M.map (Subfield.subtype F)).det ≠ 0 := by
    have := RingHom.map_det (Subfield.subtype F) M
    rw [RingHom.mapMatrix_apply] at this
    rw [← this]
    exact fun k => det ((map_eq_zero _).1 k)
  have z : (M.map (Subfield.subtype F)).mulVec (fun j : s => g j) = 0 := by
    funext i
    show ∑ j : s, B (b i) (b j) * g j = 0
    have : B (b i) (∑ j ∈ s, g j • b j) = 0 := by rw [hg, map_zero]
    rw [← this, map_sum, ← Finset.sum_attach s fun j => B (b i) (g j • b j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have := Matrix.eq_zero_of_mulVec_eq_zero det' z
  exact congrFun this ⟨i, hi⟩

variable {K : Type u} {E : Type v} [Field K] [AddCommGroup E] [Module K E]

/-- the coordinates of a closed set have finite dimension over its scalars -/
theorem JData.Closed.finite [FiniteDimensional K E] {J : JData K E} {S : Set (JPt E)} (h : J.Closed S) : Module.Finite h.scalars h.coord := by
  let b := Module.Basis.ofVectorSpace h.scalars h.coord
  have li : LinearIndependent h.scalars fun i => ((b i : h.coord) : E) := b.linearIndependent.map' (Submodule.subtype h.coord) (Submodule.ker_subtype _)
  have li' := independent_of_form J.B J.aniso li fun i j => h.B_mem (b i).2 (b j).2
  have : Finite (Module.Basis.ofVectorSpaceIndex h.scalars h.coord) := li'.finite
  exact Module.Finite.of_basis b

/-! ### Associative coordinates -/

namespace CompAlg

variable {F : Type u} {C : Type v} [Field F] [i : AddCommGroup C] [Module F C] (A : CompAlg F C)

/-- an associative composition division algebra as a division ring -/
@[reducible] def toDivisionRing (assoc : ∀ a b c, A.mul (A.mul a b) c = A.mul a (A.mul b c)) : DivisionRing C :=
  { i with
    mul := fun a b => A.mul a b
    one := A.one
    left_distrib := A.mul_add
    right_distrib := A.add_mul
    zero_mul := A.zero_mul
    mul_zero := A.mul_zero
    mul_assoc := assoc
    one_mul := A.one_mul
    mul_one := A.mul_one
    inv := A.inv
    exists_pair_ne := ⟨A.one, 0, A.one_ne⟩
    mul_inv_cancel := fun _ ha => A.mul_inv ha
    inv_zero := by show A.inv 0 = 0; unfold inv; rw [A.conj_zero, smul_zero]
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

/-- with its conjugation -/
@[reducible] def toStarRing (assoc : ∀ a b c, A.mul (A.mul a b) c = A.mul a (A.mul b c)) : @StarRing C (A.toDivisionRing assoc).toNonUnitalNonAssocSemiring :=
  letI := A.toDivisionRing assoc
  { star := A.conj
    star_involutive := A.conj_conj
    star_mul := A.conj_mul
    star_add := A.conj_add }

end CompAlg

/-! ### The theorem -/

/-- a point on none of the sides of a frame -/
theorem PointPlane.exists_generic {X : Type u} (G : PointPlane X) {a b c : X} (ab : G.orth a b) (ac : G.orth a c) (bc : G.orth b c) :
    ∃ y, ¬ G.orth y a ∧ ¬ G.orth y b ∧ ¬ G.orth y c := by
  obtain ⟨x, xa, xb, xc⟩ := G.third a b c
  have xa' : a ≠ x := fun e => G.irrefl x (e ▸ xa)
  have qa := G.left xa'
  have qx := G.right xa'
  obtain ⟨y, yq, ya, yx⟩ := G.third (G.pole a x) a x
  refine ⟨y, fun k => yx ?_, fun k => ?_, fun k => ?_⟩
  · -- both are orthogonal to `a` and to the pole
    have ne : a ≠ G.pole a x := fun e => G.irrefl a (by rw [← e] at qa; exact qa)
    exact (G.unique ne k yq).trans (G.unique ne xa (G.symm qx)).symm
  · have ne : b ≠ G.pole a x := by
      intro e
      rw [← e] at qx
      -- `x` is orthogonal to `a` and `b`
      have n2 := G.ne_of_orth ab
      exact xc ((G.unique n2 xa (G.symm qx)).trans (G.unique n2 (G.symm ac) (G.symm bc)).symm)
    exact ya ((G.unique ne k yq).trans (G.unique ne ab (G.symm qa)).symm)
  · have ne : c ≠ G.pole a x := by
      intro e
      rw [← e] at qx
      have n2 := G.ne_of_orth ac
      exact xb ((G.unique n2 xa (G.symm qx)).trans (G.unique n2 (G.symm ab) bc).symm)
    exact ya ((G.unique ne k yq).trans (G.unique ne ac (G.symm qa)).symm)

namespace Ortho.IsPlane

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}

/-- an isotope of an associative algebra is associative -/
theorem _root_.ChainLaw.CompAlg.isotope_assoc {F : Type*} {C : Type*} [Field F] [AddCommGroup C] [Module F C] (A : CompAlg F C)
    (assoc : ∀ a b c, A.mul (A.mul a b) c = A.mul a (A.mul b c)) {u w : C} (hu : u ≠ 0) (hw : w ≠ 0) (a b c : C) :
    (A.isotope hu hw).mul ((A.isotope hu hw).mul a b) c = (A.isotope hu hw).mul a ((A.isotope hu hw).mul b c) := by
  have e : ∀ x y, (A.isotope hu hw).mul x y = (A.n u)⁻¹ • A.mul (A.mul x (A.conj u)) y := by
    intro x y
    have h1 := A.n_ne hu; have h2 := A.n_ne hw
    show (A.n u * A.n w)⁻¹ • A.mul (A.mul x (A.mul (A.conj u) (A.mul y (A.conj w)))) w = _
    rw [← assoc (A.conj u), ← assoc x, A.inv_right', smul_smul, ← assoc]
    congr 1; field_simp
  rw [e, e, e, e]
  simp only [A.smul_mul, A.mul_smul, assoc]

/-- **From coordinates over a real algebra to coordinates over a subfield of `ℝ`** -/
theorem coordinatize_from (h : O.IsPlane) {p : Point L → L → ℝ} (hp : O.IsTransition p) {a b c : Point L}
    (ab : a.1 ≤ O.perp b.1) (ac : a.1 ≤ O.perp c.1) (bc : b.1 ≤ O.perp c.1) {C₀ : Type} [AddCommGroup C₀] [Module ℝ C₀] [FiniteDimensional ℝ C₀]
    (J₀ : JData ℝ C₀) (pos₀ : ∀ x, x ≠ 0 → 0 < J₀.n x) (g₀ : ∀ i, J₀.g i = 1) {Φ : Point L → JPt C₀} (hΦ : ∀ x y, p x y.1 = J₀.T (Φ x) (Φ y))
    (fa : Φ a = .aff 0 0) (fb : Φ b = .mid 0) (fc : Φ c = .tip) :
    ∃ (F : Subfield ℝ) (C : Type) (_ : AddCommGroup C) (_ : Module F C) (J : JData F C), Module.Finite F C ∧
      ((∀ x y z, J₀.mul (J₀.mul x y) z = J₀.mul x (J₀.mul y z)) → ∀ x y z, J.mul (J.mul x y) z = J.mul x (J.mul y z)) ∧
      (∀ c, c ≠ 0 → 0 < ((J.n c : F) : ℝ)) ∧ J.g 0 = 1 ∧ (∀ i, 0 < ((J.g i : F) : ℝ)) ∧
      ∃ e : L ≃o JIdem J, (∀ P, e (O.perp P) = (JIdem.ortho J).perp (e P)) ∧
        ∀ (x : Point L) (P : L), p x P = ((J.tr (J.jordan (e x.1).x (e P).x) : F) : ℝ) := by
  obtain ⟨u₀, na, nb, nc⟩ := h.points.exists_generic ab ac bc
  have T0 : ∀ x y : Point L, h.points.orth x y ↔ J₀.E (Φ x) (Φ y) = 0 := fun x y => by
    rw [← JData.T_zero, ← hΦ]; exact (hp.zero_iff x y.1).symm
  -- the unit point has coordinates that do not vanish
  obtain ⟨u, w, hu, hw, e0⟩ : ∃ u w : C₀, u ≠ 0 ∧ w ≠ 0 ∧ Φ u₀ = .aff u w := by
    rw [T0, fa] at na
    rw [T0, fb] at nb
    rw [T0, fc] at nc
    cases hh : Φ u₀ with
    | aff u w =>
      rw [hh] at nb nc
      refine ⟨u, w, fun k => nb ?_, fun k => nc ?_, rfl⟩
      · unfold JData.E JData.E0; simp [JData.r, JData.a, JData.b, k, CompAlg.n_zero, CompAlg.zero_B, CompAlg.conj_zero, CompAlg.mul_zero, CompAlg.zero_mul, CompAlg.B_zero]
      · unfold JData.E JData.E0; simp [JData.r, JData.a, JData.b, k, CompAlg.n_zero, CompAlg.zero_B, CompAlg.conj_zero, CompAlg.mul_zero, CompAlg.zero_mul, CompAlg.B_zero]
    | mid w =>
      rw [hh] at na
      exact absurd (by unfold JData.E JData.E0; simp [JData.r, JData.a, JData.b, CompAlg.n_zero, CompAlg.zero_B, CompAlg.conj_zero, CompAlg.mul_zero, CompAlg.zero_mul, CompAlg.B_zero]) na
    | tip =>
      rw [hh] at na
      exact absurd (by unfold JData.E JData.E0; simp [JData.r, JData.a, JData.b, CompAlg.n_zero, CompAlg.zero_B, CompAlg.conj_zero, CompAlg.mul_zero, CompAlg.zero_mul, CompAlg.B_zero]) na
  obtain ⟨f, hf, f0, f1, f2, f3⟩ := J₀.exists_isotope_points hu hw
  let J' := J₀.isotope hu hw
  have T1 : ∀ x y, p x y.1 = J'.T (f (Φ x)) (f (Φ y)) := fun x y => by rw [hΦ]; exact (hf _ _).symm
  have orth1 : ∀ x y : Point L, h.points.orth x y ↔ J'.E (f (Φ x)) (f (Φ y)) = 0 := fun x y => by
    rw [← JData.T_zero, ← T1]; exact (hp.zero_iff x y.1).symm
  have inj : ∀ {x y : Point L}, f (Φ x) = f (Φ y) → x = y := fun {x y} e => by
    have h1 := T1 x y
    rw [e, ← T1, (hp.one_iff y y.1).2 le_rfl] at h1
    exact point_le ((hp.one_iff x y.1).1 h1)
  -- the points of the plane are a closed set
  have cl : J'.Closed (Set.range fun x => f (Φ x)) :=
    { pole := by
        rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩ xy
        have ne : x ≠ y := fun e => xy (by rw [e])
        exact ⟨h.points.pole x y, J'.plane.unique xy ((orth1 _ _).1 (h.points.left ne)) ((orth1 _ _).1 (h.points.right ne))⟩
      e0 := ⟨a, by beta_reduce; rw [fa, f0]⟩
      e1 := ⟨b, by beta_reduce; rw [fb, f1]⟩
      e2 := ⟨c, by beta_reduce; rw [fc, f2]⟩
      unit := ⟨u₀, by beta_reduce; rw [e0, f3]⟩ }
  have fin : Module.Finite cl.scalars cl.coord := cl.finite
  choose κ hκ using fun x : Point L => cl.incl_surj ⟨x, rfl⟩
  have T2 : ∀ x y, p x y.1 = ((cl.data.T (κ x) (κ y) : cl.scalars) : ℝ) := fun x y => by rw [cl.incl_T, hκ, hκ, T1]
  have bij : Function.Bijective κ := by
    constructor
    · intro x y e
      refine inj ?_
      have := hκ x
      rw [e, hκ y] at this; exact this.symm
    · intro y
      obtain ⟨x, hx⟩ := cl.incl_mem y
      exact ⟨x, cl.incl_inj ((hκ x).trans hx)⟩
  have hJ := JIdem.isPlane cl.data
  have orth2 : ∀ x y : Point L, x.1 ≤ O.perp y.1 ↔ (JIdem.ptEquiv cl.data (κ x)).1 ≤ (JIdem.ortho cl.data).perp (JIdem.ptEquiv cl.data (κ y)).1 := by
    intro x y
    have r : (JIdem.ptEquiv cl.data (κ x)).1 ≤ (JIdem.ortho cl.data).perp (JIdem.ptEquiv cl.data (κ y)).1 ↔ cl.data.E (κ x) (κ y) = 0 := by
      show cl.data.jordan (cl.data.mat (κ x)) (cl.data.id3 - cl.data.mat (κ y)) = cl.data.mat (κ x) ↔ _
      rw [cl.data.jordan_sub, cl.data.jordan_id, sub_eq_self, cl.data.jordan_orth_iff]
    rw [r, ← cl.data.T_zero, ← hp.zero_iff, T2]
    exact ⟨fun k => Subtype.ext k, fun k => by rw [k]; rfl⟩
  obtain ⟨e, he, hx⟩ := h.exists_iso hJ (f := fun x => JIdem.ptEquiv cl.data (κ x)) ((JIdem.ptEquiv cl.data).bijective.comp bij) orth2
  have nu : 0 < J₀.n u := pos₀ u hu
  have nw : 0 < J₀.n w := pos₀ w hw
  have posn : ∀ c, c ≠ 0 → 0 < ((cl.data.n c : cl.scalars) : ℝ) := by
    intro c hc
    have c1 : c.1 ≠ 0 := fun k => hc (Subtype.ext k)
    show 0 < (J₀.n u)⁻¹ * J₀.n c.1
    have := pos₀ c.1 c1
    positivity
  have posg : ∀ i, 0 < ((cl.data.g i : cl.scalars) : ℝ) := by
    intro i
    show 0 < ((cl.coeff i : cl.scalars) : ℝ)
    rw [cl.coeff_val]
    have g : ∀ i, 0 < J'.g i := by
      intro i
      fin_cases i
      · show 0 < J₀.g 0; rw [g₀]; exact one_pos
      · show 0 < J₀.g 1 * J₀.n u; rw [g₀, one_mul]; exact nu
      · show 0 < J₀.g 2 * J₀.n w; rw [g₀, one_mul]; exact nw
    exact div_pos (g i) (g 0)
  refine ⟨cl.scalars, cl.coord, inferInstance, inferInstance, cl.data, fin, fun as x y z => Subtype.ext (J₀.toCompAlg.isotope_assoc as hu hw x.1 y.1 z.1),
    posn, rfl, posg, e, he, fun x P => ?_⟩
  -- the transition probability
  have adm : cl.data.Admissible cl.scalars.subtype := ⟨posn, Or.inl posg⟩
  have t := (Ortho.Emb.of_iso e he).restrict h hJ (adm.restricts cl.data).1
  refine h.prob_ext hp t (fun x y => ?_) x P
  show p x y.1 = ((cl.data.tr (cl.data.jordan (e x.1).x (e y.1).x) : cl.scalars) : ℝ)
  rw [hx, hx, T2, JData.T_eq]; rfl

/-- **Coordinates.**  An orthocomplemented projective plane with a transition probability is the lattice of
    idempotents of `H₃(C, Γ)` for a composition algebra `C` of finite dimension over a subfield `F` of `ℝ` with
    positive definite norm and `Γ = diag(1, γ₂, γ₃)`, `γ₂, γ₃ > 0`, and the transition probability is
    `tr(x ∘ P)`. -/
theorem coordinatize (h : O.IsPlane) {p : Point L → L → ℝ} (hp : O.IsTransition p) :
    ∃ (F : Subfield ℝ) (C : Type) (_ : AddCommGroup C) (_ : Module F C) (J : JData F C), Module.Finite F C ∧
      (∀ c, c ≠ 0 → 0 < ((J.n c : F) : ℝ)) ∧ J.g 0 = 1 ∧ (∀ i, 0 < ((J.g i : F) : ℝ)) ∧
      ∃ e : L ≃o JIdem J, (∀ P, e (O.perp P) = (JIdem.ortho J).perp (e P)) ∧
        ∀ (x : Point L) (P : L), p x P = ((J.tr (J.jordan (e x.1).x (e P).x) : F) : ℝ) := by
  obtain ⟨a, b, c, ab, ac, bc⟩ := h.points.triple
  rcases h.exists_coordinates hp ab ac bc with ⟨C₀, _, _, _, J₀, -, pos, g, Φ, hΦ, fa, fb, fc⟩ | ⟨Φ, ⟨hΦ, fa, fb, fc⟩, -⟩
  · obtain ⟨F, C, i1, i2, J, fin, -, r⟩ := h.coordinatize_from hp ab ac bc J₀ pos g hΦ fa fb fc
    exact ⟨F, C, i1, i2, J, fin, r⟩
  · have : FiniteDimensional ℝ Oct := Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (Quaternion ℝ × Quaternion ℝ)).symm
    obtain ⟨F, C, i1, i2, J, fin, -, r⟩ := h.coordinatize_from hp ab ac bc octData
      (fun x hx => by rw [octData_n]; have := norm_pos_iff.2 hx; positivity) (fun _ => rfl) hΦ fa fb fc
    exact ⟨F, C, i1, i2, J, fin, r⟩

/-- **The two alternatives**: associative coordinates, or a dense part of the octonion plane -/
theorem associative_or_dense (h : O.IsPlane) {p : Point L → L → ℝ} (hp : O.IsTransition p) :
    (∃ (F : Subfield ℝ) (C : Type) (_ : AddCommGroup C) (_ : Module F C) (J : JData F C),
      (∀ x y z, J.mul (J.mul x y) z = J.mul x (J.mul y z)) ∧ ∃ e : L ≃o JIdem J, ∀ P, e (O.perp P) = (JIdem.ortho J).perp (e P)) ∨
    ∃ Φ : Point L → JPt Oct, (∀ x y, p x y.1 = octData.T (Φ x) (Φ y)) ∧ ∀ (q : JPt Oct) (ε : ℝ), 0 < ε → ∃ x, 1 - ε < octData.T (Φ x) q := by
  obtain ⟨a, b, c, ab, ac, bc⟩ := h.points.triple
  rcases h.exists_coordinates hp ab ac bc with ⟨C₀, _, _, _, J₀, as, pos, g, Φ, hΦ, fa, fb, fc⟩ | ⟨Φ, ⟨hΦ, -⟩, d⟩
  · obtain ⟨F, C, i1, i2, J, -, as', -, -, -, e, he, -⟩ := h.coordinatize_from hp ab ac bc J₀ pos g hΦ fa fb fc
    exact Or.inl ⟨F, C, i1, i2, J, as' as, e, he⟩
  · exact Or.inr ⟨Φ, hΦ, d⟩

/-- **The plane over associative coordinates**: `V = C³` with `⟨u, w⟩ = ∑ γᵢ ūᵢ wᵢ` -/
theorem subspaces_of_assoc {F : Type v} {C : Type w} [Field F] [AddCommGroup C] [Module F C] (J : JData F C)
    (assoc : ∀ a b c, J.mul (J.mul a b) c = J.mul a (J.mul b c)) (e : L ≃o JIdem J) (he : ∀ P, e (O.perp P) = (JIdem.ortho J).perp (e P)) :
    ∃ (D : Type w) (_ : DivisionRing D) (_ : StarRing D) (H : Herm D (Fin 3 → D)) (e' : L ≃o Submodule Dᵐᵒᵖ (Fin 3 → D)),
      ∀ P, e' (O.perp P) = H.ortho.perp (e' P) := by
  let _ := J.toCompAlg.toDivisionRing assoc
  let _ := J.toCompAlg.toStarRing assoc
  have r : J.IsRing := ⟨fun _ _ => rfl, rfl, fun _ => rfl⟩
  obtain ⟨e2, h2⟩ := JData.exists_iso_subspaces r
  refine ⟨C, inferInstance, inferInstance, JData.herm r, (e.trans J.idemIso.symm).trans e2, fun P => ?_⟩
  show e2 (J.idemIso.symm (e (O.perp P))) = _
  have : J.idemIso.symm (e (O.perp P)) = J.plane.lat.perp (J.idemIso.symm (e P)) := by
    rw [OrderIso.symm_apply_eq, JIdem.iso_perp, OrderIso.apply_symm_apply, he]
  rw [this, h2]; rfl

end Ortho.IsPlane

end ChainLaw
