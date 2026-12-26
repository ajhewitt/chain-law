import Geometry.Proofs.Planes.OctSpectral
import Geometry.Proofs.Planes.SpectralModel

/-!
# `H₃(𝕆)` as a model of the axioms of Cassinelli and Lahti

The Jordan product `X ∘ Y`, the maps `U_P = 2 L_P² - L_P`, and the formula `U_P(x) = tr(x ∘ P) x_P` for a point `x`.
With the spectral theorem this makes `H₃(𝕆)` a model of Axioms 2, 4 and 7.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

universe u

namespace ChainLaw

/-! ### The Jordan product -/

theorem conj_sum (f : Fin 3 → Oct) : Oct.num.conj (∑ i, f i) = ∑ i, Oct.num.conj (f i) := by
  rw [Fin.sum_univ_three, Fin.sum_univ_three, Oct.num.conj_add, Oct.num.conj_add]

/-- **the Jordan product** `X ∘ Y = (XY + YX)/2` -/
def jo (X Y : HO) : HO := HO.of (octData.jordan X.mat Y.mat) fun i j => by
  show (1 / 2 : ℝ) • ((∑ k, Oct.num.mul (X.mat i k) (Y.mat k j)) + ∑ k, Oct.num.mul (Y.mat i k) (X.mat k j)) =
    Oct.num.conj ((1 / 2 : ℝ) • ((∑ k, Oct.num.mul (X.mat j k) (Y.mat k i)) + ∑ k, Oct.num.mul (Y.mat j k) (X.mat k i)))
  rw [Oct.num.conj_smul, Oct.num.conj_add, conj_sum, conj_sum, add_comm (∑ i_1, _)]
  congr 2
  · exact Finset.sum_congr rfl fun k _ => by rw [Oct.num.conj_mul, ← X.herm, ← Y.herm]
  · exact Finset.sum_congr rfl fun k _ => by rw [Oct.num.conj_mul, ← X.herm, ← Y.herm]

theorem jo_mat (X Y : HO) (i j : Fin 3) : (jo X Y).mat i j = octData.jordan X.mat Y.mat i j := rfl

theorem jo_comm (X Y : HO) : jo X Y = jo Y X := HO.ext fun i j => by rw [jo_mat, jo_mat, octData.jordan_symm]

theorem jo_add (X Y Z : HO) : jo X (Y + Z) = jo X Y + jo X Z := HO.ext fun i j => by
  rw [HO.add_mat, jo_mat, jo_mat, jo_mat]
  show (1 / 2 : ℝ) • ((∑ k, Oct.num.mul (X.mat i k) (Y.mat k j + Z.mat k j)) + ∑ k, Oct.num.mul (Y.mat i k + Z.mat i k) (X.mat k j)) =
    (1 / 2 : ℝ) • ((∑ k, Oct.num.mul (X.mat i k) (Y.mat k j)) + ∑ k, Oct.num.mul (Y.mat i k) (X.mat k j)) +
      (1 / 2 : ℝ) • ((∑ k, Oct.num.mul (X.mat i k) (Z.mat k j)) + ∑ k, Oct.num.mul (Z.mat i k) (X.mat k j))
  simp only [map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  module

theorem jo_smul (r : ℝ) (X Y : HO) : jo X (r • Y) = r • jo X Y := HO.ext fun i j => by
  rw [HO.smul_mat, jo_mat, jo_mat]
  show (1 / 2 : ℝ) • ((∑ k, Oct.num.mul (X.mat i k) (r • Y.mat k j)) + ∑ k, Oct.num.mul (r • Y.mat i k) (X.mat k j)) =
    r • (1 / 2 : ℝ) • ((∑ k, Oct.num.mul (X.mat i k) (Y.mat k j)) + ∑ k, Oct.num.mul (Y.mat i k) (X.mat k j))
  simp only [map_smul, LinearMap.smul_apply, ← Finset.smul_sum]
  module

/-- the multiplication `L_X : Y ↦ X ∘ Y` -/
def Lo (X : HO) : HO →ₗ[ℝ] HO where
  toFun := jo X
  map_add' := jo_add X
  map_smul' r Y := jo_smul r X Y

theorem add_jo (X Y Z : HO) : jo (X + Y) Z = jo X Z + jo Y Z := by rw [jo_comm, jo_add, jo_comm Z, jo_comm Z]
theorem smul_jo (r : ℝ) (X Y : HO) : jo (r • X) Y = r • jo X Y := by rw [jo_comm, jo_smul, jo_comm Y]

/-- on idempotents it is the product of the lattice -/
theorem jo_EO (P R : JIdem octData) (i j : Fin 3) : (jo (EO P) (EO R)).mat i j = octData.jordan P.x R.x i j := rfl

theorem jo_self (P : JIdem octData) : jo (EO P) (EO P) = EO P := HO.ext fun i j => by rw [jo_EO, P.idem]; rfl

theorem jo_orth {x y : OPt} (h : x.1 ≤ OL.perp y.1) : jo (EO x.1) (EO y.1) = 0 := by
  have h : octData.jordan x.1.x (octData.id3 - y.1.x) = x.1.x := h
  rw [octData.jordan_sub, octData.jordan_id, sub_eq_self] at h
  exact HO.ext fun i j => by rw [jo_EO, h]; rfl

theorem jo_top (X : HO) : jo (EO ⊤) X = X := by
  rw [jo_comm]
  refine HO.ext fun i j => ?_
  rw [jo_mat]
  have : (EO (⊤ : JIdem octData)).mat = octData.id3 := octData.compl_zero
  rw [this, octData.jordan_id]

/-- the square of a combination of points that exclude one another -/
theorem jo_frame {x y z : OPt} (xy : x.1 ≤ OL.perp y.1) (xz : x.1 ≤ OL.perp z.1) (yz : y.1 ≤ OL.perp z.1) (a b c : ℝ) :
    jo (a • EO x.1 + b • EO y.1 + c • EO z.1) (a • EO x.1 + b • EO y.1 + c • EO z.1) = a ^ 2 • EO x.1 + b ^ 2 • EO y.1 + c ^ 2 • EO z.1 := by
  have yx := OL_plane.points.symm xy
  have zx := OL_plane.points.symm xz
  have zy := OL_plane.points.symm yz
  simp only [jo_add, add_jo, jo_smul, smul_jo, jo_self, jo_orth xy, jo_orth xz, jo_orth yz, jo_orth yx, jo_orth zx, jo_orth zy, smul_zero, add_zero, zero_add]
  module

/-- **an isometry that comes from a symmetry keeps the product** -/
theorem iso_jo {φ : OPt → OPt} (pp : ∀ x y, ⟪EO (φ x).1, EO (φ y).1⟫_ℝ = ⟪EO x.1, EO y.1⟫_ℝ) {Φ : HO ≃ₗᵢ[ℝ] HO} (hΦ : ∀ x, Φ (EO x.1) = EO (φ x).1) (X Y : HO) :
    Φ (jo X Y) = jo (Φ X) (Φ Y) := by
  have orth : ∀ {x y : OPt}, x.1 ≤ OL.perp y.1 → (φ x).1 ≤ OL.perp (φ y).1 := fun {x y} h => by
    refine (OL_transition.zero_iff _ _).1 ?_
    rw [pp]; exact (OL_transition.zero_iff x y.1).2 h
  have sq : ∀ X, Φ (jo X X) = jo (Φ X) (Φ X) := by
    intro X
    obtain ⟨x, y, z, a, b, c, o1, o2, o3, rfl⟩ := spectral X
    rw [jo_frame o1 o2 o3, map_add, map_add, map_smul, map_smul, map_smul, hΦ, hΦ, hΦ, map_add, map_add, map_smul, map_smul, map_smul, hΦ, hΦ, hΦ,
      jo_frame (orth o1) (orth o2) (orth o3)]
  have pol : ∀ X Y, jo X Y = (1 / 2 : ℝ) • (jo (X + Y) (X + Y) - jo X X - jo Y Y) := fun X Y => by
    rw [jo_add, add_jo, add_jo, jo_comm Y X]; module
  rw [pol X Y, pol (Φ X) (Φ Y), map_smul, map_sub, map_sub, sq, sq, sq, map_add]

/-! ### The product with a point -/

theorem inner_e0 (X : HO) : ⟪X, EO e0.1⟫_ℝ = X.dg 0 := by
  show ⟪X, EO (pt (.aff 0 0)).1⟫_ℝ = _
  rw [inner_aff, norm_zero, inner_zero_right, inner_zero_right, map_zero, LinearMap.zero_apply, inner_zero_right]; norm_num

/-- the product with `(1, 0, 0)` -/
theorem jo_e0 (X : HO) : (jo (EO e0.1) X).dg 0 = X.dg 0 ∧ (jo (EO e0.1) X).dg 1 = 0 ∧ (jo (EO e0.1) X).dg 2 = 0 ∧
    (jo (EO e0.1) X).mat 1 0 = (1 / 2 : ℝ) • X.mat 1 0 ∧ (jo (EO e0.1) X).mat 2 0 = (1 / 2 : ℝ) • X.mat 2 0 ∧ (jo (EO e0.1) X).mat 2 1 = 0 := by
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := entries_e0
  have m : ∀ i j, (jo (EO e0.1) X).mat i j = (1 / 2 : ℝ) • ((∑ k, Oct.num.mul ((EO e0.1).mat i k) (X.mat k j)) + ∑ k, Oct.num.mul (X.mat i k) ((EO e0.1).mat k j)) :=
    fun i j => rfl
  have b00 : (EO e0.1).mat 0 0 = Oct.num.one := by rw [HO.dg_eq, a0, one_smul]
  have b11 : (EO e0.1).mat 1 1 = 0 := by rw [HO.dg_eq, a1, zero_smul]
  have b22 : (EO e0.1).mat 2 2 = 0 := by rw [HO.dg_eq, a2, zero_smul]
  have b01 : (EO e0.1).mat 0 1 = 0 := by rw [HO.herm, a3, conj_zero']
  have b02 : (EO e0.1).mat 0 2 = 0 := by rw [HO.herm, a4, conj_zero']
  have b12 : (EO e0.1).mat 1 2 = 0 := by rw [HO.herm, a5, conj_zero']
  unfold HO.dg
  simp only [m, Fin.sum_univ_three, b00, b11, b22, b01, b02, b12, a3, a4, a5, map_zero, LinearMap.zero_apply, Oct.num.one_mul, Oct.num.mul_one, add_zero, zero_add,
    smul_zero, inner_zero_left, and_true, true_and]
  rw [real_inner_smul_left, inner_add_left]; ring

/-- a matrix without entries in row `0` is determined by its values at the points orthogonal to `(1, 0, 0)` -/
theorem block_ext {X Y : HO} (h0 : X.dg 0 = Y.dg 0) (h1 : X.mat 1 0 = Y.mat 1 0) (h2 : X.mat 2 0 = Y.mat 2 0)
    (h : ∀ y : OPt, y.1 ≤ OL.perp e0.1 → ⟪X, EO y.1⟫_ℝ = ⟪Y, EO y.1⟫_ℝ) : X = Y := by
  have om : ∀ b : Oct, (pt (.mid b)).1 ≤ OL.perp e0.1 := fun b => orth_pt (by
    unfold JData.E JData.E0; simp [JData.r, JData.a, JData.b, CompAlg.n_zero, CompAlg.zero_B, CompAlg.B_zero, CompAlg.zero_mul])
  have ol : (pt .tip).1 ≤ OL.perp e0.1 := orth_pt (by
    unfold JData.E JData.E0; simp [JData.r, JData.a, JData.b, CompAlg.n_zero, CompAlg.zero_B, CompAlg.B_zero, CompAlg.zero_mul])
  have d2 : X.dg 2 = Y.dg 2 := by have := h _ ol; rwa [inner_tip, inner_tip] at this
  have a : ∀ b : Oct, X.dg 1 + X.dg 2 * ‖b‖ ^ 2 + 2 * ⟪X.mat 2 1, b⟫_ℝ = Y.dg 1 + Y.dg 2 * ‖b‖ ^ 2 + 2 * ⟪Y.mat 2 1, b⟫_ℝ := fun b => by
    have := h _ (om b)
    rw [inner_mid, inner_mid] at this
    exact mul_left_cancel₀ (inv_ne_zero (by positivity)) this
  have d1 : X.dg 1 = Y.dg 1 := by have := a 0; rw [norm_zero, inner_zero_right, inner_zero_right] at this; linarith
  refine HO.ext6 h0 d1 d2 h1 h2 ?_
  refine ext_inner_right ℝ fun b => ?_
  have := a b
  rw [d1, d2] at this; linarith

/-- a point orthogonal to `(1, 0, 0)` has no entries in row `0` -/
theorem row_zero {z : OPt} (hz : z.1 ≤ OL.perp e0.1) : (EO z.1).dg 0 = 0 ∧ (EO z.1).mat 1 0 = 0 ∧ (EO z.1).mat 2 0 = 0 := by
  obtain ⟨x, rfl⟩ := pt.surjective z
  have h := (OL_transition.zero_iff _ _).2 hz
  beta_reduce at h
  rw [inner_e0] at h
  cases x with
  | aff a b =>
    exfalso
    have q : octData.q (.aff a b) = 1 + ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
      show 1 * (1 : ℝ) ^ 2 + 1 * octData.n a + 1 * octData.n b = _
      rw [octData_n, octData_n]; ring
    have : (EO (pt (.aff a b)).1).dg 0 = (1 + ‖a‖ ^ 2 + ‖b‖ ^ 2)⁻¹ := by
      show ⟪(1 * (octData.q (.aff a b))⁻¹) • Oct.num.mul ((1 : ℝ) • Oct.num.one) (Oct.num.conj ((1 : ℝ) • Oct.num.one)), Oct.num.one⟫_ℝ = _
      rw [one_smul, Oct.num.conj_one, Oct.num.one_mul, q, real_inner_smul_left, Oct.num.one_one]; ring
    rw [this] at h
    exact inv_ne_zero (by positivity : (1 + ‖a‖ ^ 2 + ‖b‖ ^ 2) ≠ 0) h
  | mid b => obtain ⟨b0, -, -, b3, b4, -⟩ := entries_mid b; exact ⟨b0, b3, b4⟩
  | tip => obtain ⟨b0, -, -, b3, b4, -⟩ := entries_tip; exact ⟨b0, b3, b4⟩

/-- **the product of two points**: `e ∘ x = (x + c e - (1 - c) z)/2` with `c = tr(x ∘ e)` and the foot `z` of
    `x` on `e^⊥` -/
theorem jo_pt {e x z : OPt} (xe : x ≠ e) (hz : z.1 = OL.foot x.1 (OL.perp e.1)) :
    jo (EO e.1) (EO x.1) = (1 / 2 : ℝ) • (EO x.1 + ⟪EO x.1, EO e.1⟫_ℝ • EO e.1 - (1 - ⟪EO x.1, EO e.1⟫_ℝ) • EO z.1) := by
  have T := OL_transition
  -- the chain law for a point orthogonal to `e`
  have chain : ∀ {e x z : OPt}, x ≠ e → z.1 = OL.foot x.1 (OL.perp e.1) → ∀ y : OPt, y.1 ≤ OL.perp e.1 →
      ⟪EO x.1, EO y.1⟫_ℝ = (1 - ⟪EO x.1, EO e.1⟫_ℝ) * ⟪EO z.1, EO y.1⟫_ℝ := by
    intro e x z xe hz y hy
    have n : ¬ x.1 ≤ OL.perp (OL.perp e.1) := fun k => xe (point_le (by rwa [OL.invol] at k))
    have h1 := T.chain x (OL.perp e.1) y.1 hy n z hz
    have h2 := T.add x e.1
    beta_reduce at h1 h2
    rw [h1, show ⟪EO x.1, EO (OL.perp e.1)⟫_ℝ = 1 - ⟪EO x.1, EO e.1⟫_ℝ by linarith]
  -- begin with `(1, 0, 0)`
  have key : ∀ {x z : OPt}, x ≠ e0 → z.1 = OL.foot x.1 (OL.perp e0.1) →
      EO x.1 + ⟪EO x.1, EO e0.1⟫_ℝ • EO e0.1 - (2 : ℝ) • jo (EO e0.1) (EO x.1) = (1 - ⟪EO x.1, EO e0.1⟫_ℝ) • EO z.1 := by
    intro x z xe hz
    have zo : z.1 ≤ OL.perp e0.1 := by rw [hz]; exact inf_le_right
    obtain ⟨z0, z1, z2⟩ := row_zero zo
    obtain ⟨j0, j1, j2, j3, j4, j5⟩ := jo_e0 (EO x.1)
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := entries_e0
    have m : ∀ i j, (EO x.1 + ⟪EO x.1, EO e0.1⟫_ℝ • EO e0.1 - (2 : ℝ) • jo (EO e0.1) (EO x.1)).mat i j =
        (EO x.1).mat i j + ⟪EO x.1, EO e0.1⟫_ℝ • (EO e0.1).mat i j - (2 : ℝ) • (jo (EO e0.1) (EO x.1)).mat i j := fun i j => rfl
    have dgs : ∀ i, (EO x.1 + ⟪EO x.1, EO e0.1⟫_ℝ • EO e0.1 - (2 : ℝ) • jo (EO e0.1) (EO x.1)).dg i =
        (EO x.1).dg i + ⟪EO x.1, EO e0.1⟫_ℝ * (EO e0.1).dg i - 2 * (jo (EO e0.1) (EO x.1)).dg i := fun i => by
      unfold HO.dg; rw [m, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    refine block_ext ?_ ?_ ?_ fun y hy => ?_
    · rw [dgs, a0, j0, inner_e0]
      have : ((1 - (EO x.1).dg 0) • EO z.1).dg 0 = (1 - (EO x.1).dg 0) * (EO z.1).dg 0 := real_inner_smul_left _ _ _
      rw [this, z0]; ring
    · rw [m, a3, j3, HO.smul_mat, z1, smul_zero, smul_zero, add_zero, smul_smul]; norm_num
    · rw [m, a4, j4, HO.smul_mat, z2, smul_zero, smul_zero, add_zero, smul_smul]; norm_num
    · obtain ⟨y0, y1, y2⟩ := row_zero hy
      -- the product with `(1, 0, 0)` is not seen by `y`
      have k1 : ⟪EO e0.1, EO y.1⟫_ℝ = 0 := (T.zero_iff e0 y.1).2 (OL_plane.points.symm hy)
      have k2 : ⟪jo (EO e0.1) (EO x.1), EO y.1⟫_ℝ = 0 := by
        obtain ⟨y', rfl⟩ := pt.surjective y
        cases y' with
        | aff a b =>
          exfalso
          rw [inner_e0 (EO (pt (.aff a b)).1) |>.symm] at y0
          have := (T.zero_iff (pt (.aff a b)) e0.1).2 hy
          obtain ⟨-, h2, h3⟩ := row_zero hy
          have q : octData.q (.aff a b) = 1 + ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
            show 1 * (1 : ℝ) ^ 2 + 1 * octData.n a + 1 * octData.n b = _
            rw [octData_n, octData_n]; ring
          have d : (EO (pt (.aff a b)).1).dg 0 = (1 + ‖a‖ ^ 2 + ‖b‖ ^ 2)⁻¹ := by
            show ⟪(1 * (octData.q (.aff a b))⁻¹) • Oct.num.mul ((1 : ℝ) • Oct.num.one) (Oct.num.conj ((1 : ℝ) • Oct.num.one)), Oct.num.one⟫_ℝ = _
            rw [one_smul, Oct.num.conj_one, Oct.num.one_mul, q, real_inner_smul_left, Oct.num.one_one]; ring
          rw [inner_e0, d] at y0
          exact inv_ne_zero (by positivity : (1 + ‖a‖ ^ 2 + ‖b‖ ^ 2) ≠ 0) y0
        | mid b => rw [inner_mid, j1, j2, j5, inner_zero_left]; ring
        | tip => rw [inner_tip, j2]
      rw [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, k1, k2, chain xe hz y hy]; ring
  -- carry `e` to `(1, 0, 0)`
  obtain ⟨φ, ψ, pp, φψ, ψφ, φe⟩ := exists_symmetry e
  obtain ⟨Φ, hΦ⟩ := exists_isometry pp
  have xe' : φ x ≠ e0 := fun k => xe (by rw [← ψφ x, k, ← φe, ψφ])
  have n : ¬ (φ x).1 ≤ OL.perp (OL.perp e0.1) := fun k => xe' (point_le (by rwa [OL.invol] at k))
  let z₀ : OPt := ⟨_, OL_feet.atom (φ x) (OL.perp e0.1) n⟩
  have hz₀ : z₀.1 = OL.foot (φ x).1 (OL.perp e0.1) := rfl
  have c1 : ⟪EO (φ x).1, EO e0.1⟫_ℝ = ⟪EO x.1, EO e.1⟫_ℝ := by rw [← φe, pp]
  have ne : (1 - ⟪EO x.1, EO e.1⟫_ℝ) ≠ 0 := fun k => xe (point_le ((T.one_iff x e.1).1 (by linarith)))
  -- the foot is carried to the foot
  have zz : ψ z₀ = z := by
    have zo : z.1 ≤ OL.perp e.1 := by rw [hz]; exact inf_le_right
    have φz : (φ z).1 ≤ OL.perp e0.1 := (T.zero_iff _ _).1 (by rw [← φe, pp]; exact (T.zero_iff z e.1).2 zo)
    have h1 := chain xe hz z zo
    have h2 := chain xe' hz₀ (φ z) φz
    rw [c1, pp, h1, EO_self, mul_one] at h2
    have h3 : ⟪EO z₀.1, EO (φ z).1⟫_ℝ = 1 := mul_left_cancel₀ ne (by rw [← h2, mul_one])
    have h4 := point_le ((T.one_iff z₀ (φ z).1).1 h3)
    rw [h4, ψφ]
  have k := key xe' hz₀
  rw [c1, ← φψ z₀, zz] at k
  have k2 : Φ (EO x.1 + ⟪EO x.1, EO e.1⟫_ℝ • EO e.1 - (2 : ℝ) • jo (EO e.1) (EO x.1)) = Φ ((1 - ⟪EO x.1, EO e.1⟫_ℝ) • EO z.1) := by
    rw [map_sub, map_add, map_smul, map_smul, map_smul, iso_jo pp hΦ, hΦ, hΦ, hΦ, φe]; exact k
  have k3 := Φ.injective k2
  rw [← k3]; module

/-! ### The filters -/

/-- **`U_P = 2 L_P² - L_P`** -/
def Uo (P : JIdem octData) : HO →ₗ[ℝ] HO := (2 : ℝ) • (Lo (EO P) ∘ₗ Lo (EO P)) - Lo (EO P)

theorem Uo_apply (P : JIdem octData) (X : HO) : Uo P X = (2 : ℝ) • jo (EO P) (jo (EO P) X) - jo (EO P) X := rfl

theorem EO_perp (P : JIdem octData) : EO (OL.perp P) = EO ⊤ - EO P := HO.ext fun i j => by
  rw [HO.sub_mat]
  show octData.id3 i j - P.x i j = (⊤ : JIdem octData).x i j - P.x i j
  rw [show (⊤ : JIdem octData).x = octData.id3 from octData.compl_zero]

theorem EO_bot : EO ⊥ = 0 := HO.ext fun _ _ => rfl

/-- the filter of the complement of a point -/
theorem Uo_perp (e : OPt) (X : HO) : Uo (OL.perp e.1) X = X - (3 : ℝ) • jo (EO e.1) X + (2 : ℝ) • jo (EO e.1) (jo (EO e.1) X) := by
  have s : ∀ Y, jo (EO (OL.perp e.1)) Y = Y - jo (EO e.1) Y := fun Y => by
    have e1 : EO (OL.perp e.1) + EO e.1 = EO ⊤ := by rw [EO_perp]; abel
    have := add_jo (EO (OL.perp e.1)) (EO e.1) Y
    rw [e1, jo_top] at this
    rw [eq_sub_iff_add_eq, ← this]
  have t : ∀ Y Z, jo (EO e.1) (Y - Z) = jo (EO e.1) Y - jo (EO e.1) Z := fun Y Z => by
    have := jo_add (EO e.1) (Y - Z) Z
    rw [sub_add_cancel] at this
    rw [this]; abel
  rw [Uo_apply, s, s, t]; module

/-- **`U_P(x) = tr(x ∘ P) x_P`** for the point `e` and for its complement -/
theorem Uo_pt {e x z : OPt} (xe : x ≠ e) (hz : z.1 = OL.foot x.1 (OL.perp e.1)) :
    Uo e.1 (EO x.1) = ⟪EO x.1, EO e.1⟫_ℝ • EO e.1 ∧ Uo (OL.perp e.1) (EO x.1) = (1 - ⟪EO x.1, EO e.1⟫_ℝ) • EO z.1 := by
  have j := jo_pt xe hz
  set c := ⟪EO x.1, EO e.1⟫_ℝ with hc
  have ez : e.1 ≤ OL.perp z.1 := OL_plane.points.symm (by show z.1 ≤ OL.perp e.1; rw [hz]; exact inf_le_right)
  have j2 : jo (EO e.1) (jo (EO e.1) (EO x.1)) = (1 / 2 : ℝ) • (jo (EO e.1) (EO x.1) + c • EO e.1) := by
    conv_lhs => rw [j]
    have t : ∀ Y Z, jo (EO e.1) (Y - Z) = jo (EO e.1) Y - jo (EO e.1) Z := fun Y Z => by
      have := jo_add (EO e.1) (Y - Z) Z
      rw [sub_add_cancel] at this
      rw [this]; abel
    rw [jo_smul, t, jo_add, jo_smul, jo_smul, jo_self, jo_orth ez, smul_zero, sub_zero]
  constructor
  · rw [Uo_apply, j2]; module
  · rw [Uo_perp, j2, j]; module

/-- a symmetric relation on three elements -/
theorem three_rel {α : Type*} {R : α → α → Prop} (sy : ∀ {a b}, R a b → R b a) {x y z : α} (xy : R x y) (xz : R x z) (yz : R y z) :
    ∀ i j : Fin 3, i ≠ j → R (![x, y, z] i) (![x, y, z] j) := by
  intro i j ij
  match i, j, ij with
  | 0, 0, h => exact absurd rfl h
  | 0, 1, _ => exact xy
  | 0, 2, _ => exact xz
  | 1, 0, _ => exact sy xy
  | 1, 1, h => exact absurd rfl h
  | 1, 2, _ => exact yz
  | 2, 0, _ => exact sy xz
  | 2, 1, _ => exact sy yz
  | 2, 2, h => exact absurd rfl h

/-- a plane is atomistic -/
theorem Ortho.IsPlane.atomistic {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (h : O.IsPlane) (P Q : L) (hPQ : ∀ x : Point L, x.1 ≤ P → x.1 ≤ Q) :
    P ≤ Q := by
  -- a line below `Q`
  have line : ∀ c : Point L, (∀ x : Point L, x.1 ≤ O.perp c.1 → x.1 ≤ Q) → O.perp c.1 ≤ Q := by
    intro c hc
    obtain ⟨x, y, -, xy, -, -, hx, hy, -⟩ := h.points.three_on c
    have : c = h.points.pole x y := h.points.unique xy (h.points.symm hx) (h.points.symm hy)
    rw [this, h.points_pole xy, O.invol]
    exact sup_le (hc x hx) (hc y hy)
  rcases h.cases P with rfl | ⟨x, rfl⟩ | ⟨c, rfl⟩ | rfl
  · exact bot_le
  · exact hPQ x le_rfl
  · exact line c hPQ
  · obtain ⟨a, -, -, -, -, -⟩ := h.points.triple
    rw [← O.sup_perp a.1]
    exact sup_le (hPQ a le_top) (line a fun x _ => hPQ x le_top)

theorem oct_spec (v : HO) : ∃ (n : ℕ) (x : Fin n → OPt) (c : Fin n → ℝ), (∀ i j, i ≠ j → (x i).1 ≤ OL.perp (x j).1) ∧ ∑ i, EO (x i).1 = EO ⊤ ∧
    v = ∑ i, c i • EO (x i).1 := by
  obtain ⟨x, y, z, a, b, c, o1, o2, o3, e⟩ := spectral v
  refine ⟨3, ![x, y, z], ![a, b, c], three_rel (R := fun x y : OPt => x.1 ≤ OL.perp y.1) (fun k => OL_plane.points.symm k) o1 o2 o3, ?_, ?_⟩
  · rw [Fin.sum_univ_three]; exact frame_sum o1 o2 o3
  · rw [Fin.sum_univ_three]; exact e

/-- **`H₃(𝕆)` has the spectral theorem and the filters that a model needs.** -/
def octSpectral : Spectral OL HO where
  E := EO
  bot := EO_bot
  perp := EO_perp
  join P Q h := HO.ext_pt fun u => by
    have := OL_transition.sup OL_feet u h
    beta_reduce at this
    rw [inner_add_left, real_inner_comm (EO u.1), real_inner_comm (EO u.1), real_inner_comm (EO u.1)]; exact this
  trans := OL_transition
  modular := OL_plane.modular
  atomistic := OL_plane.atomistic
  spec := oct_spec
  U := Uo
  U_zero x P h := by
    rcases OL_plane.cases P with rfl | ⟨e, rfl⟩ | ⟨e, rfl⟩ | rfl
    · rw [Uo_apply, EO_bot]
      have z : ∀ Y, jo 0 Y = 0 := fun Y => by have := smul_jo 0 0 Y; rwa [zero_smul, zero_smul] at this
      rw [z, z, smul_zero, sub_zero]
    · rw [Uo_apply, jo_orth (x := e) (y := x) (OL_plane.points.symm h)]
      have : jo (EO e.1) 0 = 0 := by have := jo_smul 0 (EO e.1) 0; rwa [zero_smul, zero_smul] at this
      rw [this, smul_zero, sub_zero]
    · rw [OL.invol] at h
      rw [point_le h, Uo_perp, jo_self, jo_self]; module
    · rw [OL.perp_top] at h; exact absurd (le_bot_iff.1 h) x.2.1
  foot x P h := by
    refine ⟨⟨_, OL_feet.atom x P h⟩, rfl, ?_⟩
    rcases OL_plane.cases P with rfl | ⟨e, rfl⟩ | ⟨e, rfl⟩ | rfl
    · rw [OL.perp_bot] at h; exact absurd le_top h
    · have fe : OL.foot x.1 e.1 = e.1 := (e.2.le_iff.1 inf_le_right).resolve_left (OL_feet.atom x e.1 h).1
      by_cases xe : x = e
      · show Uo e.1 (EO x.1) = _ • EO (OL.foot x.1 e.1)
        rw [fe, xe, Uo_apply, jo_self, jo_self, EO_self]; module
      · have n : ¬ x.1 ≤ OL.perp (OL.perp e.1) := fun k => xe (point_le (by rwa [OL.invol] at k))
        show Uo e.1 (EO x.1) = _ • EO (OL.foot x.1 e.1)
        rw [fe]
        exact (Uo_pt xe (z := ⟨_, OL_feet.atom x _ n⟩) rfl).1
    · have xe : x ≠ e := fun k => h (by rw [OL.invol, k])
      have := (Uo_pt xe (z := ⟨_, OL_feet.atom x _ h⟩) rfl).2
      rw [this]
      congr 1
      have := OL_transition.add x e.1
      beta_reduce at this
      linarith
    · have f : OL.foot x.1 ⊤ = x.1 := by unfold Ortho.foot; rw [OL.perp_top, sup_bot_eq, inf_top_eq]
      show Uo ⊤ (EO x.1) = _ • EO (OL.foot x.1 ⊤)
      rw [f, Uo_apply, jo_top, jo_top, show ⟪EO x.1, EO (⊤ : JIdem octData)⟫_ℝ = 1 from (OL_transition.one_iff x ⊤).2 le_top]; module

/-- **`H₃(𝕆)` satisfies Axioms 2, 4 and 7**, with the idempotents as propositions. -/
def octModel : Postulate octSpectral.states OL := octSpectral.model

end ChainLaw
