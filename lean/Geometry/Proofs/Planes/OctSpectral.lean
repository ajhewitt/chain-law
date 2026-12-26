import Geometry.Proofs.Planes.OctSpace

/-!
# The spectral theorem of `H₃(𝕆)`

Every Hermitian 3×3 matrix over the octonions is `λ₀ x₀ + λ₁ x₁ + λ₂ x₂` with real `λᵢ` and three points `xᵢ` of `𝕆P²`
that exclude one another.  A point where `⟨X, ·⟩` is largest is carried to `(1, 0, 0)` by a symmetry; there the
entries beside the corner vanish, and the rest is a matrix with two rows, which is treated by hand.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

universe u

namespace ChainLaw

theorem continuous_mat (i j : Fin 3) : Continuous fun X : HO => X.mat i j := by
  have : Continuous fun X : HOs => (X.1 : M3) (i, j) := (PiLp.continuous_apply 2 _ (i, j)).comp continuous_subtype_val
  exact this

theorem continuous_mul_mat {f g : HO → Oct} (hf : Continuous f) (hg : Continuous g) : Continuous fun X => Oct.num.mul (f X) (g X) :=
  Continuous.comp (g := fun p : Oct × Oct => Oct.num.mul p.1 p.2) (f := fun X => (f X, g X)) OP2.continuous_mul (hf.prodMk hg)

theorem continuous_square (i j : Fin 3) : Continuous fun X : HO => ∑ k, Oct.num.mul (X.mat i k) (X.mat k j) :=
  continuous_finsetSum _ fun k _ => continuous_mul_mat (continuous_mat i k) (continuous_mat k j)

theorem continuous_dg (i : Fin 3) : Continuous fun X : HO => X.dg i := (continuous_mat i i).inner continuous_const

theorem isClosed_idem : IsClosed {X : HO | ∀ i j, ∑ k, Oct.num.mul (X.mat i k) (X.mat k j) = X.mat i j} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (continuous_square i j) (continuous_mat i j)

/-- the points are the idempotents of trace one -/
theorem range_pts : (Set.range fun x : OPt => EO x.1) =
    {X : HO | ∀ i j, ∑ k, Oct.num.mul (X.mat i k) (X.mat k j) = X.mat i j} ∩ {X : HO | X.dg 0 + X.dg 1 + X.dg 2 = 1} := by
  ext X
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun i j => ?_, ?_⟩
    · have := congrFun (congrFun x.1.idem i) j
      rw [octData.jordan_self] at this; exact this
    · have := (JIdem.isAtom_iff_tr x.1).1 x.2
      rw [x.1.tr_eq] at this; exact this
  · rintro ⟨h1, h2⟩
    let P : JIdem octData := ⟨⟨X.mat, fun i j => by
      have e : octData.g j / octData.g i = 1 := by show (1 : ℝ) / 1 = 1; norm_num
      rw [e, one_smul]; exact X.herm i j⟩, by funext i j; rw [octData.jordan_self]; exact h1 i j⟩
    have hP : IsAtom P := (JIdem.isAtom_iff_tr P).2 (by rw [P.tr_eq]; exact h2)
    exact ⟨⟨P, hP⟩, HO.ext fun i j => rfl⟩

/-- **the points are a compact set** -/
theorem isCompact_pts : IsCompact (Set.range fun x : OPt => EO x.1) := by
  have cl : IsClosed (Set.range fun x : OPt => EO x.1) := by
    rw [range_pts]
    exact isClosed_idem.inter (isClosed_eq (((continuous_dg 0).add (continuous_dg 1)).add (continuous_dg 2)) continuous_const)
  have : ProperSpace HO := FiniteDimensional.proper ℝ HO
  refine (isCompact_closedBall (0 : HO) 1).of_isClosed_subset cl ?_
  rintro _ ⟨x, rfl⟩
  rw [mem_closedBall_zero_iff]
  have := EO_self x
  rw [real_inner_self_eq_norm_sq] at this
  nlinarith [norm_nonneg (EO x.1)]

/-! ### Symmetries -/

/-- **a map of the points that keeps the transition probability extends to an isometry of the space** -/
theorem exists_isometry {φ : OPt → OPt} (h : ∀ x y, ⟪EO (φ x).1, EO (φ y).1⟫_ℝ = ⟪EO x.1, EO y.1⟫_ℝ) :
    ∃ Φ : HO ≃ₗᵢ[ℝ] HO, ∀ x, Φ (EO x.1) = EO (φ x).1 := by
  let l : (OPt →₀ ℝ) →ₗ[ℝ] HO := Finsupp.linearCombination ℝ fun x : OPt => EO x.1
  let m : (OPt →₀ ℝ) →ₗ[ℝ] HO := Finsupp.linearCombination ℝ fun x : OPt => EO (φ x).1
  have sur : Function.Surjective l := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]; exact span_pts
  have norm : ∀ c, ‖m c‖ = ‖l c‖ := by
    intro c
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    show ⟪Finsupp.linearCombination ℝ _ c, Finsupp.linearCombination ℝ _ c⟫_ℝ = ⟪Finsupp.linearCombination ℝ _ c, Finsupp.linearCombination ℝ _ c⟫_ℝ
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    unfold Finsupp.sum
    simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, h]
  have ker : LinearMap.ker l ≤ LinearMap.ker m := fun c hc => by
    have hc : l c = 0 := hc
    have := norm c
    rw [hc, norm_zero, norm_eq_zero] at this; exact this
  let Φ₀ : HO →ₗ[ℝ] HO := (LinearMap.ker l).liftQ m ker ∘ₗ (l.quotKerEquivOfSurjective sur).symm.toLinearMap
  have val : ∀ c, Φ₀ (l c) = m c := fun c => by
    show (LinearMap.ker l).liftQ m ker ((l.quotKerEquivOfSurjective sur).symm (l c)) = m c
    have : (l.quotKerEquivOfSurjective sur).symm (l c) = Submodule.Quotient.mk c := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    rw [this]; exact Submodule.liftQ_apply _ _ _
  let Φ₁ : HO →ₗᵢ[ℝ] HO := ⟨Φ₀, fun v => by obtain ⟨c, rfl⟩ := sur v; rw [val, norm]⟩
  refine ⟨Φ₁.toLinearIsometryEquiv rfl, fun x => ?_⟩
  show Φ₀ (EO x.1) = _
  have e1 : EO x.1 = l (Finsupp.single x 1) := by show _ = Finsupp.linearCombination ℝ _ _; rw [Finsupp.linearCombination_single, one_smul]
  have e2 : EO (φ x).1 = m (Finsupp.single x 1) := by show _ = Finsupp.linearCombination ℝ _ _; rw [Finsupp.linearCombination_single, one_smul]
  rw [e1, val, ← e2]

/-- a point as a point of `𝕆P²` in the entries -/
def toO2 (x : OPt) : OP2 where
  x := x.1.x
  herm i j := by rw [← Oct.num_conj]; exact oct_herm x.1.toJMat j i
  idem i j := by
    have := congrFun (congrFun x.1.idem i) j
    rw [octData.jordan_self] at this; exact this
  trace := by
    have h := (JIdem.isAtom_iff_tr x.1).1 x.2
    rw [x.1.tr_eq] at h
    rw [Fin.sum_univ_three, x.1.diag, x.1.diag, x.1.diag, ← add_smul, ← add_smul, h, one_smul]; rfl

/-- and back -/
def ofO2 (X : OP2) : OPt :=
  ⟨⟨⟨X.x, fun i j => by
      have e : octData.g j / octData.g i = 1 := by show (1 : ℝ) / 1 = 1; norm_num
      rw [e, one_smul, X.herm i j]
      show _ = Oct.num.conj (Oct.conj (X.x i j))
      rw [← Oct.num_conj, Oct.num.conj_conj]⟩, by funext i j; rw [octData.jordan_self]; exact X.idem i j⟩,
    (JIdem.isAtom_iff_tr _).2 (by
      show octData.B (∑ i, X.x i i) octData.one = 1
      rw [X.trace]; exact octData.one_one)⟩

theorem toO2_ofO2 (X : OP2) : toO2 (ofO2 X) = X := rfl
theorem ofO2_toO2 (x : OPt) : ofO2 (toO2 x) = x := rfl

theorem inner_toO2 (x y : OPt) : ⟪EO x.1, EO y.1⟫_ℝ = (toO2 x).p (toO2 y) := by rw [HO.inner_eq]; rfl

/-- the point `(1, 0, 0)` of the frame -/
def e0 : OPt := pt (.aff 0 0)
def e2 : OPt := pt .tip

/-- **The plane is homogeneous**: some symmetry carries a point to `(1, 0, 0)`. -/
theorem exists_symmetry (z : OPt) : ∃ φ ψ : OPt → OPt, (∀ x y, ⟪EO (φ x).1, EO (φ y).1⟫_ℝ = ⟪EO x.1, EO y.1⟫_ℝ) ∧ (∀ x, φ (ψ x) = x) ∧ (∀ x, ψ (φ x) = x) ∧ φ z = e0 := by
  let e : OPt ≃ OP2 := ⟨toO2, ofO2, ofO2_toO2, toO2_ofO2⟩
  let f : Pt ≃ OPt := Pt.equivOP2.trans e.symm
  have fp : ∀ x y, ⟪EO (f x).1, EO (f y).1⟫_ℝ = x.p y := fun x y => by
    rw [inner_toO2]; exact Pt.toOP2_p x y
  obtain ⟨φ, ψ, S, hz⟩ := Pt.homogeneous (f.symm z)
  have pp : ∀ x y, ⟪EO (f (φ (f.symm x))).1, EO (f (φ (f.symm y))).1⟫_ℝ = ⟪EO x.1, EO y.1⟫_ℝ := fun x y => by
    rw [fp, S.1, ← fp, f.apply_symm_apply, f.apply_symm_apply]
  have right : ∀ x, f (φ (f.symm (f (ψ (f.symm x))))) = x := fun x => by rw [f.symm_apply_apply, S.2.2, f.apply_symm_apply]
  refine ⟨fun x => f (φ (f.symm x)), fun x => f (ψ (f.symm x)), pp, right, fun x => ?_, ?_⟩
  · -- the map is injective
    refine EO_pt_inj ?_
    have h1 := pp (f (ψ (f.symm (f (φ (f.symm x)))))) x
    rw [right, EO_self] at h1
    have h2 := (OL_transition.one_iff (f (ψ (f.symm (f (φ (f.symm x)))))) x.1).1 h1.symm
    exact congrArg (fun y : OPt => EO y.1) (point_le h2)
  · beta_reduce
    rw [hz]
    refine point_le ((OL_transition.one_iff _ _).1 ?_)
    have : e0 = f Pt.o := by
      refine (point_le ((OL_transition.one_iff (f Pt.o) e0.1).1 ?_)).symm
      show ⟪EO (f Pt.o).1, EO (pt (.aff 0 0)).1⟫_ℝ = 1
      rw [inner_aff, norm_zero, inner_zero_right, inner_zero_right, map_zero, LinearMap.zero_apply, inner_zero_right]
      have : (EO (f Pt.o).1).dg 0 = 1 := by
        show ⟪(1 : ℝ) • Oct.num.one, Oct.num.one⟫_ℝ = 1
        rw [one_smul, Oct.num.one_one]
      rw [this]; norm_num
    rw [this, fp]; exact Pt.p_self _

/-! ### Frames -/

theorem OL_feet : OL.Feet := OL_plane.feet

/-- three points that exclude one another add up to one -/
theorem frame_sum {x y z : OPt} (xy : x.1 ≤ OL.perp y.1) (xz : x.1 ≤ OL.perp z.1) (yz : y.1 ≤ OL.perp z.1) : EO x.1 + EO y.1 + EO z.1 = EO ⊤ := by
  refine HO.ext_pt fun u => ?_
  have h1 := OL_transition.sup OL_feet u xy
  have e : x.1 ⊔ y.1 = OL.perp z.1 := by
    have ne : x ≠ y := OL_plane.points.ne_of_orth xy
    have : z = OL_plane.points.pole x y := OL_plane.points.unique ne (OL_plane.points.symm xz) (OL_plane.points.symm yz)
    rw [this, OL_plane.points_pole ne, OL.invol]
  have h2 := OL_transition.add u z.1
  have h3 : ⟪EO u.1, EO (⊤ : JIdem octData)⟫_ℝ = 1 := (OL_transition.one_iff u ⊤).2 le_top
  beta_reduce at h1 h2
  rw [e] at h1
  rw [inner_add_left, inner_add_left, real_inner_comm (EO u.1), real_inner_comm (EO u.1), real_inner_comm (EO u.1), real_inner_comm (EO u.1), h3]
  linarith

theorem orth_pt {x y : JPt Oct} (h : octData.E x y = 0) : (pt x).1 ≤ OL.perp (pt y).1 := by
  show octData.jordan (octData.mat x) (octData.id3 - octData.mat y) = octData.mat x
  rw [octData.jordan_sub, octData.jordan_id, octData.jordan_orth h, sub_zero]

/-- a linear form that is bounded by a square is zero -/
theorem zero_of_square {A B : ℝ} (h : ∀ t : ℝ, 2 * t * A ≤ t ^ 2 * B) : A = 0 := by
  by_contra k
  have h1 := h (A / (|B| + 1))
  have b := abs_nonneg B
  have b1 := le_abs_self B
  have p : 0 < |B| + 1 := by linarith
  have a2 : 0 < A ^ 2 := by positivity
  have e1 : 2 * (A / (|B| + 1)) * A = 2 * (A ^ 2 / (|B| + 1)) := by ring
  have e2 : (A / (|B| + 1)) ^ 2 * B = A ^ 2 / (|B| + 1) * (B / (|B| + 1)) := by ring
  rw [e1, e2] at h1
  have q : 0 < A ^ 2 / (|B| + 1) := by positivity
  have l : B / (|B| + 1) ≤ 1 := by rw [div_le_one p]; linarith
  nlinarith

/-- a matrix that is largest at `(1, 0, 0)` has no entries beside the corner -/
theorem corner {X : HO} (h : ∀ y : OPt, ⟪X, EO y.1⟫_ℝ ≤ ⟪X, EO e0.1⟫_ℝ) : X.mat 1 0 = 0 ∧ X.mat 2 0 = 0 := by
  have h0 : ⟪X, EO e0.1⟫_ℝ = X.dg 0 := by
    show ⟪X, EO (pt (.aff 0 0)).1⟫_ℝ = _
    rw [inner_aff, norm_zero, inner_zero_right, inner_zero_right, map_zero, LinearMap.zero_apply, inner_zero_right]; norm_num
  rw [h0] at h
  constructor
  · refine (inner_self_eq_zero (𝕜 := ℝ)).1 (zero_of_square (B := ‖X.mat 1 0‖ ^ 2 * (X.dg 0 - X.dg 1)) fun t => ?_)
    have := h (pt (.aff (t • X.mat 1 0) 0))
    rw [inner_aff, map_zero, LinearMap.zero_apply, inner_zero_right, inner_zero_right, real_inner_smul_right, norm_zero, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, inv_mul_le_iff₀ (by positivity)] at this
    nlinarith
  · refine (inner_self_eq_zero (𝕜 := ℝ)).1 (zero_of_square (B := ‖X.mat 2 0‖ ^ 2 * (X.dg 0 - X.dg 2)) fun t => ?_)
    have := h (pt (.aff 0 (t • X.mat 2 0)))
    have c0 : Oct.num.conj (0 : Oct) = 0 := by
      have := Oct.num.conj_smul 0 (0 : Oct)
      rwa [zero_smul, zero_smul] at this
    rw [inner_aff, c0, map_zero, inner_zero_right, inner_zero_right, real_inner_smul_right, norm_zero, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs, inv_mul_le_iff₀ (by positivity)] at this
    nlinarith

/-! ### Entries -/

theorem HO.ext6 {X Y : HO} (h0 : X.dg 0 = Y.dg 0) (h1 : X.dg 1 = Y.dg 1) (h2 : X.dg 2 = Y.dg 2) (h3 : X.mat 1 0 = Y.mat 1 0)
    (h4 : X.mat 2 0 = Y.mat 2 0) (h5 : X.mat 2 1 = Y.mat 2 1) : X = Y := by
  refine HO.ext fun i j => ?_
  fin_cases i <;> fin_cases j
  · show X.mat 0 0 = Y.mat 0 0; rw [X.dg_eq, Y.dg_eq, h0]
  · show X.mat 0 1 = Y.mat 0 1; rw [X.herm, Y.herm, h3]
  · show X.mat 0 2 = Y.mat 0 2; rw [X.herm, Y.herm, h4]
  · exact h3
  · show X.mat 1 1 = Y.mat 1 1; rw [X.dg_eq, Y.dg_eq, h1]
  · show X.mat 1 2 = Y.mat 1 2; rw [X.herm, Y.herm, h5]
  · exact h4
  · exact h5
  · show X.mat 2 2 = Y.mat 2 2; rw [X.dg_eq, Y.dg_eq, h2]

theorem HO.mat_comb (a b c : ℝ) (X Y Z : HO) (i j : Fin 3) : (a • X + b • Y + c • Z).mat i j = a • X.mat i j + b • Y.mat i j + c • Z.mat i j := rfl

theorem HO.dg_comb (a b c : ℝ) (X Y Z : HO) (i : Fin 3) : (a • X + b • Y + c • Z).dg i = a * X.dg i + b * Y.dg i + c * Z.dg i := by
  unfold HO.dg
  rw [HO.mat_comb, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]

theorem conj_zero' : Oct.num.conj (0 : Oct) = 0 := by
  have := Oct.num.conj_smul 0 (0 : Oct)
  rwa [zero_smul, zero_smul] at this

theorem pt_mat (x : JPt Oct) (i j : Fin 3) : (EO (pt x).1).mat i j = (1 * (octData.q x)⁻¹) • Oct.num.mul (octData.vec x i) (Oct.num.conj (octData.vec x j)) := rfl

theorem entries_e0 : (EO e0.1).dg 0 = 1 ∧ (EO e0.1).dg 1 = 0 ∧ (EO e0.1).dg 2 = 0 ∧ (EO e0.1).mat 1 0 = 0 ∧ (EO e0.1).mat 2 0 = 0 ∧ (EO e0.1).mat 2 1 = 0 := by
  have q : octData.q (.aff 0 0) = 1 := by
    show 1 * (1 : ℝ) ^ 2 + 1 * octData.n (0 : Oct) + 1 * octData.n (0 : Oct) = _
    rw [octData_n, norm_zero]; ring
  have v0 : octData.vec (.aff 0 0) 0 = Oct.num.one := one_smul ℝ _
  have v1 : octData.vec (.aff 0 0) 1 = 0 := rfl
  have v2 : octData.vec (.aff 0 0) 2 = 0 := rfl
  unfold e0 HO.dg
  simp only [pt_mat, q, v0, v1, v2, conj_zero', map_zero, LinearMap.zero_apply, smul_zero, inner_zero_left, Oct.num.conj_one, Oct.num.one_mul, inv_one, one_mul, one_smul,
    Oct.num.one_one, and_self]

theorem entries_mid (b : Oct) : (EO (pt (.mid b)).1).dg 0 = 0 ∧ (EO (pt (.mid b)).1).dg 1 = (1 + ‖b‖ ^ 2)⁻¹ ∧
    (EO (pt (.mid b)).1).dg 2 = ‖b‖ ^ 2 * (1 + ‖b‖ ^ 2)⁻¹ ∧ (EO (pt (.mid b)).1).mat 1 0 = 0 ∧ (EO (pt (.mid b)).1).mat 2 0 = 0 ∧
    (EO (pt (.mid b)).1).mat 2 1 = (1 + ‖b‖ ^ 2)⁻¹ • b := by
  have q : octData.q (.mid b) = 1 + ‖b‖ ^ 2 := by
    show 1 * (0 : ℝ) ^ 2 + 1 * octData.n Oct.num.one + 1 * octData.n b = _
    rw [octData_n, octData_n, Oct.num.norm_one]; ring
  have v0 : octData.vec (.mid b) 0 = 0 := zero_smul ℝ _
  have v1 : octData.vec (.mid b) 1 = Oct.num.one := rfl
  have v2 : octData.vec (.mid b) 2 = b := rfl
  have n : Oct.num.mul b (Oct.num.conj b) = ‖b‖ ^ 2 • Oct.num.one := OP2.num_sq b
  unfold HO.dg
  simp only [pt_mat, q, v0, v1, v2, conj_zero', map_zero, LinearMap.zero_apply, smul_zero, inner_zero_left, Oct.num.conj_one, Oct.num.one_mul, Oct.num.mul_one, one_mul, n,
    real_inner_smul_left, Oct.num.one_one, mul_one, true_and, and_true]
  ring

theorem entries_tip : (EO (pt .tip).1).dg 0 = 0 ∧ (EO (pt .tip).1).dg 1 = 0 ∧ (EO (pt .tip).1).dg 2 = 1 ∧ (EO (pt .tip).1).mat 1 0 = 0 ∧
    (EO (pt .tip).1).mat 2 0 = 0 ∧ (EO (pt .tip).1).mat 2 1 = 0 := by
  have q : octData.q (.tip : JPt Oct) = 1 := by
    show 1 * (0 : ℝ) ^ 2 + 1 * octData.n (0 : Oct) + 1 * octData.n Oct.num.one = _
    rw [octData_n, octData_n, Oct.num.norm_one, norm_zero]; ring
  have v0 : octData.vec (.tip : JPt Oct) 0 = 0 := zero_smul ℝ _
  have v1 : octData.vec (.tip : JPt Oct) 1 = 0 := rfl
  have v2 : octData.vec (.tip : JPt Oct) 2 = Oct.num.one := rfl
  unfold HO.dg
  simp only [pt_mat, q, v0, v1, v2, conj_zero', map_zero, LinearMap.zero_apply, smul_zero, inner_zero_left, Oct.num.conj_one, Oct.num.one_mul, inv_one, one_mul, one_smul,
    Oct.num.one_one, and_self]

/-- the spectral theorem for a matrix without entries beside the corner -/
theorem spectral_corner {X : HO} (h1 : X.mat 1 0 = 0) (h2 : X.mat 2 0 = 0) : ∃ (y z : OPt) (a b c : ℝ), e0.1 ≤ OL.perp y.1 ∧ e0.1 ≤ OL.perp z.1 ∧
    y.1 ≤ OL.perp z.1 ∧ X = a • EO e0.1 + b • EO y.1 + c • EO z.1 := by
  have orth0 : ∀ b : Oct, e0.1 ≤ OL.perp (pt (.mid b)).1 := fun b => orth_pt (by
    unfold JData.E JData.E0; simp [JData.r, JData.a, JData.b, CompAlg.n_zero, CompAlg.zero_B, CompAlg.zero_mul])
  have orth0' : e0.1 ≤ OL.perp (pt .tip).1 := orth_pt (by
    unfold JData.E JData.E0; simp [JData.r, JData.a, JData.b, CompAlg.n_zero, CompAlg.zero_B, CompAlg.zero_mul])
  by_cases w0 : X.mat 2 1 = 0
  · refine ⟨pt (.mid 0), pt .tip, X.dg 0, X.dg 1, X.dg 2, orth0 0, orth0', orth_pt (by
      unfold JData.E JData.E0; simp [JData.r, JData.a, JData.b, CompAlg.n_zero, CompAlg.zero_B, CompAlg.zero_mul, CompAlg.conj_zero, CompAlg.mul_zero]), ?_⟩
    obtain ⟨a0, a1, a2, a3, a4, a5⟩ := entries_e0
    obtain ⟨b0, b1, b2, b3, b4, b5⟩ := entries_mid 0
    obtain ⟨c0, c1, c2, c3, c4, c5⟩ := entries_tip
    refine HO.ext6 ?_ ?_ ?_ ?_ ?_ ?_
    · rw [HO.dg_comb, a0, b0, c0]; ring
    · rw [HO.dg_comb, a1, b1, c1, norm_zero]; norm_num
    · rw [HO.dg_comb, a2, b2, c2, norm_zero]; norm_num
    · rw [HO.mat_comb, a3, b3, c3, h1]; simp
    · rw [HO.mat_comb, a4, b4, c4, h2]; simp
    · rw [HO.mat_comb, a5, b5, c5, w0]; simp
  · set r := ‖X.mat 2 1‖ with hr
    have r0 : 0 < r := norm_pos_iff.2 w0
    obtain ⟨u, nu, wu⟩ : ∃ u : Oct, ‖u‖ = 1 ∧ X.mat 2 1 = r • u :=
      ⟨r⁻¹ • X.mat 2 1, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ r0.ne'], by rw [smul_smul, mul_inv_cancel₀ r0.ne', one_smul]⟩
    set D := X.dg 1 - X.dg 2 with hD
    -- the slope of an eigenvector
    obtain ⟨τ, t0, ht⟩ : ∃ τ : ℝ, τ ≠ 0 ∧ r * τ ^ 2 + D * τ - r = 0 := by
      obtain ⟨R, hR⟩ : ∃ R : ℝ, R ^ 2 = D ^ 2 + 4 * r ^ 2 := ⟨√(D ^ 2 + 4 * r ^ 2), Real.sq_sqrt (by positivity)⟩
      have e : r * ((-D + R) / (2 * r)) ^ 2 + D * ((-D + R) / (2 * r)) - r = 0 := by
        field_simp
        linear_combination hR
      refine ⟨_, fun k => ?_, e⟩
      rw [k] at e; linarith
    have nt : ‖τ • u‖ ^ 2 = τ ^ 2 := by rw [norm_smul, nu, mul_one, Real.norm_eq_abs, sq_abs]
    have nt' : ‖(-τ⁻¹) • u‖ ^ 2 = (τ⁻¹) ^ 2 := by rw [norm_smul, nu, mul_one, Real.norm_eq_abs, sq_abs, neg_sq]
    refine ⟨pt (.mid (τ • u)), pt (.mid ((-τ⁻¹) • u)), X.dg 0, X.dg 1 + r * τ, X.dg 1 - r / τ, orth0 _, orth0 _, orth_pt ?_, ?_⟩
    · -- the two exclude one another
      have : octData.E (.mid (τ • u)) (.mid ((-τ⁻¹) • u)) = 1 + τ ^ 2 * (τ⁻¹) ^ 2 + 2 * ⟪τ • u, (-τ⁻¹) • u⟫_ℝ := by
        show (1 * (0 : ℝ) * 0) ^ 2 + 1 ^ 2 * (octData.n Oct.num.one * octData.n Oct.num.one) + 1 ^ 2 * (octData.n (τ • u) * octData.n ((-τ⁻¹) • u)) +
          2 * (1 * 1 * ((0 : ℝ) * 0) * _) + 2 * (1 * 1 * ((0 : ℝ) * 0) * _) +
          2 * (1 * 1 * ⟪Oct.num.mul Oct.num.one (Oct.num.conj (τ • u)), Oct.num.mul Oct.num.one (Oct.num.conj ((-τ⁻¹) • u))⟫_ℝ) = _
        rw [octData_n, octData_n, octData_n, nt, nt', Oct.num.norm_one, Oct.num.one_mul, Oct.num.one_mul, Oct.num.conj_inner, Oct.num.conj_conj]; ring
      rw [this, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, nu]
      field_simp; ring
    · obtain ⟨a0, a1, a2, a3, a4, a5⟩ := entries_e0
      obtain ⟨b0, b1, b2, b3, b4, b5⟩ := entries_mid (τ • u)
      obtain ⟨c0, c1, c2, c3, c4, c5⟩ := entries_mid ((-τ⁻¹) • u)
      rw [nt] at b1 b2 b5
      rw [nt'] at c1 c2 c5
      have p1 : (1 + τ ^ 2) ≠ 0 := by positivity
      have p2 : (1 + (τ⁻¹) ^ 2) ≠ 0 := by positivity
      have q2 : (1 + (τ⁻¹) ^ 2)⁻¹ = τ ^ 2 * (1 + τ ^ 2)⁻¹ := by field_simp; ring
      refine HO.ext6 ?_ ?_ ?_ ?_ ?_ ?_
      · rw [HO.dg_comb, a0, b0, c0]; ring
      · rw [HO.dg_comb, a1, b1, c1, q2]; field_simp; ring
      · rw [HO.dg_comb, a2, b2, c2, q2]
        have : X.dg 2 = X.dg 1 - D := by rw [hD]; ring
        rw [this]
        field_simp
        linear_combination (-(τ ^ 2 + 1)) * ht
      · rw [HO.mat_comb, a3, b3, c3, h1]; simp
      · rw [HO.mat_comb, a4, b4, c4, h2]; simp
      · rw [HO.mat_comb, a5, b5, c5, wu, q2, smul_zero, zero_add, smul_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1
        field_simp; ring

/-- **The spectral theorem**: every matrix is a real combination of three points that exclude one another. -/
theorem spectral (X : HO) : ∃ (x y z : OPt) (a b c : ℝ), x.1 ≤ OL.perp y.1 ∧ x.1 ≤ OL.perp z.1 ∧ y.1 ≤ OL.perp z.1 ∧
    X = a • EO x.1 + b • EO y.1 + c • EO z.1 := by
  have ne : (Set.range fun x : OPt => EO x.1).Nonempty := ⟨_, e0, rfl⟩
  obtain ⟨_, ⟨m, rfl⟩, hm⟩ := isCompact_pts.exists_isMaxOn ne (f := fun Y => ⟪X, Y⟫_ℝ) (continuous_const.inner continuous_id).continuousOn
  have hm : ∀ y : OPt, ⟪X, EO y.1⟫_ℝ ≤ ⟪X, EO m.1⟫_ℝ := fun y => hm ⟨y, rfl⟩
  obtain ⟨φ, ψ, pp, φψ, ψφ, φm⟩ := exists_symmetry m
  obtain ⟨Φ, hΦ⟩ := exists_isometry pp
  have mx : ∀ y : OPt, ⟪Φ X, EO y.1⟫_ℝ ≤ ⟪Φ X, EO e0.1⟫_ℝ := fun y => by
    rw [← φψ y, ← hΦ, Φ.inner_map_map, ← φm, ← hΦ, Φ.inner_map_map]; exact hm _
  obtain ⟨h1, h2⟩ := corner mx
  obtain ⟨y, z, a, b, c, o1, o2, o3, e⟩ := spectral_corner h1 h2
  have back : ∀ x : OPt, Φ.symm (EO x.1) = EO (ψ x).1 := fun x => by rw [LinearIsometryEquiv.symm_apply_eq, hΦ, φψ]
  have orth : ∀ {x y : OPt}, x.1 ≤ OL.perp y.1 → (ψ x).1 ≤ OL.perp (ψ y).1 := fun {x y} h => by
    refine (OL_transition.zero_iff _ _).1 ?_
    rw [← pp, φψ, φψ]; exact (OL_transition.zero_iff x y.1).2 h
  refine ⟨ψ e0, ψ y, ψ z, a, b, c, orth o1, orth o2, orth o3, ?_⟩
  have : X = Φ.symm (Φ X) := (Φ.symm_apply_apply X).symm
  rw [this, e, map_add, map_add, map_smul, map_smul, map_smul, back, back, back]

end ChainLaw
