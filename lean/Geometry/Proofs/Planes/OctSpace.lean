import Geometry.Proofs.Planes.Frame
import Geometry.Proofs.Planes.JTransition
import Shared.Grade.Split

/-!
# The Euclidean space `H₃(𝕆)` and its spectral theorem

The Hermitian 3×3 matrices over the octonions with the trace form.  The points of `𝕆P²` are the idempotents of
trace one; they span the space, a symmetry of the plane extends to an isometry of the space, and every matrix is
a real combination of three points that exclude one another.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

universe u

namespace ChainLaw

/-- additivity on orthogonal elements, for every transition probability on an orthomodular lattice with Sasaki
    projections of points -/
theorem Ortho.IsTransition.sup {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (F : O.Feet) {p : Point L → L → ℝ} (hp : O.IsTransition p)
    (x : Point L) {P Q : L} (h : P ≤ O.perp Q) : p x (P ⊔ Q) = p x P + p x Q := by
  have hQ : Q ≤ O.perp P := by have := O.anti h; rwa [O.invol] at this
  -- begin with a point below the join
  have key : ∀ y : Point L, y.1 ≤ P ⊔ Q → p y P + p y Q = 1 := by
    intro y hy
    by_cases k : y.1 ≤ O.perp (O.perp P)
    · have k' : y.1 ≤ P := by rwa [O.invol] at k
      rw [(hp.one_iff y P).2 k', (hp.zero_iff y Q).2 (k'.trans h), add_zero]
    · let z : Point L := ⟨_, F.atom y (O.perp P) k⟩
      have zQ : z.1 ≤ Q := by
        show (y.1 ⊔ O.perp (O.perp P)) ⊓ O.perp P ≤ Q
        rw [O.invol, ← F.mod P Q hQ]
        exact inf_le_inf_right _ (sup_le hy le_sup_left)
      have := hp.chain y (O.perp P) Q hQ k z rfl
      rw [(hp.one_iff z Q).2 zQ, mul_one] at this
      rw [this]; exact hp.add y P
  by_cases k : x.1 ≤ O.perp (P ⊔ Q)
  · rw [(hp.zero_iff x _).2 k, (hp.zero_iff x P).2 (k.trans (O.anti le_sup_left)), (hp.zero_iff x Q).2 (k.trans (O.anti le_sup_right)), add_zero]
  · let y : Point L := ⟨_, F.atom x _ k⟩
    have h1 := hp.chain x (P ⊔ Q) P le_sup_left k y rfl
    have h2 := hp.chain x (P ⊔ Q) Q le_sup_right k y rfl
    rw [h1, h2, ← mul_add, key y inf_le_right, mul_one]

/-! ### The space -/

/-- the 3×3 matrices over the octonions, as a Euclidean space -/
abbrev M3 : Type := PiLp 2 fun _ : Fin 3 × Fin 3 => Oct

instance : FiniteDimensional ℝ Oct := Module.Finite.equiv (WithLp.linearEquiv 2 ℝ (Quaternion ℝ × Quaternion ℝ)).symm

/-- the Hermitian matrices as a subspace -/
def HOs : Submodule ℝ M3 where
  carrier := {X | ∀ i j, X (i, j) = Oct.num.conj (X (j, i))}
  add_mem' {X Y} hX hY i j := by
    show X (i, j) + Y (i, j) = Oct.num.conj (X (j, i) + Y (j, i))
    rw [Oct.num.conj_add, ← hX i j, ← hY i j]
  zero_mem' i j := by
    show (0 : Oct) = Oct.num.conj 0
    have := Oct.num.conj_smul 0 (0 : Oct)
    rw [zero_smul, zero_smul] at this; exact this.symm
  smul_mem' r X hX i j := by
    show r • X (i, j) = Oct.num.conj (r • X (j, i))
    rw [Oct.num.conj_smul, ← hX i j]

/-- **`H₃(𝕆)`**: the Hermitian matrices, with the inner product `∑ ⟨xᵢⱼ, yᵢⱼ⟩ = tr(X ∘ Y)` -/
def HO : Type := HOs

instance : NormedAddCommGroup HO := inferInstanceAs (NormedAddCommGroup HOs)
instance : InnerProductSpace ℝ HO := inferInstanceAs (InnerProductSpace ℝ HOs)
instance : FiniteDimensional ℝ HO := inferInstanceAs (FiniteDimensional ℝ HOs)

namespace HO

/-- the matrix -/
def mat (X : HO) (i j : Fin 3) : Oct := X.1 (i, j)

theorem herm (X : HO) (i j : Fin 3) : X.mat i j = Oct.num.conj (X.mat j i) := X.2 i j

theorem ext {X Y : HO} (h : ∀ i j, X.mat i j = Y.mat i j) : X = Y := by
  refine Subtype.ext ?_
  ext ⟨i, j⟩ : 1
  exact h i j

/-- a Hermitian matrix as an element of the space -/
def of (x : Fin 3 → Fin 3 → Oct) (h : ∀ i j, x i j = Oct.num.conj (x j i)) : HO := ⟨WithLp.toLp 2 fun p => x p.1 p.2, h⟩

theorem of_mat (x : Fin 3 → Fin 3 → Oct) (h : ∀ i j, x i j = Oct.num.conj (x j i)) (i j : Fin 3) : (of x h).mat i j = x i j := rfl

theorem inner_eq (X Y : HO) : ⟪X, Y⟫_ℝ = ∑ i, ∑ j, ⟪X.mat i j, Y.mat i j⟫_ℝ := by
  show ⟪X.1, Y.1⟫_ℝ = _
  rw [PiLp.inner_apply, Fintype.sum_prod_type]; rfl

theorem add_mat (X Y : HO) (i j : Fin 3) : (X + Y).mat i j = X.mat i j + Y.mat i j := rfl
theorem smul_mat (r : ℝ) (X : HO) (i j : Fin 3) : (r • X).mat i j = r • X.mat i j := rfl
theorem sub_mat (X Y : HO) (i j : Fin 3) : (X - Y).mat i j = X.mat i j - Y.mat i j := rfl
theorem zero_mat (i j : Fin 3) : (0 : HO).mat i j = 0 := rfl

end HO

/-- an element of `H₃(C, Γ)` for the octonions and `Γ = 1` is Hermitian -/
theorem oct_herm (X : JMat octData) (i j : Fin 3) : X.x i j = Oct.num.conj (X.x j i) := by
  have := X.herm i j
  have e : octData.g j / octData.g i = 1 := by show (1 : ℝ) / 1 = 1; norm_num
  rw [e, one_smul] at this; exact this

/-- **an idempotent as a vector** -/
def EO (P : JIdem octData) : HO := HO.of P.x (oct_herm P.toJMat)

theorem EO_mat (P : JIdem octData) (i j : Fin 3) : (EO P).mat i j = P.x i j := rfl

/-- **the inner product is the trace form** -/
theorem EO_inner (P R : JIdem octData) : ⟪EO P, EO R⟫_ℝ = octData.tr (octData.jordan P.x R.x) := by
  rw [HO.inner_eq, JData.tr_jordan]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  show ⟪P.x i k, R.x i k⟫_ℝ = octData.B (octData.mul (P.x i k) (R.x k i)) octData.one
  rw [octData.adj_right, octData.one_mul]
  show _ = ⟪P.x i k, Oct.num.conj (R.x k i)⟫_ℝ
  rw [← oct_herm R.toJMat i k]

/-- the points of the octonion plane -/
abbrev OPt : Type := Point (JIdem octData)

/-- the point with given coordinates -/
def pt : JPt Oct ≃ OPt := JIdem.ptEquiv octData

theorem pt_val (x : JPt Oct) : (pt x).1.x = octData.mat x := rfl

/-- the lattice -/
def OL : Ortho (JIdem octData) := JIdem.ortho octData

theorem OL_plane : OL.IsPlane := JIdem.isPlane octData

theorem id_admissible : octData.Admissible (RingHom.id ℝ) :=
  ⟨fun c hc => by
    show 0 < octData.n c
    rw [octData_n]; have := norm_pos_iff.2 hc; positivity, Or.inl fun _ => one_pos⟩

/-- **`⟨E x, E P⟩ = tr(x ∘ P)` is a transition probability** -/
theorem OL_transition : OL.IsTransition fun x P => ⟪EO x.1, EO P⟫_ℝ := by
  have h := (id_admissible.restricts octData).1
  have : (fun (x : OPt) (P : JIdem octData) => ⟪EO x.1, EO P⟫_ℝ) = octData.pPhi (RingHom.id ℝ) := by
    funext x P; exact EO_inner x.1 P
  rw [this]; exact h

theorem EO_self (x : OPt) : ⟪EO x.1, EO x.1⟫_ℝ = 1 := (OL_transition.one_iff x x.1).2 le_rfl

theorem EO_pt_inj {x y : OPt} (h : EO x.1 = EO y.1) : x = y := by
  refine point_le ((OL_transition.one_iff x y.1).1 ?_)
  rw [h, EO_self]

/-- the inner product with a point, in coordinates -/
theorem inner_pt (X : HO) (x : JPt Oct) : ⟪X, EO (pt x).1⟫_ℝ =
    (octData.q x)⁻¹ * ∑ i, ∑ j, ⟪X.mat i j, Oct.num.mul (octData.vec x i) (Oct.num.conj (octData.vec x j))⟫_ℝ := by
  rw [HO.inner_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show ⟪X.mat i j, (1 * (octData.q x)⁻¹) • _⟫_ℝ = _
  rw [one_mul, real_inner_smul_right]; rfl

theorem conj_sm (r : ℝ) : Oct.num.conj (r • Oct.num.one) = r • Oct.num.one := by rw [Oct.num.conj_smul, Oct.num.conj_one]
theorem mul_sm (r : ℝ) (a : Oct) : Oct.num.mul a (r • Oct.num.one) = r • a := by rw [map_smul, Oct.num.mul_one]
theorem sm_mul (r : ℝ) (a : Oct) : Oct.num.mul (r • Oct.num.one) a = r • a := by rw [map_smul, LinearMap.smul_apply, Oct.num.one_mul]

/-- the real diagonal entries -/
def HO.dg (X : HO) (i : Fin 3) : ℝ := ⟪X.mat i i, Oct.num.one⟫_ℝ

theorem HO.dg_eq (X : HO) (i : Fin 3) : X.mat i i = X.dg i • Oct.num.one := by
  have h := X.herm i i
  have := octData.conj_fix (x := X.mat i i) h.symm
  exact this

/-- a point `(r, a, b)` with `r` a scalar: the inner product in terms of the entries -/
theorem inner_aff (X : HO) (a b : Oct) : ⟪X, EO (pt (.aff a b)).1⟫_ℝ = (1 + ‖a‖ ^ 2 + ‖b‖ ^ 2)⁻¹ *
    (X.dg 0 + X.dg 1 * ‖a‖ ^ 2 + X.dg 2 * ‖b‖ ^ 2 + 2 * ⟪X.mat 1 0, a⟫_ℝ + 2 * ⟪X.mat 2 0, b⟫_ℝ + 2 * ⟪X.mat 2 1, Oct.num.mul b (Oct.num.conj a)⟫_ℝ) := by
  rw [inner_pt]
  have q : octData.q (.aff a b) = 1 + ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
    show 1 * (1 : ℝ) ^ 2 + 1 * octData.n a + 1 * octData.n b = _
    rw [octData_n, octData_n]; ring
  have v0 : octData.vec (.aff a b) 0 = Oct.num.one := one_smul ℝ _
  have v1 : octData.vec (.aff a b) 1 = a := rfl
  have v2 : octData.vec (.aff a b) 2 = b := rfl
  have cc : ∀ x y : Oct, ⟪Oct.num.conj x, Oct.num.conj y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by rw [Oct.num.conj_inner, Oct.num.conj_conj]
  have n : ∀ x : Oct, Oct.num.mul x (Oct.num.conj x) = ‖x‖ ^ 2 • Oct.num.one := OP2.num_sq
  rw [q]
  congr 1
  simp only [Fin.sum_univ_three, v0, v1, v2, Oct.num.conj_one, Oct.num.one_mul, Oct.num.mul_one, n]
  rw [X.herm 0 1, X.herm 0 2, X.herm 1 2, cc, cc, show Oct.num.mul a (Oct.num.conj b) = Oct.num.conj (Oct.num.mul b (Oct.num.conj a)) by
    rw [Oct.num.conj_mul, Oct.num.conj_conj], cc, real_inner_smul_right, real_inner_smul_right]
  unfold HO.dg; ring

theorem inner_mid (X : HO) (b : Oct) : ⟪X, EO (pt (.mid b)).1⟫_ℝ = (1 + ‖b‖ ^ 2)⁻¹ * (X.dg 1 + X.dg 2 * ‖b‖ ^ 2 + 2 * ⟪X.mat 2 1, b⟫_ℝ) := by
  rw [inner_pt]
  have q : octData.q (.mid b) = 1 + ‖b‖ ^ 2 := by
    show 1 * (0 : ℝ) ^ 2 + 1 * octData.n Oct.num.one + 1 * octData.n b = _
    rw [octData_n, octData_n, Oct.num.norm_one]; ring
  have v0 : octData.vec (.mid b) 0 = 0 := zero_smul ℝ _
  have v1 : octData.vec (.mid b) 1 = Oct.num.one := rfl
  have v2 : octData.vec (.mid b) 2 = b := rfl
  have cc : ∀ x y : Oct, ⟪Oct.num.conj x, Oct.num.conj y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by rw [Oct.num.conj_inner, Oct.num.conj_conj]
  have n : ∀ x : Oct, Oct.num.mul x (Oct.num.conj x) = ‖x‖ ^ 2 • Oct.num.one := OP2.num_sq
  have c0 : Oct.num.conj (0 : Oct) = 0 := by
    have := Oct.num.conj_smul 0 (0 : Oct)
    rwa [zero_smul, zero_smul] at this
  rw [q]
  congr 1
  simp only [Fin.sum_univ_three, v0, v1, v2, c0, map_zero, LinearMap.zero_apply, inner_zero_right, zero_add, add_zero, Oct.num.conj_one, Oct.num.one_mul,
    Oct.num.mul_one, n]
  rw [X.herm 1 2, cc, real_inner_smul_right]
  unfold HO.dg; ring

theorem inner_tip (X : HO) : ⟪X, EO (pt .tip).1⟫_ℝ = X.dg 2 := by
  rw [inner_pt]
  have q : octData.q (.tip : JPt Oct) = 1 := by
    show 1 * (0 : ℝ) ^ 2 + 1 * octData.n (0 : Oct) + 1 * octData.n Oct.num.one = _
    rw [octData_n, octData_n, Oct.num.norm_one, norm_zero]; ring
  have v0 : octData.vec (.tip : JPt Oct) 0 = 0 := zero_smul ℝ _
  have v1 : octData.vec (.tip : JPt Oct) 1 = 0 := rfl
  have v2 : octData.vec (.tip : JPt Oct) 2 = Oct.num.one := rfl
  have c0 : Oct.num.conj (0 : Oct) = 0 := by
    have := Oct.num.conj_smul 0 (0 : Oct)
    rwa [zero_smul, zero_smul] at this
  rw [q, inv_one, one_mul]
  simp only [Fin.sum_univ_three, v0, v1, v2, c0, map_zero, LinearMap.zero_apply, inner_zero_right, zero_add, Oct.num.conj_one, Oct.num.mul_one]
  rfl

/-- **a matrix is determined by its values at the points** -/
theorem HO.eq_zero {X : HO} (h : ∀ x : OPt, ⟪X, EO x.1⟫_ℝ = 0) : X = 0 := by
  have a1 : ∀ a b, X.dg 0 + X.dg 1 * ‖a‖ ^ 2 + X.dg 2 * ‖b‖ ^ 2 + 2 * ⟪X.mat 1 0, a⟫_ℝ + 2 * ⟪X.mat 2 0, b⟫_ℝ + 2 * ⟪X.mat 2 1, Oct.num.mul b (Oct.num.conj a)⟫_ℝ = 0 :=
    fun a b => by
      have := h (pt (.aff a b))
      rw [inner_aff] at this
      exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (by positivity))
  have a2 : ∀ b, X.dg 1 + X.dg 2 * ‖b‖ ^ 2 + 2 * ⟪X.mat 2 1, b⟫_ℝ = 0 := fun b => by
    have := h (pt (.mid b))
    rw [inner_mid] at this
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero (by positivity))
  have d2 : X.dg 2 = 0 := by have := h (pt .tip); rwa [inner_tip] at this
  have d1 : X.dg 1 = 0 := by have := a2 0; rw [norm_zero, inner_zero_right, d2] at this; linarith
  have m21 : X.mat 2 1 = 0 := by
    have := a2 (X.mat 2 1)
    rw [d1, d2] at this
    exact (inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith)
  have d0 : X.dg 0 = 0 := by have := a1 0 0; rw [norm_zero, inner_zero_right, inner_zero_right, m21, inner_zero_left] at this; linarith
  have m10 : X.mat 1 0 = 0 := by
    have := a1 (X.mat 1 0) 0
    rw [d0, d1, d2, m21, inner_zero_left, inner_zero_right] at this
    exact (inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith)
  have m20 : X.mat 2 0 = 0 := by
    have := a1 0 (X.mat 2 0)
    rw [d0, d1, d2, m21, inner_zero_left, inner_zero_right] at this
    exact (inner_self_eq_zero (𝕜 := ℝ)).1 (by linarith)
  have c0 : Oct.num.conj (0 : Oct) = 0 := by
    have := Oct.num.conj_smul 0 (0 : Oct)
    rwa [zero_smul, zero_smul] at this
  refine HO.ext fun i j => ?_
  rw [HO.zero_mat]
  fin_cases i <;> fin_cases j
  · show X.mat 0 0 = 0; rw [X.dg_eq, d0, zero_smul]
  · show X.mat 0 1 = 0; rw [X.herm, m10, c0]
  · show X.mat 0 2 = 0; rw [X.herm, m20, c0]
  · exact m10
  · show X.mat 1 1 = 0; rw [X.dg_eq, d1, zero_smul]
  · show X.mat 1 2 = 0; rw [X.herm, m21, c0]
  · exact m20
  · exact m21
  · show X.mat 2 2 = 0; rw [X.dg_eq, d2, zero_smul]

theorem HO.ext_pt {X Y : HO} (h : ∀ x : OPt, ⟪X, EO x.1⟫_ℝ = ⟪Y, EO x.1⟫_ℝ) : X = Y :=
  sub_eq_zero.1 (HO.eq_zero fun x => by rw [inner_sub_left, h, sub_self])

/-- **the points span the space** -/
theorem span_pts : Submodule.span ℝ (Set.range fun x : OPt => EO x.1) = ⊤ := by
  refine Submodule.orthogonal_eq_bot_iff.1 ((Submodule.eq_bot_iff _).2 fun X hX => HO.eq_zero fun x => ?_)
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ _).1 hX _ (Submodule.subset_span ⟨x, rfl⟩)

/-- linear maps that agree at the points are equal -/
theorem HO.ext_lin {M : Type*} [AddCommMonoid M] [Module ℝ M] {f g : HO →ₗ[ℝ] M} (h : ∀ x : OPt, f (EO x.1) = g (EO x.1)) : f = g :=
  LinearMap.ext_on span_pts (by rintro _ ⟨x, rfl⟩; exact h x)

end ChainLaw
