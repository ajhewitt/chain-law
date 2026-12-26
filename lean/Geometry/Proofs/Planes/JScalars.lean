import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Geometry.Proofs.Planes.CompAlg
import Shared.Table.OctonionPlane

/-!
# Composition algebras with a positive embedding of their scalars lie in the octonions

If `φ : F → ℝ` is a homomorphism of fields for which `φ(n(c)) > 0` for `c ≠ 0`, then the composition algebra
`C` maps into the octonions over `φ`.  The coordinates of an orthogonal basis embed `C` densely in a
Euclidean space, the product extends to it by continuity, and the theorem of Hurwitz applies.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion

universe u v

namespace ChainLaw

/-! ### A real algebra in which lengths multiply lies in the octonions -/

/-- `ℍ` in `𝕆` -/
def Oct.quat : LengthMul.Into (A := ℍ) (· * ·) star 1 Oct.num where
  f := { toLinearMap :=
          { toFun := fun q => Oct.mk q 0
            map_add' := fun x y => Oct.ext rfl (show (0 : ℍ) = 0 + 0 by rw [add_zero])
            map_smul' := fun r x => Oct.ext rfl (show (0 : ℍ) = r • 0 by rw [smul_zero]) }
         norm_map' := fun q => by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          rw [Oct.sq]
          show ‖q‖ ^ 2 + ‖(0 : ℍ)‖ ^ 2 = ‖q‖ ^ 2
          rw [norm_zero]; ring }
  map_mul x y := Oct.ext (show x * y = x * y - star 0 * 0 by rw [mul_zero, sub_zero]) (show (0 : ℍ) = 0 * x + 0 * star y by rw [zero_mul, zero_mul, add_zero])
  map_one := rfl
  map_conj x := by
    rw [Oct.num_conj]
    exact Oct.ext rfl (show (0 : ℍ) = -0 by rw [neg_zero])

/-- the unit `i` of the quaternions -/
def iq : ℍ := ⟨0, 1, 0, 0⟩

theorem Oct.exists_complex : ∃ _ : LengthMul.Into (A := ℂ) (· * ·) star 1 Oct.num, True := by
  have h : ‖Oct.mk iq 0‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [Oct.sq]
    show ‖iq‖ ^ 2 + ‖(0 : ℍ)‖ ^ 2 = 1 ^ 2
    rw [quat_sq, norm_zero]
    show (0 : ℝ) ^ 2 + 1 ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2 = 1 ^ 2
    norm_num
  refine ⟨LengthMul.complexes h fun x => ?_, trivial⟩
  show ⟪x • Oct.mk 1 0, Oct.mk iq 0⟫_ℝ = 0
  rw [real_inner_smul_left, WithLp.prod_inner_apply]
  show x * (⟪(1 : ℍ), iq⟫_ℝ + ⟪(0 : ℍ), (0 : ℍ)⟫_ℝ) = 0
  rw [inner_zero_right, add_zero, Quaternion.inner_def, one_mul, Quaternion.re_star]
  show x * 0 = 0
  rw [mul_zero]

/-- **A real inner product space with a product that has a unit and multiplies lengths lies in the
    octonions.** -/
theorem LengthMul.exists_oct {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : LengthMul E) :
    ∃ k : E →ₗᵢ[ℝ] Oct, (∀ x y, k (D.mul x y) = Oct.num.mul (k x) (k y)) ∧ k D.one = Oct.num.one := by
  -- through an algebra that is mapped onto `E` and into the octonions
  have key : ∀ {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {m : A → A → A} {s : A → A} {o : A}
      (F : LengthMul.Into m s o D) (_ : Function.Surjective F.f) (G : LengthMul.Into m s o Oct.num),
      ∃ k : E →ₗᵢ[ℝ] Oct, (∀ x y, k (D.mul x y) = Oct.num.mul (k x) (k y)) ∧ k D.one = Oct.num.one := by
    intro A _ _ m s o F sur G
    let e : A ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.ofSurjective F.f sur
    have es : ∀ a, e.symm (F.f a) = a := e.symm_apply_apply
    refine ⟨G.f.comp e.symm.toLinearIsometry, fun x y => ?_, ?_⟩
    · obtain ⟨a, rfl⟩ := sur x
      obtain ⟨b, rfl⟩ := sur y
      show G.f (e.symm (D.mul (F.f a) (F.f b))) = Oct.num.mul (G.f (e.symm (F.f a))) (G.f (e.symm (F.f b)))
      rw [← F.map_mul, es, es, es, G.map_mul]
    · show G.f (e.symm D.one) = _
      rw [← F.map_one, es, G.map_one]
  rcases D.hurwitz with ⟨F, sur⟩ | ⟨F, sur⟩ | ⟨F, sur⟩ | ⟨F, sur⟩
  · exact key F sur (LengthMul.reals Oct.num)
  · exact key F sur Oct.exists_complex.choose
  · exact key F sur Oct.quat
  · refine key F sur ⟨LinearIsometry.id, fun x y => rfl, rfl, fun x => ?_⟩
    rw [Oct.num_conj]; rfl

/-- a product on a dense part, extended by continuity -/
def LengthMul.ofDense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (M : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (Mcont : Continuous fun p : E × E => M p.1 p.2) {X : Type*} {j : X → E} (jdense : DenseRange j) (m : X → X → X) (o : X)
    (Mj : ∀ a b, M (j a) (j b) = j (m a b)) (om : ∀ a, m o a = a) (mo : ∀ a, m a o = a) (no : ‖j o‖ = 1)
    (nm : ∀ a b, ‖j (m a b)‖ = ‖j a‖ * ‖j b‖) : LengthMul E where
  mul := M
  one := j o
  one_mul x := by
    have : (fun x => M (j o) x) = id := jdense.equalizer (Mcont.comp (continuous_const.prodMk continuous_id)) continuous_id
      (funext fun c => by show M (j o) (j c) = j c; rw [Mj, om])
    exact congrFun this x
  mul_one x := by
    have : (fun x => M x (j o)) = id := jdense.equalizer (Mcont.comp (continuous_id.prodMk continuous_const)) continuous_id
      (funext fun c => by show M (j c) (j o) = j c; rw [Mj, mo])
    exact congrFun this x
  norm_one := no
  norm_mul x y := by
    have : (fun p : E × E => ‖M p.1 p.2‖) = fun p => ‖p.1‖ * ‖p.2‖ :=
      (jdense.prodMap jdense).equalizer Mcont.norm (continuous_fst.norm.mul continuous_snd.norm) (funext fun ⟨a, b⟩ => by
        show ‖M (j a) (j b)‖ = ‖j a‖ * ‖j b‖
        rw [Mj, nm])
    exact congrFun this (x, y)

/-! ### The Euclidean space of a composition algebra -/

namespace CompAlg

variable {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C] (A : CompAlg F C)

/-- `φ(n(c)) > 0` for `c ≠ 0` -/
def Positive (φ : F →+* ℝ) : Prop := ∀ c, c ≠ 0 → 0 < φ (A.n c)

end CompAlg

variable {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C] (A : CompAlg F C)

/-- **`C` is dense over `φ` in a Euclidean space with a product that multiplies lengths**, by an orthogonal basis -/
theorem exists_euclid_basis {ι : Type} [Fintype ι] (v : Module.Basis ι F C) (orth : ∀ i j, i ≠ j → A.B (v i) (v j) = 0)
    (φ : F →+* ℝ) (pos : A.Positive φ) : ∃ (D : LengthMul (EuclideanSpace ℝ ι)) (j : C → EuclideanSpace ℝ ι),
    (∀ a b, j (a + b) = j a + j b) ∧ (∀ (r : F) a, j (r • a) = φ r • j a) ∧
    (∀ a b, j (A.mul a b) = D.mul (j a) (j b)) ∧ j A.one = D.one ∧ ∀ a b, ⟪j a, j b⟫_ℝ = φ (A.B a b) := by
  let s : ι → ℝ := fun i => √(φ (A.n (v i)))
  have sp : ∀ i, 0 < s i := fun i => Real.sqrt_pos.2 (pos _ (v.ne_zero i))
  have ss : ∀ i, s i * s i = φ (A.n (v i)) := fun i => Real.mul_self_sqrt (pos _ (v.ne_zero i)).le
  let E := EuclideanSpace ℝ ι
  -- the embedding
  let j : C → E := fun c => WithLp.toLp 2 fun i => s i * φ (v.repr c i)
  have ji : ∀ c i, j c i = s i * φ (v.repr c i) := fun _ _ => rfl
  have jadd : ∀ a b, j (a + b) = j a + j b := fun a b => by
    ext i
    show j (a + b) i = j a i + j b i
    rw [ji, ji, ji, map_add, Finsupp.add_apply, map_add, mul_add]
  have jsmul : ∀ (r : F) a, j (r • a) = φ r • j a := fun r a => by
    ext i
    show j (r • a) i = φ r * j a i
    rw [ji, ji, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul]; ring
  have jin : ∀ a b, ⟪j a, j b⟫_ℝ = φ (A.B a b) := by
    intro a b
    have e : A.B a b = ∑ i, v.repr a i * v.repr b i * A.n (v i) := by
      conv_lhs => rw [← v.sum_repr a, ← v.sum_repr b]
      rw [LinearMap.map_sum₂]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_sum, Finset.sum_eq_single i]
      · rw [A.B_smul, A.B_smul']; unfold CompAlg.n; ring
      · intro k _ ki; rw [A.B_smul, A.B_smul', orth i k ki.symm]; ring
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [e, map_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ji, ji, map_mul, map_mul, ← ss]
    show s i * φ (v.repr b i) * (s i * φ (v.repr a i)) = _
    ring
  have jdense : DenseRange j := by
    have d1 : DenseRange fun q : ι → ℚ => fun i => ((q i : ℚ) : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
    let g : (ι → ℝ) → E := fun x => WithLp.toLp 2 fun i => s i * x i
    have gc : Continuous g := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => continuous_const.mul (continuous_apply i))
    have gs : Function.Surjective g := fun y => ⟨fun i => (s i)⁻¹ * y i, by
      ext i; show s i * ((s i)⁻¹ * y i) = y i; rw [← mul_assoc, mul_inv_cancel₀ (sp i).ne', one_mul]⟩
    have d2 := gs.denseRange.comp d1 gc
    refine d2.mono ?_
    rintro _ ⟨q, rfl⟩
    refine ⟨∑ i, (q i : F) • v i, ?_⟩
    ext i
    show s i * φ (v.repr (∑ i, (q i : F) • v i) i) = s i * ((q i : ℚ) : ℝ)
    congr 1
    have : v.repr (∑ k, (q k : F) • v k) i = (q i : F) := by
      have := congrFun (v.repr_sum_self fun k => (q k : F)) i
      exact this
    rw [this, map_ratCast]
  -- the product
  let M : E → E → E := fun x y => ∑ i, ∑ k, ((s i)⁻¹ * x i * ((s k)⁻¹ * y k)) • j (A.mul (v i) (v k))
  have Mj : ∀ a b, M (j a) (j b) = j (A.mul a b) := by
    intro a b
    have jsum : ∀ f : ι → C, j (∑ i, f i) = ∑ i, j (f i) := fun f => map_sum (AddMonoidHom.mk' j jadd) f _
    conv_rhs => rw [← v.sum_repr a, ← v.sum_repr b]
    rw [LinearMap.map_sum₂, jsum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, jsum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [A.smul_mul, A.mul_smul, jsmul, jsmul, smul_smul, ji, ji]
    congr 1
    have h1 := (sp i).ne'
    have h2 := (sp k).ne'
    field_simp
  have Mcont : Continuous fun p : E × E => M p.1 p.2 := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
    have c : ∀ i : ι, Continuous fun x : E => x i := fun i => (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous
    have h : Continuous fun p : E × E => (s i)⁻¹ * p.1 i * ((s k)⁻¹ * p.2 k) :=
      (continuous_const.mul ((c i).comp continuous_fst)).mul (continuous_const.mul ((c k).comp continuous_snd))
    exact h.smul continuous_const
  let N : E →ₗ[ℝ] E →ₗ[ℝ] E := LinearMap.mk₂ ℝ M
        (fun x x' y => by
          show M (x + x') y = M x y + M x' y
          simp only [M, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [← add_smul]; congr 1
          show (s i)⁻¹ * (x i + x' i) * _ = _; ring)
        (fun r x y => by
          show M (r • x) y = r • M x y
          simp only [M, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [smul_smul]; congr 1
          show (s i)⁻¹ * (r * x i) * _ = _; ring)
        (fun x y y' => by
          show M x (y + y') = M x y + M x y'
          simp only [M, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [← add_smul]; congr 1
          show _ * ((s k)⁻¹ * (y k + y' k)) = _; ring)
        (fun r x y => by
          show M x (r • y) = r • M x y
          simp only [M, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
          rw [smul_smul]; congr 1
          show _ * ((s k)⁻¹ * (r * y k)) = _; ring)
  have n2 : ∀ c, ‖j c‖ ^ 2 = φ (A.n c) := fun c => by rw [← real_inner_self_eq_norm_sq, jin]; rfl
  exact ⟨LengthMul.ofDense N Mcont jdense (fun a b => A.mul a b) A.one Mj A.one_mul A.mul_one
    ((sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [n2, A.n_one, map_one, one_pow]))
    (fun a b => (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 (by rw [mul_pow, n2, n2, n2, A.n_mul, map_mul])), j, jadd, jsmul,
    fun a b => (Mj a b).symm, rfl, jin⟩

/-- the same with the dimension -/
theorem exists_euclid [Module.Finite F C] (φ : F →+* ℝ) (pos : A.Positive φ) :
    ∃ (D : LengthMul (EuclideanSpace ℝ (Fin (Module.finrank F C)))) (j : C → EuclideanSpace ℝ (Fin (Module.finrank F C))),
    (∀ a b, j (a + b) = j a + j b) ∧ (∀ (r : F) a, j (r • a) = φ r • j a) ∧
    (∀ a b, j (A.mul a b) = D.mul (j a) (j b)) ∧ j A.one = D.one ∧ ∀ a b, ⟪j a, j b⟫_ℝ = φ (A.B a b) := by
  have : Invertible (2 : F) := invertibleOfNonzero A.two
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (K := F) (V := C) (B := A.B) ⟨A.symm⟩
  exact exists_euclid_basis A v (fun i j ij => hv ij) φ pos

/-- **A composition algebra of finite dimension lies in the octonions over `φ`** if `φ(n(c)) > 0` for `c ≠ 0`. -/
theorem exists_oct [Module.Finite F C] (φ : F →+* ℝ) (pos : A.Positive φ) : ∃ j : C → Oct,
    (∀ a b, j (a + b) = j a + j b) ∧ (∀ (r : F) a, j (r • a) = φ r • j a) ∧
    (∀ a b, j (A.mul a b) = Oct.num.mul (j a) (j b)) ∧ j A.one = Oct.num.one ∧ ∀ a b, ⟪j a, j b⟫_ℝ = φ (A.B a b) := by
  obtain ⟨D, j, j1, j2, j3, j4, j5⟩ := exists_euclid A φ pos
  obtain ⟨k, k1, k2⟩ := D.exists_oct
  refine ⟨fun c => k (j c), fun a b => ?_, fun r a => ?_, fun a b => ?_, ?_, fun a b => ?_⟩
  · beta_reduce; rw [j1, map_add]
  · beta_reduce; rw [j2, map_smul]
  · beta_reduce; rw [j3, k1]
  · beta_reduce; rw [j4, k2]
  · beta_reduce; rw [k.inner_map_map, j5]

/-- **Such an algebra is associative or has dimension eight.** -/
theorem assoc_or_eight [Module.Finite F C] (φ : F →+* ℝ) (pos : A.Positive φ) :
    (∀ a b c, A.mul (A.mul a b) c = A.mul a (A.mul b c)) ∨ Module.finrank F C = 8 := by
  obtain ⟨D, j, j1, j2, j3, j4, j5⟩ := exists_euclid A φ pos
  have inj : ∀ {a b}, j a = j b → a = b := by
    intro a b e
    have h : j (a - b) = 0 := by
      have := j1 (a - b) b
      rw [sub_add_cancel, e] at this
      exact right_eq_add.1 this
    have := j5 (a - b) (a - b)
    rw [h, inner_zero_left] at this
    exact sub_eq_zero.1 (A.aniso _ ((map_eq_zero φ).1 this.symm))
  have assoc : ∀ {A' : Type} [NormedRing A'] [NormedSpace ℝ A'] {s : A' → A'} {o : A'} (F' : LengthMul.Into (A := A') (· * ·) s o D)
      (_ : Function.Surjective F'.f), ∀ a b c, A.mul (A.mul a b) c = A.mul a (A.mul b c) := by
    intro A' _ _ s o F' sur a b c
    refine inj ?_
    rw [j3, j3, j3, j3]
    obtain ⟨x, hx⟩ := sur (j a)
    obtain ⟨y, hy⟩ := sur (j b)
    obtain ⟨z, hz⟩ := sur (j c)
    rw [← hx, ← hy, ← hz, ← F'.map_mul, ← F'.map_mul, ← F'.map_mul, ← F'.map_mul, mul_assoc]
  rcases D.hurwitz with ⟨F', sur⟩ | ⟨F', sur⟩ | ⟨F', sur⟩ | ⟨F', sur⟩
  · exact Or.inl (assoc F' sur)
  · exact Or.inl (assoc F' sur)
  · exact Or.inl (assoc F' sur)
  · refine Or.inr ?_
    have e := (LinearIsometryEquiv.ofSurjective F'.f sur).toLinearEquiv.finrank_eq
    rw [finrank_euclideanSpace, Fintype.card_fin] at e
    rw [← e]
    have : Module.finrank ℝ Oct = Module.finrank ℝ (ℍ × ℍ) := (WithLp.linearEquiv 2 ℝ (ℍ × ℍ)).finrank_eq
    rw [this, Module.finrank_prod, Quaternion.finrank_eq_four]

end ChainLaw
