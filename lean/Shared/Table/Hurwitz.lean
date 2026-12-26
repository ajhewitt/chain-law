import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Shared.Words.Octonions

/-!
# Products in which lengths multiply

The theorem of Hurwitz in the form that `Answers.from_premise1` needs: a real inner product space of any
dimension, with a bilinear product that has a unit and multiplies lengths, is `ℝ`, `ℂ`, `ℍ` or the octonions.
Urbanik and Wright do not suppose an inner product; here there is one, and the process of doubling is enough.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion

namespace ChainLaw.LengthMul

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] (C : LengthMul K)

/-- The conjugate. -/
def conj (x : K) : K := (2 * ⟪x, C.one⟫_ℝ) • C.one - x

theorem one_one : ⟪C.one, C.one⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, C.norm_one, one_pow]

theorem conj_conj (x : K) : C.conj (C.conj x) = x := by
  unfold conj
  rw [inner_sub_left, real_inner_smul_left, C.one_one]
  module

theorem inner_left (x y z : K) : ⟪C.mul x y, C.mul x z⟫_ℝ = ‖x‖ ^ 2 * ⟪y, z⟫_ℝ := by
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two, ← map_add,
    C.norm_mul, C.norm_mul, C.norm_mul,
    real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two]
  ring

theorem exch (x y w z : K) :
    ⟪C.mul x y, C.mul w z⟫_ℝ + ⟪C.mul w y, C.mul x z⟫_ℝ = 2 * ⟪x, w⟫_ℝ * ⟪y, z⟫_ℝ := by
  have h := C.inner_left (x + w) y z
  simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right] at h
  rw [C.inner_left, C.inner_left, norm_add_sq_real] at h
  linear_combination h

theorem inner_right (x w y : K) : ⟪C.mul x y, C.mul w y⟫_ℝ = ‖y‖ ^ 2 * ⟪x, w⟫_ℝ := by
  have h := C.exch x y w y
  rw [real_inner_comm (C.mul x y) (C.mul w y), real_inner_self_eq_norm_sq] at h
  linear_combination h / 2

theorem adj_left (x y z : K) : ⟪C.mul x y, z⟫_ℝ = ⟪y, C.mul (C.conj x) z⟫_ℝ := by
  have h := C.exch x y C.one z
  rw [C.one_mul, C.one_mul] at h
  unfold conj
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, C.one_mul, inner_sub_right,
    real_inner_smul_right]
  linear_combination h

theorem adj_right (x y z : K) : ⟪C.mul x y, z⟫_ℝ = ⟪x, C.mul z (C.conj y)⟫_ℝ := by
  have h := C.exch x y z C.one
  rw [C.mul_one, C.mul_one, real_inner_comm x (C.mul z y)] at h
  unfold conj
  rw [map_sub, map_smul, C.mul_one, inner_sub_right, real_inner_smul_right]
  linear_combination h

/-- `x̄(yz) + ȳ(xz) = 2 (x · y) z` -/
theorem alt_left (x y z : K) :
    C.mul (C.conj x) (C.mul y z) + C.mul (C.conj y) (C.mul x z) = (2 * ⟪x, y⟫_ℝ) • z := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_add_left, C.adj_left, C.adj_left (C.conj y), C.conj_conj, C.conj_conj,
    real_inner_smul_left, C.exch y z x w, real_inner_comm x y]

theorem alt_right (x y z : K) :
    C.mul (C.mul z x) (C.conj y) + C.mul (C.mul z y) (C.conj x) = (2 * ⟪x, y⟫_ℝ) • z := by
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_add_left, C.adj_right, C.adj_right _ (C.conj x), C.conj_conj, C.conj_conj,
    real_inner_smul_left]
  have := C.exch z x w y
  rw [real_inner_comm (C.mul z y) (C.mul w x)] at this
  linear_combination this

theorem conj_inner (x y : K) : ⟪C.conj x, y⟫_ℝ = ⟪x, C.conj y⟫_ℝ := by
  unfold conj
  rw [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm C.one y]
  ring

theorem conj_mul (x y : K) : C.conj (C.mul x y) = C.mul (C.conj y) (C.conj x) := by
  refine ext_inner_right ℝ fun z => ?_
  rw [C.conj_inner, C.adj_left (C.conj y), C.conj_conj, C.adj_left x y,
    real_inner_comm (C.mul y z) (C.conj x), C.adj_right y z, real_inner_comm]

theorem conj_one : C.conj C.one = C.one := by
  unfold conj; rw [C.one_one]; module

theorem conj_smul (r : ℝ) (x : K) : C.conj (r • x) = r • C.conj x := by
  unfold conj; rw [real_inner_smul_left]; module

theorem conj_add (x y : K) : C.conj (x + y) = C.conj x + C.conj y := by
  unfold conj; rw [inner_add_left]; module

theorem conj_perp {x : K} (h : ⟪x, C.one⟫_ℝ = 0) : C.conj x = -x := by
  unfold conj; rw [h]; module

/-! ### Doubling -/

/-- An algebra inside `K`: a linear map `f` that keeps lengths, the product `m`, the conjugate `s`
    and the unit `u`.  The algebra need not be associative. -/
structure Into {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] (m : A → A → A) (s : A → A)
    (u : A) (C : LengthMul K) where
  f : A →ₗᵢ[ℝ] K
  map_mul : ∀ x y, f (m x y) = C.mul (f x) (f y)
  map_one : f u = C.one
  map_conj : ∀ x, f (s x) = C.conj (f x)

section Double

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {m : A → A → A} {s : A → A} {u : A}
variable {C} (F : Into m s u C) {i : K} (hi : ‖i‖ = 1) (perp : ∀ x, ⟪F.f x, i⟫_ℝ = 0)

namespace Into

/-- The element `a + b i` of the doubled algebra. -/
def dbl (i : K) (a b : A) : K := F.f a + C.mul (F.f b) i

include perp

theorem conj_i : C.conj i = -i := by
  refine C.conj_perp ?_
  rw [← F.map_one, real_inner_comm]; exact perp u

/-- Everything `x i` is orthogonal to the algebra. -/
theorem perp_i (x y : A) : ⟪C.mul (F.f x) i, F.f y⟫_ℝ = 0 := by
  rw [C.adj_left, ← F.map_conj, ← F.map_mul, real_inner_comm]; exact perp _

theorem conj_mul_i (x : A) : C.conj (C.mul (F.f x) i) = -C.mul (F.f x) i := by
  refine C.conj_perp ?_
  rw [← F.map_one]; exact F.perp_i perp x u

theorem swap (x : A) : C.mul (F.f x) i = C.mul i (C.conj (F.f x)) := by
  have h := F.conj_mul_i perp x
  rw [C.conj_mul, F.conj_i perp, map_neg, LinearMap.neg_apply, neg_inj] at h
  exact h.symm

/-- `a(d i) = (d a) i` -/
theorem d1 (a d : A) : C.mul (F.f a) (C.mul (F.f d) i) = C.mul (F.f (m d a)) i := by
  have h := C.alt_left (C.conj (F.f a)) i (C.conj (F.f d))
  have h0 : ⟪C.conj (F.f a), i⟫_ℝ = 0 := by rw [← F.map_conj]; exact perp _
  rw [C.conj_conj, F.conj_i perp, h0, map_neg, LinearMap.neg_apply] at h
  rw [F.swap perp d, F.swap perp (m d a), F.map_mul, C.conj_mul, ← sub_eq_zero, sub_eq_add_neg, h]
  simp

/-- `(b i) c = (b c̄) i` -/
theorem d2 (b c : A) : C.mul (C.mul (F.f b) i) (F.f c) = C.mul (F.f (m b (s c))) i := by
  have h := C.alt_right i (C.conj (F.f c)) (F.f b)
  have h0 : ⟪i, C.conj (F.f c)⟫_ℝ = 0 := by rw [← F.map_conj, real_inner_comm]; exact perp _
  rw [F.conj_i perp, C.conj_conj, h0, map_neg] at h
  rw [F.map_mul, F.map_conj, ← sub_eq_zero, sub_eq_add_neg, h]; simp

include hi in
/-- `(b i)(d i) = -d̄ b` -/
theorem d3 (b d : A) : C.mul (C.mul (F.f b) i) (C.mul (F.f d) i) = -F.f (m (s d) b) := by
  have h := C.alt_left (C.conj (C.mul (F.f b) i)) (F.f d) i
  have k := C.alt_right i i (F.f b)
  rw [real_inner_self_eq_norm_sq, hi, F.conj_i perp, map_neg] at k
  have k' : C.mul (C.mul (F.f b) i) i = -F.f b := by
    have e : (2 : ℝ) • (C.mul (C.mul (F.f b) i) i + F.f b) = 0 := by
      linear_combination (norm := module) -k
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 e).resolve_left two_ne_zero)
  rw [C.conj_conj, F.conj_mul_i perp, inner_neg_left, F.perp_i perp, map_neg,
    LinearMap.neg_apply, k', neg_neg] at h
  rw [F.map_mul, F.map_conj, ← sub_eq_zero, sub_neg_eq_add, h]; simp

include hi in
/-- **The product of Cayley and Dickson.** -/
theorem dbl_mul (a b c d : A) : C.mul (F.dbl i a b) (F.dbl i c d) =
    F.dbl i (m a c - m (s d) b) (m d a + m b (s c)) := by
  unfold dbl
  simp only [map_add, map_sub, LinearMap.add_apply]
  rw [F.d1 perp, F.d2 perp, F.d3 hi perp, F.map_mul a c]
  abel

include hi in
theorem dbl_norm (a b : A) : ‖F.dbl i a b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  unfold dbl
  rw [norm_add_sq_real, real_inner_comm, F.perp_i perp, C.norm_mul, hi, F.f.norm_map, F.f.norm_map]
  ring

theorem dbl_conj (a b : A) : C.conj (F.dbl i a b) = F.dbl i (s a) (-b) := by
  unfold dbl
  rw [C.conj_add, F.conj_mul_i perp, F.map_conj, map_neg, map_neg, LinearMap.neg_apply]

include hi in
/-- **What can be doubled is associative.** -/
theorem assoc (d a c : A) : m d (m a c) = m (m d a) c := by
  apply F.f.injective
  rw [← sub_eq_zero, ← map_sub]
  set b := m d (m a c) - m (m d a) c with hb
  have h := C.exch (F.f a) (F.f c) (C.mul (F.f b) i) (C.mul (F.f d) i)
  have h0 : ⟪F.f a, C.mul (F.f b) i⟫_ℝ = 0 := by rw [real_inner_comm]; exact F.perp_i perp _ _
  rw [F.d3 hi perp, F.d1 perp, F.d2 perp, h0, ← F.map_mul, inner_neg_right, F.map_mul (s d) b,
    F.map_conj, ← C.adj_left] at h
  have h1 : ⟪C.mul (F.f (m b (s c))) i, C.mul (F.f (m d a)) i⟫_ℝ =
      ⟪F.f b, F.f (m (m d a) c)⟫_ℝ := by
    have k := C.exch (F.f (m b (s c))) i (F.f (m d a)) i
    rw [real_inner_self_eq_norm_sq, hi, real_inner_comm (C.mul (F.f (m b (s c))) i)] at k
    have k2 : ⟪F.f (m b (s c)), F.f (m d a)⟫_ℝ = ⟪F.f b, F.f (m (m d a) c)⟫_ℝ := by
      rw [F.map_mul b, F.map_conj, C.adj_right, C.conj_conj, ← F.map_mul]
    linear_combination k / 2 + k2
  rw [h1, ← F.map_mul, real_inner_comm] at h
  have e : ⟪F.f b, F.f b⟫_ℝ = ⟪F.f b, F.f (m d (m a c))⟫_ℝ - ⟪F.f b, F.f (m (m d a) c)⟫_ℝ := by
    rw [← inner_sub_right, ← map_sub]
  have h2 : ⟪F.f b, F.f b⟫_ℝ = 0 := by rw [e]; linarith
  exact inner_self_eq_zero.1 h2

end Into

end Double

/-- If an algebra of finite dimension does not fill the space, something is orthogonal to it. -/
theorem exists_perp {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (f : A →ₗᵢ[ℝ] K) (h : ¬ Function.Surjective f) : ∃ i : K, ‖i‖ = 1 ∧ ∀ x, ⟪f x, i⟫_ℝ = 0 := by
  have h1 : LinearMap.range f.toLinearMap ≠ ⊤ := fun k => h (LinearMap.range_eq_top.1 k)
  have h2 : (LinearMap.range f.toLinearMap)ᗮ ≠ ⊥ := fun k =>
    h1 ((Submodule.orthogonal_eq_bot_iff).1 k)
  obtain ⟨v, hv, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  refine ⟨‖v‖⁻¹ • v, ?_, fun x => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 v0)]
  · have := (Submodule.mem_orthogonal _ _).1 hv (f x) ⟨x, rfl⟩
    rw [real_inner_smul_right, this, mul_zero]

/-! ### Four steps -/

/-- The real numbers. -/
def reals : Into (A := ℝ) (· * ·) star 1 C where
  f := { toLinearMap := LinearMap.toSpanSingleton ℝ K C.one
         norm_map' := fun t => by
          show ‖t • C.one‖ = _
          rw [norm_smul, C.norm_one, _root_.mul_one] }
  map_mul x y := by
    show (x * y) • C.one = C.mul (x • C.one) (y • C.one)
    rw [map_smul, map_smul, LinearMap.smul_apply, C.one_mul, smul_smul, mul_comm]
  map_one := one_smul _ _
  map_conj x := by
    show (star x) • C.one = C.conj (x • C.one)
    rw [C.conj_smul, C.conj_one]; rfl

variable {C}

theorem Into.dbl_linear {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {m : A → A → A}
    {s : A → A} {u : A} (F : Into m s u C) (i : K) (a b c d : A) (r : ℝ) :
    F.dbl i (a + c) (b + d) = F.dbl i a b + F.dbl i c d ∧
      F.dbl i (r • a) (r • b) = r • F.dbl i a b := by
  unfold dbl
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  constructor <;> module

/-- The complex numbers. -/
def complexes {i : K} (hi : ‖i‖ = 1) (perp : ∀ x, ⟪C.reals.f x, i⟫_ℝ = 0) :
    Into (A := ℂ) (· * ·) star 1 C where
  f := { toFun := fun z => C.reals.dbl i z.re z.im
         map_add' := fun z w => (C.reals.dbl_linear i _ _ _ _ 0).1
         map_smul' := fun r z => by
          show C.reals.dbl i (r • z).re (r • z).im = r • C.reals.dbl i z.re z.im
          rw [Complex.smul_re, Complex.smul_im]
          exact (C.reals.dbl_linear i z.re z.im 0 0 r).2
         norm_map' := fun z => by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          show ‖C.reals.dbl i z.re z.im‖ ^ 2 = _
          rw [C.reals.dbl_norm hi perp, Complex.sq_norm, Complex.normSq_apply, Real.norm_eq_abs,
            Real.norm_eq_abs, sq_abs, sq_abs]; ring }
  map_mul z w := by
    show C.reals.dbl i (z * w).re (z * w).im = C.mul (C.reals.dbl i z.re z.im)
      (C.reals.dbl i w.re w.im)
    rw [C.reals.dbl_mul hi perp, Complex.mul_re, Complex.mul_im]
    simp only [star_trivial]
    congr 1 <;> ring
  map_one := by
    show C.reals.dbl i (1 : ℂ).re (1 : ℂ).im = _
    unfold Into.dbl
    rw [Complex.one_re, Complex.one_im, map_zero, map_zero, LinearMap.zero_apply, add_zero]
    exact C.reals.map_one
  map_conj z := by
    show C.reals.dbl i (star z).re (star z).im = C.conj (C.reals.dbl i z.re z.im)
    rw [C.reals.dbl_conj perp]; rfl

/-- The quaternions. -/
def quaternions (F : Into (A := ℂ) (· * ·) star 1 C) {j : K} (hj : ‖j‖ = 1)
    (perp : ∀ x, ⟪F.f x, j⟫_ℝ = 0) : Into (A := ℍ) (· * ·) star 1 C where
  f := { toFun := fun q => F.dbl j ⟨q.re, q.imI⟩ ⟨q.imJ, q.imK⟩
         map_add' := fun p q => by
          rw [← (F.dbl_linear j _ _ _ _ 0).1]; rfl
         map_smul' := fun r q => by
          show F.dbl j ⟨(r • q).re, (r • q).imI⟩ ⟨(r • q).imJ, (r • q).imK⟩ = r • F.dbl j _ _
          rw [← (F.dbl_linear j _ _ 0 0 r).2]
          congr 1 <;> apply Complex.ext <;> simp
         norm_map' := fun q => by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          show ‖F.dbl j ⟨q.re, q.imI⟩ ⟨q.imJ, q.imK⟩‖ ^ 2 = _
          rw [F.dbl_norm hj perp, Complex.sq_norm, Complex.sq_norm, Complex.normSq_mk,
            Complex.normSq_mk, pow_two ‖q‖, ← Quaternion.normSq_eq_norm_mul_self,
            Quaternion.normSq_def']; ring }
  map_mul p q := by
    show F.dbl j ⟨(p * q).re, (p * q).imI⟩ ⟨(p * q).imJ, (p * q).imK⟩ =
      C.mul (F.dbl j _ _) (F.dbl j _ _)
    rw [F.dbl_mul hj perp]
    congr 1 <;> apply Complex.ext <;> simp <;> ring
  map_one := by
    show F.dbl j ⟨(1 : ℍ).re, (1 : ℍ).imI⟩ ⟨(1 : ℍ).imJ, (1 : ℍ).imK⟩ = _
    have h1 : (⟨(1 : ℍ).re, (1 : ℍ).imI⟩ : ℂ) = 1 := by apply Complex.ext <;> simp
    have h2 : (⟨(1 : ℍ).imJ, (1 : ℍ).imK⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
    unfold Into.dbl
    rw [h1, h2, map_zero, map_zero, LinearMap.zero_apply, add_zero]
    exact F.map_one
  map_conj q := by
    show F.dbl j ⟨(star q).re, (star q).imI⟩ ⟨(star q).imJ, (star q).imK⟩ =
      C.conj (F.dbl j _ _)
    rw [F.dbl_conj perp]
    congr 1 <;> apply Complex.ext <;> simp

/-- The octonions. -/
def octonions (F : Into (A := ℍ) (· * ·) star 1 C) {l : K} (hl : ‖l‖ = 1)
    (perp : ∀ x, ⟪F.f x, l⟫_ℝ = 0) : Into (A := Oct) Oct.mul Oct.conj (Oct.mk 1 0) C where
  f := { toFun := fun x => F.dbl l x.fst x.snd
         map_add' := fun x y => (F.dbl_linear l _ _ _ _ 0).1
         map_smul' := fun r x => (F.dbl_linear l x.fst x.snd 0 0 r).2
         norm_map' := fun x => by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
          show ‖F.dbl l x.fst x.snd‖ ^ 2 = _
          rw [F.dbl_norm hl perp, WithLp.prod_norm_sq_eq_of_L2] }
  map_mul x y := by
    show F.dbl l (Oct.mul x y).fst (Oct.mul x y).snd = C.mul (F.dbl l _ _) (F.dbl l _ _)
    rw [F.dbl_mul hl perp]; rfl
  map_one := by
    show F.dbl l 1 0 = _
    unfold Into.dbl
    rw [map_zero, map_zero, LinearMap.zero_apply, add_zero]; exact F.map_one
  map_conj x := by
    show F.dbl l (star x.fst) (-x.snd) = C.conj (F.dbl l _ _)
    rw [F.dbl_conj perp]

/-- The quaternions do not commute. -/
theorem _root_.ChainLaw.quat_not_comm : ∃ x y : ℍ, x * y ≠ y * x := by
  let x : ℍ := ⟨0, 1, 0, 0⟩
  let y : ℍ := ⟨0, 0, 1, 0⟩
  refine ⟨x, y, fun h => ?_⟩
  have k : (x * y).imK = (y * x).imK := by rw [h]
  rw [Quaternion.imK_mul, Quaternion.imK_mul] at k
  norm_num [x, y] at k

/-- Not every quaternion is its own conjugate. -/
theorem _root_.ChainLaw.quat_not_real : ∃ x : ℍ, star x ≠ x := by
  let x : ℍ := ⟨0, 1, 0, 0⟩
  refine ⟨x, fun h => ?_⟩
  have k : (star x).imI = x.imI := by rw [h]
  rw [Quaternion.imI_star] at k
  norm_num [x] at k

/-- The octonions are not associative. -/
theorem _root_.ChainLaw.Oct.not_assoc :
    ¬ ∀ x y z : Oct, Oct.mul x (Oct.mul y z) = Oct.mul (Oct.mul x y) z := by
  intro h
  obtain ⟨x, y, hxy⟩ := quat_not_comm
  have k := h (Oct.mk x 0) (Oct.mk y 0) (Oct.mk 0 1)
  have k2 : 1 * y * x + 0 * star (y * 0 - star 1 * 0) = 1 * (x * y - star 0 * 0) +
      (0 * x + 0 * star y) * star 0 := by
    have := congrArg (fun z : Oct => z.snd) k
    simpa [Oct.mul, Oct.mk] using this
  exact hxy (by simpa using k2.symm)

/-- So they cannot be doubled. -/
theorem octonions_all (F : Into (A := Oct) Oct.mul Oct.conj (Oct.mk 1 0) C) :
    Function.Surjective F.f := by
  by_contra h
  obtain ⟨i, hi, perp⟩ := exists_perp F.f h
  exact Oct.not_assoc fun x y z => F.assoc hi perp x y z

variable (C)

/-- **Hurwitz's theorem.**  A real inner product space of any dimension, with a product that has a
    unit and multiplies lengths, is `ℝ`, `ℂ`, `ℍ` or the octonions. -/
theorem hurwitz :
    (∃ F : Into (A := ℝ) (· * ·) star 1 C, Function.Surjective F.f) ∨
    (∃ F : Into (A := ℂ) (· * ·) star 1 C, Function.Surjective F.f) ∨
    (∃ F : Into (A := ℍ) (· * ·) star 1 C, Function.Surjective F.f) ∨
    (∃ F : Into (A := Oct) Oct.mul Oct.conj (Oct.mk 1 0) C, Function.Surjective F.f) := by
  by_cases h1 : Function.Surjective C.reals.f
  · exact Or.inl ⟨_, h1⟩
  obtain ⟨i, hi, pi⟩ := exists_perp _ h1
  by_cases h2 : Function.Surjective (complexes hi pi).f
  · exact Or.inr (Or.inl ⟨_, h2⟩)
  obtain ⟨j, hj, pj⟩ := exists_perp _ h2
  by_cases h3 : Function.Surjective (quaternions (complexes hi pi) hj pj).f
  · exact Or.inr (Or.inr (Or.inl ⟨_, h3⟩))
  obtain ⟨l, hl, pl⟩ := exists_perp _ h3
  exact Or.inr (Or.inr (Or.inr ⟨octonions _ hl pl, octonions_all _⟩))

end ChainLaw.LengthMul
