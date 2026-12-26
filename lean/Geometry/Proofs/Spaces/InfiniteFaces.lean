import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Subadditive
import Geometry.Proofs.Spaces.GrossKeller
import Geometry.Proofs.Spaces.InfiniteMain
import Geometry.Proofs.Spaces.ModelDense

/-!
# The faces of the planes

A part of `Geometry.postulate_infinite`: let the propositions of a model of Axioms 2, 4 and 7 be the orthoclosed
subspaces of an orthomodular space `V` of infinite dimension.  Then `V` is a real, complex or quaternionic
Hilbert space, and for every plane `T` the face `S_T` spans a subspace of dimension `3`, `4` or `6`.  Here are
the parts of the proof about one plane.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions Quaternion

universe u v w

namespace ChainLaw

namespace Postulate

open StateSpace

section separate

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O)

/-- **the atoms of a plane `T ≠ 1` separate the vectors that its filter fixes** -/
theorem separates_plane {T : L} (hT : IsHeightTwo T) (T1 : T ≠ ⊤) {v : W} (hv : A.π T v = v) (z : ∀ y : Point L, y.1 ≤ T → A.eff y.1 v = 0) : v = 0 := by
  rw [← hv]
  refine A.filter_eq_zero T1 fun c hc => ?_
  have Tz : A.eff T v = 0 := by
    obtain ⟨u, hu, cu⟩ := hT
    obtain ⟨w', e1, e2⟩ := A.plane_split ⟨u, hu, cu⟩ (w := ⟨u, hu⟩) cu.le
    have o : u ≤ O.perp w'.1 := by
      have := O.anti (show w'.1 ≤ O.perp u by rw [e1]; exact inf_le_right); rwa [O.invol] at this
    conv_lhs => rw [e2, A.eff_sup o]
    show A.eff u v + A.eff w'.1 v = 0
    rw [z ⟨u, hu⟩ cu.le, z w' (by rw [e1]; exact inf_le_left), add_zero]
  by_cases c0 : c = ⊥
  · rw [c0, A.eff_bot]; rfl
  -- an atom below `c`
  obtain ⟨α, hα, h1⟩ := A.exists_one c0
  obtain ⟨y, rfl⟩ := A.exists_st hα
  have yc : y.1 ≤ c := (A.p_one y c).1 h1
  obtain ⟨y', e1, e2⟩ := A.plane_split hT (yc.trans hc)
  have cov : y.1 ⋖ T := by
    rw [e2]
    refine A.covering fun k => y'.2.1 (le_bot_iff.1 ((le_inf k ?_).trans (O.disj y.1).le))
    rw [e1]; exact inf_le_right
  rcases cov.eq_or_eq yc hc with k | k
  · rw [k]; exact z y (yc.trans hc)
  · rw [k]; exact Tz

end separate

/-! ### The dimension -/

section dimension

variable {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Herm D V}
  {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} (A : Postulate M (Herm.Closed.ortho H))

open Herm Herm.Closed Scalars

omit A in
/-- **the Born rule in the form over `K`**: `p(⟨v⟩, ⟨w⟩) = |h(w, v)|² / (h(w, w) h(v, v))` -/
theorem _root_.ChainLaw.Herm.FitsAll.value {p : Point H.Closed → H.Closed → ℝ} {φ : D →+* K} (F : H.FitsAll p φ) {e : V} (he : e ≠ 0) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    p (cline H v hv) (cline H w hw).1 = ‖hh H φ e w v‖ ^ 2 / (nn H φ e w * nn H φ e v) := by
  have pr : H.IsProj (cline H w hw).1.1 v (w <• H.co w v) := H.isProj_line hw v
  have pv := nn_pos F.pos he hv
  have pw := nn_pos F.pos he hw
  refine Scalars.real_inj (K := K) ((F.born v hv _ _ pr).trans ?_)
  -- the coefficient of the projection
  have quot : ∀ {a : V} (_ : a ≠ 0) (x : D), φ ((H.q a)⁻¹ * x) = algebraMap ℝ K (nn H φ e a)⁻¹ * φ ((H.q e)⁻¹ * x) := by
    intro a ha x
    have e1 : (H.q a)⁻¹ * x = ((H.q e)⁻¹ * H.q a)⁻¹ * ((H.q e)⁻¹ * x) := by
      rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (H.q e), mul_inv_cancel₀ (H.q_ne he), one_mul]
    rw [e1, map_mul, map_inv₀, show φ ((H.q e)⁻¹ * H.q a) = algebraMap ℝ K (nn H φ e a) from nn_eq F.pos he a, ← map_inv₀]
  have c : φ (H.co w v) = algebraMap ℝ K (nn H φ e w)⁻¹ * hh H φ e w v := quot hw _
  rw [quot hv]
  show _ * hh H φ e (w <• H.co w v) (w <• H.co w v) = _
  rw [hh_smul_right, hh_smul_left F.pos he, nn_eq F.pos he, ← Algebra.commutes, mul_assoc, star_mul_self', c, norm_mul, norm_algebraMap', Real.norm_eq_abs, ← map_mul, ← map_mul]
  congr 1
  rw [mul_pow, sq_abs]
  field_simp

/-- the space of the triples `(r, s, k)` -/
abbrev Tri (K : Type) : Type := ℝ × ℝ × K

/-- the form on it -/
def triForm (m m' : Tri K) : ℝ := m.1 * m'.1 + m.2.1 * m'.2.1 + 2 * re (m'.2.2 * star m.2.2)

theorem triForm_self (m : Tri K) : triForm m m = m.1 ^ 2 + m.2.1 ^ 2 + 2 * ‖m.2.2‖ ^ 2 := by unfold triForm; rw [re_mul_star]; ring

theorem triForm_add_right (m a b : Tri K) : triForm m (a + b) = triForm m a + triForm m b := by
  show m.1 * (a.1 + b.1) + m.2.1 * (a.2.1 + b.2.1) + 2 * re ((a.2.2 + b.2.2) * star m.2.2) = _
  rw [add_mul, re_add]; unfold triForm; ring

theorem triForm_smul_right (m a : Tri K) (r : ℝ) : triForm m (r • a) = r * triForm m a := by
  show m.1 * (r * a.1) + m.2.1 * (r * a.2.1) + 2 * re ((r • a.2.2) * star m.2.2) = _
  rw [smul_mul_assoc, re_smul]; unfold triForm; ring

theorem triForm_symm (m m' : Tri K) : triForm m m' = triForm m' m := by
  unfold triForm
  have : re (m'.2.2 * star m.2.2) = re (m.2.2 * star m'.2.2) := by
    rw [← re_star, StarMul.star_mul, star_star]
  rw [this]; ring

/-- the triple of a vector with coordinates `x`, `y` in an orthonormal basis -/
def tri (x y : K) (N : ℝ) : Tri K := (‖x‖ ^ 2 / N, ‖y‖ ^ 2 / N, N⁻¹ • (x * star y))

/-- `|x̄' x + ȳ' y|²` in terms of the triples -/
theorem triForm_tri (x y x' y' : K) {N N' : ℝ} : triForm (tri x y N) (tri x' y' N') = ‖star x' * x + star y' * y‖ ^ 2 / (N' * N) := by
  have key : ‖star x' * x + star y' * y‖ ^ 2 = ‖x'‖ ^ 2 * ‖x‖ ^ 2 + ‖y'‖ ^ 2 * ‖y‖ ^ 2 + 2 * re (x' * star y' * star (x * star y)) := by
    refine Scalars.real_inj (K := K) ?_
    rw [← star_mul_self']
    set a := star x' * x with ha
    set b := star y' * y with hb
    have e1 : ∀ a b : K, star (a + b) * (a + b) = star a * a + star b * b + (star a * b + star (star a * b)) := fun a b => by
      rw [star_add, StarMul.star_mul (star a) b, star_star]; noncomm_ring
    have na : ‖a‖ ^ 2 = ‖x'‖ ^ 2 * ‖x‖ ^ 2 := by rw [ha, norm_mul, Scalars.norm_star, mul_pow]
    have nb : ‖b‖ ^ 2 = ‖y'‖ ^ 2 * ‖y‖ ^ 2 := by rw [hb, norm_mul, Scalars.norm_star, mul_pow]
    have re' : re (star a * b) = re (x' * star y' * star (x * star y)) := by
      rw [ha, hb, StarMul.star_mul, star_star, StarMul.star_mul, star_star]
      rw [show star x * x' * (star y' * y) = star x * (x' * star y' * y) by noncomm_ring, re_comm, mul_assoc (x' * star y')]
    rw [e1, star_mul_self', star_mul_self', re_spec, re', na, nb, ← map_add, ← map_add]
  rw [key]
  show ‖x‖ ^ 2 / N * (‖x'‖ ^ 2 / N') + ‖y‖ ^ 2 / N * (‖y'‖ ^ 2 / N') + 2 * re ((N'⁻¹ • (x' * star y')) * star (N⁻¹ • (x * star y))) = _
  have s : star (N⁻¹ • (x * star y)) = N⁻¹ • star (x * star y) := by
    rw [Algebra.smul_def, StarMul.star_mul, Scalars.star_real, ← Algebra.commutes, ← Algebra.smul_def]
  rw [s, smul_mul_assoc, mul_smul_comm, re_smul, re_smul]
  by_cases n : N = 0
  · rw [n]; simp
  by_cases n' : N' = 0
  · rw [n']; simp
  field_simp

/-- the triples of the points of a plane span -/
theorem tri_span (S : Submodule ℝ (Tri K)) (h1 : ((1, 0, 0) : Tri K) ∈ S) (h2 : ((0, 1, 0) : Tri K) ∈ S) (h3 : ∀ y : K, tri 1 y (1 + ‖y‖ ^ 2) ∈ S) : S = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun m => ?_
  have k : ∀ k : K, ((0, 0, k) : Tri K) ∈ S := by
    intro k
    have n0 : (1 + ‖k‖ ^ 2) ≠ 0 := by positivity
    have h := h3 (star k)
    have e : ((0, 0, k) : Tri K) = (1 + ‖k‖ ^ 2) • tri 1 (star k) (1 + ‖star k‖ ^ 2) - ((1, 0, 0) : Tri K) - ‖k‖ ^ 2 • ((0, 1, 0) : Tri K) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show (0 : ℝ) = (1 + ‖k‖ ^ 2) * (‖(1 : K)‖ ^ 2 / (1 + ‖star k‖ ^ 2)) - 1 - ‖k‖ ^ 2 * 0
        rw [Scalars.norm_star, norm_one]; field_simp; ring
      · show (0 : ℝ) = (1 + ‖k‖ ^ 2) * (‖star k‖ ^ 2 / (1 + ‖star k‖ ^ 2)) - 0 - ‖k‖ ^ 2 * 1
        rw [Scalars.norm_star]; field_simp; ring
      · show k = (1 + ‖k‖ ^ 2) • ((1 + ‖star k‖ ^ 2)⁻¹ • ((1 : K) * star (star k))) - 0 - ‖k‖ ^ 2 • (0 : K)
        rw [Scalars.norm_star, smul_smul, mul_inv_cancel₀ n0, one_smul, star_star, one_mul, sub_zero, smul_zero, sub_zero]
    rw [e]
    exact S.sub_mem (S.sub_mem (S.smul_mem _ h) h1) (S.smul_mem _ h2)
  have e : m = m.1 • ((1, 0, 0) : Tri K) + m.2.1 • ((0, 1, 0) : Tri K) + ((0, 0, m.2.2) : Tri K) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show m.1 = m.1 * 1 + m.2.1 * 0 + 0; ring
    · show m.2.1 = m.1 * 0 + m.2.1 * 1 + 0; ring
    · show m.2.2 = m.1 • (0 : K) + m.2.1 • (0 : K) + m.2.2; rw [smul_zero, smul_zero, zero_add, zero_add]
  rw [e]
  exact S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ h2)) (k _)

/-- a triple whose form is nonnegative on the points of the plane, and zero at the basis vector `1`, is a
    multiple of `(1, 0, 0)` -/
theorem tri_corner {m : Tri K} (h1 : m.2.1 = 0) (h : ∀ k : K, 0 ≤ triForm (tri 1 k (1 + ‖k‖ ^ 2)) m) : m.2.2 = 0 := by
  by_contra n
  have n2 : 0 < ‖m.2.2‖ ^ 2 := by positivity
  have key : ∀ t : ℝ, 0 ≤ m.1 - 2 * t * ‖m.2.2‖ ^ 2 := by
    intro t
    set k : K := -(t • star m.2.2) with hk
    have N0 : 0 < 1 + ‖k‖ ^ 2 := by positivity
    have e : (1 + ‖k‖ ^ 2) * triForm (tri 1 k (1 + ‖k‖ ^ 2)) m = m.1 - 2 * t * ‖m.2.2‖ ^ 2 := by
      show (1 + ‖k‖ ^ 2) * (‖(1 : K)‖ ^ 2 / (1 + ‖k‖ ^ 2) * m.1 + ‖k‖ ^ 2 / (1 + ‖k‖ ^ 2) * m.2.1 + 2 * re (m.2.2 * star ((1 + ‖k‖ ^ 2)⁻¹ • ((1 : K) * star k)))) = _
      have s : star ((1 + ‖k‖ ^ 2)⁻¹ • ((1 : K) * star k)) = (1 + ‖k‖ ^ 2)⁻¹ • k := by
        rw [Algebra.smul_def, one_mul, StarMul.star_mul, star_star, Scalars.star_real, ← Algebra.commutes, ← Algebra.smul_def]
      have r : re (m.2.2 * k) = -(t * ‖m.2.2‖ ^ 2) := by
        have : m.2.2 * k = (-t) • (m.2.2 * star m.2.2) := by rw [hk, mul_neg, mul_smul_comm, neg_smul]
        rw [this, re_smul, re_mul_star]; ring
      rw [s, mul_smul_comm, re_smul, r, h1, norm_one]; field_simp; ring
    rw [← e]; exact mul_nonneg N0.le (h k)
  have := key ((m.1 + 1) / (2 * ‖m.2.2‖ ^ 2))
  have e : 2 * ((m.1 + 1) / (2 * ‖m.2.2‖ ^ 2)) * ‖m.2.2‖ ^ 2 = m.1 + 1 := by field_simp
  rw [e] at this; linarith

section span

variable [FiniteDimensional ℝ K] {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O) (d : Dense (Submodule.span ℝ M.pure : Set W)) {T : L}
  (ρ : {y : Point L // y.1 ≤ T} → Tri K) (val : ∀ x y, A.p x.1 y.1.1 = triForm (ρ x) (ρ y)) (span : Submodule.span ℝ (Set.range ρ) = ⊤)

variable (at' : ∀ v : W, A.π T v = v → (∀ y : Point L, y.1 ≤ T → A.eff y.1 v = 0) → v = 0)

include d val span at' in
/-- **the dimension of the span of the pure states of a plane**, from triples: a map `ρ` of the points of the
    plane with `p(x, y) = B(ρ(x), ρ(y))` whose values span the triples makes this span isomorphic to the space
    of triples.  It is all that the filter `Φ(T)` fixes. -/
theorem finrank_range : LinearMap.range (A.π T).toLinearMap = Submodule.span ℝ (Set.range fun y : {y : Point L // y.1 ≤ T} => A.st y.1) ∧
    Module.finrank ℝ (LinearMap.range (A.π T).toLinearMap) = 2 + Module.finrank ℝ K := by
  classical
  let I := {y : Point L // y.1 ≤ T}
  let Λ : (I →₀ ℝ) →ₗ[ℝ] W := Finsupp.linearCombination ℝ fun y : I => A.st y.1
  let R : (I →₀ ℝ) →ₗ[ℝ] Tri K := Finsupp.linearCombination ℝ ρ
  -- the values of the propositions of the plane
  have ev : ∀ (c : I →₀ ℝ) (y : I), A.eff y.1.1 (Λ c) = triForm (ρ y) (R c) := by
    intro c y
    have tf : ∀ s : Finset I, triForm (ρ y) (∑ x ∈ s, c x • ρ x) = ∑ x ∈ s, c x * triForm (ρ y) (ρ x) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        have := triForm_smul_right (ρ y) 0 0
        rwa [smul_zero, zero_mul] at this
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, triForm_add_right, triForm_smul_right, ih]
    show A.eff y.1.1 (∑ x ∈ c.support, c x • A.st x.1) = triForm (ρ y) (∑ x ∈ c.support, c x • ρ x)
    rw [map_sum, tf]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_smul, smul_eq_mul, triForm_symm, ← val]; rfl
  have πΛ : ∀ c, A.π T (Λ c) = Λ c := by
    intro c
    show A.π T (∑ x ∈ c.support, c x • A.st x.1) = ∑ x ∈ c.support, c x • A.st x.1
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [map_smul, A.π_of_le T x.2]
  -- the kernels agree
  have ker : LinearMap.ker Λ = LinearMap.ker R := by
    ext c
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro k
      have z : ∀ y : I, triForm (ρ y) (R c) = 0 := fun y => by rw [← ev, k, map_zero]
      -- so the triple is orthogonal to all, and to itself
      have all : ∀ m : Tri K, triForm (R c) m = 0 := by
        intro m
        have hm : m ∈ Submodule.span ℝ (Set.range ρ) := by rw [span]; trivial
        induction hm using Submodule.span_induction with
        | mem x hx => obtain ⟨y, rfl⟩ := hx; rw [triForm_symm]; exact z y
        | zero => have := triForm_smul_right (R c) 0 0; rwa [smul_zero, zero_mul] at this
        | add a b _ _ ha hb => rw [triForm_add_right, ha, hb, add_zero]
        | smul r a _ ha => rw [triForm_smul_right, ha, mul_zero]
      have s := all (R c)
      rw [triForm_self] at s
      have s1 := sq_nonneg (R c).1; have s2 := sq_nonneg (R c).2.1; have s3 := sq_nonneg ‖(R c).2.2‖
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith : (R c).1 ^ 2 = 0)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith : (R c).2.1 ^ 2 = 0)
      · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : ‖(R c).2.2‖ ^ 2 = 0))
    · intro k
      refine at' _ (πΛ c) fun y hy => ?_
      rw [ev c ⟨y, hy⟩, k]
      have := triForm_smul_right (ρ ⟨y, hy⟩) 0 0
      rwa [smul_zero, zero_mul] at this
  -- the span of the pure states
  have top : LinearMap.range R = ⊤ := by rw [Finsupp.range_linearCombination]; exact span
  let E : LinearMap.range Λ ≃ₗ[ℝ] LinearMap.range R := (Λ.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ ker)).trans R.quotKerEquivRange
  have fin : FiniteDimensional ℝ (LinearMap.range Λ) := Module.Finite.equiv E.symm
  have dim : Module.finrank ℝ (LinearMap.range Λ) = 2 + Module.finrank ℝ K := by
    rw [E.finrank_eq, top, finrank_top, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]; ring
  have cl : IsClosed (LinearMap.range Λ : Set W) := (LinearMap.range Λ).closed_of_finiteDimensional
  have rg : LinearMap.range Λ = Submodule.span ℝ (Set.range fun y : I => A.st y.1) := Finsupp.range_linearCombination ℝ
  -- it is the range of the filter
  have eq : LinearMap.range (A.π T).toLinearMap = LinearMap.range Λ := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      have cl' : IsClosed {w : W | A.π T w ∈ (LinearMap.range Λ : Set W)} := cl.preimage (A.π T).continuous
      have sub : (Submodule.span ℝ M.pure : Set W) ⊆ {w : W | A.π T w ∈ (LinearMap.range Λ : Set W)} := by
        show Submodule.span ℝ M.pure ≤ (LinearMap.range Λ).comap (A.π T).toLinearMap
        refine Submodule.span_le.2 fun α hα => ?_
        obtain ⟨x, rfl⟩ := A.exists_st hα
        show A.π T (A.st x) ∈ LinearMap.range Λ
        by_cases k : x.1 ≤ O.perp T
        · rw [A.π_zero T k]; exact Submodule.zero_mem _
        · obtain ⟨y, -, yT, e⟩ := A.π_proj T k
          rw [e, rg]
          exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨y, yT⟩, rfl⟩)
      exact closure_minimal sub cl' (d w)
    · rintro _ ⟨c, rfl⟩
      exact ⟨Λ c, πΛ c⟩
  exact ⟨eq.trans rg, by rw [eq, dim]⟩

include d val span at' in
/-- **the dimension of the span of the face `S_T`**, if the filter `Φ(T)` does not change the states of `S_T` -/
theorem finrank_span_face (id : ∀ α ∈ A.face T, A.π T α = α) : Module.finrank ℝ (Submodule.span ℝ (A.face T)) = 2 + Module.finrank ℝ K := by
  obtain ⟨rg, dim⟩ := finrank_range A d ρ val span at'
  have e : Submodule.span ℝ (A.face T) = LinearMap.range (A.π T).toLinearMap := by
    refine le_antisymm (Submodule.span_le.2 fun α hα => ⟨α, id α hα⟩) ?_
    rw [rg]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, rfl⟩
    exact Submodule.subset_span (A.st_face y.2)
  rw [e, dim]

include d val span at' in
/-- **a state on a plane that excludes `w'` is the pure state of `w`**: positivity leaves no choice, as for a
    positive `2 × 2` matrix with a zero on the diagonal -/
theorem plane_state {w w' : {y : Point L // y.1 ≤ T}} (h1 : ρ w = ((1, 0, 0) : Tri K)) (h2 : ρ w' = ((0, 1, 0) : Tri K)) (all : ∀ k : K, ∃ y, ρ y = tri 1 k (1 + ‖k‖ ^ 2))
    {β : W} (hβ : β ∈ M.cone) (z : A.eff w'.1.1 β = 0) (y : {y : Point L // y.1 ≤ T}) : A.eff y.1.1 β = A.p w.1 y.1.1 * A.eff w.1.1 β := by
  have und : ∀ y : {y : Point L // y.1 ≤ T}, A.eff y.1.1 (A.π T β) = A.eff y.1.1 β := fun y => A.undisturbed y.2 (A.after_effect T y.1.1) β
  -- the triple of the state
  obtain ⟨m, hm⟩ : ∃ m : Tri K, ∀ y, A.eff y.1.1 (A.π T β) = triForm (ρ y) m := by
    have mem : A.π T β ∈ Submodule.span ℝ (Set.range fun y : {y : Point L // y.1 ≤ T} => A.st y.1) := by
      rw [← (finrank_range A d ρ val span at').1]; exact ⟨β, rfl⟩
    generalize A.π T β = b at mem ⊢
    induction mem using Submodule.span_induction with
    | mem u hu => obtain ⟨x, rfl⟩ := hu; exact ⟨ρ x, fun y => (val x y).trans (triForm_symm _ _)⟩
    | zero =>
      refine ⟨0, fun y => ?_⟩
      have := triForm_smul_right (ρ y) 0 0
      rw [smul_zero, zero_mul] at this
      rw [map_zero, this]
    | add a b _ _ ha hb =>
      obtain ⟨m, hm⟩ := ha
      obtain ⟨n, hn⟩ := hb
      exact ⟨m + n, fun y => by rw [map_add, hm, hn, triForm_add_right]⟩
    | smul r a _ ha =>
      obtain ⟨m, hm⟩ := ha
      exact ⟨r • m, fun y => by rw [map_smul, hm, triForm_smul_right, smul_eq_mul]⟩
  have v1 : ∀ n : Tri K, triForm ((1, 0, 0) : Tri K) n = n.1 := fun n => by
    show 1 * n.1 + 0 * n.2.1 + 2 * re (n.2.2 * star (0 : K)) = n.1
    have := re_smul (0 : ℝ) (0 : K)
    rw [zero_smul, zero_mul] at this
    rw [star_zero, mul_zero, this]; ring
  have v2 : ∀ n : Tri K, triForm ((0, 1, 0) : Tri K) n = n.2.1 := fun n => by
    show 0 * n.1 + 1 * n.2.1 + 2 * re (n.2.2 * star (0 : K)) = n.2.1
    have := re_smul (0 : ℝ) (0 : K)
    rw [zero_smul, zero_mul] at this
    rw [star_zero, mul_zero, this]; ring
  have m1 : m.1 = A.eff w.1.1 β := by rw [← und, hm, h1, v1]
  have m2 : m.2.1 = 0 := by rw [← v2, ← h2, ← hm, und, z]
  have m3 : m.2.2 = 0 := tri_corner m2 fun k => by
    obtain ⟨y, hy⟩ := all k
    rw [← hy, ← hm]; exact (A.eff_effect y.1.1 _ (A.π_cone T hβ)).1
  have em : m = m.1 • ((1, 0, 0) : Tri K) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · show m.1 = m.1 * 1; ring
    · show m.2.1 = m.1 * 0; rw [m2]; ring
    · show m.2.2 = m.1 • (0 : K); rw [m3, smul_zero]
  rw [← und, hm, em, triForm_smul_right, triForm_symm, v1, m1, val, h1, v1]
  ring

end span

end dimension

end Postulate

end ChainLaw
