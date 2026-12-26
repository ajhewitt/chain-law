import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Geometry.Proofs.Spaces.StandardStates

/-!
# Pure states, effects and propositions of the Hermitian matrices

The pure states are the projections of rank one, and the extreme effects are the projections.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

open Scalars StateSpace

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Pure states -/

/-- **the pure state of a line** -/
noncomputable def rho (u : ι → K) (hu : u ≠ 0) : HM K ι := matL.symm (prj (line K u hu).1)

theorem rho_mat (u : ι → K) (hu : u ≠ 0) : matL (rho u hu) = prj (line K u hu).1 := LinearEquiv.apply_symm_apply _ _

theorem htr_prj_line {u : ι → K} (hu : u ≠ 0) : htr (prj (line K u hu).1) = 1 := by
  rw [htr_eq, inn_line, unit_quad, div_self (lenSq_pos hu).ne']

theorem rho_state (u : ι → K) (hu : u ≠ 0) : rho u hu ∈ (stdStates K ι).states := by
  rw [mem_states, rho_mat]; exact ⟨prj_psd _, htr_prj_line hu⟩

theorem list_psd (l : List (ι → K)) : Psd (l.map outer).sum := by
  induction l with
  | nil => exact psd_zero
  | cons v l ih => rw [List.map_cons, List.sum_cons]; exact (outer_psd v).add ih

/-- a positive matrix that vanishes on the complement of a line is a multiple of the projection on the line -/
theorem Psd.on_line {B : HermMat K ι} (hB : Psd B) {u : ι → K} (hu : u ≠ 0) (h : inn B (prj ((std K ι).perp (line K u hu).1)) = 0) :
    B = htr B • prj (line K u hu).1 := by
  obtain ⟨l, -, rfl⟩ := hB.decomp
  have key : ∀ l : List (ι → K), inn (l.map outer).sum (prj ((std K ι).perp (line K u hu).1)) = 0 →
      (l.map outer).sum = htr (l.map outer).sum • prj (line K u hu).1 := by
    intro l
    induction l with
    | nil => intro _; rw [List.map_nil, List.sum_nil, show htr (0 : HermMat K ι) = 0 by rw [htr_eq, inn_zero_left], zero_smul]
    | cons v l ih =>
      intro h
      rw [List.map_cons, List.sum_cons, inn_add_left] at h
      have h1 := (outer_psd v).inn_nonneg (prj_psd ((std K ι).perp (line K u hu).1))
      have h2 := (list_psd l).inn_nonneg (prj_psd ((std K ι).perp (line K u hu).1))
      have e1 : inn (outer v) (prj ((std K ι).perp (line K u hu).1)) = 0 := by linarith
      have e2 := ih (by linarith)
      rw [List.map_cons, List.sum_cons, htr_add, htr_outer, add_smul, ← e2]
      congr 1
      rw [inn_outer, prj_quad, prv_perp] at e1
      -- `v` lies on the line
      have z := lenSq_zero e1
      by_cases v0 : v = 0
      · have : Herm.lenSq (0 : ι → K) = 0 := by unfold Herm.lenSq; simp
        rw [v0, outer_zero, this, zero_smul]
      have mem : v ∈ (line K u hu).1 := by rw [sub_eq_zero.1 z]; exact (prv_spec _ v).1
      have e : (line K v v0).1 = (line K u hu).1 := ((line K u hu).2.le_iff.1 ((line_le v0).2 mem)).resolve_left (line K v v0).2.1
      rw [outer_eq v0, e]
  exact key l h

/-- **the pure states are the projections of rank one** -/
theorem pure_iff {α : HM K ι} : α ∈ (stdStates K ι).pure ↔ ∃ u hu, α = rho u hu := by
  constructor
  · intro hα
    obtain ⟨p, t⟩ := mem_states.1 hα.1
    obtain ⟨l, hl, e⟩ := p.decomp
    cases l with
    | nil => rw [e, List.map_nil, List.sum_nil, htr_eq, inn_zero_left] at t; exact absurd t zero_ne_one
    | cons u l =>
      have hu := hl u List.mem_cons_self
      refine ⟨u, hu, ?_⟩
      rw [List.map_cons, List.sum_cons] at e
      set B := (l.map outer).sum with hB
      have pB : Psd B := list_psd l
      have t' := t
      rw [e, htr_add, htr_outer] at t'
      have lu := lenSq_pos hu
      by_cases z : htr B = 0
      · have B0 := pB.eq_zero z
        have l1 : Herm.lenSq u = 1 := by linarith
        refine (LinearEquiv.injective matL ?_)
        rw [rho_mat, e, B0, add_zero, outer_eq hu, l1, one_smul]
      · have bp : 0 < htr B := lt_of_le_of_ne (htr_nonneg pB) (Ne.symm z)
        have sB : matL.symm ((htr B)⁻¹ • B) ∈ (stdStates K ι).states := by
          rw [mem_states, LinearEquiv.apply_symm_apply]
          exact ⟨pB.smul (inv_nonneg.2 bp.le), by rw [htr_smul, inv_mul_cancel₀ z]⟩
        refine (hα.2 (rho_state u hu) sB ⟨Herm.lenSq u, htr B, lu, bp, t', ?_⟩).symm
        refine LinearEquiv.injective matL ?_
        rw [map_add, map_smul, map_smul, rho_mat, LinearEquiv.apply_symm_apply, smul_inv_smul₀ z, ← outer_eq hu, e]
  · rintro ⟨u, hu, rfl⟩
    refine ⟨rho_state u hu, fun x hx y hy hs => ?_⟩
    obtain ⟨a, b, a0, b0, ab, e⟩ := hs
    obtain ⟨px, tx⟩ := mem_states.1 hx
    obtain ⟨py, ty⟩ := mem_states.1 hy
    have ev := congrArg (fun A => inn (matL A) (prj ((std K ι).perp (line K u hu).1))) e
    have ev : a * inn (matL x) (prj ((std K ι).perp (line K u hu).1)) + b * inn (matL y) (prj ((std K ι).perp (line K u hu).1)) = 0 := by
      have := ev
      simp only [map_add, map_smul] at this
      rw [inn_add_left, inn_smul_left, inn_smul_left, rho_mat, inn_line, prj_quad, prv_perp, prv_mem (show u ∈ (line K u hu).1 from Submodule.mem_span_singleton_self u), sub_self] at this
      rw [this]
      have : Herm.lenSq (0 : ι → K) = 0 := by unfold Herm.lenSq; simp
      rw [this, zero_div]
    have h1 := (px.inn_prj ((std K ι).perp (line K u hu).1)).1
    have h2 := (py.inn_prj ((std K ι).perp (line K u hu).1)).1
    have z : inn (matL x) (prj ((std K ι).perp (line K u hu).1)) = 0 := by nlinarith
    refine LinearEquiv.injective matL ?_
    rw [rho_mat, px.on_line hu z, tx, one_smul]

/-- **the Born weight as a value of a proposition at a pure state** -/
theorem innC_rho (P : Submodule Kᵐᵒᵖ (ι → K)) (u : ι → K) (hu : u ≠ 0) : innC P (rho u hu) = Herm.lenSq (prv P u) / Herm.lenSq u := by
  rw [innC_apply, rho_mat, inn_born]

theorem innC_one (P : Submodule Kᵐᵒᵖ (ι → K)) (u : ι → K) (hu : u ≠ 0) : innC P (rho u hu) = 1 ↔ u ∈ P := by
  rw [innC_rho, div_eq_one_iff_eq (lenSq_pos hu).ne']
  exact ⟨prv_len_eq, fun h => by rw [prv_mem h]⟩

/-! ### Effects -/

/-- the form of `1 - X` -/
theorem quad_compl (X : HermMat K ι) (u : ι → K) : quad (unitH - X).1 u = Herm.lenSq u - quad X.1 u := by
  have h := quad_add ((unitH : HermMat K ι) - X).1 X.1 u
  have e : ((unitH : HermMat K ι) - X).1 + X.1 = (unitH : HermMat K ι).1 := congrArg Subtype.val (sub_add_cancel (unitH : HermMat K ι) X)
  rw [e, unit_quad] at h
  linarith

section finite

variable [FiniteDimensional ℝ K]

instance : FiniteDimensional ℝ (HermMat K ι) := inferInstance
instance : FiniteDimensional ℝ (HM K ι) := inferInstanceAs (FiniteDimensional ℝ (HermMat K ι))

/-- **every linear functional is a trace form** -/
theorem exists_matrix (f : HermMat K ι →ₗ[ℝ] ℝ) : ∃ X : HermMat K ι, ∀ A, f A = inn X A := by
  let g : HermMat K ι →ₗ[ℝ] Module.Dual ℝ (HermMat K ι) :=
    { toFun := innL
      map_add' := fun A B => LinearMap.ext fun C => inn_add_left A B C
      map_smul' := fun r A => LinearMap.ext fun C => inn_smul_left r A C }
  have inj : Function.Injective g := (injective_iff_map_eq_zero g).2 fun A hA =>
    inn_zero (congrArg (fun f : Module.Dual ℝ (HermMat K ι) => f A) hA)
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (Subspace.dual_finrank_eq (K := ℝ) (V := HermMat K ι)).symm).1 inj
  obtain ⟨X, hX⟩ := sur f
  exact ⟨X, fun A => by rw [← hX]; rfl⟩

/-- **the effects are the matrices between `0` and `1`** -/
theorem effect_matrix {f : HM K ι →L[ℝ] ℝ} (hf : f ∈ (stdStates K ι).effects) :
    ∃ X : HermMat K ι, Psd X ∧ Psd (unitH - X) ∧ ∀ A, f A = inn (matL A) X := by
  obtain ⟨X, hX⟩ := exists_matrix (f.toLinearMap.comp (matL (K := K) (ι := ι)).symm.toLinearMap)
  have val : ∀ A, f A = inn (matL A) X := fun A => by
    have := hX (matL A)
    rw [inn_symm, ← this]
    show f A = f (matL.symm (matL A)); rw [LinearEquiv.symm_apply_apply]
  have out : ∀ u : ι → K, 0 ≤ quad X.1 u ∧ quad X.1 u ≤ Herm.lenSq u := by
    intro u
    have h := hf (matL.symm (outer u)) (by rw [mem_cone, LinearEquiv.apply_symm_apply]; exact outer_psd u)
    rw [val, std_e, LinearEquiv.apply_symm_apply, inn_outer, htr_outer] at h
    exact h
  refine ⟨X, fun u => (out u).1, fun u => ?_, val⟩
  rw [quad_compl]; linarith [(out u).2]

omit [FiniteDimensional ℝ K] in
/-- and every such matrix is an effect -/
theorem matrix_effect {X : HermMat K ι} (h0 : Psd X) (h1 : Psd (unitH - X)) {f : HM K ι →L[ℝ] ℝ} (hf : ∀ A, f A = inn (matL A) X) :
    f ∈ (stdStates K ι).effects := by
  intro A hA
  have hA : Psd (matL A) := hA
  rw [hf, std_e, htr_eq]
  refine ⟨hA.inn_nonneg h0, ?_⟩
  have := hA.inn_nonneg h1
  have e := inn_add (matL A) (unitH - X) X
  rw [sub_add_cancel] at e; linarith

omit [FiniteDimensional ℝ K] in
theorem innC_effect (P : Submodule Kᵐᵒᵖ (ι → K)) : innC P ∈ (stdStates K ι).effects :=
  matrix_effect (prj_psd P) (by rw [← prj_perp]; exact prj_psd _) (innC_apply P)

omit [FiniteDimensional ℝ K] in
/-- the square of a matrix, as `X 1 X` -/
theorem sand_unit (X : HermMat K ι) : (sand X unitH).1 = X.1 * X.1 := by show X.1 * 1 * X.1 = _; rw [Matrix.mul_one]

omit [FiniteDimensional ℝ K] in
/-- a Hermitian matrix with `X² = X` is a projection -/
theorem idem_prj {X : HermMat K ι} (h : X.1 * X.1 = X.1) : ∃ P, X = prj P := by
  let P : Submodule Kᵐᵒᵖ (ι → K) :=
    { carrier := {v | X.1.mulVec v = v}
      add_mem' := fun {u v} hu hv => by show X.1.mulVec (u + v) = u + v; rw [Matrix.mulVec_add, hu, hv]
      zero_mem' := Matrix.mulVec_zero _
      smul_mem' := fun a v hv => by
        show X.1.mulVec (a • v) = a • v
        have := mulVec_smul X.1 v a.unop
        rw [MulOpposite.op_unop] at this
        rw [this, show X.1.mulVec v = v from hv] }
  refine ⟨P, ext_mulVec fun v => ?_⟩
  rw [prj_mulVec]
  refine Herm.IsProj.unique (std K ι) ⟨?_, fun u hu => ?_⟩ (prv_spec P v)
  · show X.1.mulVec (X.1.mulVec v) = X.1.mulVec v; rw [Matrix.mulVec_mulVec, h]
  · have hu : X.1.mulVec u = u := hu
    rw [(std K ι).sub_right, ← form_mulVec, hu, sub_self]

/-- **an extreme effect is a projection** -/
theorem extreme_prj {f : HM K ι →L[ℝ] ℝ} (hf : f ∈ (stdStates K ι).effects.extremePoints ℝ) : ∃ P, f = innC P := by
  obtain ⟨X, h0, h1, val⟩ := effect_matrix hf.1
  -- the functional of a matrix
  let F : HermMat K ι → (HM K ι →L[ℝ] ℝ) := fun Y => LinearMap.toContinuousLinearMap ((innL Y).comp (matL (K := K) (ι := ι)).toLinearMap)
  have Fv : ∀ Y A, F Y A = inn (matL A) Y := fun Y A => inn_symm _ _
  set S := sand X unitH with hS
  -- `X - X²` is positive
  have d0 : Psd (X - S) := by
    have e : X - S = sand X (unitH - X) + sand (unitH - X) X := by
      refine Subtype.ext ?_
      show X.1 - S.1 = X.1 * (1 - X.1) * X.1 + (1 - X.1) * X.1 * (1 - X.1)
      rw [hS, sand_unit]; noncomm_ring
    rw [e]; exact (sand_psd X h1).add (sand_psd _ h0)
  have s0 : Psd S := sand_psd X psd_unit
  have m1 : F (X + (X - S)) ∈ (stdStates K ι).effects := by
    refine matrix_effect (h0.add d0) ?_ (Fv _)
    have e : unitH - (X + (X - S)) = sand (unitH - X) unitH := by
      refine Subtype.ext ?_
      rw [sand_unit]
      show 1 - (X.1 + (X.1 - S.1)) = (1 - X.1) * (1 - X.1)
      rw [hS, sand_unit]; noncomm_ring
    rw [e]; exact sand_psd _ psd_unit
  have m2 : F S ∈ (stdStates K ι).effects := by
    refine matrix_effect s0 ?_ (Fv _)
    have e : unitH - S = (unitH - X) + (X - S) := by abel
    rw [e]; exact h1.add d0
  have := hf.2 m1 m2 ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    ext A
    show 1 / 2 * F _ A + 1 / 2 * F _ A = f A
    rw [Fv, Fv, val, inn_add]
    have := inn_add (matL A) (X - S) S
    rw [sub_add_cancel] at this
    linarith⟩
  -- so `X² = X`
  have e : X - S = 0 := by
    refine inn_zero ?_
    have := congrArg (fun f : HM K ι →L[ℝ] ℝ => f (matL.symm (X - S))) this
    have this : F (X + (X - S)) (matL.symm (X - S)) = f (matL.symm (X - S)) := this
    rw [Fv, val, LinearEquiv.apply_symm_apply, inn_add] at this
    linarith
  obtain ⟨P, hP⟩ := idem_prj (X := X) (by rw [← sand_unit, ← hS]; exact (congrArg Subtype.val (sub_eq_zero.1 e)).symm)
  exact ⟨P, ContinuousLinearMap.ext fun A => by rw [val, innC_apply, hP]⟩

/-- **and every projection is an extreme effect** -/
theorem innC_extreme (P : Submodule Kᵐᵒᵖ (ι → K)) : innC P ∈ (stdStates K ι).effects.extremePoints ℝ := by
  refine ⟨innC_effect P, fun g hg k hk hs => ?_⟩
  obtain ⟨a, b, a0, b0, ab, e⟩ := hs
  obtain ⟨X, h0, h1, vX⟩ := effect_matrix hg
  obtain ⟨Y, k0, k1, vY⟩ := effect_matrix hk
  have ev : ∀ u : ι → K, a * quad X.1 u + b * quad Y.1 u = Herm.lenSq (prv P u) := by
    intro u
    have := congrArg (fun f : HM K ι →L[ℝ] ℝ => f (matL.symm (outer u))) e
    have this : a * g (matL.symm (outer u)) + b * k (matL.symm (outer u)) = innC P (matL.symm (outer u)) := this
    rwa [vX, vY, innC_apply, LinearEquiv.apply_symm_apply, inn_outer, inn_outer, inn_outer, prj_quad] at this
  -- on `P` the matrix `X` is the identity, on `P^⊥` it is zero
  have on : ∀ u ∈ P, X.1.mulVec u = u := by
    intro u hu
    have h := ev u
    rw [prv_mem hu] at h
    have x1 := h1 u; have y1 := k1 u
    rw [quad_compl] at x1 y1
    have s : a * (Herm.lenSq u - quad X.1 u) + b * (Herm.lenSq u - quad Y.1 u) = 0 := by
      have : (a + b) * Herm.lenSq u = Herm.lenSq u := by rw [ab, one_mul]
      linarith
    have z1 : a * (Herm.lenSq u - quad X.1 u) = 0 := le_antisymm (by linarith [mul_nonneg b0.le y1]) (mul_nonneg a0.le x1)
    have z : quad (unitH - X).1 u = 0 := by rw [quad_compl]; exact (mul_eq_zero.1 z1).resolve_left a0.ne'
    have := h1.null z
    have this : ((1 : Matrix ι ι K) - X.1).mulVec u = 0 := this
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
    exact this.symm
  have off : ∀ u ∈ (std K ι).perp P, X.1.mulVec u = 0 := by
    intro u hu
    have pz : prv P u = 0 := (std K ι).disj (prv_spec P u).1 (by
      have := ((std K ι).perp P).sub_mem hu (prv_spec P u).2
      rwa [sub_sub_cancel] at this)
    have h := ev u
    have l0 : Herm.lenSq (0 : ι → K) = 0 := by unfold Herm.lenSq; simp
    rw [pz, l0] at h
    exact h0.null (by have := h0 u; have := k0 u; nlinarith)
  have : X = prj P := ext_mulVec fun v => by
    conv_lhs => rw [show v = prv P v + (v - prv P v) by abel]
    rw [Matrix.mulVec_add, on _ (prv_spec P v).1, off _ (prv_spec P v).2, add_zero, prj_mulVec]
  exact ContinuousLinearMap.ext fun A => by rw [vX, this, innC_apply]

end finite

end ChainLaw
