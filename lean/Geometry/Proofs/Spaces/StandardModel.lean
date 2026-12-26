import Geometry.Proofs.Spaces.ModelStandard
import Geometry.Proofs.Spaces.StandardEffects

/-!
# The Hermitian matrices satisfy the axioms

`Geometry.standard_models`: the propositions are the orthogonal projections, the maps `ρ ↦ P ρ P` are all the
filters, and the projection postulate holds.  So the axioms are not void.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

open Scalars StateSpace

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The lattice -/

theorem std_modular : (std K ι).ortho.Modular := by
  intro P Q hQ
  refine le_antisymm ?_ (le_inf le_sup_right hQ)
  rintro v ⟨h1, h2⟩
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 h1
  have hq' : q ∈ (std K ι).perp P := hQ hq
  have : p ∈ (std K ι).perp P := by have := ((std K ι).perp P).sub_mem h2 hq'; rwa [add_sub_cancel_right] at this
  rw [(std K ι).disj hp this, zero_add]; exact hq

/-- the projection on a smaller subspace -/
theorem prv_prv {P Q : Submodule Kᵐᵒᵖ (ι → K)} (h : P ≤ Q) (v : ι → K) : prv P (prv Q v) = prv P v := by
  have h1 := prv_add P (prv Q v) (v - prv Q v)
  have z : prv P (v - prv Q v) = 0 := by
    refine (std K ι).disj (prv_spec P _).1 ?_
    have a := ((std K ι).perp P).sub_mem ((std K ι).perp_anti h (prv_spec Q v).2) (prv_spec P (v - prv Q v)).2
    rwa [sub_sub_cancel] at a
  rw [z, add_zero, add_sub_cancel] at h1
  exact h1.symm

theorem innC_le {P Q : Submodule Kᵐᵒᵖ (ι → K)} : P ≤ Q ↔ ∀ A ∈ (stdStates K ι).cone, innC P A ≤ innC Q A := by
  constructor
  · intro h A hA
    rw [innC_apply, innC_apply]
    obtain ⟨l, -, e⟩ := (mem_cone.1 hA).decomp
    rw [e]
    clear e
    induction l with
    | nil => rw [List.map_nil, List.sum_nil, inn_zero_left, inn_zero_left]
    | cons v l ih =>
      rw [List.map_cons, List.sum_cons, inn_add_left, inn_add_left, inn_outer, inn_outer, prj_quad, prj_quad]
      refine add_le_add ?_ ih
      rw [← prv_prv h v]; exact prv_len_le _ _
  · intro h v hv
    by_cases v0 : v = 0
    · rw [v0]; exact Submodule.zero_mem _
    have := h _ (rho_state v v0).1
    rw [(innC_one P v v0).2 hv] at this
    exact (innC_one Q v v0).1 (le_antisymm (effect_state (innC_effect Q) (rho_state v v0)).2 this)

theorem innC_inj : Function.Injective (innC (K := K) (ι := ι)) := fun P Q h =>
  le_antisymm (innC_le.2 fun A _ => by rw [h]) (innC_le.2 fun A _ => by rw [h])

theorem innC_perp (P : Submodule Kᵐᵒᵖ (ι → K)) : innC ((std K ι).ortho.perp P) = (stdStates K ι).e - innC P := by
  refine ContinuousLinearMap.ext fun A => ?_
  show innC _ A = (stdStates K ι).e A - innC P A
  rw [innC_apply, innC_apply, std_e, htr_eq, (std K ι).ortho_perp, prj_perp]
  have := inn_add (matL A) (unitH - prj P) (prj P)
  rw [sub_add_cancel] at this; linarith

theorem innC_bot : innC (⊥ : Submodule Kᵐᵒᵖ (ι → K)) = 0 := ContinuousLinearMap.ext fun A => by
  rw [innC_apply, prj_bot, inn_zero_right]; rfl

/-! ### The filters -/

/-- **the filter `ρ ↦ P ρ P`** -/
noncomputable def luders (P : Submodule Kᵐᵒᵖ (ι → K)) : HM K ι →ₗ[ℝ] HM K ι :=
  (matL (K := K) (ι := ι)).symm.toLinearMap ∘ₗ sand (prj P) ∘ₗ (matL (K := K) (ι := ι)).toLinearMap

theorem luders_mat (P : Submodule Kᵐᵒᵖ (ι → K)) (A : HM K ι) : matL (luders P A) = sand (prj P) (matL A) := LinearEquiv.apply_symm_apply _ _

/-- **the filter of a pure state `α`**: `A ↦ Re tr(α A) α` -/
noncomputable def stdFil (α : HM K ι) : HM K ι →ₗ[ℝ] HM K ι where
  toFun A := inn (matL α) (matL A) • α
  map_add' A B := by rw [map_add, inn_add, add_smul]
  map_smul' r A := by rw [map_smul, inn_smul, mul_smul]; rfl

theorem stdFil_apply (α A : HM K ι) : stdFil α A = inn (matL α) (matL A) • α := rfl

theorem smul_rho (u : ι → K) (hu : u ≠ 0) : outer u = Herm.lenSq u • matL (rho u hu) := by rw [rho_mat, outer_eq hu]

/-- the value of a filter at a pure state -/
theorem luders_rho (P : Submodule Kᵐᵒᵖ (ι → K)) (u : ι → K) (hu : u ≠ 0) :
    (prv P u = 0 → luders P (rho u hu) = 0) ∧
    ∀ h : prv P u ≠ 0, luders P (rho u hu) = innC P (rho u hu) • rho (prv P u) h := by
  have e : matL (luders P (rho u hu)) = (Herm.lenSq u)⁻¹ • outer (prv P u) := by
    rw [luders_mat, rho_mat, prj_line hu, map_smul, sand_outer, prj_mulVec]
  refine ⟨fun h => LinearEquiv.injective matL ?_, fun h => LinearEquiv.injective matL ?_⟩
  · rw [e, h, outer_zero, smul_zero, map_zero]
  · rw [e, map_smul, rho_mat, outer_eq h, smul_smul, innC_rho]
    congr 1; rw [div_eq_inv_mul]

/-- the projection on a line, as a multiple of `u` -/
theorem prv_line' {u : ι → K} (hu : u ≠ 0) (w : ι → K) : prv (line K u hu).1 w = u <• (std K ι).co u w :=
  Herm.IsProj.unique (std K ι) (prv_spec _ w) ((std K ι).isProj_line hu w)

theorem co_norm {u : ι → K} (w : ι → K) : ‖(std K ι).co u w‖ ^ 2 = ‖(std K ι).form u w‖ ^ 2 / Herm.lenSq u ^ 2 := by
  unfold Herm.co
  rw [show (std K ι).q u = algebraMap ℝ K (Herm.lenSq u) from std_q u, ← map_inv₀, norm_mul, norm_algebraMap', Real.norm_eq_abs, mul_pow, sq_abs,
    inv_pow, div_eq_inv_mul]

theorem prv_line_len {u : ι → K} (hu : u ≠ 0) (w : ι → K) : Herm.lenSq (prv (line K u hu).1 w) = ‖(std K ι).form u w‖ ^ 2 / Herm.lenSq u := by
  rw [prv_line', lenSq_smul, co_norm]
  have := (lenSq_pos hu).ne'
  field_simp

/-- the filter of a line is the filter of its pure state -/
theorem luders_line (u : ι → K) (hu : u ≠ 0) : luders (line K u hu).1 = stdFil (rho u hu) := by
  have key : sand (prj (line K u hu).1) = (innL (prj (line K u hu).1)).smulRight (prj (line K u hu).1) := by
    have S : LinearMap.eqLocus (sand (prj (line K u hu).1)) ((innL (prj (line K u hu).1)).smulRight (prj (line K u hu).1)) = ⊤ :=
      eq_top_of_lines fun w hw => by
        show sand (prj (line K u hu).1) (prj (line K w hw).1) = inn (prj (line K u hu).1) (prj (line K w hw).1) • prj (line K u hu).1
        rw [prj_line hw, map_smul, sand_outer, prj_mulVec, prv_line', outer_smul, inn_smul, inn_symm, inn_outer, prj_quad, prv_line_len, prj_line hu,
          smul_smul, smul_smul, co_norm]
        congr 1
        have := (lenSq_pos hu).ne'
        field_simp
    exact LinearMap.eqLocus_eq_top.1 S
  refine LinearMap.ext fun A => LinearEquiv.injective matL ?_
  rw [luders_mat, stdFil_apply, map_smul, rho_mat, key]; rfl

theorem inn_luders (P : Submodule Kᵐᵒᵖ (ι → K)) (A : HM K ι) : (stdStates K ι).e (luders P A) = innC P A := by
  rw [std_e, luders_mat, innC_apply, htr_eq]
  -- linear in `A`, so it is enough for rank one
  have : (innL unitH).comp (sand (prj P)) = innL (prj P) := by
    have S : LinearMap.eqLocus ((innL unitH).comp (sand (prj P))) (innL (prj P)) = ⊤ := eq_top_of_lines fun u hu => by
      show inn unitH (sand (prj P) (prj (line K u hu).1)) = inn (prj P) (prj (line K u hu).1)
      rw [prj_line hu, map_smul, sand_outer, prj_mulVec, inn_smul, inn_smul, inn_symm, inn_outer, unit_quad, inn_symm, inn_outer, prj_quad]
    exact LinearMap.eqLocus_eq_top.1 S
  have h := congrArg (fun f : HermMat K ι →ₗ[ℝ] ℝ => f (matL A)) this
  have h : inn unitH (sand (prj P) (matL A)) = inn (prj P) (matL A) := h
  rw [inn_symm, h, inn_symm]

/-- **the maps `ρ ↦ P ρ P` are filters** -/
theorem luders_filter (P : Submodule Kᵐᵒᵖ (ι → K)) : (stdStates K ι).IsFilter stdFil (luders P) where
  pos A hA := by rw [mem_cone, luders_mat]; exact sand_psd _ hA
  le A hA := by rw [inn_luders]; exact (innC_effect P A hA).2
  P1 α hα := by
    obtain ⟨u, hu, rfl⟩ := pure_iff.1 hα
    by_cases h : prv P u = 0
    · exact ⟨0, le_rfl, _, hα, by rw [(luders_rho P u hu).1 h, zero_smul]⟩
    · exact ⟨_, (innC_effect P _ (rho_state u hu).1).1, _, pure_iff.2 ⟨_, h, rfl⟩, (luders_rho P u hu).2 h⟩
  F1 α hα h := by
    obtain ⟨u, hu, rfl⟩ := pure_iff.1 hα
    rw [inn_luders, innC_one] at h
    have e := prv_mem h
    have n : prv P u ≠ 0 := by rw [e]; exact hu
    rw [(luders_rho P u hu).2 n, (innC_one P u hu).2 h, one_smul]
    congr 1
  F2 α hα := by
    obtain ⟨u, hu, rfl⟩ := pure_iff.1 hα
    by_cases h : prv P u = 0
    · rw [(luders_rho P u hu).1 h, map_zero]
    · rw [(luders_rho P u hu).2 h, map_smul, map_smul, map_smul, inn_luders, (innC_one P _ h).2 (prv_spec P u).1, pure_e (pure_iff.2 ⟨_, h, rfl⟩)]
  I1 α hα hn := by
    obtain ⟨u, hu, rfl⟩ := pure_iff.1 hα
    by_cases h : prv P u = 0
    · exact absurd ((luders_rho P u hu).1 h) hn
    have e := (luders_rho P u hu).2 h
    have p0 : innC P (rho u hu) ≠ 0 := by
      rw [innC_rho]; exact div_ne_zero (lenSq_pos h).ne' (lenSq_pos hu).ne'
    have ee : (stdStates K ι).e (luders P (rho u hu)) = innC P (rho u hu) := inn_luders P _
    rw [ee, e, inv_smul_smul₀ p0, stdFil_apply, map_smul, pure_e (pure_iff.2 ⟨_, h, rfl⟩), rho_mat, rho_mat, smul_eq_mul, mul_one, inn_line,
      prj_quad, prv_line_len, form_prv, std_q, norm_algebraMap', Real.norm_eq_abs, sq_abs, innC_rho]
    have := (lenSq_pos h).ne'; have := (lenSq_pos hu).ne'
    field_simp

/-- linear maps that agree at the pure states are equal -/
theorem ext_rho {φ ψ : HM K ι →ₗ[ℝ] HM K ι} (h : ∀ u hu, φ (rho u hu) = ψ (rho u hu)) : φ = ψ := by
  have S : LinearMap.eqLocus (φ ∘ₗ (matL (K := K) (ι := ι)).symm.toLinearMap) (ψ ∘ₗ (matL (K := K) (ι := ι)).symm.toLinearMap) = ⊤ :=
    eq_top_of_lines fun u hu => h u hu
  have e := LinearMap.eqLocus_eq_top.1 S
  refine LinearMap.ext fun A => ?_
  have := congrArg (fun f : HermMat K ι →ₗ[ℝ] HM K ι => f (matL A)) e
  have this : φ (matL.symm (matL A)) = ψ (matL.symm (matL A)) := this
  rwa [LinearEquiv.symm_apply_apply] at this

theorem luders_inj : Function.Injective (luders (K := K) (ι := ι)) := fun P Q h =>
  innC_inj (ContinuousLinearMap.ext fun A => by rw [← inn_luders, h, inn_luders])

section finite

variable [FiniteDimensional ℝ K]

/-- **every filter is one of them** -/
theorem filter_luders {φ : HM K ι →ₗ[ℝ] HM K ι} (h : (stdStates K ι).IsFilter stdFil φ) : ∃ P, luders P = φ := by
  -- the effect `e ∘ φ` as a matrix
  have ef : ((stdStates K ι).e).comp h.toIsOperation.cont ∈ (stdStates K ι).effects := fun A hA => ⟨e_nonneg (h.pos A hA), h.le A hA⟩
  obtain ⟨X, h0, h1, val⟩ := effect_matrix ef
  have val : ∀ A, (stdStates K ι).e (φ A) = inn (matL A) X := val
  let P : Submodule Kᵐᵒᵖ (ι → K) :=
    { carrier := {v | X.1.mulVec v = v}
      add_mem' := fun {u v} hu hv => by show X.1.mulVec (u + v) = u + v; rw [Matrix.mulVec_add, hu, hv]
      zero_mem' := Matrix.mulVec_zero _
      smul_mem' := fun a v hv => by
        show X.1.mulVec (a • v) = a • v
        have := mulVec_smul X.1 v a.unop
        rw [MulOpposite.op_unop] at this
        rw [this, show X.1.mulVec v = v from hv] }
  have mP : ∀ {v}, quad X.1 v = Herm.lenSq v → v ∈ P := by
    intro v hv
    have := h1.null (v := v) (by rw [quad_compl, hv, sub_self])
    have this : ((1 : Matrix ι ι K) - X.1).mulVec v = 0 := this
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at this
    exact this.symm
  refine ⟨P, ext_rho fun u hu => ?_⟩
  have pu := prv_spec P u
  have Xp : X.1.mulVec (prv P u) = prv P u := pu.1
  have lu := lenSq_pos hu
  -- the value at the pure state
  have a1 : (stdStates K ι).e (φ (rho u hu)) = quad X.1 u / Herm.lenSq u := by rw [val, rho_mat, inn_line]
  -- `X` is at least the projection
  have ge : Herm.lenSq (prv P u) ≤ quad X.1 u := by
    have e := quad_vec_add X (prv P u) (u - prv P u)
    have z : mform X.1 (prv P u) (u - prv P u) = 0 := by
      rw [mform_eq, ← form_mulVec, Xp]; exact pu.2 _ pu.1
    have q : quad X.1 (prv P u) = Herm.lenSq (prv P u) := by
      unfold quad; rw [mform_eq, Xp, std_q, re_real]
    rw [add_sub_cancel, z, re_zero, mul_zero, add_zero, q] at e
    rw [e]; linarith [h0 (u - prv P u)]
  obtain ⟨r, r0, β, hβ, eβ⟩ := h.P1 _ (pure_iff.2 ⟨u, hu, rfl⟩)
  have rv : r = quad X.1 u / Herm.lenSq u := by rw [← a1, eβ, map_smul, pure_e hβ, smul_eq_mul, mul_one]
  by_cases rz : r = 0
  · -- both are zero
    have qz : quad X.1 u = 0 := by
      rw [rz, eq_comm, div_eq_zero_iff, or_iff_left lu.ne'] at rv; exact rv
    have pz : prv P u = 0 := lenSq_zero (le_antisymm (by rw [← qz]; exact ge) (lenSq_nonneg _))
    rw [(luders_rho P u hu).1 pz, eβ, rz, zero_smul]
  · obtain ⟨s, hs, rfl⟩ := pure_iff.1 hβ
    -- (F2) puts `s` in `P`
    have f2 := h.F2 _ (pure_iff.2 ⟨u, hu, rfl⟩)
    rw [eβ, map_smul, map_smul, map_smul, pure_e hβ, smul_eq_mul, smul_eq_mul, mul_one, val, rho_mat, inn_line] at f2
    have q1 : quad X.1 s / Herm.lenSq s = 1 := mul_left_cancel₀ rz (by rw [f2, mul_one])
    have sP : s ∈ P := mP ((div_eq_one_iff_eq (lenSq_pos hs).ne').1 q1)
    -- (I1) gives the value
    have n0 : φ (rho u hu) ≠ 0 := fun k => rz (by rw [rv, ← a1, k, map_zero])
    have i1 := h.I1 _ (pure_iff.2 ⟨u, hu, rfl⟩) n0
    rw [a1, ← rv, eβ, inv_smul_smul₀ rz, stdFil_apply, map_smul, pure_e hβ, rho_mat, rho_mat, smul_eq_mul, mul_one, inn_symm, inn_born] at i1
    -- the line of `s` lies in `P`
    have le : (line K s hs).1 ≤ P := (line_le hs).2 sP
    have q2 : quad X.1 u = Herm.lenSq (prv (line K s hs).1 u) := by
      rw [i1] at rv; field_simp at rv; exact rv.symm
    have l1 := prv_len_le (line K s hs).1 (prv P u)
    rw [prv_prv le] at l1
    have eq : Herm.lenSq (prv (line K s hs).1 (prv P u)) = Herm.lenSq (prv P u) := by
      rw [prv_prv le]; exact le_antisymm l1 (by rw [← q2]; exact ge)
    have ps : prv P u ∈ (line K s hs).1 := prv_len_eq eq
    have p0 : prv P u ≠ 0 := fun k => rz (by
      rw [rv, q2, ← prv_prv le, k]
      have : prv (line K s hs).1 (0 : ι → K) = 0 := prv_mem (Submodule.zero_mem _)
      rw [this]; unfold Herm.lenSq; simp)
    have el : (line K _ p0).1 = (line K s hs).1 := ((line K s hs).2.le_iff.1 ((line_le p0).2 ps)).resolve_left (line K _ p0).2.1
    rw [(luders_rho P u hu).2 p0, eβ, innC_rho, rv, q2, ← prv_prv le, eq]
    congr 1
    refine LinearEquiv.injective matL ?_
    rw [rho_mat, rho_mat, el]

/-! ### The projection postulate -/

variable (K ι) in
/-- **The Hermitian matrices satisfy Axioms 2, 4 and 7**, with the subspaces of `Kⁿ` as propositions. -/
noncomputable def stdModel : Postulate (stdStates K ι) (std K ι).ortho where
  sub := subset_rfl
  weak_compact := effects_weak_compact
  convex := effects_convex
  rest _ _ _ h := h
  plane _ _ _ h _ := h
  eff := innC
  range := by
    ext f
    constructor
    · rintro ⟨P, rfl⟩
      by_cases P0 : P = ⊥
      · rw [P0, innC_bot]; exact Set.mem_insert _ _
      · obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff P).1 P0
        exact Set.mem_insert_of_mem _ ⟨innC_extreme P, _, pure_iff.2 ⟨u, u0, rfl⟩, (innC_one P u u0).2 hu⟩
    · rintro (rfl | ⟨h, -⟩)
      · exact ⟨⊥, innC_bot⟩
      · obtain ⟨P, rfl⟩ := extreme_prj h; exact ⟨P, rfl⟩
  le_iff P Q := innC_le
  perp := innC_perp
  modular := std_modular
  atomistic P Q h := fun v hv => by
    by_cases v0 : v = 0
    · rw [v0]; exact Submodule.zero_mem _
    · exact (line_le v0).1 (h (line K v v0) ((line_le v0).2 hv))
  strong P Q _ h := fun v hv => by
    by_cases v0 : v = 0
    · rw [v0]; exact Submodule.zero_mem _
    · exact (innC_one Q v v0).1 (h _ (pure_iff.2 ⟨v, v0, rfl⟩) ((innC_one P v v0).2 hv))
  fil := stdFil
  S1 α hα := by
    obtain ⟨u, hu, rfl⟩ := pure_iff.1 hα
    refine ⟨by rw [← luders_line]; exact luders_filter _, fun β hβ => ?_⟩
    obtain ⟨v, hv, rfl⟩ := pure_iff.1 hβ
    rw [← luders_line, inn_luders, innC_one]
    constructor
    · intro m
      have el : (line K v hv).1 = (line K u hu).1 := ((line K u hu).2.le_iff.1 ((line_le hv).2 m)).resolve_left (line K v hv).2.1
      refine LinearEquiv.injective matL ?_
      rw [rho_mat, rho_mat, el]
    · intro e
      have e := congrArg matL e
      rw [rho_mat, rho_mat] at e
      have h1 := (innC_one (line K v hv).1 v hv).2 (Submodule.mem_span_singleton_self v)
      rw [innC_apply, rho_mat] at h1
      rw [e] at h1
      refine (innC_one _ v hv).1 ?_
      rw [innC_apply, rho_mat, e]; exact h1
  S2 φ hφ := by
    obtain ⟨P, rfl⟩ := filter_luders hφ
    refine ⟨luders ((std K ι).ortho.perp P), luders_filter _, fun A => ?_⟩
    rw [inn_luders, inn_luders, innC_perp]; rfl
  Φ := luders
  Φ_inj := luders_inj
  Φ_range := by
    ext φ
    constructor
    · rintro ⟨P, rfl⟩; exact luders_filter P
    · intro h; exact filter_luders h
  Φ_eff P α _ := (inn_luders P α).symm

/-- the filters and the propositions of the model -/
theorem stdModel_eff (P : Submodule Kᵐᵒᵖ (ι → K)) (A : HM K ι) : (stdModel K ι).eff P A = inn (matL A) (prj P) := innC_apply P A

theorem stdModel_filter (P : Submodule Kᵐᵒᵖ (ι → K)) (A : HM K ι) : (matL ((stdModel K ι).Φ P A)).1 = (prj P).1 * (matL A).1 * (prj P).1 :=
  congrArg Subtype.val (luders_mat P A)

/-- the pure state of the atom `⟨u⟩` in this model -/
theorem stdModel_st (u : ι → K) (hu : u ≠ 0) : (stdModel K ι).st (line K u hu) = rho u hu :=
  (((stdModel K ι).st_iff (line K u hu) (pure_iff.2 ⟨u, hu, rfl⟩)).1 ((innC_one _ u hu).2 (Submodule.mem_span_singleton_self u))).symm

/-- **the probabilities of the model are the Born weights** -/
theorem stdModel_p (u : ι → K) (hu : u ≠ 0) (P : Submodule Kᵐᵒᵖ (ι → K)) : (stdModel K ι).p (line K u hu) P = Herm.lenSq (prv P u) / Herm.lenSq u := by
  unfold PostulateRest.p; rw [stdModel_st]; exact innC_rho P u hu

/-- **it is the standard model** -/
theorem stdModel_standard : IsStandard (stdModel K ι) (fun P : Submodule Kᵐᵒᵖ (ι → K) => P) (matL (K := K) (ι := ι)) where
  emb := ⟨fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  sur P := ⟨P, rfl⟩
  states := by
    ext ρ
    constructor
    · rintro ⟨A, hA, rfl⟩; exact mem_states.1 hA
    · intro h; exact ⟨matL.symm ρ, mem_states.2 (by rw [LinearEquiv.apply_symm_apply]; exact h), LinearEquiv.apply_symm_apply _ _⟩
  eff := stdModel_eff
  filter := stdModel_filter

end finite

end ChainLaw
