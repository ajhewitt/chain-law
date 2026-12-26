import Geometry.Premises
import Geometry.Proofs.Spaces.HermMore

/-!
# The state space of the Hermitian matrices

A part of `Geometry.standard_models`: the Hermitian matrices over `ℝ`, `ℂ` or `ℍ`, with the positive matrices as
cone, the trace as intensity and the base norm, satisfy Axiom 2.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

open Scalars

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Positive matrices and the trace -/

theorem Psd.add {A B : HermMat K ι} (hA : Psd A) (hB : Psd B) : Psd (A + B) := fun u => by
  show 0 ≤ quad (A.1 + B.1) u; rw [quad_add]; exact add_nonneg (hA u) (hB u)
theorem Psd.smul {r : ℝ} (h : 0 ≤ r) {A : HermMat K ι} (hA : Psd A) : Psd (r • A) := fun u => by
  show 0 ≤ quad (r • A.1) u; rw [quad_smul]; exact mul_nonneg h (hA u)
theorem psd_zero : Psd (0 : HermMat K ι) := fun u => by
  unfold quad; rw [mform_eq, show ((0 : HermMat K ι).1).mulVec u = 0 from Matrix.zero_mulVec u, (std K ι).zero_right, re_zero]
theorem psd_unit : Psd (unitH : HermMat K ι) := fun u => by rw [unit_quad]; exact lenSq_nonneg u

/-- the trace form is nonnegative on positive matrices -/
theorem Psd.inn_nonneg {A B : HermMat K ι} (hA : Psd A) (hB : Psd B) : 0 ≤ inn A B := by
  obtain ⟨l, -, rfl⟩ := hA.decomp
  have : ∀ l : List (ι → K), 0 ≤ inn (l.map outer).sum B := by
    intro l
    induction l with
    | nil => rw [List.map_nil, List.sum_nil, inn_zero_left]
    | cons u l ih => rw [List.map_cons, List.sum_cons, inn_add_left, inn_outer]; exact add_nonneg (hB u) ih
  exact this l

theorem htr_nonneg {A : HermMat K ι} (hA : Psd A) : 0 ≤ htr A := by rw [htr_eq]; exact hA.inn_nonneg psd_unit

/-- a positive matrix with trace zero is zero -/
theorem Psd.eq_zero {A : HermMat K ι} (hA : Psd A) (h : htr A = 0) : A = 0 := by
  obtain ⟨l, hl, rfl⟩ := hA.decomp
  have key : ∀ l : List (ι → K), (∀ u ∈ l, u ≠ 0) → htr (l.map outer).sum = 0 → l = [] := by
    intro l
    cases l with
    | nil => intro _ _; rfl
    | cons u l =>
      intro hl h
      exfalso
      rw [List.map_cons, List.sum_cons, htr_eq, inn_add_left, ← htr_eq, ← htr_eq, htr_outer] at h
      have p : Psd (l.map outer).sum := by
        clear h hl
        induction l with
        | nil => exact psd_zero
        | cons v l ih => rw [List.map_cons, List.sum_cons]; exact (outer_psd v).add ih
      have := htr_nonneg p
      have := lenSq_pos (hl u List.mem_cons_self)
      linarith
  rw [key l hl h]; rfl

/-- the values at a projection are between zero and the trace -/
theorem Psd.inn_prj {A : HermMat K ι} (hA : Psd A) (P : Submodule Kᵐᵒᵖ (ι → K)) : 0 ≤ inn A (prj P) ∧ inn A (prj P) ≤ htr A := by
  refine ⟨hA.inn_nonneg (prj_psd P), ?_⟩
  have h := hA.inn_nonneg (prj_psd ((std K ι).perp P))
  have e : prj P + prj ((std K ι).perp P) = unitH := by rw [prj_perp]; abel
  have := inn_add A (prj P) (prj ((std K ι).perp P))
  rw [e, ← htr_eq] at this
  linarith

/-! ### The base norm -/

/-- the values `tr B + tr C` over the decompositions `A = B - C` into positive matrices -/
def parts (A : HermMat K ι) : Set ℝ := {r | ∃ B C : HermMat K ι, Psd B ∧ Psd C ∧ A = B - C ∧ r = htr B + htr C}

theorem parts_ne (A : HermMat K ι) : (parts A).Nonempty := by
  obtain ⟨r, r0, h⟩ := exists_shift A
  exact ⟨_, A + r • unitH, r • unitH, h, psd_unit.smul r0, by abel, rfl⟩

theorem parts_nonneg {A : HermMat K ι} {r : ℝ} (h : r ∈ parts A) : 0 ≤ r := by
  obtain ⟨B, C, hB, hC, -, rfl⟩ := h; exact add_nonneg (htr_nonneg hB) (htr_nonneg hC)

theorem parts_bdd (A : HermMat K ι) : BddBelow (parts A) := ⟨0, fun _ h => parts_nonneg h⟩

/-- **the base norm** -/
noncomputable def base (A : HermMat K ι) : ℝ := sInf (parts A)

theorem base_nonneg (A : HermMat K ι) : 0 ≤ base A := le_csInf (parts_ne A) fun _ h => parts_nonneg h

theorem base_le {B C : HermMat K ι} (hB : Psd B) (hC : Psd C) : base (B - C) ≤ htr B + htr C := csInf_le (parts_bdd _) ⟨B, C, hB, hC, rfl, rfl⟩

theorem base_lt {A : HermMat K ι} {r : ℝ} (h : base A < r) : ∃ B C : HermMat K ι, Psd B ∧ Psd C ∧ A = B - C ∧ htr B + htr C < r := by
  obtain ⟨s, ⟨B, C, hB, hC, e, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (parts_ne A) h
  exact ⟨B, C, hB, hC, e, lt⟩

theorem inn_le_base (A : HermMat K ι) (P : Submodule Kᵐᵒᵖ (ι → K)) : |inn A (prj P)| ≤ base A := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨B, C, hB, hC, e, lt⟩ := base_lt (A := A) (r := base A + ε) (by linarith)
  have h1 := hB.inn_prj P; have h2 := hC.inn_prj P
  have : inn A (prj P) = inn B (prj P) - inn C (prj P) := by
    have := inn_add_left A C (prj P)
    rw [e, sub_add_cancel, ← e] at this; linarith
  rw [this, abs_le]; constructor <;> linarith

theorem base_zero_iff {A : HermMat K ι} (h : base A = 0) : A = 0 := by
  refine quad_ext fun u => ?_
  have z : quad (0 : HermMat K ι).1 u = 0 := by
    unfold quad; rw [mform_eq, show ((0 : HermMat K ι).1).mulVec u = 0 from Matrix.zero_mulVec u, (std K ι).zero_right, re_zero]
  by_cases hu : u = 0
  · rw [hu]; unfold quad; rw [mform_eq, mform_eq, (std K ι).zero_left, (std K ι).zero_left]
  have := inn_le_base A (line K u hu).1
  rw [h, inn_symm, inn_line] at this
  have := abs_nonpos_iff.1 this
  rw [div_eq_zero_iff, or_iff_left (lenSq_pos hu).ne'] at this
  rw [z, this]

theorem base_neg (A : HermMat K ι) : base (-A) = base A := by
  have : ∀ A : HermMat K ι, parts A ⊆ parts (-A) := by
    rintro A r ⟨B, C, hB, hC, rfl, rfl⟩
    exact ⟨C, B, hC, hB, by abel, add_comm _ _⟩
  have e : parts (-A) = parts A := le_antisymm (by have := this (-A); rwa [neg_neg] at this) (this A)
  unfold base; rw [e]

theorem htr_add (A B : HermMat K ι) : htr (A + B) = htr A + htr B := by rw [htr_eq, htr_eq, htr_eq, inn_add_left]
theorem htr_smul (r : ℝ) (A : HermMat K ι) : htr (r • A) = r * htr A := by rw [htr_eq, htr_eq, inn_smul_left]

theorem base_add (A B : HermMat K ι) : base (A + B) ≤ base A + base B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨A₁, A₂, h1, h2, e, lt⟩ := base_lt (A := A) (r := base A + ε / 2) (by linarith)
  obtain ⟨B₁, B₂, k1, k2, e', lt'⟩ := base_lt (A := B) (r := base B + ε / 2) (by linarith)
  have := base_le (h1.add k1) (h2.add k2)
  rw [show A₁ + B₁ - (A₂ + B₂) = A + B by rw [e, e']; abel, htr_add, htr_add] at this
  linarith

theorem base_zero : base (0 : HermMat K ι) = 0 := by
  refine le_antisymm ?_ (base_nonneg _)
  have := base_le (psd_zero (K := K) (ι := ι)) psd_zero
  have z : htr (0 : HermMat K ι) = 0 := by rw [htr_eq, inn_zero_left]
  rwa [sub_zero, z, add_zero] at this

theorem base_smul (r : ℝ) (A : HermMat K ι) : base (r • A) ≤ |r| * base A := by
  -- begin with nonnegative numbers
  have key : ∀ {r : ℝ}, 0 ≤ r → ∀ A : HermMat K ι, base (r • A) ≤ r * base A := by
    intro r r0 A
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨B, C, hB, hC, e, lt⟩ := base_lt (A := A) (r := base A + ε / (r + 1)) (lt_add_of_pos_right _ (by positivity))
    have := base_le (hB.smul r0) (hC.smul r0)
    have e' : r • B - r • C = r • A := by rw [e]; exact (smul_sub r B C).symm
    rw [e', htr_smul, htr_smul] at this
    have h1 : r * (ε / (r + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left lt.le r0]
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h]; exact key h A
  · rw [abs_of_nonpos h]
    have := key (neg_nonneg.2 h) A
    have e' : -r • A = -(r • A) := neg_smul r A
    rwa [e', base_neg] at this

variable (K ι) in
/-- **the Hermitian matrices with the base norm**, as a type of its own -/
def HM : Type _ := HermMat K ι

noncomputable instance : AddCommGroup (HM K ι) := inferInstanceAs (AddCommGroup (HermMat K ι))
noncomputable instance : Module ℝ (HM K ι) := inferInstanceAs (Module ℝ (HermMat K ι))

/-- an element of this type as a matrix -/
noncomputable def matL : HM K ι ≃ₗ[ℝ] HermMat K ι := LinearEquiv.refl ℝ (HermMat K ι)

noncomputable instance : NormedAddCommGroup (HM K ι) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun A : HM K ι => base (matL A)
      map_zero' := by rw [map_zero]; exact base_zero
      add_le' := fun A B => by rw [map_add]; exact base_add _ _
      neg' := fun A => by rw [map_neg]; exact base_neg _
      eq_zero_of_map_eq_zero' := fun A h => (LinearEquiv.map_eq_zero_iff matL).1 (base_zero_iff h) }

theorem norm_eq_base (A : HM K ι) : ‖A‖ = base (matL A) := rfl

noncomputable instance : NormedSpace ℝ (HM K ι) where
  norm_smul_le r A := by rw [norm_eq_base, norm_eq_base, map_smul, Real.norm_eq_abs]; exact base_smul r _

/-- **the proposition `P`** as a continuous linear functional: `A ↦ Re tr(P A)` -/
noncomputable def innC (P : Submodule Kᵐᵒᵖ (ι → K)) : HM K ι →L[ℝ] ℝ :=
  ((innL (prj P)).comp (matL (K := K) (ι := ι)).toLinearMap).mkContinuous 1 fun A => by
    rw [Real.norm_eq_abs, one_mul, norm_eq_base]
    show |inn (prj P) (matL A)| ≤ _
    rw [inn_symm]; exact inn_le_base _ P

theorem innC_apply (P : Submodule Kᵐᵒᵖ (ι → K)) (A : HM K ι) : innC P A = inn (matL A) (prj P) := inn_symm _ _

theorem innC_top (A : HM K ι) : innC ⊤ A = htr (matL A) := by rw [innC_apply, prj_top, htr_eq]

variable (K ι) in
/-- **Axiom 2 for the Hermitian matrices**: the positive matrices, the trace, and the base norm -/
noncomputable def stdStates : StateSpace (HM K ι) where
  cone := {A | Psd (matL A)}
  e := innC ⊤
  add_mem {A B} h h' := by show Psd (matL (A + B)); rw [map_add]; exact Psd.add h h'
  smul_mem {r A} h h' := by show Psd (matL (r • A)); rw [map_smul]; exact Psd.smul h h'
  closed := by
    have : {A : HM K ι | Psd (matL A)} = ⋂ u : {u : ι → K // u ≠ 0}, {A | 0 ≤ innC (line K u.1 u.2).1 A} := by
      ext A
      rw [Set.mem_iInter]
      constructor
      · intro h u
        show 0 ≤ innC _ A
        rw [innC_apply]; exact (Psd.inn_prj h _).1
      · intro h u
        by_cases hu : u = 0
        · rw [hu]; unfold quad; rw [mform_eq, (std K ι).zero_left, re_zero]
        have := h ⟨u, hu⟩
        have this : 0 ≤ innC (line K u hu).1 A := this
        rw [innC_apply, inn_symm, inn_line] at this
        have k := mul_nonneg this (lenSq_pos hu).le
        rwa [div_mul_cancel₀ _ (lenSq_pos hu).ne'] at k
    rw [this]
    exact isClosed_iInter fun u => isClosed_le continuous_const (innC _).continuous
  norm_le {A B} hA hB := by rw [norm_eq_base, innC_top, innC_top, map_sub]; exact base_le hA hB
  norm_lt {A r} h := by
    obtain ⟨B, C, hB, hC, e, lt⟩ := base_lt h
    refine ⟨matL.symm B, by show Psd (matL _); rw [LinearEquiv.apply_symm_apply]; exact hB, matL.symm C,
      by show Psd (matL _); rw [LinearEquiv.apply_symm_apply]; exact hC, ?_, ?_⟩
    · rw [← map_sub, ← e, LinearEquiv.symm_apply_apply]
    · rw [innC_top, innC_top, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; exact lt

theorem mem_cone {A : HM K ι} : A ∈ (stdStates K ι).cone ↔ Psd (matL A) := Iff.rfl

theorem mem_states {A : HM K ι} : A ∈ (stdStates K ι).states ↔ Psd (matL A) ∧ htr (matL A) = 1 :=
  and_congr_right fun _ => by rw [← innC_top]; rfl

theorem std_e (A : HM K ι) : (stdStates K ι).e A = htr (matL A) := innC_top A

end ChainLaw
