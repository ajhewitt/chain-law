import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Geometry.Proofs.Grades.Subgroup
import Shared.Grade.Interpolate

/-!
# Translations are projectivities, and similarities extend

A part of `Geometry.line_as_space`: the
translation by a point of the line is the restriction of a composition of perspectivities, and a similarity of a
dense part of a Hilbert space extends to a similarity of the space.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

/-! ### Similarities of a dense part -/

/-- **A similarity of a dense part of a Hilbert space extends**, and in one way only, to a map `x ↦ κ A x + c`
    with `A` linear and isometric. -/
theorem similarity_extends {Y E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {ι : Y → E} (dense : DenseRange ι) (σ : Y → Y) {κ : ℝ} (κ0 : 0 < κ)
    (h : ∀ x y, ‖ι (σ x) - ι (σ y)‖ = κ * ‖ι x - ι y‖) : ∃ (A : E →ₗᵢ[ℝ] E) (c : E), (∀ x, ι (σ x) = κ • A (ι x) + c) ∧
      ∀ F : E → E, Continuous F → (∀ x, F (ι x) = ι (σ x)) → ∀ z, F z = κ • A z + c := by
  let _ : PseudoMetricSpace Y := PseudoMetricSpace.induced ι inferInstance
  have ui : IsUniformInducing ι := ⟨rfl⟩
  have dY : ∀ x y : Y, dist x y = ‖ι x - ι y‖ := fun x y => dist_eq_norm _ _
  let f : Y → E := fun x => κ⁻¹ • ι (σ x)
  have fi : Isometry f := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dY, ← smul_sub, norm_smul, h, Real.norm_of_nonneg (inv_nonneg.2 κ0.le), inv_mul_cancel_left₀ κ0.ne']
  let g : E → E := (ui.isDenseInducing dense).extend f
  have gc : Continuous g := (uniformContinuous_uniformly_extend ui dense fi.uniformContinuous).continuous
  have ge : ∀ x, g (ι x) = f x := uniformly_extend_of_ind ui dense fi.uniformContinuous
  have gi : Isometry g := Isometry.of_dist_eq fun a b => by
    refine isClosed_property2 dense (p := fun a b => dist (g a) (g b) = dist a b) ?_ (fun x y => ?_) a b
    · exact isClosed_eq ((gc.comp continuous_fst).dist (gc.comp continuous_snd)) continuous_dist
    · rw [ge, ge, fi.dist_eq, dY, dist_eq_norm]
  let A := gi.affineIsometryOfStrictConvexSpace
  have val : ∀ z, g z = A.linearIsometry z + g 0 := fun z => by
    have := A.map_vadd 0 z
    rw [vadd_eq_add, add_zero] at this
    exact this
  have key : ∀ z, κ • g z = κ • A.linearIsometry z + κ • g 0 := fun z => by rw [← smul_add, ← val]
  have ext : ∀ x, κ • g (ι x) = ι (σ x) := fun x => by rw [ge]; exact smul_inv_smul₀ κ0.ne' _
  refine ⟨A.linearIsometry, κ • g 0, fun x => by rw [← key, ext], fun F hF e z => ?_⟩
  rw [← key]
  exact congrFun (dense.equalizer hF (gc.const_smul κ) (funext fun x => (e x).trans (ext x).symm)) z

/-! ### Translations -/

open PointPlane

variable {X : Type*} {G : PointPlane X}

/-- **The translation by a point of the line is the restriction of a composition of perspectivities that fixes
    `b`.** -/
theorem PGrade.Mid.translation {g : PGrade G} (h : g.Mid) {l b : X} (hb : G.orth b l) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : g.Chart l b → E}
    (iso : letI := h.metric hb; ∀ x y, ‖ι x - ι y‖ = dist x y) (dense : DenseRange ι) {o : g.Chart l b} (ho : ι o = 0) :
    ((∀ x y, ∃ z, ι z = ι x + ι y) ∧ ∀ x, ∃ z, ι z = -ι x) ∧
    ∀ k : g.Chart l b, ∃ τ, G.IsProj l l τ ∧ τ b = b ∧ ∀ x : g.Chart l b, ∃ y : g.Chart l b, y.1 = τ x.1 ∧ ι y = ι x + ι k := by
  let _ := h.metric hb
  obtain ⟨R, S, T, -, sur', -, -, proj⟩ := h.exists_interp hb 2 1 le_rfl one_pos (by norm_num)
  refine ⟨T.subgroup iso dense ho sur', fun k => ?_⟩
  obtain ⟨u, hu⟩ := sur' o k
  obtain ⟨P, -, hP, -, Pb, -, eP, -⟩ := proj u
  obtain ⟨P', Q', -, hQ, -, Qb, eP', bQ⟩ := proj o
  refine ⟨fun x => P (Q' x), .comp hQ hP, by show P (Q' b) = b; rw [Qb, Pb], fun x => ?_⟩
  obtain ⟨q1, q2, q3⟩ := bQ x
  let v : g.Chart l b := ⟨Q' x.1, q1, q2⟩
  have hv : T.f o v = x := Subtype.ext ((eP' v).trans q3)
  exact ⟨T.f u v, eP v, by rw [T.add iso dense ho, hu, hv, add_comm]⟩

end ChainLaw
