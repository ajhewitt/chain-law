import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Positivity
import Shared.Grade.Grade
import Shared.Plane.PlaneTable

/-!
# From grades on the points to grades on the plane

A grade that is given on the points of a plane extends to the lattice of its subspaces, by the values at
the Sasaki projections.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

namespace PGrade

open PointPlane

variable {X : Type u} {G : PointPlane X} (g : PGrade G)

open Classical in
/-- the values at all elements of the plane, for a point `a` -/
def ext (a : X) : G.Lat → ℝ
  | .bot => 0
  | .pt y => g.g a y
  | .ln c => if a = c then 0 else g.g a (G.foot c a)
  | .top => 1

/-- **The grade on the plane** -/
def toLat (x : Point G.Lat) (P : G.Lat) : ℝ := g.ext (G.pointEquiv.symm x) P

variable {g}

theorem toLat_pt (a : X) (P : G.Lat) : g.toLat ⟨.pt a, G.isAtom_pt a⟩ P = g.ext a P := by
  unfold toLat; rw [symm_pt]

theorem ext_ln_self (c : X) : g.ext c (.ln c) = 0 := if_pos rfl

theorem ext_ln {a c : X} (ac : a ≠ c) : g.ext a (.ln c) = g.g a (G.foot c a) := if_neg ac

theorem foot_ne {a c : X} (ac : a ≠ c) : g.g a (G.foot c a) ≠ 0 := by
  rw [Ne, g.zero]
  intro k
  have h1 : G.orth (G.foot c a) c := persp_on (G.irrefl c) ac
  have h2 : G.orth (G.foot c a) (G.pole a c) := persp_line (G.irrefl c) ac
  rw [← G.unique ac (G.symm k) h1] at h2
  exact G.irrefl _ h2

theorem toLat_grade : G.lat.IsGrade g.toLat := by
  refine ⟨fun x P => ?_, fun x P => ?_, fun x P => ?_, fun x P Q hQ hx y hy => ?_⟩
  · obtain ⟨a, rfl⟩ := exists_pt x
    rw [toLat_pt]
    cases P with
    | bot => exact le_rfl
    | pt y => exact g.nonneg _ _
    | ln c =>
      by_cases ac : a = c
      · rw [ac, ext_ln_self]
      · rw [ext_ln ac]; exact g.nonneg _ _
    | top => exact zero_le_one
  · obtain ⟨a, rfl⟩ := exists_pt x
    rw [toLat_pt]
    cases P with
    | bot => exact zero_le_one
    | pt y => exact g.le_one _ _
    | ln c =>
      by_cases ac : a = c
      · rw [ac, ext_ln_self]; exact zero_le_one
      · rw [ext_ln ac]; exact g.le_one _ _
    | top => exact le_rfl
  · obtain ⟨a, rfl⟩ := exists_pt x
    rw [toLat_pt]
    cases P with
    | bot => exact iff_of_true rfl (G.le_top' _)
    | pt y => exact g.zero a y
    | ln c =>
      show _ ↔ a = c
      by_cases ac : a = c
      · rw [ac, ext_ln_self]; exact iff_of_true rfl rfl
      · rw [ext_ln ac]; exact iff_of_false (foot_ne ac) ac
    | top => exact iff_of_false one_ne_zero id
  · obtain ⟨a, rfl⟩ := exists_pt x
    obtain ⟨f, rfl⟩ := exists_pt y
    rw [toLat_pt, toLat_pt, toLat_pt]
    cases P with
    | bot =>
      cases Q with
      | bot => exact (zero_mul _).symm
      | pt y => exact absurd hQ id
      | ln y => exact absurd hQ id
      | top => exact absurd hQ id
    | pt b =>
      have cb : f = b := by
        have : (Lat.pt f : G.Lat) ≤ .pt b := by
          have : (Lat.pt f : G.Lat) = _ := hy
          rw [this]; exact inf_le_right
        exact this
      cases Q with
      | bot => exact (mul_zero _).symm
      | pt y =>
        have hQ : y = b := hQ
        show g.g a y = g.g a b * g.g f y
        rw [cb, hQ, g.self, mul_one]
      | ln y => exact absurd hQ id
      | top => exact absurd hQ id
    | ln c =>
      have ac : a ≠ c := hx
      have fc : G.orth f c := by
        have : (Lat.pt f : G.Lat) ≤ .ln c := by
          have : (Lat.pt f : G.Lat) = _ := hy
          rw [this]; exact inf_le_right
        exact this
      have e : f = G.foot c a := by
        have h1 : (Lat.pt f : G.Lat) ≤ .ln (G.pole a c) := by
          have e : (Lat.pt f : G.Lat) = (.pt a ⊔ .pt c) ⊓ .ln c := hy
          rw [e, G.sup_pt ac]; exact inf_le_left
        exact persp_unique (G.irrefl c) ac fc h1
      have e1 : g.ext a (.ln c) = g.g a f := by rw [ext_ln ac, e]
      rw [e1]
      cases Q with
      | bot => exact (mul_zero _).symm
      | pt y =>
        have yc : G.orth y c := hQ
        show g.g a y = g.g a f * g.g f y
        rw [e]; exact g.chain ac yc
      | ln c' =>
        have hQ : c' = c := hQ
        subst hQ
        have fne : f ≠ c' := G.ne_of_orth fc
        rw [e1, ext_ln fne, show G.foot c' f = f from persp_self (G.irrefl c') fc, g.self, mul_one]
      | top => exact absurd hQ id
    | top =>
      have : (Lat.pt f : G.Lat) = .pt a := by
        have e : (Lat.pt f : G.Lat) = (.pt a ⊔ .bot) ⊓ .top := hy
        rw [e]; show (Lat.pt a ⊔ ⊥ : G.Lat) ⊓ ⊤ = _; rw [sup_bot_eq, inf_top_eq]
      have fa : f = a := by injection this
      show _ = 1 * _
      rw [fa, one_mul]

end PGrade

end ChainLaw
