import Geometry.Proofs.States.Tests
import Geometry.Proofs.Spaces.Compose
import Geometry.Words.Algebras

/-!
# From the postulate back to the tests

The postulate gives a test for every pure state (`Postulate.tests`): the proposition of its atom, and the filter of the
complement.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion RightActions

namespace ChainLaw

universe u w

open StateSpace

namespace Postulate

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O)

theorem st_inj {x y : Point L} (h : A.st x = A.st y) : x = y :=
  point_le ((A.p_one x y.1).1 (by show A.eff y.1 (A.st x) = 1; rw [h]; exact A.st_one y))

open Classical in
/-- the atom of a pure state -/
def atom (α : W) : L := if h : ∃ x : Point L, A.st x = α then h.choose.1 else ⊥

theorem atom_st (x : Point L) : A.atom (A.st x) = x.1 := by
  have h : ∃ y : Point L, A.st y = A.st x := ⟨x, rfl⟩
  rw [atom, dif_pos h, A.st_inj h.choose_spec]

variable [FiniteDimensional ℝ W]

/-- the filter of `a` leaves every state as it is that is sure to pass, the mixed ones, too -/
theorem Φ_fix (a : L) {y : W} (hy : y ∈ M.states) (h : A.eff a y = 1) : A.Φ a y = y := by
  let F : Set W := {α | α ∈ M.states ∧ A.eff a α = 1}
  have cv : Convex ℝ M.states := fun α hα β hβ r s hr hs hrs =>
    ⟨M.add_mem (M.smul_mem hr hα.1) (M.smul_mem hs hβ.1), by
      rw [map_add, map_smul, map_smul, hα.2, hβ.2, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hrs]⟩
  have comp : IsCompact F := (isCompact_states M).inter_right (isClosed_eq (A.eff a).continuous continuous_const)
  have conv : Convex ℝ F := cv.inter fun α hα β hβ r s hr hs hrs => by
    show A.eff a (r • α + s • β) = 1
    rw [map_add, map_smul, map_smul, show A.eff a α = 1 from hα, show A.eff a β = 1 from hβ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hrs]
  -- the extreme points of the face are pure
  have ext : F.extremePoints ℝ ⊆ LinearMap.eqLocus (A.Φ a) LinearMap.id := fun α hα => by
    have pure : α ∈ M.pure := by
      refine mem_extremePoints_iff_left.2 ⟨hα.1.1, fun β hβ γ hγ ⟨r, s, hr, hs, hrs, e⟩ => ?_⟩
      have b1 := (effect_state (A.eff_effect a) hβ).2
      have c1 := (effect_state (A.eff_effect a) hγ).2
      have sum : r * A.eff a β + s * A.eff a γ = 1 := by
        rw [← hα.1.2, ← e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have hb : A.eff a β = 1 := by nlinarith
      have hc : A.eff a γ = 1 := by nlinarith
      exact (mem_extremePoints_iff_left.1 hα).2 β ⟨hβ, hb⟩ γ ⟨hγ, hc⟩ ⟨r, s, hr, hs, hrs, e⟩
    exact (A.filter a).F1 α pure (by rw [← A.Φ_eff _ _ pure]; exact hα.1.2)
  have cl : IsClosed (LinearMap.eqLocus (A.Φ a) LinearMap.id : Set W) := Submodule.closed_of_finiteDimensional _
  have mem : y ∈ closure (convexHull ℝ (F.extremePoints ℝ)) := by rw [closure_convexHull_extremePoints comp conv]; exact ⟨hy, h⟩
  exact closure_minimal (convexHull_min ext (Submodule.convex _)) cl mem

theorem e_Φ (a : L) (w : W) : M.e (A.Φ a w) = A.eff a w := by
  have : M.e.toLinearMap ∘ₗ A.Φ a = (A.eff a).toLinearMap := ext_pure (M := M) fun α hα => (A.Φ_eff a α hα).symm
  exact LinearMap.congr_fun this w

/-- **The tests that belong to the postulate** -/
def tests : M.Tests where
  test α := A.eff (A.atom α)
  no α := A.Φ (O.perp (A.atom α))
  effect α _ := A.eff_effect _
  sure α hα := by
    obtain ⟨x, rfl⟩ := A.exists_st hα
    rw [atom_st]; exact A.st_one x
  least α hα f hf h1 w hw := by
    obtain ⟨x, rfl⟩ := A.exists_st hα
    rw [atom_st]
    exact A.ge_of_one x.2.1 hf (fun β hβ hb => by rw [(A.st_iff x hβ).1 hb]; exact h1) w hw
  maps α _ w hw := (A.filter _).pos w hw
  weight α _ w _ := by rw [A.e_Φ, A.perp]; rfl
  alone α _ y hy h := A.Φ_fix _ hy (by
    rw [A.perp]
    show M.e y - A.eff (A.atom α) y = 1
    rw [h, hy.2, sub_zero])

theorem tests_apply (x : Point L) (w : W) : A.tests.test (A.st x) w = A.eff x.1 w := by
  show A.eff (A.atom (A.st x)) w = _
  rw [atom_st]

theorem tests_no (x : Point L) (w : W) : A.tests.no (A.st x) w = A.Φ (O.perp x.1) w := by
  show A.Φ (O.perp (A.atom (A.st x))) w = _
  rw [atom_st]

theorem tests_symmetric (h : ∀ x y : Point L, A.p x y.1 = A.p y x.1) : A.tests.Symmetric := fun α hα β hβ => by
  obtain ⟨x, rfl⟩ := A.exists_st hα
  obtain ⟨y, rfl⟩ := A.exists_st hβ
  rw [tests_apply, tests_apply]; exact h y x

/-- the tests come from the model -/
theorem tests_link : A.Gives A.tests := by
  intro x hx
  obtain ⟨p, rfl⟩ := A.exists_st hx
  exact ⟨p, rfl, fun w => (A.tests_apply p w).symm, fun w => (A.tests_no p w).symm⟩

/-- what their noes leave of a pure state is pure -/
theorem tests_pure_left (x : W) (hx : x ∈ M.pure) (y : W) (hy : y ∈ M.pure) : ∃ r : ℝ, ∃ z ∈ M.pure, A.tests.no x y = r • z := by
  obtain ⟨p, rfl⟩ := A.exists_st hx
  obtain ⟨r, -, z, hz, h⟩ := (A.filter (O.perp p.1)).P1 y hy
  exact ⟨r, z, hz, by rw [tests_no, h]⟩

theorem tests_zero (x y : Point L) : A.tests.test (A.st x) (A.st y) = 0 ↔ y.1 ≤ O.perp x.1 := by
  rw [tests_apply]; exact A.p_zero y x.1

theorem tests_whole (h : ∀ x y : Point L, ∃ z : Point L, ¬ z.1 ≤ O.perp x.1 ∧ ¬ z.1 ≤ O.perp y.1) : A.tests.Whole := by
  intro α hα β hβ
  obtain ⟨x, rfl⟩ := A.exists_st hα
  obtain ⟨y, rfl⟩ := A.exists_st hβ
  obtain ⟨z, h1, h2⟩ := h x y
  exact ⟨A.st z, A.st_pure z, fun k => h1 ((A.tests_zero x z).1 k), fun k => h2 ((A.tests_zero y z).1 k)⟩

theorem tests_three (h : ∃ x y z : Point L, y.1 ≤ O.perp x.1 ∧ z.1 ≤ O.perp x.1 ∧ z.1 ≤ O.perp y.1) : A.tests.Three := by
  obtain ⟨x, y, z, h1, h2, h3⟩ := h
  exact ⟨A.st x, A.st_pure x, A.st y, A.st_pure y, A.st z, A.st_pure z, (A.tests_zero x y).2 h1, (A.tests_zero x z).2 h2, (A.tests_zero y z).2 h3⟩

end Postulate

end ChainLaw
