import Geometry.Proofs.States.Algebras
import Geometry.Proofs.States.Back

/-!
# Every algebra has such tests

Every Euclidean Jordan algebra has symmetric tests, with the trace as intensity (`EuclideanJordan.tests`).  And every algebra of
the list has three states that exclude one another and no separate parts.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion RightActions

namespace ChainLaw

universe u v w

open StateSpace

/-! ### Euclidean Jordan algebras -/

namespace EuclideanJordan

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (J : EuclideanJordan V)

/-- **the tests of a Euclidean Jordan algebra** -/
def tests : J.spectral.states.Tests := J.spectral.model.tests

theorem tests_symmetric : J.tests.Symmetric := J.spectral.model.tests_symmetric fun x y => by
  show J.spectral.model.eff y.1 (J.spectral.model.st x) = J.spectral.model.eff x.1 (J.spectral.model.st y)
  rw [J.isModel.eff, J.isModel.eff, J.isModel.pure, J.isModel.pure, real_inner_comm]

theorem tests_pure (w : J.spectral.W) : w ∈ J.spectral.states.pure ↔ J.IsMinimal (J.spectral.vec w) := by
  constructor
  · intro hw
    obtain ⟨x, rfl⟩ := J.spectral.pure_iff.1 hw
    rw [Spectral.rho_vec]; exact Idem.point_minimal x
  · intro hw
    obtain ⟨x, hx⟩ := Idem.minimal_point hw
    refine J.spectral.pure_iff.2 ⟨x, J.spectral.vec.injective ?_⟩
    rw [Spectral.rho_vec]; exact hx.symm

theorem tests_formulas {x : J.spectral.W} (hx : x ∈ J.spectral.states.pure) (w : J.spectral.W) :
    J.tests.test x w = ⟪J.spectral.vec x, J.spectral.vec w⟫_ℝ ∧
      J.spectral.vec (J.tests.no x w) = J.U (J.one - J.spectral.vec x) (J.spectral.vec w) := by
  obtain ⟨p, rfl⟩ := J.spectral.model.exists_st hx
  have h : J.spectral.vec (J.spectral.model.st p) = p.1.1 := J.isModel.pure p
  constructor
  · rw [show J.tests.test (J.spectral.model.st p) w = _ from J.spectral.model.tests_apply p w, J.isModel.eff, h, real_inner_comm]; rfl
  · rw [show J.tests.no (J.spectral.model.st p) w = _ from J.spectral.model.tests_no p w, J.isModel.filter, h]; rfl

end EuclideanJordan

/-! ### The algebras of the list -/

section planes

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}

/-- in a projective plane there is a point that is orthogonal to neither of two points -/
theorem Ortho.IsPlane.neither (h : O.IsPlane) (x y : Point L) : ∃ z : Point L, ¬ z.1 ≤ O.perp x.1 ∧ ¬ z.1 ≤ O.perp y.1 := by
  by_cases o : x.1 ≤ O.perp y.1
  · have xy : x ≠ y := fun e => O.point_ne (e ▸ o)
    let G := h.points
    obtain ⟨z, zc, zx, zy⟩ := G.third (G.pole x y) x y
    refine ⟨z, fun k => zy ?_, fun k => zx ?_⟩
    · -- `z` and `y` are orthogonal to `x` and to the pole
      have ne : x ≠ G.pole x y := fun e => G.irrefl (G.pole x y) (by have := G.left xy; rwa [← e] at this ⊢)
      exact (G.unique ne k zc).trans (G.unique ne (G.symm o) (G.symm (G.right xy))).symm
    · have ne : y ≠ G.pole x y := fun e => G.irrefl (G.pole x y) (by have := G.right xy; rwa [← e] at this ⊢)
      exact (G.unique ne k zc).trans (G.unique ne o (G.symm (G.left xy))).symm
  · exact ⟨x, O.point_ne, o⟩

/-- in a projective plane there are three points that are orthogonal to one another -/
theorem Ortho.IsPlane.triple (h : O.IsPlane) : ∃ x y z : Point L, y.1 ≤ O.perp x.1 ∧ z.1 ≤ O.perp x.1 ∧ z.1 ≤ O.perp y.1 := by
  let G := h.points
  obtain ⟨a, -⟩ := G.quad
  obtain ⟨y, yx, -, -⟩ := G.third a a a
  have ne : a ≠ y := fun e => G.irrefl a (by rwa [← e] at yx)
  exact ⟨a, y, G.pole a y, yx, G.left ne, G.right ne⟩

end planes

section matrices

variable (K : Type) [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {n : ℕ}

theorem line_orth {u v : Fin n → K} (hu : u ≠ 0) (hv : v ≠ 0) :
    (line K v hv).1 ≤ (std K (Fin n)).ortho.perp (line K u hu).1 ↔ (std K (Fin n)).form u v = 0 := by
  show Submodule.span Kᵐᵒᵖ {v} ≤ (std K (Fin n)).perp (Submodule.span Kᵐᵒᵖ {u}) ↔ _
  rw [Submodule.span_singleton_le_iff_mem, Herm.mem_perp_span]

variable [FiniteDimensional ℝ K]

/-- **the density matrices of size at least three have such tests** -/
theorem matrices_have_tests (hn : 3 ≤ n) : ∃ T : (stdStates K (Fin n)).Tests, T.Symmetric ∧ T.Whole ∧ T.Three ∧
    T.IsMatrices (matL (K := K) (ι := Fin n)) := by
  classical
  let A := stdModel K (Fin n)
  have S := stdModel_standard (K := K) (ι := Fin n)
  refine ⟨A.tests, A.tests_symmetric fun x y => ?_, A.tests_whole fun x y => ?_, A.tests_three ?_, S.matrices A.tests_link⟩
  · show A.eff y.1 (A.st x) = A.eff x.1 (A.st y)
    rw [S.eff, S.eff, S.pure, S.pure, inn_symm]
  · obtain ⟨u, hu, rfl⟩ := exists_line x
    obtain ⟨v, hv, rfl⟩ := exists_line y
    by_cases o : (std K (Fin n)).form v u = 0
    · have o' : (std K (Fin n)).form u v = 0 := by rw [(std K (Fin n)).symm, o, star_zero]
      have uu : (std K (Fin n)).form u u ≠ 0 := fun k => hu ((std K (Fin n)).aniso u k)
      have vv : (std K (Fin n)).form v v ≠ 0 := fun k => hv ((std K (Fin n)).aniso v k)
      have ne : u + v ≠ 0 := fun k => uu (by
        have := congrArg ((std K (Fin n)).form u) k
        rwa [(std K (Fin n)).add_right, o', add_zero, (std K (Fin n)).zero_right] at this)
      refine ⟨line K (u + v) ne, ?_, ?_⟩
      · rw [line_orth, (std K (Fin n)).add_right, o', add_zero]; exact uu
      · rw [line_orth, (std K (Fin n)).add_right, o, zero_add]; exact vv
    · exact ⟨line K u hu, (std K (Fin n)).ortho.point_ne, by rw [line_orth]; exact o⟩
  · let b : Fin 3 → Fin n → K := fun i => Pi.single (Fin.castLE hn i) 1
    have ne : ∀ i, b i ≠ 0 := fun i k => one_ne_zero (α := K) (by
      have := congrFun k (Fin.castLE hn i)
      simp [b] at this)
    have orth : ∀ i j, i ≠ j → (std K (Fin n)).form (b i) (b j) = 0 := fun i j ij => by
      show ∑ k, star (b i k) * b j k = 0
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases h : k = Fin.castLE hn i
      · have : k ≠ Fin.castLE hn j := fun h' => ij (Fin.castLE_injective hn (h.symm.trans h'))
        simp [b, Pi.single_apply, this]
      · simp [b, Pi.single_apply, h]
    exact ⟨line K (b 0) (ne 0), line K (b 1) (ne 1), line K (b 2) (ne 2), (line_orth K _ _).2 (orth 0 1 (by decide)),
      (line_orth K _ _).2 (orth 0 2 (by decide)), (line_orth K _ _).2 (orth 1 2 (by decide))⟩

end matrices

/-- **the states of `H₃(𝕆)` have such tests** -/
theorem octonions_have_tests : ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
    (M : StateSpace W) (T : M.Tests), T.Symmetric ∧ T.Whole ∧ T.Three ∧ ∃ Θ : W ≃ₗ[ℝ] HO, T.IsOctonions Θ := by
  have fin : FiniteDimensional ℝ octSpectral.W := Module.Finite.equiv octSpectral.vec.symm
  have S : Postulate.IsOctonionic octModel (OrderIso.refl _) octSpectral.vec := by
    refine ⟨fun P => rfl, fun w => ?_, fun P w => ?_, fun P w => ?_⟩
    · show octSpectral.Pos (octSpectral.vec w) ∧ octSpectral.effC ⊤ w = 1 ↔ _
      rw [octSpectral.effC_apply]; exact Iff.rfl
    · exact octSpectral.effC_apply P w
    · rfl
  refine ⟨octSpectral.W, inferInstance, inferInstance, fin, octSpectral.states, octModel.tests, octModel.tests_symmetric fun x y => ?_,
    octModel.tests_whole OL_plane.neither, octModel.tests_three OL_plane.triple, octSpectral.vec, S.octonions octModel.tests_link⟩
  show octModel.eff y.1 (octModel.st x) = octModel.eff x.1 (octModel.st y)
  rw [S.eff, S.eff, S.pure, S.pure, real_inner_comm]

end ChainLaw
