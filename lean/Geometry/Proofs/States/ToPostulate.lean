import Geometry.Proofs.States.Algebra
import Geometry.Proofs.States.Transport
import Geometry.Proofs.Spaces.JordanModel

/-!
# From tests with symmetric probabilities to the projection postulate

The idempotents of the Jordan algebra are the propositions.  They form the lattice, and the postulate holds with the purity.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw

namespace EuclideanJordan.Idem

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {J : EuclideanJordan V} [FiniteDimensional ℝ V]

/-- the product with a minimal idempotent `p`, by the filters of `p` and `1 - p` -/
theorem product (p : Point J.Idem) (v : V) :
    J.mul p.1.1 v = (1 / 2 : ℝ) • (v + ⟪p.1.1, v⟫_ℝ • p.1.1 - J.U (J.one - p.1.1) v) := by
  have h1 : ⟪p.1.1, v⟫_ℝ • p.1.1 = J.U p.1.1 v := by
    rw [point_line p (mul_U p.1.2 v), U_sym, U_of_one p.1.2, real_inner_comm]
  rw [h1, U_apply, U_apply]
  simp only [map_sub, LinearMap.sub_apply, J.one_mul]
  module

end EuclideanJordan.Idem

namespace StateSpace.Tests

universe w

open EuclideanJordan

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {M : StateSpace W} {T : M.Tests}

/-- **The postulate comes out.**  The propositions are the idempotents of the Jordan algebra; the test for a pure state is the
    proposition of a minimal idempotent, and what its no leaves is the filter of the complement. -/
theorem exists_postulate (hS : T.Symmetric) :
    ∃ (V : Type w) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V) (J : EuclideanJordan V)
      (φ : W ≃ₗ[ℝ] V) (A : Postulate M (Idem.ortho (J := J))), J.IsModel A (OrderIso.refl _) φ ∧
      (∀ x, x ∈ M.pure ↔ J.IsMinimal (φ x)) ∧
      ∀ x ∈ M.pure, ∃ p : Point J.Idem, p.1.1 = φ x ∧ A.st p = x ∧ (∀ w, A.eff p.1 w = T.test x w) ∧
        ∀ w, A.Φ (Idem.ortho.perp p.1) w = T.no x w := by
  obtain ⟨V, _, _, _, J, φ, hc, he, hx⟩ := exists_algebra hS
  let Ψ : W ≃L[ℝ] J.spectral.W := (φ.trans J.spectral.vec.symm).toContinuousLinearEquiv
  have vec : ∀ w, J.spectral.vec (Ψ w) = φ w := fun w => J.spectral.vec.apply_symm_apply _
  have iso : IsIso M J.spectral.states Ψ :=
    { cone := fun w => by rw [hc, Spectral.mem_cone, Idem.pos_iff, vec]
      e := fun w => by rw [he, Spectral.e_apply, vec]; rfl }
  let A := J.spectral.model.transport iso
  have eff : ∀ (a : J.Idem) w, A.eff a w = ⟪φ w, a.1⟫_ℝ := fun a w => by
    show J.spectral.model.eff a (Ψ w) = _
    rw [J.isModel.eff, vec]; rfl
  have filter : ∀ (a : J.Idem) w, φ (A.Φ a w) = J.U a.1 (φ w) := fun a w => by
    show φ (Ψ.symm (J.spectral.model.Φ a (Ψ w))) = _
    rw [← vec, Ψ.apply_symm_apply, J.isModel.filter, vec]; rfl
  have pure : ∀ x, x ∈ M.pure ↔ J.IsMinimal (φ x) := fun x => by
    rw [iso.pure, J.spectral.pure_iff]
    constructor
    · rintro ⟨p, hp⟩
      have := congrArg J.spectral.vec hp
      rw [vec, Spectral.rho_vec] at this
      rw [this]; exact Idem.point_minimal p
    · intro h
      obtain ⟨p, hp⟩ := Idem.minimal_point h
      exact ⟨p, J.spectral.vec.injective (by rw [vec, Spectral.rho_vec]; exact hp.symm)⟩
  have st : ∀ (p : Point J.Idem) x, x ∈ M.pure → p.1.1 = φ x → A.st p = x := fun p x hx' hp =>
    ((A.st_iff p hx').1 (by rw [eff, hp]; exact (by rw [← hp]; exact Idem.point_self p))).symm
  refine ⟨V, _, _, _, J, φ, A, ⟨fun a => rfl, fun α => ?_, fun p => ?_, eff, filter⟩, pure, fun x hx' => ?_⟩
  · show α ∈ M.cone ∧ M.e α = 1 ↔ _
    rw [hc, he]
  · obtain ⟨x, hx'⟩ := φ.surjective p.1.1
    have : x ∈ M.pure := (pure x).2 (by rw [hx']; exact Idem.point_minimal p)
    rw [st p x this hx'.symm, hx']; rfl
  · obtain ⟨p, hp⟩ := Idem.minimal_point ((pure x).1 hx')
    refine ⟨p, hp, st p x hx' hp, fun w => ?_, fun w => φ.injective ?_⟩
    · rw [eff, hp, (hx x hx' w).1, real_inner_comm]
    · have h1 := (hx x hx' w).2
      rw [← hp, Idem.product p, hp, ← (hx x hx' w).1] at h1
      have h2 := smul_right_injective V (show (1 / 2 : ℝ) ≠ 0 by norm_num) h1
      rw [filter]
      show J.U (J.one - p.1.1) (φ w) = _
      rw [map_sub, map_add, map_smul] at h2
      rw [hp]
      exact sub_right_injective h2

end StateSpace.Tests

end ChainLaw
