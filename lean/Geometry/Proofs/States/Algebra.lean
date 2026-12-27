import Geometry.Proofs.States.Frames
import Geometry.Proofs.States.Jordan

/-!
# From tests with symmetric probabilities to the purity and to a Jordan algebra

`Geometry.purity`: what a no leaves of a pure state is pure.  `Geometry.jordan_algebra`: the states are those of a Euclidean
Jordan algebra.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.StateSpace.Tests

universe w

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {M : StateSpace W} {T : M.Tests}

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- the cone over the states, in the space with the inner product -/
def toCone (hS : T.Symmetric) (φ : W ≃ₗ[ℝ] V) (hφ : ∀ v w, ⟪φ v, φ w⟫_ℝ = T.form v w) (e : W)
    (he : T.form e = M.e.toLinearMap) : StateCone V :=
  have hin : ∀ v w, ⟪v, w⟫_ℝ = T.form (φ.symm v) (φ.symm w) := fun v w => by rw [← hφ, φ.apply_symm_apply, φ.apply_symm_apply]
  { C := {w | φ.symm w ∈ M.cone}
    one := φ e
    pure := {w | φ.symm w ∈ M.pure}
    T := fun x => φ.toLinearMap ∘ₗ T.no (φ.symm x) ∘ₗ φ.symm.toLinearMap
    closed := by
      have : FiniteDimensional ℝ V := φ.finiteDimensional
      exact M.closed.preimage φ.symm.toLinearMap.continuous_of_finiteDimensional
    zero_mem := by simpa using M.zero_mem
    add_mem := fun hv hw => by simpa using M.add_mem hv hw
    smul_mem := fun hr hv => by simpa using M.smul_mem hr hv
    nonneg := fun hv hw => by rw [hin]; exact form_nonneg hS hv hw
    pure_mem := fun hx => pure_cone hx
    self := fun hx => by rw [hin, form_left hS hx, hat_self hx]
    one_pure := fun {x} hx => by rw [hin, φ.symm_apply_apply, he]; exact pure_e hx
    spec := fun v => by
      obtain ⟨t, c, ht, hu, ev⟩ := decompose hS (φ.symm v)
      refine ⟨t.map φ.toEquiv.toEmbedding, fun x => c (φ.symm x), ?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hx
        simpa using ht.1 y hy
      · intro x hx y hy hne
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hy
        have hab : a ≠ b := fun h => hne (by rw [h])
        rw [hin]
        simp only [Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv, LinearEquiv.symm_apply_apply]
        rw [form_left hS (ht.1 a ha), ht.2 a ha b hb hab]
      · rw [Finset.sum_map]
        simp only [Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv]
        rw [← map_sum]
        congr 1
        refine sub_eq_zero.1 (eq_zero hS ?_)
        rw [map_sub, he, hu, map_sum, sub_eq_zero]
        exact Finset.sum_congr rfl fun y hy => form_left hS (ht.1 y hy)
      · rw [Finset.sum_map]
        simp only [Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv, LinearEquiv.symm_apply_apply]
        rw [← φ.apply_symm_apply v, ev, map_sum]
        exact Finset.sum_congr rfl fun y _ => by rw [map_smul]
    T_mem := fun hx hv => by simpa using no_mem (T := T) hx hv
    T_symm := fun {x} hx v w => by
      rw [hin, hin]
      simpa using no_symm hS hx (φ.symm v) (φ.symm w)
    T_fix := fun {x v} hx hv h => by
      rw [hin, form_left hS hx] at h
      simp [T.no_fix hx hv h]
    T_self := fun {x} hx => by simp [no_self hS hx]
    T_one := fun {x} hx => by
      have h : T.no (φ.symm x) e = e - φ.symm x := sub_eq_zero.1 (eq_zero hS (LinearMap.ext fun w => by
        have h1 := LinearMap.congr_fun (u_no (T := T) hx) w
        rw [LinearMap.comp_apply, LinearMap.sub_apply] at h1
        rw [map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, no_symm hS hx, he, h1, form_left hS hx, LinearMap.zero_apply]
        ring))
      simp [h] }

/-- **What the no to `x` leaves of another pure state is pure.** -/
theorem purity (hS : T.Symmetric) {x y : W} (hx : x ∈ M.pure) (hy : y ∈ M.pure) (hne : x ≠ y) :
    ∃ r : ℝ, 0 < r ∧ ∃ z ∈ M.pure, T.no x y = r • z := by
  obtain ⟨e, he⟩ := exists_unit hS
  obtain ⟨V, _, _, φ, hφ⟩ := exists_space T.form (form_comm hS) (form_pos hS)
  have : FiniteDimensional ℝ V := φ.finiteDimensional
  obtain ⟨h1, z, hz, h⟩ := StateCone.purity (S := toCone hS φ hφ e he) (x := φ x) (y := φ y)
    (by simpa [toCone] using hx) (by simpa [toCone] using hy) (fun h => hne (φ.injective h))
  refine ⟨1 - ⟪φ x, φ y⟫_ℝ, by linarith, φ.symm z, hz, ?_⟩
  have h2 := congrArg φ.symm h
  simpa [toCone] using h2

/-- **The states are those of a Euclidean Jordan algebra.** -/
theorem exists_algebra (hS : T.Symmetric) :
    ∃ (V : Type w) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : FiniteDimensional ℝ V) (J : EuclideanJordan V)
      (φ : W ≃ₗ[ℝ] V), (∀ v, v ∈ M.cone ↔ ∃ a, φ v = J.mul a a) ∧ (∀ v, M.e v = ⟪φ v, J.one⟫_ℝ) ∧
      ∀ x ∈ M.pure, ∀ v, T.test x v = ⟪φ x, φ v⟫_ℝ ∧
        J.mul (φ x) (φ v) = (1 / 2 : ℝ) • φ (v + T.test x v • x - T.no x v) := by
  obtain ⟨e, he⟩ := exists_unit hS
  obtain ⟨V, _, _, φ, hφ⟩ := exists_space T.form (form_comm hS) (form_pos hS)
  have : FiniteDimensional ℝ V := φ.finiteDimensional
  refine ⟨V, _, _, this, (toCone hS φ hφ e he).jordan, φ, fun v => ?_, fun v => ?_, fun x hx v => ⟨?_, ?_⟩⟩
  · rw [← StateCone.mem_iff_square]
    simp [toCone]
  · change M.e v = ⟪φ v, φ e⟫_ℝ
    rw [hφ, form_comm hS, he]; rfl
  · rw [hφ, form_left hS hx]; rfl
  · have hx' : φ x ∈ (toCone hS φ hφ e he).pure := by simpa [toCone] using hx
    change (toCone hS φ hφ e he).mul (φ x) (φ v) = _
    rw [StateCone.mul_left hx', StateCone.L_apply, hφ, form_left hS hx, hat_apply]
    simp [toCone]

end ChainLaw.StateSpace.Tests
