import Shared.Space.Basic

/-!
# Spaces with many orthogonal vectors

If there are `n + 1` nonzero vectors that are orthogonal to one another, any `n` vectors are orthogonal to
another nonzero one.  So a space of dimension at least three has the property `Big`, and a form restricts to
subspaces.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] (H : Herm D V)

/-- **the restriction of a form to a subspace** -/
def sub (S : Submodule Dᵐᵒᵖ V) : Herm D S where
  form u v := H.form u v
  add_right u v w := H.add_right _ _ _
  smul_right u v a := H.smul_right _ _ _
  symm u v := H.symm _ _
  aniso v h := Subtype.ext (H.aniso _ h)

omit [StarRing D] in
theorem finrank_self : Module.finrank Dᵐᵒᵖ D = 1 :=
  finrank_eq_one (1 : D) one_ne_zero fun w => ⟨MulOpposite.op w, one_mul w⟩

omit [StarRing D] in
theorem finite_self : Module.Finite Dᵐᵒᵖ D := FiniteDimensional.of_finrank_pos (by rw [finrank_self]; exact one_pos)

omit [StarRing D] in
theorem finite_vecs (ι : Type*) [Fintype ι] : Module.Finite Dᵐᵒᵖ (ι → D) :=
  have : Module.Finite Dᵐᵒᵖ D := finite_self
  Module.Finite.pi

omit [StarRing D] in
theorem finrank_vecs (ι : Type*) [Fintype ι] : Module.finrank Dᵐᵒᵖ (ι → D) = Fintype.card ι := by
  have : Module.Finite Dᵐᵒᵖ D := finite_self
  rw [Module.finrank_pi_fintype]; simp [finrank_self]

/-- `n` vectors are orthogonal to a nonzero vector of a subspace of dimension greater than `n`. -/
theorem exists_perp_of_lt {n : ℕ} (P : Submodule Dᵐᵒᵖ V) [FiniteDimensional Dᵐᵒᵖ P] (h : n < Module.finrank Dᵐᵒᵖ P)
    (w : Fin n → V) : ∃ t ∈ P, t ≠ 0 ∧ ∀ i, H.form (w i) t = 0 := by
  let f : P →ₗ[Dᵐᵒᵖ] (Fin n → D) :=
    { toFun := fun t i => H.form (w i) t
      map_add' := fun s t => funext fun i => H.add_right _ _ _
      map_smul' := fun c t => funext fun i => H.smul_right (w i) (t : V) c.unop }
  by_contra k
  push Not at k
  have inj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro t ht
    by_contra t0
    obtain ⟨i, hi⟩ := k t t.2 fun e => t0 ((Submodule.mem_bot _).2 (Subtype.ext e))
    exact hi (congrFun (LinearMap.mem_ker.1 ht) i)
  have : Module.Finite Dᵐᵒᵖ (Fin n → D) := finite_vecs _
  have := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_vecs, Fintype.card_fin] at this
  omega

/-- vectors that are orthogonal to one another are independent -/
theorem independent {ι : Type*} [Fintype ι] {s : ι → V} (s0 : ∀ i, s i ≠ 0) (o : ∀ i j, i ≠ j → H.form (s i) (s j) = 0) :
    LinearIndependent Dᵐᵒᵖ s := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 : H.form (s i) (∑ j, g j • s j) = H.q (s i) * (g i).unop := by
    have h2 : ∀ T : Finset ι, H.form (s i) (∑ j ∈ T, g j • s j) = ∑ j ∈ T, H.form (s i) (s j) * (g j).unop := by
      intro T
      induction T using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty, H.zero_right]
      | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, H.add_right, ih]; congr 1; exact H.smul_right _ _ (g a).unop
    rw [h2, Finset.sum_eq_single i]
    · rfl
    · intro j _ ji; rw [o i j ji.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hg, H.zero_right] at h1
  have := (mul_eq_zero.1 h1.symm).resolve_left (H.q_ne (s0 i))
  exact MulOpposite.unop_injective this

/-- **`n` vectors are orthogonal to another one, if `n + 1` vectors are orthogonal to one another.** -/
theorem exists_perp {n : ℕ} {s : Fin (n + 1) → V} (s0 : ∀ i, s i ≠ 0) (o : ∀ i j, i ≠ j → H.form (s i) (s j) = 0)
    (w : Fin n → V) : ∃ t, t ≠ 0 ∧ ∀ i, H.form (w i) t = 0 := by
  have : FiniteDimensional Dᵐᵒᵖ (Submodule.span Dᵐᵒᵖ (Set.range s)) := FiniteDimensional.span_of_finite _ (Set.finite_range s)
  obtain ⟨t, -, h⟩ := H.exists_perp_of_lt (Submodule.span Dᵐᵒᵖ (Set.range s))
    (by rw [finrank_span_eq_card (H.independent s0 o), Fintype.card_fin]; exact Nat.lt_succ_self n) w
  exact ⟨t, h⟩

/-- three vectors that are orthogonal to one another -/
theorem big_of_three {a b c : V} (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (ab : H.form a b = 0) (ac : H.form a c = 0)
    (bc : H.form b c = 0) : H.Big := by
  intro u v
  obtain ⟨t, t0, h⟩ := H.exists_perp (n := 2) (s := ![a, b, c]) (fun i => by fin_cases i <;> assumption)
    (fun i j ij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | assumption | exact H.symm0 (by assumption)) ![u, v]
  exact ⟨t, t0, h 0, h 1⟩

/-- four vectors that are orthogonal to one another: any three vectors are orthogonal to another one -/
theorem perp_three {a b c d : V} (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (ab : H.form a b = 0) (ac : H.form a c = 0)
    (ad : H.form a d = 0) (bc : H.form b c = 0) (bd : H.form b d = 0) (cd : H.form c d = 0) (u v w : V) :
    ∃ t, t ≠ 0 ∧ H.form u t = 0 ∧ H.form v t = 0 ∧ H.form w t = 0 := by
  obtain ⟨t, t0, h⟩ := H.exists_perp (n := 3) (s := ![a, b, c, d]) (fun i => by fin_cases i <;> assumption)
    (fun i j ij => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | assumption | exact H.symm0 (by assumption)) ![u, v, w]
  exact ⟨t, t0, h 0, h 1, h 2⟩

end ChainLaw.Herm
