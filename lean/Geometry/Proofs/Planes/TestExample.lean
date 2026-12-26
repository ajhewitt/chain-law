import Geometry.Proofs.Planes.TestMain

/-!
# Condition (a) of `Geometry.test_spaces` cannot be dropped

The tests `{a, b, c}` and `{a, b, d}` form an algebraic test space whose logic is the Boolean algebra with eight
elements, a product of three two-element lattices.  But `c` lies below the class of `d`, and there is no family
of weights with (S) and (C).
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

namespace TestSpace

namespace TwoTests

/-- the tests `{0, 1, 2}` and `{0, 1, 3}` -/
def S : TestSpace (Fin 4) where
  tests := {E | E = {0, 1, 2} ∨ E = {0, 1, 3}}
  ne E hE := by rcases hE with rfl | rfl <;> exact ⟨0, by decide⟩
  cover x := by
    fin_cases x
    · exact ⟨{0, 1, 2}, .inl rfl, by decide⟩
    · exact ⟨{0, 1, 2}, .inl rfl, by decide⟩
    · exact ⟨{0, 1, 2}, .inl rfl, by decide⟩
    · exact ⟨{0, 1, 3}, .inr rfl, by decide⟩

/-- complementary events, in a form that can be computed -/
def C (A B : Finset (Fin 4)) : Prop := Disjoint A B ∧ (A ∪ B = {0, 1, 2} ∨ A ∪ B = {0, 1, 3})

instance (A B : Finset (Fin 4)) : Decidable (C A B) := by unfold C; infer_instance

theorem compl_iff {A B : Finset (Fin 4)} : S.Compl A B ↔ C A B := by
  unfold Compl C
  have e : (fun a b => Classical.propDecidable (a = b) : DecidableEq (Fin 4)) = instDecidableEqFin 4 := Subsingleton.elim _ _
  rw [e]; rfl

theorem union_eq' (A G : Finset (Fin 4)) : (@Union.union _ (@Finset.instUnion _ fun a b => Classical.propDecidable (a = b)) A G) = A ∪ G := by
  have e : (fun a b => Classical.propDecidable (a = b) : DecidableEq (Fin 4)) = instDecidableEqFin 4 := Subsingleton.elim _ _
  rw [e]

theorem alg : ∀ A B D E : Finset (Fin 4), C A D → C B D → C A E → C B E := by decide +kernel

theorem algebraic : S.Algebraic := by
  rintro A B ⟨D, h1, h2⟩ E h3
  rw [compl_iff] at *
  exact alg A B D E h1 h2 h3

/-- `c` lies below the class of `d` -/
theorem below : out algebraic 2 ≤ out algebraic 3 ∧ (2 : Fin 4) ≠ 3 := by
  refine ⟨(cls_le algebraic).2 ⟨∅, Finset.disjoint_empty_right _, {0, 1}, ?_, ?_⟩, by decide⟩
  · rw [compl_iff, union_eq']; decide
  · rw [compl_iff]; decide

/-- **no family of weights with (S) and (C)** -/
theorem no_family : ¬ ∃ δ, IsFamily algebraic δ := fun ⟨_, D⟩ => below.2 (D.sep _ _ below.1)

/-! ### The logic -/

/-- the two-element lattice -/
def two : Ortho Bool := ⟨fun b => !b, fun {P Q} h => by revert P Q; decide, by decide, by decide⟩

theorem two_isTwo : two.IsTwo := ⟨by decide, by decide⟩

/-- the element of `2³` that an event gives -/
def g (A : Finset (Fin 4)) : Fin 3 → Bool := ![decide (0 ∈ A), decide (1 ∈ A), decide (2 ∈ A ∨ 3 ∈ A)]

/-- an event for every element of `2³` -/
def back (f : Fin 3 → Bool) : Finset (Fin 4) := (Finset.univ : Finset (Fin 4)).filter fun x => (x = 0 ∧ f 0) ∨ (x = 1 ∧ f 1) ∨ (x = 2 ∧ f 2)

theorem f1 : ∀ A B D : Finset (Fin 4), C A D → C B D → g A = g B := by decide +kernel
theorem f2 : ∀ f : Fin 3 → Bool, ∃ D, C (back f) D := by decide +kernel
theorem f3 : ∀ f : Fin 3 → Bool, g (back f) = f := by decide +kernel
theorem f4 : ∀ A D : Finset (Fin 4), C A D → ∃ E, C A E ∧ C (back (g A)) E := by decide +kernel
theorem f5 : ∀ A D : Finset (Fin 4), C A D → ∀ i, g D i = !(g A i) := by decide +kernel
theorem f6 : ∀ A B D E : Finset (Fin 4), C A D → C B E → (∀ i, g A i ≤ g B i) → ∃ G, Disjoint A G ∧ ∃ K, C (A ∪ G) K ∧ C B K := by decide +kernel
theorem f7 : ∀ A G B K : Finset (Fin 4), Disjoint A G → C (A ∪ G) K → C B K → ∀ i, g A i ≤ g B i := by decide +kernel

theorem ev_iff {A : Finset (Fin 4)} : S.IsEvent A ↔ ∃ D, C A D :=
  ⟨fun h => by obtain ⟨D, hD⟩ := h.exists_compl; exact ⟨D, compl_iff.1 hD⟩, fun ⟨_, hD⟩ => (compl_iff.2 hD).event⟩

theorem le_iff' {A B : Finset (Fin 4)} (hA : S.IsEvent A) (hB : S.IsEvent B) : g A ≤ g B ↔ cls algebraic A hA ≤ cls algebraic B hB := by
  rw [cls_le]
  constructor
  · intro k
    obtain ⟨D, hD⟩ := ev_iff.1 hA
    obtain ⟨E, hE⟩ := ev_iff.1 hB
    obtain ⟨G, d, K, h1, h2⟩ := f6 A B D E hD hE k
    exact ⟨G, d, K, by rw [compl_iff, union_eq']; exact h1, compl_iff.2 h2⟩
  · rintro ⟨G, d, K, h1, h2⟩
    rw [compl_iff, union_eq'] at h1
    exact f7 A G B K d h1 (compl_iff.1 h2)

/-- the logic as `2³` -/
def toFun : S.Logic algebraic → Fin 3 → Bool :=
  Quotient.lift (fun A : S.Event => g A.1) fun A B ⟨D, h1, h2⟩ => f1 A.1 B.1 D (compl_iff.1 h1) (compl_iff.1 h2)

/-- **the logic is the product of three two-element lattices** -/
def rep : Rep algebraic (fun _ : Fin 3 => Bool) fun _ => two where
  e :=
    { toFun := toFun
      invFun := fun f => cls algebraic (back f) (ev_iff.2 (f2 f))
      left_inv := fun P => by
        obtain ⟨A, hA, rfl⟩ := exists_rep algebraic P
        obtain ⟨D, hD⟩ := ev_iff.1 hA
        obtain ⟨E, h1, h2⟩ := f4 A D hD
        exact (cls_eq algebraic).2 ⟨E, compl_iff.2 h2, compl_iff.2 h1⟩
      right_inv := f3
      map_rel_iff' := fun {P Q} => by
        obtain ⟨A, hA, rfl⟩ := exists_rep algebraic P
        obtain ⟨B, hB, rfl⟩ := exists_rep algebraic Q
        exact le_iff' hA hB }
  perp P i := by
    obtain ⟨A, hA, rfl⟩ := exists_rep algebraic P
    obtain ⟨D, hD⟩ := hA.exists_compl
    rw [compl_cls algebraic hD]
    exact f5 A D (compl_iff.1 hD) i

/-- **(b) holds, but (a) does not** -/
theorem isProduct : IsProduct algebraic := ⟨3, fun _ => Bool, fun _ => inferInstance, fun _ => inferInstance, fun _ => two, fun _ => .inl two_isTwo, ⟨rep⟩⟩

end TwoTests

end TestSpace

end ChainLaw
