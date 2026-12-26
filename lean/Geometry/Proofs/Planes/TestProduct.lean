import Geometry.Proofs.Planes.Factors
import Geometry.Proofs.Planes.TestLogic

/-!
# The logic of a test space with a family of weights is a finite product

One direction of `Geometry.test_spaces`: if an algebraic test space with finite tests carries a family of
weights with (S) and (C), its logic is the product of finitely many factors, and the family is a transition
probability on each.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

/-! ### Orthogonal sets of points of a factor -/

namespace Ortho

variable {F : Type u} [Lattice F] [BoundedOrder F] {O : Ortho F}

theorem orth_symm {P Q : F} (h : P ≤ O.perp Q) : Q ≤ O.perp P := by have := O.anti h; rwa [O.invol] at this

/-- the probability of the join of points that are orthogonal to one another -/
theorem IsTransition.finset_sup (f : O.Feet) {w : Point F → F → ℝ} (hw : O.IsTransition w) (x : Point F) {ι : Type*} (B : Finset ι) (g : ι → Point F)
    (o : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (g a).1 ≤ O.perp (g b).1) : w x (B.sup fun i => (g i).1) = ∑ i ∈ B, w x (g i).1 := by
  classical
  induction B using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty, Finset.sum_empty, hw.zero_iff, O.perp_bot]; exact le_top
  | insert a B ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha, hw.sup f, ih fun a ha b hb => o a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)]
    refine orth_symm (Finset.sup_le fun b hb => ?_)
    exact o b (Finset.mem_insert_of_mem hb) a (Finset.mem_insert_self _ _) fun e => ha (e ▸ hb)

/-- `x ∨ (Q ∧ x^⊥) = Q` for `x ≤ Q` -/
theorem Modular.sup_inf (m : O.Modular) {P Q : F} (h : P ≤ Q) : P ⊔ (Q ⊓ O.perp P) = Q := by
  have := m P (O.perp Q) (O.anti h)
  have := congrArg O.perp this
  rw [O.perp_inf, O.perp_sup, O.invol, O.invol] at this
  rw [sup_comm, inf_comm]; exact this

/-- **every element is the join of finitely many points that are orthogonal to one another** -/
theorem Regular.exists_orth (h : O.Regular) (Q : F) : ∃ B : Finset (Point F), (∀ a ∈ B, ∀ b ∈ B, a ≠ b → a.1 ≤ O.perp b.1) ∧ B.sup (fun a => a.1) = Q := by
  classical
  have wf : WellFounded fun a b : F => O.perp a > O.perp b := InvImage.wf O.perp h.wf.wf
  induction Q using wf.induction with
  | _ Q ih =>
    by_cases k : Q = ⊥
    · exact ⟨∅, by simp, by rw [Finset.sup_empty, k]⟩
    obtain ⟨x, hx⟩ : ∃ x : Point F, x.1 ≤ Q := by
      by_contra j
      push Not at j
      exact k (le_bot_iff.1 (h.atomistic _ _ fun x hx => absurd hx (j x)))
    have lt : O.perp (Q ⊓ O.perp x.1) > O.perp Q := by
      refine lt_of_le_of_ne (O.anti inf_le_left) fun e => ?_
      have e : Q = Q ⊓ O.perp x.1 := by have := congrArg O.perp e; rwa [O.invol, O.invol] at this
      have : x.1 ≤ O.perp x.1 := hx.trans (e.le.trans inf_le_right)
      exact x.2.1 (le_bot_iff.1 ((le_inf le_rfl this).trans (O.disj x.1).le))
    obtain ⟨B, h1, h2⟩ := ih _ lt
    have bx : ∀ b ∈ B, b.1 ≤ O.perp x.1 := fun b hb => (Finset.le_sup (f := fun a : Point F => a.1) hb).trans (h2.le.trans inf_le_right)
    refine ⟨insert x B, ?_, by rw [Finset.sup_insert, h2]; exact h.feet.mod.sup_inf hx⟩
    intro a ha b hb ab
    rcases Finset.mem_insert.1 ha with ax | ha'
    · rcases Finset.mem_insert.1 hb with bx' | hb'
      · exact absurd (ax.trans bx'.symm) ab
      · rw [ax]; exact orth_symm (bx b hb')
    · rcases Finset.mem_insert.1 hb with bx' | hb'
      · rw [bx']; exact bx a ha'
      · exact h1 a ha' b hb' ab

/-- the elements are determined by the points on which a transition probability is one -/
theorem Regular.le_iff (h : O.Regular) {w : Point F → F → ℝ} (hw : O.IsTransition w) {P Q : F} : P ≤ Q ↔ ∀ x, w x P = 1 → w x Q = 1 := by
  constructor
  · intro k x hx; exact (hw.one_iff _ _).2 (((hw.one_iff _ _).1 hx).trans k)
  · intro k; exact h.atomistic _ _ fun x hx => (hw.one_iff _ _).1 (k x ((hw.one_iff _ _).2 hx))

end Ortho

/-! ### The representation of the logic -/

namespace TestSpace

variable {X : Type u} {S : TestSpace X} (h : S.Algebraic)

/-- **an isomorphism of the logic, as an orthocomplemented lattice, with a product** -/
structure Rep {ι : Type*} (F : ι → Type u) [∀ i, Lattice (F i)] [∀ i, BoundedOrder (F i)] (O : ∀ i, Ortho (F i)) where
  e : S.Logic h ≃o ∀ i, F i
  perp : ∀ P i, e (compl h P) i = (O i).perp (e P i)

namespace IsFamily

variable {h} {δ : X → X → ℝ} (D : IsFamily h δ)

include D

/-- the order of the logic, on outcomes -/
theorem le_of_out {A B : Finset X} {hA : S.IsEvent A} {hB : S.IsEvent B} [Nonempty X] (k : ∀ a ∈ A, val δ a B = 1) : cls h A hA ≤ cls h B hB := by
  classical
  obtain ⟨C, hC⟩ := hB.exists_compl
  have zero : ∀ a ∈ A, ∀ c ∈ C, δ a c = 0 := by
    intro a ha c hc
    have := D.val_compl hC a
    rw [k a ha] at this
    have z : val δ a C = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => D.nonneg a y).1 z c hc
  have dis : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro a ha hc
    have := zero a ha a hc
    rw [D.self] at this; exact one_ne_zero this
  have ev : S.IsEvent (A ∪ C) := by
    refine D.event_of_orth (fun x hx y hy xy => ?_) inferInstance
    rcases Finset.mem_union.1 hx with hx | hx
    · rcases Finset.mem_union.1 hy with hy | hy
      · exact D.event_orth hA hx hy xy
      · exact zero x hx y hy
    · rcases Finset.mem_union.1 hy with hy | hy
      · exact D.zero_symm (zero y hy x hx)
      · exact D.event_orth hC.symm.event hx hy xy
  obtain ⟨G, hG⟩ := ev.exists_compl
  have d1 : Disjoint A G := hG.1.mono_left Finset.subset_union_left
  have d2 : Disjoint C G := hG.1.mono_left Finset.subset_union_right
  refine (cls_le h).2 ⟨G, d1, C, ⟨Finset.disjoint_union_left.2 ⟨dis, d2.symm⟩, ?_⟩, hC⟩
  have : A ∪ G ∪ C = A ∪ C ∪ G := by rw [Finset.union_assoc, Finset.union_comm G C, Finset.union_assoc]
  rw [this]; exact hG.2

theorem le_iff {A B : Finset X} {hA : S.IsEvent A} {hB : S.IsEvent B} [Nonempty X] : cls h A hA ≤ cls h B hB ↔ ∀ x, val δ x A = 1 → val δ x B = 1 := by
  classical
  constructor
  · intro k x hx
    obtain ⟨C, d, p⟩ := (cls_le h).1 k
    have h1 := D.val_le hB x
    rw [← D.val_persp p x] at h1 ⊢
    rw [val_union d] at h1 ⊢
    linarith [D.val_nonneg x C]
  · intro k
    refine D.le_of_out fun a ha => k a (le_antisymm (D.val_le hA a) ?_)
    calc (1 : ℝ) = δ a a := (D.self a).symm
      _ ≤ val δ a A := Finset.single_le_sum (f := fun y => δ a y) (fun y _ => D.nonneg a y) ha

theorem cls_antisymm {A B : Finset X} {hA : S.IsEvent A} {hB : S.IsEvent B} (h1 : cls h A hA ≤ cls h B hB) (h2 : ∀ x, val δ x B = 1 → val δ x A = 1) :
    cls h A hA = cls h B hB := by
  classical
  obtain ⟨C, d, p⟩ := (cls_le h).1 h1
  have ev : S.IsEvent (A ∪ C) := by obtain ⟨D, k, -⟩ := p; exact k.event
  have : C = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro c hc
    have z : val δ c A = 0 := Finset.sum_eq_zero fun a ha => D.event_orth ev (Finset.mem_union_right _ hc) (Finset.mem_union_left _ ha) fun e =>
      Finset.disjoint_left.1 d ha (e ▸ hc)
    have o : val δ c B = 1 := by
      rw [← D.val_persp p c]
      refine le_antisymm (D.val_le ev c) ?_
      calc (1 : ℝ) = δ c c := (D.self c).symm
        _ ≤ val δ c (A ∪ C) := Finset.single_le_sum (f := fun y => δ c y) (fun y _ => D.nonneg c y) (Finset.mem_union_right _ hc)
    have := h2 c o
    rw [z] at this; exact zero_ne_one this
  subst this
  rw [cls_eq]; simpa using p

end IsFamily

end TestSpace

end ChainLaw
