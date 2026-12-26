import Geometry.Proofs.Planes.ModelsOfFiniteHeight

/-!
# Lattices of height at least four

`Geometry.lattices`: an irreducible orthocomplemented lattice of finite height at least four, in which every
element is a join of atoms and the covering property holds, is `L(V)` for an anisotropic Hermitian space `V`.
For a lattice that carries a transition probability the coordinatization theorem is not needed: the numbers give
the space.
-/

set_option autoImplicit false

noncomputable section

universe u v

open scoped RightActions Quaternion

namespace ChainLaw

namespace Ortho

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}

/-- **`Geometry.lattices`**: an irreducible atomistic orthomodular lattice with the covering property, of finite
    height `n ≥ 4`, that carries a transition probability `p` is `L(V)` for an anisotropic Hermitian space `V`
    of dimension `n`, and `p` is the image of a transition probability on `V`. -/
theorem IsTransition.exists_space {p : Point L → L → ℝ} (T : O.IsTransition p) (m : O.Modular) (at' : O.IsAtomistic) (cov : O.IsCovering) (irr : O.IsIrred)
    {n : ℕ} (hn : 4 ≤ n) (ht : Order.height (⊤ : L) = n) :
    ∃ (D : Type) (V : Type u) (_ : DivisionRing D) (_ : StarRing D) (_ : AddCommGroup V) (_ : Module Dᵐᵒᵖ V) (_ : FiniteDimensional Dᵐᵒᵖ V) (H : Herm D V)
      (E : L ≃o Submodule Dᵐᵒᵖ V) (p' : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ), Module.finrank Dᵐᵒᵖ V = n ∧ (∀ P, E (O.perp P) = H.ortho.perp (E P)) ∧
        H.ortho.IsTransition p' ∧ ∀ x P, p x P = p' (ptMap E x) (E P) := by
  classical
  have wf := wf_of_height ht
  have reg : O.Regular := ⟨cov.feet m, at', wf⟩
  have link := irr.linked at'
  obtain ⟨B, oB, sB⟩ := reg.exists_orth ⊤
  obtain ⟨own⟩ : Nonempty (Point L) := by
    by_contra k
    exact irr.1 ((le_bot_iff.1 (at' ⊤ ⊥ fun x _ => absurd ⟨x⟩ k)).symm)
  have card : B.card = n := by have := T.height_eq reg own link oB sB; rw [ht] at this; exact_mod_cast this.symm
  let t := T.table reg.feet own link
  have sum : ∀ x, ∑ b ∈ B, t.p x b = 1 := fun x => by
    show ∑ b ∈ B, p x b.1 = 1
    rw [← T.finset_sup reg.feet x _ (fun a => a) oB, sB, T.one_iff]; exact le_top
  have orth : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → t.p a b = 0 := fun a ha b hb ab => (T.zero_iff _ _).2 (oB a ha b hb ab)
  have three : t.Three := by
    obtain ⟨Y, sub, hY⟩ := Finset.exists_subset_card_eq (show 3 ≤ B.card by omega)
    obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 hY
    exact ⟨a, b, c, orth a (sub (by simp)) b (sub (by simp)) ab, orth a (sub (by simp)) c (sub (by simp)) ac, orth b (sub (by simp)) c (sub (by simp)) bc⟩
  obtain ⟨D, V, i1, i2, i3, i4, i5, H, p', e, dim, tr, val⟩ := t.exists_high three.sym orth sum (by omega)
  have wf' : WellFoundedGT (Submodule Dᵐᵒᵖ V) := inferInstance
  have reg' : H.ortho.Regular := ⟨H.feet, Herm.atomistic, wf'⟩
  obtain ⟨E, hE, Ex⟩ := reg.exists_iso reg' T tr e val
  -- the dimension is the height
  have fr : Module.finrank Dᵐᵒᵖ V = n := by
    have h1 := Module.length_eq_height (R := Dᵐᵒᵖ) (M := V)
    have h2 := Order.height_orderIso E ⊤
    rw [map_top, ht] at h2
    rw [Module.length_eq_finrank, h2] at h1
    exact_mod_cast h1
  refine ⟨D, V, i1, i2, i3, i4, i5, H, E, p', fr, hE, tr, fun x P => ?_⟩
  -- both sides are sums over an orthogonal family with join `P`
  obtain ⟨S, oS, sS⟩ := reg.exists_orth P
  have ex : ∀ x : Point L, ptMap E x = e x := fun x => Subtype.ext (Ex x)
  have h1 : p x P = ∑ b ∈ S, p x b.1 := by
    conv_lhs => rw [← sS, T.finset_sup reg.feet x _ (fun a => a) oS]
  have h2 : E P = S.sup fun b => (e b).1 := by
    conv_lhs => rw [← sS]
    rw [map_finset_sup]
    exact Finset.sup_congr rfl fun b _ => Ex b
  rw [h1, h2, ex, tr.finset_sup reg'.feet (e x) S e fun a ha b hb ab => ?_]
  · exact Finset.sum_congr rfl fun b _ => (val x b).symm
  · rw [← Ex, ← Ex, ← hE]; exact E.monotone (oS a ha b hb ab)

/-- **An automorphism that commutes with `⊥` carries a transition probability to a transition probability, and
    where there is only one, it keeps it.** -/
theorem IsTransition.invariant {p : Point L → L → ℝ} (T : O.IsTransition p) (e : L ≃o L) (he : ∀ P, e (O.perp P) = O.perp (e P)) :
    O.IsTransition (fun x P => p (ptMap e x) (e P)) ∧ ((∀ p', O.IsTransition p' → p' = p) → ∀ x P, p (ptMap e x) (e P) = p x P) := by
  have h := T.of_iso e he
  exact ⟨h, fun only x P => congrFun (congrFun (only _ h) x) P⟩

end Ortho

end ChainLaw
