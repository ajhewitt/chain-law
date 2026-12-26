import Mathlib.RingTheory.Length
import Geometry.Proofs.Planes.Irreducible
import Geometry.Proofs.Planes.ModelPlanes
import Geometry.Proofs.Planes.TestMore

/-!
# The axioms of Cassinelli and Lahti in every finite height

`Geometry.standard_models_only`: in finite dimension the models of Axioms 2, 4 and 7
whose propositions form an irreducible lattice of height `n ≥ 3` are the standard models of `H_n(ℝ)`, `H_n(ℂ)`,
`H_n(ℍ)` and, for `n = 3`, of `H₃(𝕆)`.
-/

set_option autoImplicit false

noncomputable section

universe u v

open scoped Quaternion RightActions

namespace ChainLaw

namespace Ortho

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}

/-- **a transition probability on an irreducible lattice is a table with single exclusion** -/
def IsTransition.table (f : O.Feet) {p : Point L → L → ℝ} (hp : O.IsTransition p) (own : Point L)
    (link : ∀ x y : Point L, Relation.ReflTransGen (fun a b : Point L => ¬ a.1 ≤ O.perp b.1) x y) : Table (Point L) := by
  classical
  exact
  { p := fun x y => p x y.1
    nonneg := fun x y => hp.nonneg _ _
    le_one := fun x y => hp.le_one _ _
    self := fun x => (hp.one_iff _ _).2 le_rfl
    eq_of_one := fun h => point_le ((hp.one_iff _ _).1 h)
    symm0 := fun h => (hp.zero_iff _ _).2 (orth_symm ((hp.zero_iff _ _).1 h))
    lv := fun b x => if h : x.1 ≤ O.perp (O.perp b.1) then b else ⟨_, f.atom x (O.perp b.1) h⟩
    lv_self := fun b => dif_pos (by rw [O.invol])
    lv_perp := fun {b x} h => by
      have n : ¬ x.1 ≤ O.perp (O.perp b.1) := fun k => h (point_le (by rwa [O.invol] at k))
      rw [dif_neg n, hp.zero_iff]; exact inf_le_right
    p_lv := fun {b x} h => by
      have n : ¬ x.1 ≤ O.perp (O.perp b.1) := fun k => h (point_le (by rwa [O.invol] at k))
      rw [dif_neg n]
      have := hp.chain x (O.perp b.1) (O.foot x.1 (O.perp b.1)) inf_le_right n ⟨_, f.atom x _ n⟩ rfl
      rw [this, (hp.one_iff ⟨_, f.atom x _ n⟩ _).2 le_rfl, mul_one]
      linarith [hp.add x b.1]
    single := fun {b x y} h hy => by
      have n : ¬ x.1 ≤ O.perp (O.perp b.1) := fun k => h (point_le (by rwa [O.invol] at k))
      rw [dif_neg n, hp.chain x (O.perp b.1) y.1 ((hp.zero_iff _ _).1 hy) n ⟨_, f.atom x _ n⟩ rfl]
      rw [show p x (O.perp b.1) = 1 - p x b.1 by linarith [hp.add x b.1]]
    own := own
    reach := fun x => Relation.ReflTransGen.mono (fun _ _ h k => h ((hp.zero_iff _ _).1 k)) own x (link own x) }

theorem IsTransition.table_p (f : O.Feet) {p : Point L → L → ℝ} (hp : O.IsTransition p) (own : Point L)
    (link : ∀ x y : Point L, Relation.ReflTransGen (fun a b : Point L => ¬ a.1 ≤ O.perp b.1) x y) (x y : Point L) : (hp.table f own link).p x y = p x y.1 := rfl

/-- **regular lattices are isomorphic if their points are, with the probabilities** -/
theorem Regular.exists_iso {L' : Type v} [Lattice L'] [BoundedOrder L'] {O' : Ortho L'} (r : O.Regular) (r' : O'.Regular) {p : Point L → L → ℝ} (hp : O.IsTransition p)
    {p' : Point L' → L' → ℝ} (hp' : O'.IsTransition p') (e : Point L ≃ Point L') (val : ∀ x y, p' (e x) (e y).1 = p x y.1) :
    ∃ E : L ≃o L', (∀ P, E (O.perp P) = O'.perp (E P)) ∧ ∀ x : Point L, E x.1 = (e x).1 := by
  classical
  choose B o sup using r.exists_orth
  have orth : ∀ {x y : Point L}, (e x).1 ≤ O'.perp (e y).1 ↔ x.1 ≤ O.perp y.1 := fun {x y} => by rw [← hp'.zero_iff, ← hp.zero_iff, val]
  let ψ : L → L' := fun P => (B P).sup fun b => (e b).1
  have pψ : ∀ x P, p' (e x) (ψ P) = p x P := by
    intro x P
    show p' (e x) ((B P).sup fun b => (e b).1) = _
    rw [hp'.finset_sup r'.feet _ _ e fun a ha b hb ab => orth.2 (o P a ha b hb ab)]
    conv_rhs => rw [← sup P, hp.finset_sup r.feet _ _ (fun a => a) (o P)]
    exact Finset.sum_congr rfl fun b _ => val x b
  have le : ∀ x P, (e x).1 ≤ ψ P ↔ x.1 ≤ P := fun x P => by rw [← hp'.one_iff, pψ, hp.one_iff]
  have mono : ∀ {P Q}, ψ P ≤ ψ Q ↔ P ≤ Q := by
    intro P Q
    constructor
    · intro k; exact r.atomistic _ _ fun x hx => (le x Q).1 (((le x P).2 hx).trans k)
    · intro k; exact r'.atomistic _ _ fun y hy => by
        obtain ⟨x, rfl⟩ := e.surjective y
        exact (le x Q).2 (((le x P).1 hy).trans k)
  have sur : Function.Surjective ψ := by
    intro Q
    obtain ⟨C, hC, hQ⟩ := r'.exists_orth Q
    refine ⟨C.sup fun c => (e.symm c).1, ?_⟩
    refine le_antisymm (r'.atomistic _ _ fun y hy => ?_) (r'.atomistic _ _ fun y hy => ?_) <;> obtain ⟨x, rfl⟩ := e.surjective y
    all_goals
      have key : p x (C.sup fun c => (e.symm c).1) = p' (e x) Q := by
        rw [hp.finset_sup r.feet _ _ e.symm fun a ha b hb ab => by rw [← orth, e.apply_symm_apply, e.apply_symm_apply]; exact hC a ha b hb ab]
        rw [← hQ, hp'.finset_sup r'.feet _ _ (fun a => a) hC]
        exact Finset.sum_congr rfl fun c _ => by rw [← val, e.apply_symm_apply]
    · rw [← hp'.one_iff, ← key, hp.one_iff]; exact (le _ _).1 hy
    · rw [le, ← hp.one_iff, key, hp'.one_iff]; exact hy
  let E : L ≃o L' :=
    { toEquiv := Equiv.ofBijective ψ ⟨fun P Q k => le_antisymm (mono.1 k.le) (mono.1 k.symm.le), sur⟩, map_rel_iff' := mono }
  have EP : ∀ P, E P = ψ P := fun P => rfl
  refine ⟨E, fun P => ?_, fun x => ?_⟩
  · have key : ∀ x, (e x).1 ≤ ψ (O.perp P) ↔ (e x).1 ≤ O'.perp (ψ P) := fun x => by rw [le, ← hp'.zero_iff, pψ, hp.zero_iff]
    rw [EP, EP]
    refine le_antisymm (r'.atomistic _ _ fun y hy => ?_) (r'.atomistic _ _ fun y hy => ?_) <;> obtain ⟨x, rfl⟩ := e.surjective y
    · exact (key x).1 hy
    · exact (key x).2 hy
  · have a : IsAtom (E x.1) := (E.isAtom_iff _).2 x.2
    have : (e x).1 ≤ E x.1 := (le x x.1).2 le_rfl
    exact ((a.le_iff.1 this).resolve_left (e x).2.1).symm

/-- two orthogonal sets of points with the same join have the same size -/
theorem IsTransition.card_eq (r : O.Regular) {p : Point L → L → ℝ} (hp : O.IsTransition p) (own : Point L)
    (link : ∀ x y : Point L, Relation.ReflTransGen (fun a b : Point L => ¬ a.1 ≤ O.perp b.1) x y) {B B' : Finset (Point L)}
    (o : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → a.1 ≤ O.perp b.1) (o' : ∀ a ∈ B', ∀ b ∈ B', a ≠ b → a.1 ≤ O.perp b.1)
    (e : B.sup (fun a => a.1) = B'.sup fun a => a.1) : B.card = B'.card := by
  classical
  -- complete both sets by the same points
  obtain ⟨C, hC, hC'⟩ := r.exists_orth (O.perp (B.sup fun a => a.1))
  have full : ∀ {A : Finset (Point L)}, (∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.1 ≤ O.perp b.1) → A.sup (fun a => a.1) = B.sup (fun a => a.1) →
      A.card + C.card = (A ∪ C).card ∧ (∀ a ∈ A ∪ C, ∀ b ∈ A ∪ C, a ≠ b → (hp.table r.feet own link).p a b = 0) ∧ ∀ x, ∑ b ∈ A ∪ C, (hp.table r.feet own link).p x b = 1 := by
    intro A hA eA
    have ac : ∀ a ∈ A, ∀ c ∈ C, a.1 ≤ O.perp c.1 := fun a ha c hc => by
      refine orth_symm ((Finset.le_sup (f := fun a : Point L => a.1) hc).trans ?_)
      rw [hC']; refine O.anti ?_
      rw [← eA]; exact Finset.le_sup (f := fun a : Point L => a.1) ha
    have d : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro a ha hc
      exact O.point_ne (ac a ha a hc)
    have oo : ∀ a ∈ A ∪ C, ∀ b ∈ A ∪ C, a ≠ b → a.1 ≤ O.perp b.1 := by
      intro a ha b hb ab
      rcases Finset.mem_union.1 ha with ha | ha
      · rcases Finset.mem_union.1 hb with hb | hb
        · exact hA a ha b hb ab
        · exact ac a ha b hb
      · rcases Finset.mem_union.1 hb with hb | hb
        · exact orth_symm (ac b hb a ha)
        · exact hC a ha b hb ab
    refine ⟨(Finset.card_union_of_disjoint d).symm, fun a ha b hb ab => (hp.zero_iff _ _).2 (oo a ha b hb ab), fun x => ?_⟩
    show ∑ b ∈ A ∪ C, p x b.1 = 1
    rw [← hp.finset_sup r.feet x _ (fun a => a) oo, Finset.sup_union, eA, hC', O.sup_perp, hp.one_iff]
    exact le_top
  obtain ⟨h1, h2, h3⟩ := full o rfl
  obtain ⟨h1', h2', h3'⟩ := full o' e.symm
  have := (hp.table r.feet own link).card_eq h2 h3 h2' h3'
  omega

/-- **the height is the number of points that are orthogonal to one another and have the join `1`** -/
theorem IsTransition.height_eq (r : O.Regular) {p : Point L → L → ℝ} (hp : O.IsTransition p) (own : Point L)
    (link : ∀ x y : Point L, Relation.ReflTransGen (fun a b : Point L => ¬ a.1 ≤ O.perp b.1) x y) {B : Finset (Point L)}
    (o : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → a.1 ≤ O.perp b.1) (e : B.sup (fun a => a.1) = ⊤) : Order.height (⊤ : L) = B.card := by
  classical
  choose A oA sA using r.exists_orth
  let n : L → ℕ := fun P => (A P).card
  have hn : ∀ {P : L} {C : Finset (Point L)}, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → a.1 ≤ O.perp b.1) → C.sup (fun a => a.1) = P → n P = C.card := by
    intro P C hC eC
    exact hp.card_eq r own link (oA P) hC ((sA P).trans eC.symm)
  have mono : StrictMono n := by
    intro P Q lt
    have h1 := r.feet.mod.sup_inf lt.le
    have ac : ∀ a ∈ A P, ∀ c ∈ A (Q ⊓ O.perp P), a.1 ≤ O.perp c.1 := fun a ha c hc => by
      refine orth_symm ((Finset.le_sup (f := fun a : Point L => a.1) hc).trans ?_)
      rw [sA]; refine inf_le_right.trans (O.anti ?_)
      conv_rhs => rw [← sA P]
      exact Finset.le_sup (f := fun a : Point L => a.1) ha
    have d : Disjoint (A P) (A (Q ⊓ O.perp P)) := by
      rw [Finset.disjoint_left]
      intro a ha hc
      exact O.point_ne (ac a ha a hc)
    have oo : ∀ a ∈ A P ∪ A (Q ⊓ O.perp P), ∀ b ∈ A P ∪ A (Q ⊓ O.perp P), a ≠ b → a.1 ≤ O.perp b.1 := by
      intro a ha b hb ab
      rcases Finset.mem_union.1 ha with ha | ha
      · rcases Finset.mem_union.1 hb with hb | hb
        · exact oA _ a ha b hb ab
        · exact ac a ha b hb
      · rcases Finset.mem_union.1 hb with hb | hb
        · exact orth_symm (ac b hb a ha)
        · exact oA _ a ha b hb ab
    have k : n Q = _ := hn oo (by rw [Finset.sup_union, sA, sA]; exact h1)
    rw [k, Finset.card_union_of_disjoint d]
    have : (A (Q ⊓ O.perp P)).card ≠ 0 := fun j => by
      have := sA (Q ⊓ O.perp P)
      rw [Finset.card_eq_zero.1 j, Finset.sup_empty] at this
      rw [← this, sup_bot_eq] at h1
      exact lt.ne h1
    show (A P).card < _
    omega
  refine le_antisymm ?_ ?_
  · have := Order.height_le_height_apply_of_strictMono n mono ⊤
    rw [Order.height_nat, hn o e] at this
    exact this
  · have low : ∀ C : Finset (Point L), (∀ a ∈ C, ∀ b ∈ C, a ≠ b → a.1 ≤ O.perp b.1) → (C.card : ℕ∞) ≤ Order.height (C.sup fun a => a.1) := by
      intro C
      induction C using Finset.induction_on with
      | empty => intro _; simp
      | insert a C ha ih =>
        intro hC
        have hC' : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → x.1 ≤ O.perp y.1 := fun x hx y hy => hC x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
        have lt : C.sup (fun a => a.1) < (insert a C).sup fun a => a.1 := by
          rw [Finset.sup_insert]
          refine lt_of_le_of_ne le_sup_right fun j => ?_
          have h1 : a.1 ≤ C.sup fun a => a.1 := le_sup_left.trans j.symm.le
          have h2 : C.sup (fun a => a.1) ≤ O.perp a.1 := Finset.sup_le fun c hc => hC c (Finset.mem_insert_of_mem hc) a (Finset.mem_insert_self _ _) fun k => ha (k ▸ hc)
          exact O.point_ne (h1.trans h2)
        rw [Finset.card_insert_of_notMem ha]
        push_cast
        exact (add_le_add_left (ih hC') 1).trans (Order.height_add_one_le lt)
    rw [← e]; exact low B o

end Ortho

/-! ### The models of finite height -/

namespace Postulate

open StateSpace

variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {M : StateSpace W} {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}

/-- a lattice with elements of finite height only has no infinite ascending chains -/
theorem _root_.ChainLaw.wf_of_height {n : ℕ} (h : Order.height (⊤ : L) = n) : WellFoundedGT L := by
  refine ⟨wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ => ?_⟩⟩
  have low : ∀ k : ℕ, (k : ℕ∞) ≤ Order.height (f k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => push_cast; exact (add_le_add_left ih 1).trans (Order.height_add_one_le (hf k))
  have := (low (n + 1)).trans (Order.height_mono (le_top : f (n + 1) ≤ ⊤))
  rw [h] at this
  exact absurd (by exact_mod_cast this : n + 1 ≤ n) (by omega)

/-- **Corollary on the axioms of Cassinelli and Lahti**: in finite dimension the models whose propositions form
    an irreducible lattice of height `n ≥ 3` are the standard models of `H_n(ℝ)`, `H_n(ℂ)`, `H_n(ℍ)` and, for
    `n = 3`, of `H₃(𝕆)`. -/
theorem irreducible_model (A : Postulate M O) (irr : O.IsIrred) {n : ℕ} (hn : 3 ≤ n) (ht : Order.height (⊤ : L) = n) : O.IsTransition A.p ∧
    ((∃ (F : L → Submodule ℝᵐᵒᵖ (Fin n → ℝ)) (Θ : W ≃ₗ[ℝ] HermMat ℝ (Fin n)), IsStandard A F Θ) ∨
     (∃ (F : L → Submodule ℂᵐᵒᵖ (Fin n → ℂ)) (Θ : W ≃ₗ[ℝ] HermMat ℂ (Fin n)), IsStandard A F Θ) ∨
     (∃ (F : L → Submodule ℍᵐᵒᵖ (Fin n → ℍ)) (Θ : W ≃ₗ[ℝ] HermMat ℍ (Fin n)), IsStandard A F Θ) ∨
     n = 3 ∧ ∃ (e : L ≃o JIdem octData) (Θ : W ≃ₗ[ℝ] HO), IsOctonionic A e Θ) := by
  classical
  have T := A.H_of_finite.transition
  refine ⟨T, ?_⟩
  have wf := wf_of_height ht
  have reg : O.Regular := ⟨A.feet, A.atomistic, wf⟩
  have link := irr.linked A.atomistic
  rcases Nat.lt_or_ge n 4 with lt | n4
  · -- height three: a plane
    obtain rfl : n = 3 := by omega
    have plane : O.IsPlane := Ortho.isPlane_of_height ht A.atomistic (fun x P h => A.feet.covBy x h) irr
    rcases (A.plane_model plane).2 with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨rfl, h⟩))
  · -- height at least four: a Hermitian space
    obtain ⟨B, oB, sB⟩ := reg.exists_orth ⊤
    obtain ⟨own⟩ : Nonempty (Point L) := by
      by_contra k
      exact irr.1 ((le_bot_iff.1 (A.atomistic ⊤ ⊥ fun x _ => absurd ⟨x⟩ k)).symm)
    have card : B.card = n := by have := T.height_eq reg own link oB sB; rw [ht] at this; exact_mod_cast this.symm
    let t := T.table reg.feet own link
    have sum : ∀ x, ∑ b ∈ B, t.p x b = 1 := fun x => by
      show ∑ b ∈ B, A.p x b.1 = 1
      rw [← T.finset_sup reg.feet x _ (fun a => a) oB, sB, T.one_iff]; exact le_top
    have orth : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → t.p a b = 0 := fun a ha b hb ab => (T.zero_iff _ _).2 (oB a ha b hb ab)
    have three : t.Three := by
      obtain ⟨Y, sub, hY⟩ := Finset.exists_subset_card_eq (show 3 ≤ B.card by omega)
      obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 hY
      exact ⟨a, b, c, orth a (sub (by simp)) b (sub (by simp)) ab, orth a (sub (by simp)) c (sub (by simp)) ac, orth b (sub (by simp)) c (sub (by simp)) bc⟩
    obtain ⟨D, V, _, _, _, _, _, H, p, e, dim, tr, val⟩ := t.exists_high three.sym orth sum (by omega)
    have wf' : WellFoundedGT (Submodule Dᵐᵒᵖ V) := inferInstance
    have reg' : H.ortho.Regular := ⟨H.feet, Herm.atomistic, wf'⟩
    obtain ⟨E, hE, -⟩ := reg.exists_iso reg' T tr e val
    -- the dimension is the height
    have fr : Module.finrank Dᵐᵒᵖ V = n := by
      have h1 := Module.length_eq_height (R := Dᵐᵒᵖ) (M := V)
      have h2 := Order.height_orderIso E ⊤
      rw [map_top, ht] at h2
      rw [Module.length_eq_finrank, h2] at h1
      exact_mod_cast h1
    have back : ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] (F : Submodule Dᵐᵒᵖ V → Submodule Kᵐᵒᵖ (Fin n → K))
        (Θ : W ≃ₗ[ℝ] HermMat K (Fin n)), IsStandard (A.map (O' := H.ortho) E hE) F Θ → IsStandard A (fun P => F (E P)) Θ := by
      intro K _ _ _ _ F Θ S
      refine ⟨S.emb.trans (Ortho.Emb.of_iso E hE), S.sur.comp E.surjective, S.states, fun P w => ?_, fun P w => ?_⟩
      · rw [← S.eff]; show A.eff P w = A.eff (E.symm (E P)) w; rw [E.symm_apply_apply]
      · rw [← S.filter]; show _ = (Θ (A.Φ (E.symm (E P)) w)).1; rw [E.symm_apply_apply]
    have fm := (finite_model (H := H) (by omega) (A.map (O' := H.ortho) E hE)).2
    rw [fr] at fm
    rcases fm with ⟨-, -, F, Θ, S⟩ | ⟨-, -, F, Θ, S⟩ | ⟨-, -, F, Θ, S⟩
    · exact .inl ⟨_, Θ, back F Θ S⟩
    · exact .inr (.inl ⟨_, Θ, back F Θ S⟩)
    · exact .inr (.inr (.inl ⟨_, Θ, back F Θ S⟩))

end Postulate

end ChainLaw
