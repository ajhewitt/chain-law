import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Subadditive
import Geometry.Proofs.Planes.OctSpace

/-!
# Products of orthocomplemented lattices

A transition probability on a finite product of orthocomplemented lattices is the same as one on each factor, and it
vanishes between the factors.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace ChainLaw

namespace Ortho

variable {ι : Type v} {F : ι → Type u} [∀ i, Lattice (F i)] [∀ i, BoundedOrder (F i)] (O : ∀ i, Ortho (F i))

/-- **the product of orthocomplemented lattices** -/
def pi : Ortho (∀ i, F i) where
  perp P i := (O i).perp (P i)
  anti h i := (O i).anti (h i)
  invol P := funext fun i => (O i).invol (P i)
  disj P := funext fun i => (O i).disj (P i)

variable {O}

theorem pi_perp (P : ∀ i, F i) (i : ι) : (pi O).perp P i = (O i).perp (P i) := rfl
theorem pi_foot (x P : ∀ i, F i) (i : ι) : (pi O).foot x P i = (O i).foot (x i) (P i) := rfl

theorem Modular.pi (m : ∀ i, (O i).Modular) : (Ortho.pi O).Modular := fun P Q h => funext fun i => m i (P i) (Q i) (h i)

omit [∀ i, BoundedOrder (F i)] in
/-- the element of the product with one component -/
theorem single_le [DecidableEq ι] [∀ i, BoundedOrder (F i)] {i : ι} {p : F i} {P : ∀ i, F i} : Function.update (⊥ : ∀ i, F i) i p ≤ P ↔ p ≤ P i := by
  rw [update_le_iff]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => bot_le⟩⟩

/-- the point of the product that a point of a factor gives -/
def incl [DecidableEq ι] (i : ι) (p : Point (F i)) : Point (∀ i, F i) := ⟨Function.update ⊥ i p.1, Pi.isAtom_single p.2⟩

theorem incl_self [DecidableEq ι] (i : ι) (p : Point (F i)) : (incl i p).1 i = p.1 := Function.update_self ..
theorem incl_ne [DecidableEq ι] {i j : ι} (h : j ≠ i) (p : Point (F i)) : (incl i p).1 j = ⊥ := Function.update_of_ne h ..

/-- every point of the product is a point of one factor -/
theorem exists_incl [DecidableEq ι] (x : Point (∀ i, F i)) : ∃ i p, x = incl i p := by
  obtain ⟨i, a, ha, e⟩ := Pi.isAtom_iff_eq_single.1 x.2
  exact ⟨i, ⟨a, ha⟩, Subtype.ext e⟩

theorem incl_inj [DecidableEq ι] {i j : ι} {p : Point (F i)} {q : Point (F j)} (h : incl i p = incl j q) : i = j := by
  by_contra k
  have := congrFun (congrArg Subtype.val h) i
  rw [incl_self, incl_ne k] at this
  exact p.2.1 this

theorem incl_inj' [DecidableEq ι] {i : ι} {p q : Point (F i)} (h : incl i p = incl i q) : p = q := by
  have := congrFun (congrArg Subtype.val h) i
  rw [incl_self, incl_self] at this
  exact Subtype.ext this

theorem Feet.pi (f : ∀ i, (O i).Feet) : (Ortho.pi O).Feet where
  mod := Modular.pi fun i => (f i).mod
  atom x P hx := by
    classical
    obtain ⟨i, p, rfl⟩ := exists_incl x
    have hp : ¬ p.1 ≤ (O i).perp (P i) := fun k => hx (single_le.2 k)
    refine Pi.isAtom_iff.2 ⟨i, ?_, fun j hj => ?_⟩
    · rw [pi_foot, incl_self]; exact (f i).atom p (P i) hp
    · rw [pi_foot, incl_ne hj]; unfold foot; rw [bot_sup_eq, inf_comm, (O j).disj]

/-- the join with a point covers -/
theorem Feet.covBy {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (f : O.Feet) (x : Point L) {P : L} (h : ¬ x.1 ≤ P) : P ⋖ P ⊔ x.1 := by
  refine ⟨lt_of_le_of_ne le_sup_left fun e => h (le_sup_right.trans e.symm.le), fun R h1 h2 => ?_⟩
  -- the part of `R` orthogonal to `P` is zero or the foot
  have sup_inf : ∀ {P Q : L}, P ≤ Q → P ⊔ (Q ⊓ O.perp P) = Q := by
    intro P Q h
    have := congrArg O.perp (f.mod P (O.perp Q) (O.anti h))
    rw [O.perp_inf, O.perp_sup, O.invol, O.invol] at this
    rw [sup_comm, inf_comm]; exact this
  have at' := f.atom x (O.perp P) (by rwa [O.invol])
  have e : O.foot x.1 (O.perp P) = (P ⊔ x.1) ⊓ O.perp P := by unfold foot; rw [O.invol, sup_comm]
  rw [e] at at'
  have le : R ⊓ O.perp P ≤ (P ⊔ x.1) ⊓ O.perp P := inf_le_inf_right _ h2.le
  rcases at'.le_iff.1 le with k | k
  · have := sup_inf h1.le
    rw [k, sup_bot_eq] at this
    exact h1.ne this
  · have h3 := sup_inf h1.le
    have h4 := sup_inf (le_sup_left : P ≤ P ⊔ x.1)
    rw [k, h4] at h3
    exact h2.ne h3.symm

/-! ### Transition probabilities -/

/-- **a transition probability on the product, restricted to a factor** -/
theorem IsTransition.factor [DecidableEq ι] (f : ∀ i, (O i).Feet) {p : Point (∀ i, F i) → (∀ i, F i) → ℝ} (hp : (Ortho.pi O).IsTransition p) (i : ι) :
    (O i).IsTransition fun x P => p (incl i x) (Function.update ⊥ i P) where
  nonneg x P := hp.nonneg _ _
  le_one x P := hp.le_one _ _
  one_iff x P := by rw [hp.one_iff]; show Function.update _ _ _ ≤ _ ↔ _; rw [single_le, Function.update_self]
  zero_iff x P := by
    rw [hp.zero_iff]; show Function.update _ _ _ ≤ _ ↔ _
    rw [single_le, pi_perp, Function.update_self]
  add x P := by
    have orth : Function.update (⊥ : ∀ i, F i) i P ≤ (Ortho.pi O).perp (Function.update ⊥ i ((O i).perp P)) := by
      rw [single_le, pi_perp, Function.update_self, (O i).invol]
    rw [← hp.sup (Feet.pi f) (incl i x) orth, hp.one_iff]
    show Function.update _ _ _ ≤ _
    rw [single_le, Pi.sup_apply, Function.update_self, Function.update_self, (O i).sup_perp]; exact le_top
  chain x P Q hQ hx y hy := by
    refine hp.chain (incl i x) (Function.update ⊥ i P) (Function.update ⊥ i Q) (by rw [single_le, Function.update_self]; exact hQ) ?_ (incl i y) ?_
    · show ¬ Function.update _ _ _ ≤ _
      rw [single_le, pi_perp, Function.update_self]; exact hx
    · funext j
      by_cases k : j = i
      · subst k; rw [incl_self, pi_foot, incl_self, Function.update_self]; exact hy
      · rw [incl_ne k, pi_foot, Function.update_of_ne k]; exact (inf_bot_eq _).symm

/-- it depends only on the component in the factor of the point -/
theorem IsTransition.pi_apply [DecidableEq ι] (f : ∀ i, (O i).Feet) {p : Point (∀ i, F i) → (∀ i, F i) → ℝ} (hp : (Ortho.pi O).IsTransition p) (i : ι)
    (x : Point (F i)) (P : ∀ i, F i) : p (incl i x) P = p (incl i x) (Function.update ⊥ i (P i)) := by
  -- the rest is orthogonal to the point
  have e : P = Function.update ⊥ i (P i) ⊔ Function.update P i ⊥ := by
    funext j
    by_cases k : j = i
    · subst k; rw [Pi.sup_apply, Function.update_self, Function.update_self, sup_bot_eq]
    · rw [Pi.sup_apply, Function.update_of_ne k, Function.update_of_ne k]; exact (bot_sup_eq _).symm
  have orth : Function.update (⊥ : ∀ i, F i) i (P i) ≤ (Ortho.pi O).perp (Function.update P i ⊥) := by
    rw [single_le, pi_perp, Function.update_self, (O i).perp_bot]; exact le_top
  have z : p (incl i x) (Function.update P i ⊥) = 0 := by
    rw [hp.zero_iff]; show Function.update _ _ _ ≤ _
    rw [single_le, pi_perp, Function.update_self, (O i).perp_bot]; exact le_top
  conv_lhs => rw [e]
  rw [hp.sup (Feet.pi f) _ orth, z, add_zero]

/-- the numbers on a product that numbers on the factors give -/
def piProb (w : ∀ i, Point (F i) → F i → ℝ) (x : Point (∀ i, F i)) (P : ∀ i, F i) : ℝ := by
  classical exact w (exists_incl x).choose (exists_incl x).choose_spec.choose (P (exists_incl x).choose)

theorem piProb_incl [dec : DecidableEq ι] (w : ∀ i, Point (F i) → F i → ℝ) (i : ι) (x : Point (F i)) (P : ∀ i, F i) : piProb w (incl i x) P = w i x (P i) := by
  classical
  -- the index and the point are determined
  have key : ∀ (j : ι) (q : Point (F j)), incl i x = incl j q → w j q (P j) = w i x (P i) := by
    intro j q e
    obtain rfl := incl_inj e
    rw [incl_inj' e]
  unfold piProb
  have e : ∀ (d : DecidableEq ι) (y : Point (∀ i, F i)) (h : ∃ i p, y = @incl ι F _ _ d i p), @incl ι F _ _ d i x = y →
      w h.choose h.choose_spec.choose (P h.choose) = w i x (P i) := by
    intro d y h k
    obtain rfl : d = dec := Subsingleton.elim _ _
    exact key _ _ (k.trans h.choose_spec.choose_spec)
  refine e _ _ _ ?_
  congr 1
  exact Subsingleton.elim _ _

/-- **transition probabilities on the factors give one on the product** -/
theorem IsTransition.pi {w : ∀ i, Point (F i) → F i → ℝ} (hw : ∀ i, (O i).IsTransition (w i)) : (Ortho.pi O).IsTransition (piProb w) := by
  classical
  refine ⟨fun x P => ?_, fun x P => ?_, fun x P => ?_, fun x P => ?_, fun x P => ?_, fun x P Q hQ hx y hy => ?_⟩ <;> obtain ⟨i, p, rfl⟩ := exists_incl x
  · rw [piProb_incl]; exact (hw i).nonneg _ _
  · rw [piProb_incl]; exact (hw i).le_one _ _
  · rw [piProb_incl, (hw i).one_iff]; exact (single_le (P := P)).symm
  · rw [piProb_incl, (hw i).zero_iff]; exact (single_le (P := (Ortho.pi O).perp P)).symm
  · rw [piProb_incl, piProb_incl]; exact (hw i).add _ _
  · have hx' : ¬ p.1 ≤ (O i).perp (P i) := fun k => hx (single_le.2 k)
    obtain ⟨j, q, rfl⟩ := exists_incl y
    -- the foot is in the same factor
    have ij : j = i := by
      by_contra k
      have := congrFun hy j
      rw [incl_self, pi_foot, incl_ne k] at this
      unfold foot at this
      rw [bot_sup_eq, inf_comm, (O j).disj] at this
      exact q.2.1 this
    subst ij
    rw [piProb_incl, piProb_incl, piProb_incl]
    refine (hw _).chain p (P _) (Q _) (hQ _) hx' q ?_
    have := congrFun hy j
    rwa [incl_self, pi_foot, incl_self] at this

end Ortho

end ChainLaw
