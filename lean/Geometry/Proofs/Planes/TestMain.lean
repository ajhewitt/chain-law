import Geometry.Proofs.Planes.TestFactors
import Geometry.Proofs.Planes.TestRep

/-!
# Test spaces: the main result

`Geometry.test_spaces`: an algebraic test space with finite tests carries a family of weights with (S) and (C)
exactly if no outcome lies below another one and the logic is a finite product of two-element lattices, lattices
`MO_κ`, classical planes and lattices `L(V)` of Hermitian spaces of finite dimension at least four that carry a
transition probability.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace ChainLaw

namespace TestSpace

variable {X : Type u} {S : TestSpace X} {h : S.Algebraic}

namespace IsFamily

variable {δ : X → X → ℝ} (D : IsFamily h δ)

/-- the tables of the kinds of outcomes, realized as factors -/
structure Parts (r : ℕ) where
  κ : Fin r ≃ D.Kind
  F : Fin r → Type u
  lat : ∀ k, Lattice (F k)
  bo : ∀ k, BoundedOrder (F k)
  O : ∀ k, Ortho (F k)
  w : ∀ k, Point (F k) → F k → ℝ
  e : ∀ k, {x : X // D.kind x = κ k} ≃ Point (F k)
  fac : ∀ k, (O k).IsFactor
  tr : ∀ k, (O k).IsTransition (w k)
  val : ∀ k x y, w k (e k x) (e k y).1 = δ x.1 y.1

theorem exists_parts [Nonempty X] : ∃ r, Nonempty (D.Parts r) := by
  classical
  have : Finite D.Kind := D.finite_kinds
  obtain ⟨r, ⟨κ⟩⟩ := Finite.exists_equiv_fin D.Kind
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨E, hE, -⟩ := S.cover x
  have ex : ∀ k, (D.table (κ.symm k)).HasFactor := fun k => by
    refine Table.hasFactor (B := D.part (κ.symm k) E) (fun a ha b hb ab => ?_) fun x => ?_
    · exact D.event_orth ⟨E, hE, Finset.Subset.refl E⟩ ((D.mem_part).1 ha) ((D.mem_part).1 hb) fun e => ab (Subtype.ext e)
    · rw [D.val_part]; exact D.sum _ E hE
  choose F lat bo O w e fac tr val using ex
  exact ⟨r, ⟨⟨κ.symm, F, lat, bo, O, w, e, fac, tr, val⟩⟩⟩

namespace Parts

variable {D} {r : ℕ} (Q : D.Parts r)

instance (k : Fin r) : Lattice (Q.F k) := Q.lat k
instance (k : Fin r) : BoundedOrder (Q.F k) := Q.bo k

theorem reg (k : Fin r) : (Q.O k).Regular := (Q.fac k).regular.1

/-- the join of the outcomes of an event in a factor -/
def ψ (A : Finset X) (k : Fin r) : Q.F k := (D.part (Q.κ k) A).sup fun y => (Q.e k y).1

theorem orth_iff {k : Fin r} (x y : {x : X // D.kind x = Q.κ k}) : (Q.e k x).1 ≤ (Q.O k).perp (Q.e k y).1 ↔ δ x.1 y.1 = 0 := by
  rw [← (Q.tr k).zero_iff, Q.val]

theorem w_ψ {A : Finset X} (hA : S.IsEvent A) {k : Fin r} (x : {x : X // D.kind x = Q.κ k}) : Q.w k (Q.e k x) (Q.ψ A k) = TestSpace.val δ x.1 A := by
  unfold ψ
  rw [(Q.tr k).finset_sup (Q.reg k).feet _ _ (Q.e k), ← D.val_part x A]
  · exact Finset.sum_congr rfl fun y _ => Q.val k x y
  · intro a ha b hb ab
    exact (Q.orth_iff a b).2 (D.event_orth hA (D.mem_part.1 ha) (D.mem_part.1 hb) fun e => ab (Subtype.ext e))

theorem ψ_le {A B : Finset X} (hA : S.IsEvent A) (hB : S.IsEvent B) (k : Fin r) :
    Q.ψ A k ≤ Q.ψ B k ↔ ∀ x : {x : X // D.kind x = Q.κ k}, TestSpace.val δ x.1 A = 1 → TestSpace.val δ x.1 B = 1 := by
  rw [(Q.reg k).le_iff (Q.tr k)]
  constructor
  · intro j x hx
    rw [← Q.w_ψ hB x]; exact j _ (by rw [Q.w_ψ hA]; exact hx)
  · intro j x hx
    obtain ⟨x, rfl⟩ := (Q.e k).surjective x
    rw [Q.w_ψ hA] at hx
    rw [Q.w_ψ hB]; exact j x hx

/-- the map of the logic to the product -/
def toFun : S.Logic h → ∀ k, Q.F k :=
  Quotient.lift (fun A : S.Event => Q.ψ A.1) fun A B p => funext fun k =>
    le_antisymm ((Q.ψ_le A.2 B.2 k).2 fun x hx => by rw [← D.val_persp p x.1]; exact hx)
      ((Q.ψ_le B.2 A.2 k).2 fun x hx => by rw [D.val_persp p x.1]; exact hx)

theorem toFun_cls {A : Finset X} (hA : S.IsEvent A) : Q.toFun (cls h A hA) = Q.ψ A := rfl

variable [Nonempty X]

theorem toFun_le {P P' : S.Logic h} : Q.toFun P ≤ Q.toFun P' ↔ P ≤ P' := by
  obtain ⟨A, hA, rfl⟩ := exists_rep h P
  obtain ⟨B, hB, rfl⟩ := exists_rep h P'
  rw [D.le_iff, Q.toFun_cls, Q.toFun_cls]
  constructor
  · intro j x hx
    obtain ⟨k, hk⟩ := Q.κ.surjective (D.kind x)
    exact (Q.ψ_le hA hB k).1 (j k) ⟨x, hk.symm⟩ hx
  · intro j k
    exact (Q.ψ_le hA hB k).2 fun x hx => j x.1 hx

theorem toFun_injective : Function.Injective Q.toFun := by
  intro P P' e
  have h1 := Q.toFun_le.1 e.le
  have h2 := Q.toFun_le.1 e.symm.le
  obtain ⟨A, hA, rfl⟩ := exists_rep h P
  obtain ⟨B, hB, rfl⟩ := exists_rep h P'
  exact D.cls_antisymm h1 (D.le_iff.1 h2)

theorem toFun_surjective : Function.Surjective Q.toFun := by
  classical
  intro P
  choose B o sup using fun k => (Q.reg k).exists_orth (P k)
  -- the outcomes of the orthogonal points
  let A : Finset X := Finset.univ.biUnion fun k => (B k).image fun p => ((Q.e k).symm p).1
  have mem : ∀ {x : X}, x ∈ A ↔ ∃ k, ∃ p ∈ B k, ((Q.e k).symm p).1 = x := by
    intro x
    simp only [A, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
  have hA : S.IsEvent A := by
    refine D.event_of_orth (fun x hx y hy xy => ?_) inferInstance
    obtain ⟨k, p, hp, rfl⟩ := mem.1 hx
    obtain ⟨l, q, hq, rfl⟩ := mem.1 hy
    by_cases kl : k = l
    · subst kl
      have pq : p ≠ q := fun e => xy (by rw [e])
      rw [← Q.val, (Q.tr k).zero_iff, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact o k p hp q hq pq
    · refine D.zero_of_kind fun e => kl (Q.κ.injective ?_)
      rw [← ((Q.e k).symm p).2, e]; exact ((Q.e l).symm q).2
  refine ⟨cls h A hA, ?_⟩
  rw [Q.toFun_cls]
  funext k
  rw [← sup k]
  refine le_antisymm (Finset.sup_le fun y hy => ?_) (Finset.sup_le fun p hp => ?_)
  · obtain ⟨l, p, hp, e⟩ := mem.1 (D.mem_part.1 hy)
    have kl : l = k := Q.κ.injective (by rw [← ((Q.e l).symm p).2, e]; exact y.2)
    subst kl
    have : y = (Q.e l).symm p := Subtype.ext e.symm
    rw [this, Equiv.apply_symm_apply]
    exact Finset.le_sup (f := fun a : Point (Q.F l) => a.1) hp
  · have m : (Q.e k).symm p ∈ D.part (Q.κ k) A := D.mem_part.2 (mem.2 ⟨k, p, hp, rfl⟩)
    have := Finset.le_sup (f := fun y => (Q.e k y).1) m
    rwa [Equiv.apply_symm_apply] at this

theorem toFun_perp (P : S.Logic h) (k : Fin r) : Q.toFun (compl h P) k = (Q.O k).perp (Q.toFun P k) := by
  obtain ⟨A, hA, rfl⟩ := exists_rep h P
  obtain ⟨C, hC⟩ := hA.exists_compl
  rw [compl_cls h hC, Q.toFun_cls, Q.toFun_cls]
  have key : ∀ x, Q.w k x (Q.ψ C k) = 1 ↔ x.1 ≤ (Q.O k).perp (Q.ψ A k) := by
    intro x
    obtain ⟨x, rfl⟩ := (Q.e k).surjective x
    rw [← (Q.tr k).zero_iff, Q.w_ψ hC.symm.event, Q.w_ψ hA]
    have := D.val_compl hC x.1
    constructor <;> intro j <;> linarith
  exact le_antisymm ((Q.reg k).atomistic _ _ fun x hx => (key x).1 (((Q.tr k).one_iff _ _).2 hx))
    ((Q.reg k).atomistic _ _ fun x hx => ((Q.tr k).one_iff _ _).1 ((key x).2 hx))

/-- **the logic is the product** -/
def rep : Rep h Q.F Q.O where
  e := { toEquiv := Equiv.ofBijective Q.toFun ⟨Q.toFun_injective, Q.toFun_surjective⟩, map_rel_iff' := Q.toFun_le }
  perp := Q.toFun_perp

end Parts

end IsFamily

/-- **(b)** the logic is, as an orthocomplemented lattice, a finite product of factors -/
def IsProduct (h : S.Algebraic) : Prop :=
  ∃ (r : ℕ) (F : Fin r → Type u) (_ : ∀ i, Lattice (F i)) (_ : ∀ i, BoundedOrder (F i)) (O : ∀ i, Ortho (F i)), (∀ i, (O i).IsFactor) ∧ Nonempty (Rep h F O)

/-- **The theorem on test spaces.** -/
theorem exists_family_iff [Nonempty X] : (∃ δ, IsFamily h δ) ↔ (∀ x y, out h x ≤ out h y → x = y) ∧ IsProduct h := by
  constructor
  · rintro ⟨δ, D⟩
    obtain ⟨r, ⟨Q⟩⟩ := D.exists_parts
    exact ⟨D.sep, r, Q.F, Q.lat, Q.bo, Q.O, Q.fac, ⟨Q.rep⟩⟩
  · rintro ⟨sep, r, F, _, _, O, fac, ⟨R⟩⟩
    choose w hw using fun i => (fac i).regular.2
    exact ⟨_, R.family sep (fun i => (fac i).regular.1.feet) (Ortho.IsTransition.pi hw)⟩

end TestSpace

end ChainLaw
