import Geometry.Proofs.Planes.TestRep

/-!
# The test space of an orthomodular lattice

The finite sets of points that are orthogonal to one another and have the join `1` are the tests of an algebraic
test space whose logic is the lattice, and a transition probability on the lattice is a family of weights with
(S) and (C) on it.  So the test spaces of the theorem include the orthogonal triples of the points of a plane
and the orthogonal bases of a Hermitian space.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

namespace TestSpace

attribute [local instance] Classical.propDecidable

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}

/-- equality of points is decided as in the definitions -/
@[reducible] def decPt : DecidableEq (Point L) := fun a b => Classical.propDecidable (a = b)

attribute [local instance 10000] decPt

/-- pairwise orthogonal points -/
def Orth (O : Ortho L) (A : Finset (Point L)) : Prop := ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a.1 ≤ O.perp b.1

/-- the join of a finite set of points -/
def join (A : Finset (Point L)) : L := A.sup fun a => a.1

theorem join_union (A B : Finset (Point L)) : join (A ∪ B) = join A ⊔ join B := Finset.sup_union

theorem Orth.mono {A B : Finset (Point L)} (h : Orth O B) (s : A ⊆ B) : Orth O A := fun a ha b hb => h a (s ha) b (s hb)

/-- the union of sets with orthogonal joins -/
theorem Orth.union {A B : Finset (Point L)} (hA : Orth O A) (hB : Orth O B) (h : join A ≤ O.perp (join B)) : Orth O (A ∪ B) ∧ Disjoint A B := by
  have ac : ∀ a ∈ A, ∀ b ∈ B, a.1 ≤ O.perp b.1 := fun a ha b hb =>
    ((Finset.le_sup (f := fun a : Point L => a.1) ha).trans h).trans (O.anti (Finset.le_sup (f := fun a : Point L => a.1) hb))
  refine ⟨fun a ha b hb ab => ?_, Finset.disjoint_left.2 fun a ha hb => O.point_ne (ac a ha a hb)⟩
  rcases Finset.mem_union.1 ha with ha | ha
  · rcases Finset.mem_union.1 hb with hb | hb
    · exact hA a ha b hb ab
    · exact ac a ha b hb
  · rcases Finset.mem_union.1 hb with hb | hb
    · exact Ortho.orth_symm (ac b hb a ha)
    · exact hB a ha b hb ab

/-- disjoint parts of an orthogonal set have orthogonal joins -/
theorem Orth.split {A B : Finset (Point L)} (h : Orth O (A ∪ B)) (d : Disjoint A B) : join A ≤ O.perp (join B) := by
  refine Finset.sup_le fun a ha => Ortho.orth_symm (Finset.sup_le fun b hb => ?_)
  exact h b (Finset.mem_union_right _ hb) a (Finset.mem_union_left _ ha) fun e => Finset.disjoint_left.1 d ha (e ▸ hb)

variable (r : O.Regular) (ne : (⊥ : L) ≠ ⊤)

/-- **the test space of a lattice**: the tests are the finite sets of points that are orthogonal to one another
    and have the join `1` -/
def ofLattice : TestSpace (Point L) where
  tests := {E | Orth O E ∧ join E = ⊤}
  ne E hE := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact ne (by have := hE.2; unfold join at this; rwa [Finset.sup_empty] at this)
  cover x := by
    obtain ⟨B, h1, h2⟩ := r.exists_orth (O.perp x.1)
    have hx : Orth O {x} := fun a ha b hb ab => absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) ab
    have jx : join {x} = x.1 := Finset.sup_singleton
    refine ⟨{x} ∪ B, ⟨(hx.union h1 ?_).1, ?_⟩, Finset.mem_union_left _ (Finset.mem_singleton_self x)⟩
    · show join {x} ≤ O.perp (B.sup fun a => a.1); rw [jx, h2, O.invol]
    · rw [join_union, jx]; show x.1 ⊔ B.sup (fun a => a.1) = ⊤; rw [h2, O.sup_perp]

theorem ofLattice_event {A : Finset (Point L)} : (ofLattice r ne).IsEvent A ↔ Orth O A := by
  constructor
  · rintro ⟨E, hE, s⟩; exact hE.1.mono s
  · intro h
    obtain ⟨B, h1, h2⟩ := r.exists_orth (O.perp (join A))
    have k := h.union h1 (by show join A ≤ O.perp (B.sup fun a => a.1); rw [h2, O.invol])
    exact ⟨A ∪ B, ⟨k.1, by rw [join_union]; show join A ⊔ B.sup (fun a => a.1) = ⊤; rw [h2, O.sup_perp]⟩, Finset.subset_union_left⟩

/-- complementary events have complementary joins -/
theorem ofLattice_compl {A B : Finset (Point L)} : (ofLattice r ne).Compl A B ↔ Orth O A ∧ Orth O B ∧ join B = O.perp (join A) := by
  constructor
  · rintro ⟨d, h, t⟩
    have k := h.split d
    refine ⟨h.mono Finset.subset_union_left, h.mono Finset.subset_union_right, ?_⟩
    have m := r.feet.mod (join A) (join B) (Ortho.orth_symm k)
    rw [← join_union, t, top_inf_eq] at m
    exact m.symm
  · rintro ⟨h1, h2, e⟩
    have k := h1.union h2 (by rw [e, O.invol])
    exact ⟨k.2, k.1, by rw [join_union, e, O.sup_perp]⟩

theorem ofLattice_persp {A B : Finset (Point L)} : (ofLattice r ne).Persp A B ↔ Orth O A ∧ Orth O B ∧ join A = join B := by
  constructor
  · rintro ⟨C, h1, h2⟩
    rw [ofLattice_compl] at h1 h2
    exact ⟨h1.1, h2.1, O.perp_inj (h1.2.2.symm.trans h2.2.2)⟩
  · rintro ⟨h1, h2, e⟩
    obtain ⟨C, c1, c2⟩ := r.exists_orth (O.perp (join A))
    exact ⟨C, (ofLattice_compl r ne).2 ⟨h1, c1, c2⟩, (ofLattice_compl r ne).2 ⟨h2, c1, by rw [← e]; exact c2⟩⟩

theorem ofLattice_algebraic : (ofLattice r ne).Algebraic := by
  intro A B p C hC
  rw [ofLattice_persp] at p
  rw [ofLattice_compl] at hC ⊢
  exact ⟨p.2.1, hC.2.1, by rw [← p.2.2]; exact hC.2.2⟩

/-- the join of the events of a class -/
def toLattice : (ofLattice r ne).Logic (ofLattice_algebraic r ne) → L :=
  Quotient.lift (fun A => join A.1) fun _ _ p => ((ofLattice_persp r ne).1 p).2.2

theorem toLattice_le {P Q : (ofLattice r ne).Logic (ofLattice_algebraic r ne)} : toLattice r ne P ≤ toLattice r ne Q ↔ P ≤ Q := by
  obtain ⟨A, hA, rfl⟩ := exists_rep _ P
  obtain ⟨B, hB, rfl⟩ := exists_rep _ Q
  show join A ≤ join B ↔ _
  rw [cls_le]
  constructor
  · intro k
    obtain ⟨C, c1, c2⟩ := r.exists_orth (join B ⊓ O.perp (join A))
    have oA := (ofLattice_event r ne).1 hA
    have oB := (ofLattice_event r ne).1 hB
    have u := oA.union c1 (by show join A ≤ O.perp (C.sup fun a => a.1); rw [c2]; exact Ortho.orth_symm inf_le_right)
    refine ⟨C, u.2, (ofLattice_persp r ne).2 ⟨u.1, oB, ?_⟩⟩
    rw [join_union]; show join A ⊔ C.sup (fun a => a.1) = _; rw [c2]; exact r.feet.mod.sup_inf k
  · rintro ⟨C, -, p⟩
    rw [← ((ofLattice_persp r ne).1 p).2.2, join_union]; exact le_sup_left

/-- **the logic is the lattice** -/
def ofLattice_rep : Rep (ofLattice_algebraic r ne) (fun _ : PUnit.{1} => L) fun _ => O where
  e :=
    { toFun := fun P _ => toLattice r ne P
      invFun := fun f => cls _ (r.exists_orth (f ⟨⟩)).choose ((ofLattice_event r ne).2 (r.exists_orth (f ⟨⟩)).choose_spec.1)
      left_inv := fun P => by
        obtain ⟨A, hA, rfl⟩ := exists_rep _ P
        refine (cls_eq _).2 ((ofLattice_persp r ne).2 ⟨(r.exists_orth (join A)).choose_spec.1, (ofLattice_event r ne).1 hA, (r.exists_orth (join A)).choose_spec.2⟩)
      right_inv := fun f => funext fun _ => (r.exists_orth (f ⟨⟩)).choose_spec.2
      map_rel_iff' := fun {P Q} => ⟨fun k => (toLattice_le r ne).1 (k ⟨⟩), fun k _ => (toLattice_le r ne).2 k⟩ }
  perp P i := by
    obtain ⟨A, hA, rfl⟩ := exists_rep _ P
    obtain ⟨C, hC⟩ := hA.exists_compl
    rw [compl_cls _ hC]
    exact ((ofLattice_compl r ne).1 hC).2.2

theorem ofLattice_sep (x y : Point L) (k : out (ofLattice_algebraic r ne) x ≤ out (ofLattice_algebraic r ne) y) : x = y := by
  have := (toLattice_le r ne).2 k
  have e : ∀ x : Point L, toLattice r ne (out (ofLattice_algebraic r ne) x) = x.1 := fun x => Finset.sup_singleton
  rw [e, e] at this
  exact point_le this

/-- **a transition probability on the lattice is a family of weights with (S) and (C)** on the test space -/
theorem ofLattice_family {p : Point L → L → ℝ} (hp : O.IsTransition p) : IsFamily (ofLattice_algebraic r ne) fun x y => p x y.1 := by
  have pi : (Ortho.pi fun _ : PUnit.{1} => O).IsTransition (Ortho.piProb fun _ => p) := Ortho.IsTransition.pi fun _ => hp
  have := (ofLattice_rep r ne).family (ofLattice_sep r ne) (fun _ => r.feet) pi
  have e : (fun x y : Point L => Ortho.piProb (fun _ : PUnit.{1} => p) ((ofLattice_rep r ne).point (ofLattice_sep r ne) x) ((ofLattice_rep r ne).e (out _ y))) = fun x y => p x y.1 := by
    funext x y
    have ex : (ofLattice_rep r ne).point (ofLattice_sep r ne) x = Ortho.incl PUnit.unit x := by
      refine Subtype.ext (funext fun i => ?_)
      rw [Ortho.incl_self]; exact Finset.sup_singleton
    rw [ex, Ortho.piProb_incl]
    congr 1
    exact Finset.sup_singleton
  rwa [e] at this

end TestSpace

end ChainLaw
