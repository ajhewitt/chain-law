import Geometry.Proofs.Planes.Coordinatize
import Geometry.Proofs.Planes.TestRep
import Geometry.Proofs.Spaces.Main

/-!
# More on test spaces

`Geometry.test_space_family` and `Geometry.finite_test_spaces`: every test has as many outcomes as the height of
the logic, on a finite test space only the factors of height one and two occur, the covering property, and the
example of an algebraic test space on which condition (a) fails.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace ChainLaw

/-! ### The number of outcomes of a test -/

/-- two finite sets of outcomes that exclude one another, with probabilities adding up to one, have the same size -/
theorem Table.card_eq {X : Type u} (T : Table X) {B B' : Finset X} (o : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → T.p a b = 0) (sum : ∀ x, ∑ b ∈ B, T.p x b = 1)
    (o' : ∀ a ∈ B', ∀ b ∈ B', a ≠ b → T.p a b = 0) (sum' : ∀ x, ∑ b ∈ B', T.p x b = 1) : B.card = B'.card := by
  classical
  by_cases three : T.Three
  · -- count the sum over both sets
    have sym := three.sym
    have h1 : ∑ a ∈ B, ∑ b ∈ B', T.p a b = B.card := by rw [Finset.sum_congr rfl fun a _ => sum' a]; simp
    have h2 : ∑ b ∈ B', ∑ a ∈ B, T.p b a = B'.card := by rw [Finset.sum_congr rfl fun b _ => sum b]; simp
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => sym a b, h2] at h1
    exact_mod_cast h1.symm
  · -- at most two outcomes exclude one another
    have small : ∀ {C : Finset X}, (∀ a ∈ C, ∀ b ∈ C, a ≠ b → T.p a b = 0) → C.card ≤ 2 := by
      intro C hC
      by_contra k
      obtain ⟨Y, sub, hY⟩ := Finset.exists_subset_card_eq (show 3 ≤ C.card by omega)
      obtain ⟨a, b, c, ab, ac, bc, rfl⟩ := Finset.card_eq_three.1 hY
      exact three ⟨a, b, c, hC a (sub (by simp)) b (sub (by simp)) ab, hC a (sub (by simp)) c (sub (by simp)) ac, hC b (sub (by simp)) c (sub (by simp)) bc⟩
    have pos : ∀ {C : Finset X}, (∀ x, ∑ b ∈ C, T.p x b = 1) → C.card ≠ 0 := by
      intro C hC k
      have := hC T.own
      rw [Finset.card_eq_zero.1 k, Finset.sum_empty] at this
      exact zero_ne_one this
    -- one outcome is all
    have one : ∀ {C C' : Finset X}, (∀ x, ∑ b ∈ C, T.p x b = 1) → C.card = 1 → C'.card ≤ 1 := by
      intro C C' hC k
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 k
      refine Finset.card_le_one.2 fun x _ y _ => ?_
      have hx := hC x
      have hy := hC y
      rw [Finset.sum_singleton] at hx hy
      rw [T.eq_of_one hx, T.eq_of_one hy]
    have b1 := small o
    have b2 := small o'
    have p1 := pos sum
    have p2 := pos sum'
    have q1 := one (C' := B') sum
    have q2 := one (C' := B) sum'
    omega

namespace TestSpace

variable {X : Type u} {S : TestSpace X} {h : S.Algebraic}

namespace IsFamily

variable {δ : X → X → ℝ} (D : IsFamily h δ)

include D

/-- **all tests have the same number of outcomes** -/
theorem card_eq {E E' : Finset X} (hE : E ∈ S.tests) (hE' : E' ∈ S.tests) : E.card = E'.card := by
  classical
  obtain ⟨x, -⟩ := S.ne E hE
  have : Nonempty X := ⟨x⟩
  have : Finite D.Kind := D.finite_kinds
  have : Fintype D.Kind := Fintype.ofFinite _
  have part : ∀ {E}, E ∈ S.tests → ∀ i, (∀ a ∈ D.part i E, ∀ b ∈ D.part i E, a ≠ b → (D.table i).p a b = 0) ∧ ∀ x, ∑ b ∈ D.part i E, (D.table i).p x b = 1 := by
    intro E hE i
    refine ⟨fun a ha b hb ab => D.event_orth ⟨E, hE, Finset.Subset.refl E⟩ (D.mem_part.1 ha) (D.mem_part.1 hb) fun e => ab (Subtype.ext e), fun x => ?_⟩
    rw [D.val_part]; exact D.sum _ E hE
  have cnt : ∀ E : Finset X, E.card = ∑ i : D.Kind, (D.part i E).card := by
    intro E
    rw [Finset.card_eq_sum_card_fiberwise (f := D.kind) (t := Finset.univ) fun _ _ => by simp]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold IsFamily.part
    rw [Finset.card_subtype]
  rw [cnt E, cnt E']
  exact Finset.sum_congr rfl fun i _ => (D.table i).card_eq (part hE i).1 (part hE i).2 (part hE' i).1 (part hE' i).2

/-- perspective events have the same number of outcomes -/
theorem card_persp {A B : Finset X} (p : S.Persp A B) : A.card = B.card := by
  classical
  obtain ⟨C, h1, h2⟩ := p
  have := D.card_eq h1.2 h2.2
  rw [Finset.card_union_of_disjoint h1.1, Finset.card_union_of_disjoint h2.1] at this
  omega

variable {ι : Type v} {F : ι → Type u} [∀ i, Lattice (F i)] [∀ i, BoundedOrder (F i)] {O : ∀ i, Ortho (F i)} (R : Rep h F O)

include R in
/-- **the height of the logic is the number of outcomes of every test** -/
theorem height_eq {E : Finset X} (hE : E ∈ S.tests) : Order.height (⊤ : ∀ i, F i) = E.card := by
  classical
  -- the number of outcomes of an element
  let n : (∀ i, F i) → ℕ := fun P => (exists_rep h (R.e.symm P)).choose.card
  have hn : ∀ {A : Finset X} (hA : S.IsEvent A), n (R.e (cls h A hA)) = A.card := by
    intro A hA
    have key : ∀ (P : S.Logic h) (k : ∃ (B : Finset X) (hB : S.IsEvent B), P = cls h B hB), P = cls h A hA → k.choose.card = A.card := by
      intro P k e
      exact (D.card_persp ((cls_eq h).1 (e.symm.trans k.choose_spec.choose_spec))).symm
    exact key _ _ (OrderIso.symm_apply_apply _ _)
  have mono : StrictMono n := by
    intro P Q lt
    obtain ⟨A, hA, e⟩ := exists_rep h (R.e.symm P)
    obtain rfl : P = R.e (cls h A hA) := by rw [← e, OrderIso.apply_symm_apply]
    obtain ⟨B, hB, e'⟩ := exists_rep h (R.e.symm Q)
    obtain rfl : Q = R.e (cls h B hB) := by rw [← e', OrderIso.apply_symm_apply]
    rw [hn, hn]
    obtain ⟨C, d, p⟩ := (cls_le h).1 (R.le_iff.1 lt.le)
    rw [← D.card_persp p, Finset.card_union_of_disjoint d]
    have : C.card ≠ 0 := fun k => lt.ne (by
      have : A ∪ C = A := by rw [Finset.card_eq_zero.1 k, Finset.union_empty]
      rw [this] at p
      rw [(cls_eq h).2 p])
    omega
  have ev : S.IsEvent E := ⟨E, hE, Finset.Subset.refl E⟩
  have top : R.e (cls h E ev) = ⊤ := R.test_eq hE
  have ntop : n ⊤ = E.card := by rw [← top]; exact hn ev
  refine le_antisymm ?_ ?_
  · have := Order.height_le_height_apply_of_strictMono n mono ⊤
    rw [Order.height_nat, ntop] at this
    exact this
  · -- the outcomes of the test one after the other
    have low : ∀ {A : Finset X} (hA : S.IsEvent A), (A.card : ℕ∞) ≤ Order.height (R.e (cls h A hA)) := by
      intro A
      induction A using Finset.induction_on with
      | empty => intro _; simp
      | insert a A ha ih =>
        intro hA
        have hA' := hA.mono (Finset.subset_insert a A)
        have lt : R.e (cls h A hA') < R.e (cls h (insert a A) hA) := by
          refine lt_of_le_of_ne (R.le_iff.2 (sub_le hA (Finset.subset_insert _ _))) fun e => ?_
          have := congrArg n e
          rw [hn, hn, Finset.card_insert_of_notMem ha] at this
          omega
        rw [Finset.card_insert_of_notMem ha]
        push_cast
        exact (add_le_add_left (ih hA') 1).trans (Order.height_add_one_le lt)
    rw [← top]; exact low ev

/-- **the covering property** of the logic: the join with an outcome covers -/
theorem covBy (f : ∀ i, (O i).Feet) (x : X) {A : Finset X} (hA : S.IsEvent A) (nx : ¬ out h x ≤ cls h A hA) :
    R.e (cls h A hA) ⋖ R.e (cls h A hA) ⊔ R.e (out h x) :=
  (Ortho.Feet.pi f).covBy (R.point D.sep x) fun k => nx (R.le_iff.1 k)

end IsFamily

end TestSpace

/-! ### Planes and Hermitian spaces have infinitely many points -/

variable {F : Type u} [Lattice F] [BoundedOrder F]

theorem Ortho.IsPlane.infinite {O : Ortho F} (h : O.IsPlane) {p : Point F → F → ℝ} (hp : O.IsTransition p) : Infinite (Point F) := by
  obtain ⟨K, C, _, _, J, fin, pos, g0, g1, e, he, hp'⟩ := h.coordinatize hp
  -- the points `(1, c, 0)` for `c` in the field
  have one : J.one ≠ 0 := by
    intro k
    have := J.toCompAlg.one_ne
    exact this k
  have inj : Function.Injective fun c : K => e.symm (JIdem.ptEquiv J (.aff (c • J.one) 0)).1 := by
    intro c d hcd
    have := (JIdem.ptEquiv J).injective (Subtype.ext (e.symm.injective hcd))
    have := (JPt.aff.inj this).1
    rw [← sub_eq_zero, ← sub_smul] at this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right one)
  have : Infinite K := inferInstance
  exact Infinite.of_injective (fun c : K => (⟨e.symm (JIdem.ptEquiv J (.aff (c • J.one) 0)).1, (e.symm.isAtom_iff _).2 (JIdem.ptEquiv J _).2⟩ : Point F))
    fun c d hcd => inj (congrArg Subtype.val hcd)

open scoped RightActions Quaternion in
/-- the lines of a Hermitian space of dimension at least three with a transition probability -/
theorem Herm.infinite {D : Type v} {V : Type u} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)
    (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ} (hp : H.ortho.IsTransition p) :
    Infinite (Point (Submodule Dᵐᵒᵖ V)) := by
  have cz : CharZero D := (H.main dim hp).1
  -- two vectors that are independent
  have nt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := Dᵐᵒᵖ) (by omega)
  obtain ⟨w, w0⟩ := exists_ne (0 : V)
  obtain ⟨v, hv⟩ : ∃ v, v ∉ Submodule.span Dᵐᵒᵖ {w} := by
    by_contra k
    push Not at k
    have top : Submodule.span Dᵐᵒᵖ {w} = ⊤ := Submodule.eq_top_iff'.2 k
    have := finrank_span_singleton (K := Dᵐᵒᵖ) w0
    rw [top, finrank_top] at this
    omega
  have ne : ∀ a : D, v + w <• a ≠ 0 := fun a k => hv (by
    have : v = w <• (-a) := by rw [MulOpposite.op_neg, neg_smul]; exact eq_neg_of_add_eq_zero_left k
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
  have : Infinite D := Infinite.of_injective (fun n : ℕ => (n : D)) Nat.cast_injective
  refine Infinite.of_injective (fun a : D => line D (v + w <• a) (ne a)) fun a b hab => ?_
  have h1 : v + w <• a ∈ (line D (v + w <• b) (ne b)).1 := by rw [← congrArg Subtype.val hab]; exact Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
  -- `v (c - 1) = w (a - b c)`
  have e : (c - 1) • v = w <• (a - b * c.unop) := by
    have : c • v + c • w <• b = v + w <• a := by rw [← smul_add]; exact hc
    rw [sub_smul, one_smul, MulOpposite.op_sub, sub_smul, MulOpposite.op_mul, MulOpposite.op_unop, mul_smul]
    rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
  have c1 : c = 1 := by
    by_contra k
    refine hv ?_
    have : v = (c - 1)⁻¹ • w <• (a - b * c.unop) := by rw [← e, smul_smul, inv_mul_cancel₀ (sub_ne_zero.2 k), one_smul]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
  rw [c1, sub_self, zero_smul, MulOpposite.unop_one, mul_one] at e
  have := (smul_eq_zero.1 e.symm).resolve_right w0
  exact sub_eq_zero.1 ((MulOpposite.op_eq_zero_iff _).1 this)

/-- **a factor with finitely many points has height one or two** -/
theorem Ortho.IsFactor.finite {O : Ortho F} (h : O.IsFactor) [Finite (Point F)] : O.IsTwo ∨ O.IsMO := by
  rcases h with h | h | ⟨h, c⟩ | ⟨D, V, _, _, _, _, _, H, dim, ⟨p, hp⟩, e, he⟩
  · exact .inl h
  · exact .inr h
  · obtain ⟨p, hp⟩ := c.exists_transition h
    exact absurd (h.infinite hp) (not_infinite_iff_finite.2 inferInstance)
  · have inf := H.infinite (by omega) hp
    refine absurd (Infinite.of_injective (fun x : Point (Submodule Dᵐᵒᵖ V) => (⟨e.symm x.1, (e.symm.isAtom_iff _).2 x.2⟩ : Point F)) fun x y k => ?_)
      (not_infinite_iff_finite.2 inferInstance)
    exact Subtype.ext (e.symm.injective (congrArg Subtype.val k))

namespace TestSpace

variable {X : Type u} {S : TestSpace X} {h : S.Algebraic} {ι : Type v} {F : ι → Type u} [∀ i, Lattice (F i)] [∀ i, BoundedOrder (F i)]
  {O : ∀ i, Ortho (F i)}

/-- **on a finite test space only the two-element lattice and the `MO_n` occur** -/
theorem Rep.finite (R : Rep h F O) (sep : ∀ x y, out h x ≤ out h y → x = y) [Finite X] (fac : ∀ i, (O i).IsFactor) (i : ι) :
    (O i).IsTwo ∨ (O i).IsMO := by
  classical
  have : Finite (Point (∀ i, F i)) := Finite.of_equiv X (R.point sep)
  have : Finite (Point (F i)) := Finite.of_injective (Ortho.incl i) fun _ _ k => Ortho.incl_inj' k
  exact (fac i).finite

end TestSpace

end ChainLaw
