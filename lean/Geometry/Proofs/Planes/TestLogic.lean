import Geometry.Premises
import Shared.Table.Table

/-!
# The logic of a test space with a family of weights

`x ≤ P` exactly when `δ x P = 1`; the outcomes of a finite set that
exclude one another pairwise form an event; and the outcomes that are linked by weights that do not vanish form a
table with single exclusion.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

namespace TestSpace

attribute [local instance] Classical.propDecidable

variable {X : Type u} {S : TestSpace X} (h : S.Algebraic)

/-! ### The order -/

theorem cls_eq {A B : Finset X} {hA : S.IsEvent A} {hB : S.IsEvent B} : cls h A hA = cls h B hB ↔ S.Persp A B :=
  ⟨fun e => Quotient.exact e, fun k => Quotient.sound k⟩

include h in
/-- the union with a set that is disjoint from a perspective event -/
theorem Persp.union {A A' C : Finset X} (p : S.Persp A' A) (d : Disjoint A' C) (e : S.IsEvent (A' ∪ C)) :
    Disjoint A C ∧ S.Persp (A' ∪ C) (A ∪ C) := by
  obtain ⟨D, hD⟩ := e.exists_compl
  have d1 : Disjoint A' D := hD.1.mono_left Finset.subset_union_left
  have d2 : Disjoint C D := hD.1.mono_left Finset.subset_union_right
  have k : S.Compl A' (C ∪ D) := ⟨Finset.disjoint_union_right.2 ⟨d, d1⟩, by rw [← Finset.union_assoc]; exact hD.2⟩
  have k' := h _ _ p _ k
  have d3 := Finset.disjoint_union_right.1 k'.1
  exact ⟨d3.1, D, hD, ⟨Finset.disjoint_union_left.2 ⟨d3.2, d2⟩, by rw [Finset.union_assoc]; exact k'.2⟩⟩

theorem cls_le {A B : Finset X} {hA : S.IsEvent A} {hB : S.IsEvent B} : cls h A hA ≤ cls h B hB ↔ ∃ C, Disjoint A C ∧ S.Persp (A ∪ C) B := by
  constructor
  · rintro ⟨A₁, C, d, e, h1, h2⟩
    obtain ⟨d', p⟩ := Persp.union h ((cls_eq h).1 h1).symm d e
    exact ⟨C, d', (S.setoid h).iseqv.trans (x := ⟨_, by obtain ⟨D, k1, k2⟩ := p; exact k2.event⟩) (y := ⟨_, e⟩) (z := ⟨B, hB⟩) p.symm ((cls_eq h).1 h2).symm⟩
  · rintro ⟨C, d, p⟩
    have e : S.IsEvent (A ∪ C) := by obtain ⟨D, k, -⟩ := p; exact k.event
    exact ⟨A, C, d, e, rfl, ((cls_eq h).2 p.symm)⟩

theorem compl_cls {A B : Finset X} (k : S.Compl A B) : compl h (cls h A k.event) = cls h B k.symm.event := by
  refine (cls_eq h).2 ⟨A, ?_, k.symm⟩
  exact (IsEvent.exists_compl k.event).choose_spec.symm

theorem exists_rep (P : S.Logic h) : ∃ (A : Finset X) (hA : S.IsEvent A), P = cls h A hA := by
  obtain ⟨⟨A, hA⟩, rfl⟩ := Quotient.exists_rep P; exact ⟨A, hA, rfl⟩

/-! ### Values -/

theorem val_union {δ : X → X → ℝ} {A B : Finset X} (d : Disjoint A B) (x : X) : val δ x (A ∪ B) = val δ x A + val δ x B := Finset.sum_union d

theorem val_single (δ : X → X → ℝ) (x y : X) : val δ x {y} = δ x y := Finset.sum_singleton _ _

namespace IsFamily

variable {h} {δ : X → X → ℝ} (D : IsFamily h δ)

include D

theorem self (x : X) : δ x x = 1 := (D.sharp x x).2 rfl

theorem val_nonneg (x : X) (A : Finset X) : 0 ≤ val δ x A := Finset.sum_nonneg fun y _ => D.nonneg x y

theorem val_compl {A B : Finset X} (k : S.Compl A B) (x : X) : val δ x A + val δ x B = 1 := by
  rw [← val_union k.1]; exact D.sum x _ k.2

theorem val_le {A : Finset X} (hA : S.IsEvent A) (x : X) : val δ x A ≤ 1 := by
  obtain ⟨B, k⟩ := hA.exists_compl
  have := D.val_compl k x
  linarith [D.val_nonneg x B]

theorem val_persp {A B : Finset X} (p : S.Persp A B) (x : X) : val δ x A = val δ x B := by
  obtain ⟨C, k1, k2⟩ := p
  linarith [D.val_compl k1 x, D.val_compl k2 x]

/-- **an outcome lies below a class exactly when its weight is one there** -/
theorem out_le {A : Finset X} {hA : S.IsEvent A} {x : X} : out h x ≤ cls h A hA ↔ val δ x A = 1 := by
  constructor
  · intro k
    obtain ⟨C, d, p⟩ := (cls_le h).1 k
    have e : S.IsEvent ({x} ∪ C) := by obtain ⟨D, k, -⟩ := p; exact k.event
    have h1 := D.val_le e x
    rw [← D.val_persp p x]
    rw [val_union d, val_single, D.self] at h1 ⊢
    linarith [D.val_nonneg x C]
  · intro k
    obtain ⟨z, h1, h2⟩ := D.cond x A hA (by rw [k]; exact one_pos)
    have := h2 z h1
    rw [k, one_mul, D.self] at this
    rwa [(D.sharp x z).1 this] at h1

/-- **a weight vanishes exactly at the outcomes that share a test with its own** -/
theorem zero_iff {x y : X} : δ x y = 0 ↔ ∃ E ∈ S.tests, x ∈ E ∧ y ∈ E ∧ x ≠ y := by
  constructor
  · intro k
    obtain ⟨C, hC⟩ := (singleton_event (S := S) y).exists_compl
    have h1 := D.val_compl hC x
    rw [val_single, k, zero_add] at h1
    obtain ⟨B, d, p⟩ := (cls_le h).1 ((D.out_le (hA := hC.symm.event)).2 h1)
    have := h _ _ p.symm _ hC.symm
    refine ⟨_, this.2, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self x)), Finset.mem_union_right _ (Finset.mem_singleton_self y), ?_⟩
    rintro rfl
    exact Finset.disjoint_left.1 this.1 (Finset.mem_union_left _ (Finset.mem_singleton_self x)) (Finset.mem_singleton_self x)
  · rintro ⟨E, hE, hx, hy, xy⟩
    have h1 := D.sum x E hE
    have h2 : δ x x + δ x y ≤ val δ x E := by
      have : val δ x {x, y} ≤ val δ x E := Finset.sum_le_sum_of_subset_of_nonneg (by
        intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact hx
        · rw [Finset.mem_singleton.1 hz]; exact hy) fun z _ _ => D.nonneg x z
      unfold val at this ⊢
      rwa [Finset.sum_pair xy] at this
    rw [D.self] at h2
    exact le_antisymm (by linarith) (D.nonneg x y)

theorem zero_symm {x y : X} (k : δ x y = 0) : δ y x = 0 := by
  obtain ⟨E, hE, hx, hy, xy⟩ := D.zero_iff.1 k
  exact D.zero_iff.2 ⟨E, hE, hy, hx, xy.symm⟩

theorem event_orth {A : Finset X} (hA : S.IsEvent A) {x y : X} (hx : x ∈ A) (hy : y ∈ A) (xy : x ≠ y) : δ x y = 0 := by
  obtain ⟨E, hE, sub⟩ := hA
  exact D.zero_iff.2 ⟨E, hE, sub hx, sub hy, xy⟩

/-- **outcomes that exclude one another pairwise form an event** -/
theorem event_of_orth {A : Finset X} (o : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ x y = 0) (ne : Nonempty X) : S.IsEvent A := by
  induction A using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := ne
    obtain ⟨E, hE, -⟩ := S.cover x
    exact ⟨E, hE, Finset.empty_subset _⟩
  | insert a A ha ih =>
    have hA := ih fun x hx y hy => o x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    obtain ⟨C, hC⟩ := hA.exists_compl
    have z : val δ a A = 0 := Finset.sum_eq_zero fun y hy => o a (Finset.mem_insert_self _ _) y (Finset.mem_insert_of_mem hy) fun e => ha (e ▸ hy)
    have h1 := D.val_compl hC a
    rw [z, zero_add] at h1
    obtain ⟨B, d, p⟩ := (cls_le h).1 ((D.out_le (hA := hC.symm.event)).2 h1)
    have := h _ _ p.symm _ hC.symm
    refine ⟨_, this.2, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))
    · exact Finset.mem_union_right _ hy

/-- an event that no outcome excludes as a whole is a test -/
theorem test_of_max {A : Finset X} (hA : S.IsEvent A) (mx : ∀ x, (∀ y ∈ A, δ x y = 0) → False) : A ∈ S.tests := by
  obtain ⟨E, hE, sub⟩ := hA
  have : A = E := by
    refine Finset.Subset.antisymm sub fun x hx => ?_
    by_contra k
    exact mx x fun y hy => D.event_orth ⟨E, hE, Finset.Subset.refl E⟩ hx (sub hy) fun e => k (e ▸ hy)
  rw [this]; exact hE

/-! ### Linked outcomes -/

/-- outcomes linked by weights that do not vanish -/
def linked : Setoid X where
  r := Relation.ReflTransGen fun x y => δ x y ≠ 0
  iseqv :=
    { refl := fun _ => .refl
      symm := fun {x y} k => by
        induction k with
        | refl => exact .refl
        | tail _ h1 ih => exact Relation.ReflTransGen.head (fun e => h1 (D.zero_symm e)) ih
      trans := fun h1 h2 => h1.trans h2 }

/-- the kinds of outcomes -/
def Kind : Type u := Quotient D.linked

/-- the kind of an outcome -/
def kind (x : X) : D.Kind := Quotient.mk D.linked x

theorem kind_eq {x y : X} (k : δ x y ≠ 0) : D.kind x = D.kind y := Quotient.sound (show D.linked.r x y from .single k)

/-- weights vanish between outcomes of different kinds -/
theorem zero_of_kind {x y : X} (k : D.kind x ≠ D.kind y) : δ x y = 0 := by by_contra j; exact k (D.kind_eq j)

/-- the state after a no to `b` -/
theorem exists_leave (b x : X) (xb : x ≠ b) : ∃ z, δ z b = 0 ∧ δ x z = 1 - δ x b ∧ ∀ y, δ y b = 0 → δ x y = (1 - δ x b) * δ z y := by
  obtain ⟨C, hC⟩ := (singleton_event (S := S) b).exists_compl
  have v : ∀ y, val δ y C = 1 - δ y b := fun y => by have := D.val_compl hC y; rw [val_single] at this; linarith
  have lt : δ x b < 1 := lt_of_le_of_ne (D.le_one x b) fun k => xb ((D.sharp x b).1 k).symm
  obtain ⟨z, h1, h2⟩ := D.cond x C hC.symm.event (by rw [v]; linarith)
  have z1 := (D.out_le).1 h1
  rw [v] at z1
  refine ⟨z, by linarith, by rw [h2 z h1, v, D.self, mul_one], fun y hy => ?_⟩
  rw [← v]; exact h2 y ((D.out_le).2 (by rw [v, hy, sub_zero]))

/-- **the outcomes of one kind are a table with single exclusion** -/
def table (i : D.Kind) : Table {x : X // D.kind x = i} where
  p x y := δ x.1 y.1
  nonneg x y := D.nonneg _ _
  le_one x y := D.le_one _ _
  self x := D.self _
  eq_of_one {x y} k := Subtype.ext ((D.sharp x.1 y.1).1 k).symm
  symm0 k := D.zero_symm k
  lv b x := if xb : x.1 = b.1 then b else ⟨(D.exists_leave b.1 x.1 xb).choose, by
    have hz := (D.exists_leave b.1 x.1 xb).choose_spec.2.1
    have lt : δ x.1 b.1 < 1 := lt_of_le_of_ne (D.le_one _ _) fun k => xb ((D.sharp x.1 b.1).1 k).symm
    rw [← D.kind_eq (x := x.1) (by rw [hz]; linarith)]; exact x.2⟩
  lv_self b := dif_pos rfl
  lv_perp {b x} k := by
    have xb : ¬ x.1 = b.1 := fun e => k (Subtype.ext e)
    rw [dif_neg xb]; exact (D.exists_leave b.1 x.1 xb).choose_spec.1
  p_lv {b x} k := by
    have xb : ¬ x.1 = b.1 := fun e => k (Subtype.ext e)
    rw [dif_neg xb]; exact (D.exists_leave b.1 x.1 xb).choose_spec.2.1
  single {b x y} k hy := by
    have xb : ¬ x.1 = b.1 := fun e => k (Subtype.ext e)
    rw [dif_neg xb]; exact (D.exists_leave b.1 x.1 xb).choose_spec.2.2 y.1 hy
  own := ⟨Quotient.out i, Quotient.out_eq i⟩
  reach x := by
    have : D.linked.r (Quotient.out i) x.1 := Quotient.exact ((Quotient.out_eq i).trans x.2.symm)
    -- a path stays in the kind
    have key : ∀ {a b : X} (p : Relation.ReflTransGen (fun x y => δ x y ≠ 0) a b) (ha : D.kind a = i), ∃ hb : D.kind b = i,
        Relation.ReflTransGen (fun x y : {x : X // D.kind x = i} => δ x.1 y.1 ≠ 0) ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b p ha
      induction p with
      | refl => exact ⟨ha, .refl⟩
      | tail _ h1 ih =>
        obtain ⟨hb, q⟩ := ih
        exact ⟨(D.kind_eq h1).symm.trans hb, q.tail h1⟩
    obtain ⟨hb, q⟩ := key this (Quotient.out_eq i)
    exact q

theorem table_p (i : D.Kind) (x y : {x : X // D.kind x = i}) : (D.table i).p x y = δ x.1 y.1 := rfl

/-- the outcomes of one kind in a test -/
def part (i : D.Kind) (A : Finset X) : Finset {x : X // D.kind x = i} := A.subtype fun x => D.kind x = i

theorem mem_part {i : D.Kind} {A : Finset X} {x : {x : X // D.kind x = i}} : x ∈ D.part i A ↔ x.1 ∈ A := Finset.mem_subtype

/-- the weights see only the part of their own kind -/
theorem val_part {i : D.Kind} (x : {x : X // D.kind x = i}) (A : Finset X) : ∑ y ∈ D.part i A, (D.table i).p x y = val δ x.1 A := by
  unfold val part
  have : ∑ y ∈ A.subtype (fun x => D.kind x = i), (D.table i).p x y = ∑ y ∈ A.filter (fun x => D.kind x = i), δ x.1 y :=
    Finset.sum_subtype_eq_sum_filter (s := A) (p := fun x => D.kind x = i) fun y => δ x.1 y
  rw [this, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases k : D.kind y = i
  · rw [if_pos k]
  · rw [if_neg k, D.zero_of_kind (fun e => k (e.symm.trans x.2))]

/-- the kinds are finitely many, because every test has outcomes of every kind -/
theorem kind_surj {E : Finset X} (hE : E ∈ S.tests) (i : D.Kind) : ∃ x ∈ E, D.kind x = i := by
  by_contra k
  push Not at k
  have h1 := D.sum (Quotient.out i) E hE
  have : val δ (Quotient.out i) E = 0 := Finset.sum_eq_zero fun y hy => D.zero_of_kind fun e => k y hy (by rw [← e]; exact Quotient.out_eq i)
  rw [this] at h1; exact zero_ne_one h1

theorem finite_kinds [ne : Nonempty X] : Finite D.Kind := by
  obtain ⟨x⟩ := ne
  obtain ⟨E, hE, -⟩ := S.cover x
  exact Finite.of_surjective (fun y : E => D.kind y.1) fun i => by
    obtain ⟨y, hy, e⟩ := D.kind_surj hE i
    exact ⟨⟨y, hy⟩, e⟩

end IsFamily

end TestSpace

end ChainLaw
