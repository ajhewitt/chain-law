import Geometry.Proofs.Planes.ProductLattice
import Geometry.Proofs.Planes.TestProduct

/-!
# Families of weights are transition probabilities on the logic

Let the logic of an algebraic test space with finite tests be isomorphic to a product of orthomodular lattices, and
suppose that no outcome lies below another one.  Then the outcomes are the atoms, and the families of weights with (S)
and (C) are the transition probabilities on the product.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace ChainLaw

namespace TestSpace

variable {X : Type u} {S : TestSpace X} {h : S.Algebraic}

theorem Compl.empty {E : Finset X} (hE : E ∈ S.tests) : S.Compl ∅ E := by classical exact ⟨Finset.disjoint_empty_left _, by simpa using hE⟩

/-- an outcome is not in the class of the empty event -/
theorem out_not_le_empty {x : X} (e : S.IsEvent ∅) : ¬ out h x ≤ cls h ∅ e := by
  classical
  intro k
  obtain ⟨C, d, p⟩ := (cls_le h).1 k
  obtain ⟨G, h1, h2⟩ := p
  have t := h _ _ ⟨G, h2, h1⟩ _ (Compl.empty h1.2)
  exact Finset.disjoint_left.1 t.1 (Finset.mem_union_left _ (Finset.mem_singleton_self x))
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self x)))

theorem empty_le (e : S.IsEvent ∅) {A : Finset X} (hA : S.IsEvent A) : cls h ∅ e ≤ cls h A hA := by
  classical
  refine (cls_le h).2 ⟨A, Finset.disjoint_empty_left _, ?_⟩
  obtain ⟨C, hC⟩ := hA.exists_compl
  exact ⟨C, by simpa using hC, hC⟩

theorem out_le_of_mem {A : Finset X} (hA : S.IsEvent A) {x : X} (hx : x ∈ A) : out h x ≤ cls h A hA := by
  classical
  refine (cls_le h).2 ⟨A.erase x, by simp, ?_⟩
  obtain ⟨C, hC⟩ := hA.exists_compl
  have : {x} ∪ A.erase x = A := by rw [← Finset.insert_eq, Finset.insert_erase hx]
  rw [this]; exact ⟨C, hC, hC⟩

theorem sub_le {A B : Finset X} (hB : S.IsEvent B) (sub : A ⊆ B) : cls h A (hB.mono sub) ≤ cls h B hB := by
  classical
  refine (cls_le h).2 ⟨B \ A, Finset.disjoint_sdiff, ?_⟩
  obtain ⟨C, hC⟩ := hB.exists_compl
  rw [Finset.union_sdiff_of_subset sub]; exact ⟨C, hC, hC⟩

/-- the class of a test is the largest -/
theorem le_test {A E : Finset X} (hA : S.IsEvent A) (hE : E ∈ S.tests) : cls h A hA ≤ cls h E ⟨E, hE, Finset.Subset.refl E⟩ := by
  classical
  obtain ⟨C, hC⟩ := hA.exists_compl
  refine (cls_le h).2 ⟨C, hC.1, ∅, ⟨Finset.disjoint_empty_right _, by simpa using hC.2⟩, ⟨Finset.disjoint_empty_right _, by simpa using hE⟩⟩

namespace Rep

variable {ι : Type v} {F : ι → Type u} [∀ i, Lattice (F i)] [∀ i, BoundedOrder (F i)] {O : ∀ i, Ortho (F i)} (R : Rep h F O)

theorem le_iff {P Q : S.Logic h} : R.e P ≤ R.e Q ↔ P ≤ Q := R.e.le_iff_le

include R in
theorem trans {P Q U : S.Logic h} (h1 : P ≤ Q) (h2 : Q ≤ U) : P ≤ U := R.le_iff.1 ((R.le_iff.2 h1).trans (R.le_iff.2 h2))

theorem compl_eq {A C : Finset X} (k : S.Compl A C) : R.e (cls h C k.symm.event) = (Ortho.pi O).perp (R.e (cls h A k.event)) := by
  rw [← compl_cls h k]; exact funext fun i => R.perp _ i

include R in
theorem empty_event : S.IsEvent ∅ := by
  classical
  obtain ⟨A, hA, -⟩ := exists_rep h (R.e.symm ⊥)
  exact hA.mono (Finset.empty_subset _)

theorem empty_eq : R.e (cls h ∅ R.empty_event) = ⊥ := by
  obtain ⟨A, hA, e⟩ := exists_rep h (R.e.symm ⊥)
  refine le_bot_iff.1 ?_
  have : R.e (cls h A hA) = ⊥ := by rw [← e, OrderIso.apply_symm_apply]
  rw [← this]; exact R.le_iff.2 (empty_le _ hA)

theorem out_ne_bot (x : X) : R.e (out h x) ≠ ⊥ := fun k => by
  have : R.e (out h x) ≤ R.e (cls h ∅ R.empty_event) := by rw [k]; exact bot_le
  exact out_not_le_empty _ (R.le_iff.1 this)

theorem test_eq {E : Finset X} (hE : E ∈ S.tests) : R.e (cls h E ⟨E, hE, Finset.Subset.refl E⟩) = ⊤ := by
  obtain ⟨A, hA, e⟩ := exists_rep h (R.e.symm ⊤)
  refine top_le_iff.1 ?_
  have : R.e (cls h A hA) = ⊤ := by rw [← e, OrderIso.apply_symm_apply]
  rw [← this]; exact R.le_iff.2 (le_test hA hE)

/-- **the sum of orthogonal events is the join** -/
theorem union_eq {A B : Finset X} [DecidableEq X] (d : Disjoint A B) (ev : S.IsEvent (A ∪ B)) :
    R.e (cls h (A ∪ B) ev) = R.e (cls h A (ev.mono Finset.subset_union_left)) ⊔ R.e (cls h B (ev.mono Finset.subset_union_right)) := by
  classical
  have d' : ‹DecidableEq X› = fun a b => Classical.propDecidable (a = b) := Subsingleton.elim _ _
  subst d'
  set hA : S.IsEvent A := ev.mono Finset.subset_union_left
  set hB : S.IsEvent B := ev.mono Finset.subset_union_right
  have PU : R.e (cls h A hA) ≤ R.e (cls h (A ∪ B) ev) := R.le_iff.2 (sub_le ev Finset.subset_union_left)
  have QU : R.e (cls h B hB) ≤ R.e (cls h (A ∪ B) ev) := R.le_iff.2 (sub_le ev Finset.subset_union_right)
  -- the join is a class
  obtain ⟨D, hD, e⟩ := exists_rep h (R.e.symm (R.e (cls h A hA) ⊔ R.e (cls h B hB)))
  have eD : R.e (cls h D hD) = R.e (cls h A hA) ⊔ R.e (cls h B hB) := by rw [← e, OrderIso.apply_symm_apply]
  have AD : cls h A hA ≤ cls h D hD := R.le_iff.1 (by rw [eD]; exact le_sup_left)
  have BD : cls h B hB ≤ cls h D hD := R.le_iff.1 (by rw [eD]; exact le_sup_right)
  have DU : cls h D hD ≤ cls h (A ∪ B) ev := R.le_iff.1 (by rw [eD]; exact sup_le PU QU)
  -- what is missing is orthogonal to `D` and lies below `B`
  obtain ⟨S', dS, pS⟩ := (cls_le h).1 DU
  obtain ⟨R', dR, pR⟩ := (cls_le h).1 AD
  have evS : S.IsEvent (D ∪ S') := by obtain ⟨G, k, -⟩ := pS; exact k.event
  obtain ⟨d1, p1⟩ := Persp.union h pR.symm dS evS
  obtain ⟨C, hC⟩ := ev.exists_compl
  have hC1 : S.Compl (D ∪ S') C := h _ _ pS.symm _ hC
  have hC2 : S.Compl (A ∪ R' ∪ S') C := h _ _ p1 _ hC1
  -- `A ∪ C` is a complement of `B` and of `R' ∪ S'`
  have c1 : S.Compl B (A ∪ C) := by
    refine ⟨Finset.disjoint_union_right.2 ⟨d.symm, hC.1.mono_left Finset.subset_union_right⟩, ?_⟩
    have : B ∪ (A ∪ C) = A ∪ B ∪ C := by rw [← Finset.union_assoc, Finset.union_comm B A]
    rw [this]; exact hC.2
  have c2 : S.Compl (R' ∪ S') (A ∪ C) := by
    have e : R' ∪ S' ∪ (A ∪ C) = A ∪ R' ∪ S' ∪ C := by rw [Finset.union_assoc A, ← Finset.union_assoc (R' ∪ S'), Finset.union_comm (R' ∪ S') A]
    refine ⟨?_, by rw [e]; exact hC2.2⟩
    refine Finset.disjoint_union_right.2 ⟨(Finset.disjoint_union_right.2 ⟨dR, d1.mono_left Finset.subset_union_left⟩).symm, ?_⟩
    exact hC2.1.mono_left (by rw [Finset.union_assoc]; exact Finset.subset_union_right)
  have S0 : S' = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro s hs
    have evS' : S.IsEvent S' := evS.mono Finset.subset_union_right
    have s1 : out h s ≤ cls h D hD := by
      refine R.trans (out_le_of_mem c2.event (Finset.mem_union_right _ hs)) ?_
      have : cls h (R' ∪ S') c2.event = cls h B hB := (cls_eq h).2 ⟨_, c2, c1⟩
      rw [this]; exact BD
    -- `s` is orthogonal to `D` as well
    obtain ⟨G, hG⟩ := evS.exists_compl
    have k : S.Compl D (S' ∪ G) := ⟨Finset.disjoint_union_right.2 ⟨dS, hG.1.mono_left Finset.subset_union_left⟩, by rw [← Finset.union_assoc]; exact hG.2⟩
    have s2 : R.e (out h s) ≤ (Ortho.pi O).perp (R.e (cls h D hD)) := by
      rw [← R.compl_eq k]; exact R.le_iff.2 (out_le_of_mem k.symm.event (Finset.mem_union_left _ hs))
    exact R.out_ne_bot s (le_bot_iff.1 ((le_inf (R.le_iff.2 s1) s2).trans ((Ortho.pi O).disj _).le))
  subst S0
  have : cls h D hD = cls h (A ∪ B) ev := (cls_eq h).2 (by simpa using pS)
  rw [← this]; exact eD

/-! ### Outcomes are atoms -/

section sep

variable (sep : ∀ x y, out h x ≤ out h y → x = y)

include sep

theorem isAtom_out (x : X) : IsAtom (R.e (out h x)) := by
  classical
  refine isAtom_iff_le_of_ge.2 ⟨R.out_ne_bot x, fun P hP hle => ?_⟩
  obtain ⟨A, hA, e⟩ := exists_rep h (R.e.symm P)
  have eP : R.e (cls h A hA) = P := by rw [← e, OrderIso.apply_symm_apply]
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact absurd (eP.symm.trans R.empty_eq) hP
  · have h1 : out h a ≤ cls h A hA := out_le_of_mem hA ha
    have h2 : cls h A hA ≤ out h x := R.le_iff.1 (by rw [eP]; exact hle)
    have := sep a x (R.trans h1 h2)
    rw [← eP, ← this]; exact R.le_iff.2 h1

theorem exists_out {P : ∀ i, F i} (hP : IsAtom P) : ∃ x, R.e (out h x) = P := by
  classical
  obtain ⟨A, hA, e⟩ := exists_rep h (R.e.symm P)
  have eP : R.e (cls h A hA) = P := by rw [← e, OrderIso.apply_symm_apply]
  rcases A.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · exact absurd (eP.symm.trans R.empty_eq) hP.1
  · have h1 : R.e (out h a) ≤ P := by rw [← eP]; exact R.le_iff.2 (out_le_of_mem hA ha)
    exact ⟨a, (hP.le_iff.1 h1).resolve_left (R.out_ne_bot a)⟩

theorem out_inj {x y : X} (k : R.e (out h x) = R.e (out h y)) : x = y := sep x y (R.le_iff.1 k.le)

/-- **the outcomes are the atoms of the logic** -/
def point : X ≃ Point (∀ i, F i) :=
  Equiv.ofBijective (fun x => ⟨R.e (out h x), R.isAtom_out sep x⟩) ⟨fun _ _ k => R.out_inj sep (congrArg Subtype.val k), fun P => by
    obtain ⟨x, hx⟩ := R.exists_out sep P.2; exact ⟨x, Subtype.ext hx⟩⟩

theorem point_val (x : X) : (R.point sep x).1 = R.e (out h x) := rfl

/-! ### Transition probabilities give families -/

variable (f : ∀ i, (O i).Feet) {p : Point (∀ i, F i) → (∀ i, F i) → ℝ} (hp : (Ortho.pi O).IsTransition p)

include f hp

theorem val_eq (x : X) (A : Finset X) (hA : S.IsEvent A) : val (fun x y => p (R.point sep x) (R.e (out h y))) x A = p (R.point sep x) (R.e (cls h A hA)) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    have : R.e (cls h ∅ hA) = ⊥ := R.empty_eq
    rw [this]
    unfold val; rw [Finset.sum_empty]
    exact ((hp.zero_iff _ _).2 (by rw [(Ortho.pi O).perp_bot]; exact le_top)).symm
  | insert a A ha ih =>
    have hA' : S.IsEvent A := hA.mono (Finset.subset_insert _ _)
    have d : Disjoint A {a} := Finset.disjoint_singleton_right.2 ha
    have e : insert a A = A ∪ {a} := by rw [Finset.insert_eq, Finset.union_comm]
    have ev : S.IsEvent (A ∪ {a}) := by rw [← e]; exact hA
    have e2 : cls h (insert a A) hA = cls h (A ∪ {a}) ev := by congr 1
    rw [e2, R.union_eq d ev]
    -- the two parts are orthogonal
    obtain ⟨C, hC⟩ := ev.exists_compl
    have k : S.Compl {a} (A ∪ C) := by
      refine ⟨Finset.disjoint_union_right.2 ⟨d.symm, hC.1.mono_left Finset.subset_union_right⟩, ?_⟩
      have : {a} ∪ (A ∪ C) = A ∪ {a} ∪ C := by rw [← Finset.union_assoc, Finset.union_comm {a} A]
      rw [this]; exact hC.2
    have o : R.e (cls h A hA') ≤ (Ortho.pi O).perp (R.e (cls h {a} (ev.mono Finset.subset_union_right))) := by
      rw [← R.compl_eq k]; exact R.le_iff.2 (sub_le k.symm.event Finset.subset_union_left)
    rw [hp.sup (Ortho.Feet.pi f) _ o, ← ih hA']
    unfold val
    rw [Finset.sum_insert ha, add_comm]; rfl

/-- **a transition probability on the logic is a family of weights with (S) and (C)** -/
theorem family : IsFamily h fun x y => p (R.point sep x) (R.e (out h y)) where
  nonneg x y := hp.nonneg _ _
  le_one x y := hp.le_one _ _
  sum x E hE := by
    rw [R.val_eq sep f hp x E ⟨E, hE, Finset.Subset.refl E⟩, R.test_eq hE, hp.one_iff]; exact le_top
  sharp x y := by
    rw [hp.one_iff]
    exact ⟨fun k => (sep x y (R.le_iff.1 k)).symm, fun k => by rw [k]; exact le_rfl⟩
  cond x A hA k := by
    rw [R.val_eq sep f hp x A hA] at k ⊢
    have nx : ¬ (R.point sep x).1 ≤ (Ortho.pi O).perp (R.e (cls h A hA)) := fun j => k.ne' ((hp.zero_iff _ _).2 j)
    let y : Point (∀ i, F i) := ⟨_, (Ortho.Feet.pi f).atom _ _ nx⟩
    obtain ⟨z, hz⟩ := (R.point sep).surjective y
    have hz' : R.e (out h z) = (Ortho.pi O).foot (R.point sep x).1 (R.e (cls h A hA)) := congrArg Subtype.val hz
    refine ⟨z, R.le_iff.1 (by rw [hz']; exact inf_le_right), fun w hw => ?_⟩
    exact hp.chain _ _ _ (R.le_iff.2 hw) nx _ hz'

end sep

end Rep

/-! ### Families give transition probabilities -/

namespace IsFamily

variable {δ : X → X → ℝ} (D : IsFamily h δ)

include D

/-- **(a)** no outcome lies below another one -/
theorem sep (x y : X) (k : out h x ≤ out h y) : x = y := by
  have := D.out_le.1 k
  rw [val_single] at this
  exact ((D.sharp x y).1 this).symm

variable {ι : Type v} {F : ι → Type u} [∀ i, Lattice (F i)] [∀ i, BoundedOrder (F i)] {O : ∀ i, Ortho (F i)} (R : Rep h F O)

/-- the numbers on the product that a family gives -/
def prob (x : Point (∀ i, F i)) (P : ∀ i, F i) : ℝ := val δ ((R.point D.sep).symm x) (exists_rep h (R.e.symm P)).choose

theorem prob_eq (x : X) (A : Finset X) (hA : S.IsEvent A) : D.prob R (R.point D.sep x) (R.e (cls h A hA)) = val δ x A := by
  unfold prob
  rw [Equiv.symm_apply_apply]
  have key : ∀ (P : S.Logic h) (k : ∃ (B : Finset X) (hB : S.IsEvent B), P = cls h B hB), P = cls h A hA → val δ x k.choose = val δ x A := by
    intro P k e
    exact (D.val_persp ((cls_eq h).1 (e.symm.trans k.choose_spec.choose_spec)) x).symm
  exact key _ _ (OrderIso.symm_apply_apply _ _)

/-- the outcome of (C) is the Sasaki projection -/
theorem foot_eq (m : ∀ i, (O i).Modular) {x z : X} {A : Finset X} {hA : S.IsEvent A} (pos : 0 < val δ x A) (h1 : out h z ≤ cls h A hA)
    (h2 : δ x z = val δ x A) : R.e (out h z) = (Ortho.pi O).foot (R.e (out h x)) (R.e (cls h A hA)) := by
  classical
  have : Nonempty X := ⟨x⟩
  have M := Ortho.Modular.pi m
  obtain ⟨C, hC⟩ := hA.exists_compl
  have z1 : val δ z A = 1 := D.out_le.1 h1
  have zC : val δ z C = 0 := by linarith [D.val_compl hC z]
  have o : ∀ c ∈ C, δ z c = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => D.nonneg z y).1 zC
  have nz : z ∉ C := fun k => by have := o z k; rw [D.self] at this; exact one_ne_zero this
  have d : Disjoint C {z} := Finset.disjoint_singleton_right.2 nz
  have ev : S.IsEvent (C ∪ {z}) := by
    refine D.event_of_orth (fun a ha b hb ab => ?_) inferInstance
    rcases Finset.mem_union.1 ha with ha | ha
    · rcases Finset.mem_union.1 hb with hb | hb
      · exact D.event_orth hC.symm.event ha hb ab
      · rw [Finset.mem_singleton.1 hb]; exact D.zero_symm (o a ha)
    · rcases Finset.mem_union.1 hb with hb | hb
      · rw [Finset.mem_singleton.1 ha]; exact o b hb
      · exact absurd ((Finset.mem_singleton.1 ha).trans (Finset.mem_singleton.1 hb).symm) ab
  -- `x ≤ P' ∨ z`
  have le : R.e (out h x) ≤ (Ortho.pi O).perp (R.e (cls h A hA)) ⊔ R.e (out h z) := by
    have : R.e (out h x) ≤ R.e (cls h (C ∪ {z}) ev) := by
      refine R.le_iff.2 (D.out_le.2 ?_)
      rw [val_union d, val_single, h2]; linarith [D.val_compl hC x]
    rw [R.union_eq d ev] at this
    rw [← R.compl_eq hC]; exact this
  have zP : R.e (out h z) ≤ R.e (cls h A hA) := R.le_iff.2 h1
  have foot_le : (Ortho.pi O).foot (R.e (out h x)) (R.e (cls h A hA)) ≤ R.e (out h z) := by
    unfold Ortho.foot
    refine (inf_le_inf_right _ (sup_le le le_sup_left)).trans ?_
    have := M ((Ortho.pi O).perp (R.e (cls h A hA))) (R.e (out h z)) (by rw [(Ortho.pi O).invol]; exact zP)
    rw [(Ortho.pi O).invol] at this
    exact this.le
  -- the foot is not zero
  have nx : ¬ R.e (out h x) ≤ (Ortho.pi O).perp (R.e (cls h A hA)) := fun k => by
    rw [← R.compl_eq hC] at k
    have := D.out_le.1 (R.le_iff.1 k)
    linarith [D.val_compl hC x]
  refine (((R.isAtom_out D.sep z).le_iff.1 foot_le).resolve_left fun k => nx ?_).symm
  have k' : (R.e (out h x) ⊔ (Ortho.pi O).perp (R.e (cls h A hA))) ⊓ R.e (cls h A hA) = ⊥ := k
  have j := M.sup_inf (P := (Ortho.pi O).perp (R.e (cls h A hA))) (Q := R.e (out h x) ⊔ (Ortho.pi O).perp (R.e (cls h A hA))) le_sup_right
  rw [(Ortho.pi O).invol, k', sup_bot_eq] at j
  exact le_sup_left.trans j.symm.le

/-- **a family of weights with (S) and (C) is a transition probability on the logic** -/
theorem transition (m : ∀ i, (O i).Modular) : (Ortho.pi O).IsTransition (D.prob R) := by
  classical
  have key : ∀ {motive : Point (∀ i, F i) → (∀ i, F i) → Prop}, (∀ x A (hA : S.IsEvent A), motive (R.point D.sep x) (R.e (cls h A hA))) → ∀ x P, motive x P := by
    intro motive k x P
    obtain ⟨x, rfl⟩ := (R.point D.sep).surjective x
    obtain ⟨A, hA, e⟩ := exists_rep h (R.e.symm P)
    have : P = R.e (cls h A hA) := by rw [← e, OrderIso.apply_symm_apply]
    rw [this]; exact k x A hA
  have add : ∀ x P, D.prob R x P + D.prob R x ((Ortho.pi O).perp P) = 1 := key fun x A hA => by
    obtain ⟨C, hC⟩ := hA.exists_compl
    rw [← R.compl_eq hC, D.prob_eq, D.prob_eq]; exact D.val_compl hC x
  have one : ∀ x P, D.prob R x P = 1 ↔ x.1 ≤ P := key fun x A hA => by rw [D.prob_eq, ← D.out_le (hA := hA)]; exact R.le_iff.symm
  refine ⟨key fun x A hA => by rw [D.prob_eq]; exact D.val_nonneg x A, key fun x A hA => by rw [D.prob_eq]; exact D.val_le hA x, one, fun x P => ?_, add, ?_⟩
  · rw [← one]
    have := add x P
    constructor <;> intro k <;> linarith
  · intro x P Q hQ hx y hy
    obtain ⟨x, rfl⟩ := (R.point D.sep).surjective x
    obtain ⟨A, hA, e⟩ := exists_rep h (R.e.symm P)
    obtain rfl : P = R.e (cls h A hA) := by rw [← e, OrderIso.apply_symm_apply]
    obtain ⟨B, hB, e'⟩ := exists_rep h (R.e.symm Q)
    obtain rfl : Q = R.e (cls h B hB) := by rw [← e', OrderIso.apply_symm_apply]
    have v0 : val δ x A ≠ 0 := fun k => hx (by
      obtain ⟨C, hC⟩ := hA.exists_compl
      rw [← R.compl_eq hC]
      exact R.le_iff.2 (D.out_le.2 (by linarith [D.val_compl hC x])))
    have pos := lt_of_le_of_ne (D.val_nonneg x A) (Ne.symm v0)
    obtain ⟨z, h1, h2⟩ := D.cond x A hA pos
    have hz := D.foot_eq R m pos h1 (by rw [h2 z h1, D.self, mul_one])
    have yz : y = R.point D.sep z := Subtype.ext (hy.trans hz.symm)
    rw [yz, D.prob_eq, D.prob_eq, D.prob_eq]
    unfold val
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b hb => h2 b (R.trans (out_le_of_mem hB hb) (R.le_iff.1 hQ))

end IsFamily

end TestSpace

end ChainLaw
