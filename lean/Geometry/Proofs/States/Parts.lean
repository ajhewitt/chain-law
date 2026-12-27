import Geometry.Proofs.States.Exposed
import Geometry.Proofs.States.ToPostulate
import Geometry.Words.Algebras
import Shared.Table.Symmetry

/-!
# Separate parts: the purity gives the symmetry

Let what the noes leave of pure states be pure.  Then the pure states that are linked to a given one, by pairs that do not exclude
each other, form a table with single exclusion (`part`).  If three of them exclude one another, the probabilities among them are
symmetric, by the theorem on tables that serves `Answers`, too.  So the purity gives the symmetry whenever no part has two
exclusive states only.  Nothing but the tests for the pure states is needed for this.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.StateSpace.Tests

universe w

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {M : StateSpace W} {T : M.Tests}

/-- what the no to `b` leaves of another pure state `x`, up to its intensity, if that is pure -/
theorem leave (hP : ∀ x ∈ M.pure, ∀ y ∈ M.pure, ∃ r : ℝ, ∃ z ∈ M.pure, T.no x y = r • z) {b x : W} (hb : b ∈ M.pure) (hx : x ∈ M.pure) (ne : x ≠ b) :
    ∃ z ∈ M.pure, T.test b x < 1 ∧ T.test b z = 0 ∧ T.test z x = 1 - T.test b x ∧
      ∀ y ∈ M.pure, T.test b y = 0 → T.test y x = (1 - T.test b x) * T.test y z := by
  obtain ⟨r, z, hz, e⟩ := hP b hb x hx
  have hr : r = 1 - T.test b x := by
    have h1 := T.weight b hb x (pure_cone hx)
    rwa [e, map_smul, pure_e hz, pure_e hx, smul_eq_mul, mul_one] at h1
  have lt : T.test b x < 1 := lt_of_le_of_ne ((T.effect b hb x (pure_cone hx)).2.trans_eq (pure_e hx)) fun k => ne (T.only hb (pure_state hx) k)
  have r0 : r ≠ 0 := by rw [hr]; linarith
  have bz : T.test b z = 0 := by
    have h1 : T.test b (T.no b x) = 0 := LinearMap.congr_fun (T.test_no hb) x
    rw [e, map_smul, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).elim (fun k => absurd k r0) id
  have all : ∀ y ∈ M.pure, T.test b y = 0 → T.test y x = (1 - T.test b x) * T.test y z := fun y hy h => by
    have h1 : T.test y (T.no b x) = T.test y x :=
      LinearMap.congr_fun (T.forms hb (b := (T.test y).toLinearMap) (fun v hv => T.test_nonneg hy hv) (T.excl hy hb h)) x
    rw [← h1, e, map_smul, smul_eq_mul, hr]
  exact ⟨z, hz, lt, bz, by rw [all z hz bz, T.sure z hz, mul_one], all⟩

variable (T) in
/-- two pure states that do not exclude each other -/
def Link (x y : W) : Prop := x ∈ M.pure ∧ y ∈ M.pure ∧ T.test y x ≠ 0

open Classical in
/-- **the part of a pure state**, as a table: the probabilities for the pure states that are linked to it -/
def part (hP : ∀ x ∈ M.pure, ∀ y ∈ M.pure, ∃ r : ℝ, ∃ z ∈ M.pure, T.no x y = r • z) {own : W} (ho : own ∈ M.pure) :
    Table {x : W // x ∈ M.pure ∧ Relation.ReflTransGen T.Link own x} where
  p x y := T.test y.1 x.1
  nonneg x y := T.test_nonneg y.2.1 (pure_cone x.2.1)
  le_one x y := (T.effect y.1 y.2.1 x.1 (pure_cone x.2.1)).2.trans_eq (pure_e x.2.1)
  self x := T.sure x.1 x.2.1
  eq_of_one {x y} h := Subtype.ext (T.only y.2.1 (pure_state x.2.1) h)
  symm0 {x y} h := T.excl x.2.1 y.2.1 h
  lv b x := if h : x.1 = b.1 then b else
    ⟨(leave hP b.2.1 x.2.1 h).choose, (leave hP b.2.1 x.2.1 h).choose_spec.1, x.2.2.tail ⟨x.2.1, (leave hP b.2.1 x.2.1 h).choose_spec.1, by
      have k := (leave hP b.2.1 x.2.1 h).choose_spec.2
      rw [k.2.2.1]; linarith [k.1]⟩⟩
  lv_self b := dif_pos rfl
  lv_perp {b x} ne := by
    have h : ¬ x.1 = b.1 := fun k => ne (Subtype.ext k)
    rw [dif_neg h]; exact (leave hP b.2.1 x.2.1 h).choose_spec.2.2.1
  p_lv {b x} ne := by
    have h : ¬ x.1 = b.1 := fun k => ne (Subtype.ext k)
    rw [dif_neg h]; exact (leave hP b.2.1 x.2.1 h).choose_spec.2.2.2.1
  single {b x y} ne hy := by
    have h : ¬ x.1 = b.1 := fun k => ne (Subtype.ext k)
    rw [dif_neg h]; exact (leave hP b.2.1 x.2.1 h).choose_spec.2.2.2.2 y.1 y.2.1 hy
  own := ⟨own, ho, .refl⟩
  reach := by
    rintro ⟨x, hx, hl⟩
    induction hl with
    | refl => exact .refl
    | tail h1 h2 ih => exact (ih h2.1).tail h2.2.2

/-- **The purity gives the symmetry if no part has two exclusive states only.** -/
theorem symmetric_of_pure (h2 : T.NoTwo) (hP : ∀ x ∈ M.pure, ∀ y ∈ M.pure, ∃ r : ℝ, ∃ z ∈ M.pure, T.no x y = r • z) : T.Symmetric := by
  intro x hx y hy
  by_cases e : x = y
  · rw [e]
  by_cases k : T.test x y = 0
  · rw [k, T.excl hy hx k]
  obtain ⟨z, hz, h3, h4, w, hw, h5, h6⟩ := h2 x hx y hy e k
  have lxy : T.Link x y := ⟨hx, hy, fun h => k (T.excl hx hy h)⟩
  have lxw : T.Link x w := ⟨hx, hw, fun h => h5 (T.excl hx hw h)⟩
  have lwz : T.Link w z := ⟨hw, hz, h6⟩
  let P := part hP hx
  let X : {v : W // v ∈ M.pure ∧ Relation.ReflTransGen T.Link x v} := ⟨x, hx, .refl⟩
  let Y : {v : W // v ∈ M.pure ∧ Relation.ReflTransGen T.Link x v} := ⟨y, hy, .single lxy⟩
  let Z : {v : W // v ∈ M.pure ∧ Relation.ReflTransGen T.Link x v} := ⟨z, hz, (Relation.ReflTransGen.single lxw).tail lwz⟩
  have YX : Y ≠ X := fun k => e (congrArg Subtype.val k).symm
  have ZX : P.p Z X = 0 := h3
  have YZ : P.p Y Z = 0 := T.excl hz hy h4
  have three : P.Three := ⟨X, P.lv X Y, Z, P.symm0 (P.lv_perp YX), P.symm0 ZX, P.perp_lv YX ZX YZ⟩
  exact three.sym Y X

/-- **The symmetry and the purity say the same if no part has two exclusive states only.** -/
theorem symmetric_iff_pure (h2 : T.NoTwo) : T.Symmetric ↔ ∀ x ∈ M.pure, ∀ y ∈ M.pure, ∃ r : ℝ, ∃ z ∈ M.pure, T.no x y = r • z := by
  refine ⟨fun hS x hx y hy => ?_, symmetric_of_pure h2⟩
  by_cases e : x = y
  · subst e
    exact ⟨0, x, hx, by rw [no_self hS hx, zero_smul]⟩
  · obtain ⟨r, -, z, hz, h⟩ := purity hS hx hy e
    exact ⟨r, z, hz, h⟩

/-! ### Three exclusive states and no separate parts -/

/-- the tests for three states that exclude one another are not passed more often, together, than the intensity allows -/
theorem three_le {a b c : W} (ha : a ∈ M.pure) (hb : b ∈ M.pure) (hc : c ∈ M.pure) (ab : T.test a b = 0) (ac : T.test a c = 0)
    (bc : T.test b c = 0) {v : W} (hv : v ∈ M.cone) : T.test a v + T.test b v + T.test c v ≤ M.e v := by
  classical
  have n1 : a ≠ b := by rintro rfl; rw [T.sure a ha] at ab; exact one_ne_zero ab
  have n2 : a ≠ c := by rintro rfl; rw [T.sure a ha] at ac; exact one_ne_zero ac
  have n3 : b ≠ c := by rintro rfl; rw [T.sure b hb] at bc; exact one_ne_zero bc
  have ex : T.Excl {a, b, c} := by
    refine ⟨fun x hx => ?_, fun x hx y hy ne => ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rw [hat_apply]
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | exact absurd rfl ne | assumption | exact T.excl ‹_› ‹_› ‹_›
  obtain ⟨t, sub, ht, sum⟩ := exists_frame ex
  have h1 := LinearMap.congr_fun sum v
  rw [LinearMap.sum_apply] at h1
  have h2 : ∑ x ∈ {a, b, c}, T.hat x v ≤ ∑ x ∈ t, T.hat x v :=
    Finset.sum_le_sum_of_subset_of_nonneg sub fun x hx _ => T.hat_nonneg (ht.1 x hx) hv
  rw [Finset.sum_insert (by simp [n1, n2]), Finset.sum_insert (by simp [n3]), Finset.sum_singleton, ← h1] at h2
  simp only [hat_apply] at h2
  have h3 : M.e.toLinearMap v = M.e v := rfl
  linarith

open EuclideanJordan in
/-- with three exclusive states and no separate parts, no part has two exclusive states only -/
theorem noTwo_of_three (hS : T.Symmetric) (hw : T.Whole) (h3 : T.Three) : T.NoTwo := by
  intro x hx y hy ne _
  suffices h : ∃ z ∈ M.pure, T.test x z = 0 ∧ T.test y z = 0 by
    obtain ⟨z, hz, h1, h2⟩ := h
    obtain ⟨w, hw', h5, h6⟩ := hw x hx z hz
    exact ⟨z, hz, h1, h2, w, hw', h5, h6⟩
  obtain ⟨V, _, _, _, J, φ, A, -, -, link⟩ := exists_postulate hS
  obtain ⟨p, -, hp, hpt, -⟩ := link x hx
  obtain ⟨q, -, hq, hqt, -⟩ := link y hy
  by_cases k : Idem.ortho.perp (p.1 ⊔ q.1) = ⊥
  · exfalso
    -- then the complement of `p` is a point
    have n : ¬ q.1 ≤ Idem.ortho.perp (Idem.ortho.perp p.1) := fun h => ne (by
      rw [Idem.ortho.invol] at h; rw [← hp, ← hq, point_le h])
    let u : Point J.Idem := ⟨_, A.feet.atom q (Idem.ortho.perp p.1) n⟩
    have top : p.1 ⊔ q.1 = ⊤ := by rw [← Idem.ortho.invol (p.1 ⊔ q.1), k, Idem.ortho.perp_bot]
    have hu : u.1 = Idem.ortho.perp p.1 := by
      show Idem.ortho.foot q.1 (Idem.ortho.perp p.1) = _
      unfold Ortho.foot; rw [Idem.ortho.invol, sup_comm, top, top_inf_eq]
    obtain ⟨r, -, hr, hrt, -⟩ := link _ (A.st_pure u)
    have total : ∀ v ∈ M.pure, T.test v x + T.test v (A.st u) = 1 := fun v hv => by
      have h1 : T.test (A.st u) v = M.e v - T.test x v := by
        rw [← hrt, point_le ((A.p_one r u.1).1 (by show A.eff u.1 (A.st r) = 1; rw [hr]; exact A.st_one u)), hu, A.perp, ← hpt]; rfl
      rw [hS v hv x hx, hS v hv _ (A.st_pure u), h1, hv.1.2]; ring
    obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := h3
    have h1 := three_le (T := T) ha hb hc ab ac bc hx.1.1
    have h2 := three_le (T := T) ha hb hc ab ac bc (A.st_pure u).1.1
    rw [hx.1.2] at h1
    rw [(A.st_pure u).1.2] at h2
    linarith [total a ha, total b hb, total c hc]
  · obtain ⟨z, hz⟩ := Idem.exists_point k
    refine ⟨A.st z, A.st_pure z, ?_, ?_⟩
    · rw [← hpt]; exact (A.p_zero z p.1).2 (hz.trans (Idem.ortho.anti le_sup_left))
    · rw [← hqt]; exact (A.p_zero z q.1).2 (hz.trans (Idem.ortho.anti le_sup_right))

end ChainLaw.StateSpace.Tests
