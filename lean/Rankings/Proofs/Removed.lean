import Rankings.Proofs.RulesOneToThree
import Shared.Space.Many

/-!
# Condition (X2) is needed

If one ray is taken away from the rays of `ℝ⁴`, the Born
ranking still satisfies the six rules, and only (X2) fails.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Excl

open Herm

/-- **the states without `r`** -/
def without {X : Type*} (E : Excl X) (r : X) : Excl {x // x ≠ r} where
  perp x y := E.perp x.1 y.1
  symm := E.symm
  irrefl x := E.irrefl x.1

section space

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Herm D V}
  (big : ∀ u v w : V, ∃ t, t ≠ 0 ∧ H.form u t = 0 ∧ H.form v t = 0 ∧ H.form w t = 0) {r : Point (Submodule Dᵐᵒᵖ V)}

/-- a vector and an orthogonal one do not add up to a vector of the same ray -/
theorem add_ne {v s : V} (hv : v ≠ 0) (s0 : s ≠ 0) (vs : H.form v s = 0) (n : v + s ≠ 0) : line D (v + s) n ≠ line D v hv := by
  intro k
  obtain ⟨c, -, e⟩ := line_eq (D := D) _ _ k
  have := congrArg (H.form s) e
  rw [H.add_right, H.symm0 vs, zero_add, H.smul_right, H.symm0 vs, zero_mul] at this
  exact H.q_ne s0 this

include big

/-- what holds for the other states holds for `r` too: `p` excludes `r` if it excludes the other states that `q`
    and `z` exclude -/
theorem close {p q z : Point (Submodule Dᵐᵒᵖ V)}
    (h : ∀ y, y ≠ r → H.excl.perp y q → H.excl.perp y z → H.excl.perp y p) (rq : H.excl.perp r q) (rz : H.excl.perp r z) :
    H.excl.perp r p := by
  obtain ⟨v, hv, rfl⟩ := exists_line r
  obtain ⟨u, hu, rfl⟩ := exists_line p
  obtain ⟨w, hw, rfl⟩ := exists_line q
  obtain ⟨m, hm, rfl⟩ := exists_line z
  rw [H.perp_line] at rq rz ⊢
  obtain ⟨s, s0, h1, h2, h3⟩ := big v w m
  have n : v + s ≠ 0 := fun k => H.q_ne s0 (by
    have : H.form s (v + s) = H.q s := by rw [H.add_right, H.symm0 h1, zero_add]; rfl
    rw [← this, k, H.zero_right])
  have ne : line D s s0 ≠ line D v hv := fun k => by
    obtain ⟨c, -, e⟩ := line_eq (D := D) _ _ k
    have := congrArg (H.form s) e
    rw [H.smul_right, H.symm0 h1, zero_mul] at this; exact H.q_ne s0 this
  have a1 := (H.perp_line _ _).1 (h (line D s s0) ne ((H.perp_line _ _).2 (H.symm0 h2)) ((H.perp_line _ _).2 (H.symm0 h3)))
  have a2 := (H.perp_line _ _).1 (h (line D _ n) (add_ne hv s0 h1 n) ((H.perp_line _ _).2 (by
    rw [H.add_left, rq, H.symm0 h2, add_zero])) ((H.perp_line _ _).2 (by rw [H.add_left, rz, H.symm0 h3, add_zero])))
  rw [H.add_left, a1, add_zero] at a2; exact a2

/-- the same state is left -/
theorem without_leaves {x z w : {x // x ≠ r}} (h : (H.excl.without r).Leaves x z w) : H.excl.Leaves x.1 z.1 w.1 := by
  refine ⟨h.1, h.2.1, fun y hy => ?_⟩
  by_cases k : y = r
  · subst k
    constructor
    · intro wr
      exact H.excl.symm (close big (r := y) (p := x.1) (q := w.1) (z := z.1) (fun t ht tw tz =>
        H.excl.symm ((h.2.2 ⟨t, ht⟩ tz).1 (H.excl.symm tw))) (H.excl.symm wr) hy)
    · intro xr
      exact H.excl.symm (close big (r := y) (p := w.1) (q := x.1) (z := z.1) (fun t ht tw tz =>
        H.excl.symm ((h.2.2 ⟨t, ht⟩ tz).2 (H.excl.symm tw))) (H.excl.symm xr) hy)
  · exact h.2.2 ⟨y, k⟩ hy

theorem without_implied {x z y : {x // x ≠ r}} (h : (H.excl.without r).Implied x z y) : H.excl.Implied x.1 z.1 y.1 := by
  rcases h with h | ⟨ne, w, h1, h2⟩
  · exact Or.inl (congrArg _ h)
  · exact Or.inr ⟨fun k => ne (Subtype.ext k), w.1, without_leaves big h1, h2⟩

theorem without_line {a b y : {x // x ≠ r}} (h : y ∈ (H.excl.without r).Line a b) : y.1 ∈ H.excl.Line a.1 b.1 := by
  intro t ta tb
  by_cases k : t = r
  · subst k
    exact close big (r := t) (fun u hu ua ub => h ⟨u, hu⟩ ua ub) ta tb
  · exact h ⟨t, k⟩ ta tb

/-- **(X1) still holds.** -/
theorem without_conn (x y : {x // x ≠ r}) : Nonempty ((H.excl.without r).Seq x y) := by
  by_cases h : H.excl.perp x.1 y.1
  · obtain ⟨u, hu, ex⟩ := exists_line x.1
    obtain ⟨v, hv, ey⟩ := exists_line y.1
    rw [ex, ey, H.perp_line] at h
    obtain ⟨s, s0, h1, h2, -⟩ := big u v 0
    have f1 : ∀ s, H.form u s = 0 → H.form u (u + v + s) = H.q u := fun s h1 => by
      rw [H.add_right, H.add_right, h, h1, add_zero, add_zero]; rfl
    have f2 : ∀ s, H.form v s = 0 → H.form v (u + v + s) = H.q v := fun s h1 => by
      rw [H.add_right, H.add_right, H.symm0 h, h1, zero_add, add_zero]; rfl
    have n : ∀ s, H.form u s = 0 → u + v + s ≠ 0 := fun s h1 k => H.q_ne hu (by rw [← f1 s h1, k, H.zero_right])
    have key : ∀ s (h1 : H.form u s = 0) (_ : H.form v s = 0), line D _ (n s h1) ≠ r → Nonempty ((H.excl.without r).Seq x y) := by
      intro s h1 h2 k
      have p1 : ¬ (H.excl.without r).perp x ⟨_, k⟩ := fun k => by
        have k : H.excl.perp x.1 (line D _ (n s h1)) := k
        rw [ex, H.perp_line, f1 s h1] at k; exact H.q_ne hu k
      have p2 : ¬ (H.excl.without r).perp ⟨_, k⟩ y := fun k => by
        have k : H.excl.perp (line D _ (n s h1)) y.1 := k
        rw [ey, H.perp_line] at k
        have := H.symm0 k
        rw [f2 s h2] at this; exact H.q_ne hv this
      exact ⟨(Seq.step p1).app (Seq.step p2)⟩
    by_cases k : line D _ (n 0 (H.zero_right _)) = r
    · refine key s h1 h2 fun k' => ?_
      have n0 : u + v ≠ 0 := fun k => n 0 (H.zero_right _) (by rw [k, add_zero])
      have e : line D _ (n 0 (H.zero_right _)) = line D (u + v) n0 := by congr 1; exact add_zero _
      exact add_ne n0 s0 (by rw [H.add_left, h1, h2, add_zero]) (n s h1) (by rw [k', ← k, e])
    · exact key 0 (H.zero_right _) (H.zero_right _) k
  · exact ⟨Seq.step (E := H.excl.without r) h⟩

/-- **(X2) fails.** -/
theorem without_not_leaves : ¬ ∀ {x z : {x // x ≠ r}}, x ≠ z → ∃ w, (H.excl.without r).Leaves x z w := by
  obtain ⟨v, hv, rfl⟩ := exists_line r
  obtain ⟨s, s0, h1, -⟩ := big v v v
  have n : v + s ≠ 0 := fun k => H.q_ne s0 (by
    have : H.form s (v + s) = H.q s := by rw [H.add_right, H.symm0 h1, zero_add]; rfl
    rw [← this, k, H.zero_right])
  have ne : line D s s0 ≠ line D v hv := fun k => by
    obtain ⟨c, -, e⟩ := line_eq (D := D) _ _ k
    have := congrArg (H.form s) e
    rw [H.smul_right, H.symm0 h1, zero_mul] at this; exact H.q_ne s0 this
  have ne' : line D (v + s) n ≠ line D s s0 := fun k => by
    obtain ⟨c, -, e⟩ := line_eq (D := D) _ _ k
    have := congrArg (H.form v) e
    rw [H.add_right, h1, add_zero, H.smul_right, h1, zero_mul] at this; exact H.q_ne hv this
  intro h
  obtain ⟨w, hw⟩ := h (x := ⟨_, add_ne hv s0 h1 n⟩) (z := ⟨_, ne⟩) fun k => ne' (congrArg Subtype.val k)
  have l := without_leaves big hw
  obtain ⟨u, hu, ew⟩ := exists_line w.1
  have l' : H.excl.Leaves (line D (v + s) n) (line D s s0) (line D u hu) := by rw [← ew]; exact l
  obtain ⟨a, a0, e⟩ := H.leaves_unique s0 n hu ne'.symm l'
  -- what is left is `v`
  have rv : H.rest s (v + s) = v := by
    unfold Herm.rest Herm.co
    have : H.form s (v + s) = H.q s := by rw [H.add_right, H.symm0 h1, zero_add]; rfl
    rw [this, inv_mul_cancel₀ (H.q_ne s0), smul_one', add_sub_cancel_right]
  rw [rv] at e
  apply w.2
  rw [ew]
  subst e
  exact line_smul hv a0

end space

/-! ### `ℝ⁴` -/

/-- `ℝ⁴` with the standard form -/
abbrev R4 : Herm ℝ (Fin 4 → ℝ) := std ℝ (Fin 4)

theorem R4_rich : R4.excl.Rich := stdF_rich (F := ℝ) (K := ℝ) (RingHom.id ℝ) (fun _ => rfl) 0

theorem R4_space : R4.excl.IsSpace R4 (RingHom.id ℝ).fieldRange (imF (RingHom.id ℝ) (Fin 4)) (fun x => mapv (RingHom.id ℝ) (rep x)) :=
  stdF_isSpace (F := ℝ) (K := ℝ) (ι := Fin 4) (RingHom.id ℝ) (fun _ => rfl) Function.surjective_id.denseRange

theorem R4_form (u w : Fin 4 → ℝ) : R4.form u w = u 0 * w 0 + u 1 * w 1 + u 2 * w 2 + u 3 * w 3 := by
  show ∑ i, star (u i) * w i = _
  rw [Fin.sum_univ_four]; rfl

theorem R4_big (u v w : Fin 4 → ℝ) : ∃ t, t ≠ 0 ∧ R4.form u t = 0 ∧ R4.form v t = 0 ∧ R4.form w t = 0 := by
  refine R4.perp_three (a := ![1, 0, 0, 0]) (b := ![0, 1, 0, 0]) (c := ![0, 0, 1, 0]) (d := ![0, 0, 0, 1])
    (fun k => one_ne_zero (congrFun k 0)) (fun k => one_ne_zero (congrFun k 1)) (fun k => one_ne_zero (congrFun k 2))
    (fun k => one_ne_zero (congrFun k 3)) ?_ ?_ ?_ ?_ ?_ ?_ u v w <;> rw [R4_form] <;> simp

variable {r : Point (Submodule ℝᵐᵒᵖ (Fin 4 → ℝ))}

/-- **(X3) still holds.** -/
theorem R4_four : ∃ a b c d, (R4.excl.without r).perp a b ∧ (R4.excl.without r).perp a c ∧ (R4.excl.without r).perp a d ∧
    (R4.excl.without r).perp b c ∧ (R4.excl.without r).perp b d ∧ (R4.excl.without r).perp c d := by
  -- four orthogonal rays none of which is `r`
  have mk : ∀ {a b c d : Fin 4 → ℝ} (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0), line ℝ a a0 ≠ r → line ℝ b b0 ≠ r →
      line ℝ c c0 ≠ r → line ℝ d d0 ≠ r → R4.form a b = 0 → R4.form a c = 0 → R4.form a d = 0 → R4.form b c = 0 →
      R4.form b d = 0 → R4.form c d = 0 → ∃ a b c d, (R4.excl.without r).perp a b ∧ (R4.excl.without r).perp a c ∧
        (R4.excl.without r).perp a d ∧ (R4.excl.without r).perp b c ∧ (R4.excl.without r).perp b d ∧ (R4.excl.without r).perp c d := by
    intro a b c d a0 b0 c0 d0 ha hb hc hd ab ac ad bc bd cd
    exact ⟨⟨_, ha⟩, ⟨_, hb⟩, ⟨_, hc⟩, ⟨_, hd⟩, (R4.perp_line a0 b0).2 ab, (R4.perp_line a0 c0).2 ac, (R4.perp_line a0 d0).2 ad,
      (R4.perp_line b0 c0).2 bc, (R4.perp_line b0 d0).2 bd, (R4.perp_line c0 d0).2 cd⟩
  have a0 : (![1, 0, 0, 0] : Fin 4 → ℝ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
  have b0 : (![0, 1, 0, 0] : Fin 4 → ℝ) ≠ 0 := fun k => one_ne_zero (congrFun k 1)
  have c0 : (![0, 0, 1, 0] : Fin 4 → ℝ) ≠ 0 := fun k => one_ne_zero (congrFun k 2)
  have d0 : (![0, 0, 0, 1] : Fin 4 → ℝ) ≠ 0 := fun k => one_ne_zero (congrFun k 3)
  by_cases h : line ℝ _ a0 = r ∨ line ℝ _ b0 = r ∨ line ℝ _ c0 = r ∨ line ℝ _ d0 = r
  · -- then the rays of the other basis are different from `r`
    have a1 : (![1, 1, 0, 0] : Fin 4 → ℝ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
    have b1 : (![1, -1, 0, 0] : Fin 4 → ℝ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
    have c1 : (![0, 0, 1, 1] : Fin 4 → ℝ) ≠ 0 := fun k => one_ne_zero (congrFun k 2)
    have d1 : (![0, 0, 1, -1] : Fin 4 → ℝ) ≠ 0 := fun k => one_ne_zero (congrFun k 2)
    have key : ∀ {u v : Fin 4 → ℝ} (u0 : u ≠ 0) (v0 : v ≠ 0), (∃ i, v i ≠ 0 ∧ u i = 0) → line ℝ v v0 ≠ line ℝ u u0 := by
      rintro u v u0 v0 ⟨i, h1, h2⟩ k
      obtain ⟨c, -, e⟩ := line_eq (D := ℝ) _ _ k
      have := congrFun e i
      exact h1 (this.trans (by show u i * c = 0; rw [h2, zero_mul]))
    have ne : ∀ {v : Fin 4 → ℝ} (v0 : v ≠ 0), (∃ i, v i ≠ 0 ∧ (![1, 0, 0, 0] : Fin 4 → ℝ) i = 0) →
        (∃ i, v i ≠ 0 ∧ (![0, 1, 0, 0] : Fin 4 → ℝ) i = 0) → (∃ i, v i ≠ 0 ∧ (![0, 0, 1, 0] : Fin 4 → ℝ) i = 0) →
        (∃ i, v i ≠ 0 ∧ (![0, 0, 0, 1] : Fin 4 → ℝ) i = 0) → line ℝ v v0 ≠ r := by
      intro v v0 h1 h2 h3 h4
      rcases h with h | h | h | h <;> rw [← h]
      · exact key a0 v0 h1
      · exact key b0 v0 h2
      · exact key c0 v0 h3
      · exact key d0 v0 h4
    refine mk a1 b1 c1 d1 (ne _ ⟨1, by simp, by simp⟩ ⟨0, by simp, by simp⟩ ⟨0, by simp, by simp⟩ ⟨0, by simp, by simp⟩)
      (ne _ ⟨1, by simp, by simp⟩ ⟨0, by simp, by simp⟩ ⟨0, by simp, by simp⟩ ⟨0, by simp, by simp⟩)
      (ne _ ⟨2, by simp, by simp⟩ ⟨2, by simp, by simp⟩ ⟨3, by simp, by simp⟩ ⟨2, by simp, by simp⟩)
      (ne _ ⟨2, by simp, by simp⟩ ⟨2, by simp, by simp⟩ ⟨3, by simp, by simp⟩ ⟨2, by simp, by simp⟩) ?_ ?_ ?_ ?_ ?_ ?_ <;>
      rw [R4_form] <;> simp
  · push Not at h
    refine mk a0 b0 c0 d0 h.1 h.2.1 h.2.2.1 h.2.2.2 ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [R4_form] <;> simp

/-- **(X2) is needed**: without one ray of `ℝ⁴` the Born ranking still satisfies the six rules, and of the three
    conditions only (X2) fails. -/
theorem needed_X2 (r : Point (Submodule ℝᵐᵒᵖ (Fin 4 → ℝ))) : (∀ x y, Nonempty ((R4.excl.without r).Seq x y)) ∧
    (¬ ∀ {x z : {x // x ≠ r}}, x ≠ z → ∃ w, (R4.excl.without r).Leaves x z w) ∧
    (∃ a b c d, (R4.excl.without r).perp a b ∧ (R4.excl.without r).perp a c ∧ (R4.excl.without r).perp a d ∧
      (R4.excl.without r).perp b c ∧ (R4.excl.without r).perp b d ∧ (R4.excl.without r).perp c d) ∧
    ∀ a, let R : (R4.excl.without r).Ranking a := Ranking.byProd fun x y => R4.pr x.1 y.1
      R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6 := by
  have W : Wts R4.excl R4.pr := R4_space.wts R4_rich
  have W' : Wts (R4.excl.without r) fun x y => R4.pr x.1 y.1 :=
    { self := fun x => W.self x.1
      comm := fun x y => W.comm x.1 y.1
      pos := fun h => W.pos h
      lt := fun ne h => W.lt (fun k => ne (Subtype.ext k)) h
      near := fun x μ hμ => by
        obtain ⟨y, h1, h2, h3⟩ := W.near x.1 (max μ (R4.pr x.1 r)) (max_lt hμ (by
          by_cases k : R4.excl.perp x.1 r
          · have : R4.pr x.1 r = 0 := by
              have := (R4_space.perp x.1 r).1 k
              show R4.wt _ _ = 0
              unfold wt; rw [show R4.form (vec x.1) (vec r) = 0 from this, norm_zero]; simp
            rw [this]; exact one_pos
          · exact W.lt x.2 k))
        refine ⟨⟨y, fun k => ?_⟩, fun k => h1 (congrArg Subtype.val k), h2, (le_max_left _ _).trans_lt h3⟩
        subst k; exact lt_irrefl _ ((le_max_right _ _).trans_lt h3) }
  have ch : Chain (R4.excl.without r) fun x y => R4.pr x.1 y.1 := fun h => R4_space.chain (without_implied R4_big h)
  refine ⟨without_conn R4_big, without_not_leaves R4_big, R4_four, fun a => ?_⟩
  refine ⟨Ranking.byVal_total _, W'.r1 ch, W'.r2, W'.r3, W'.r4, W'.r5, W'.r6 ?_⟩
  -- a state that `a` excludes and that is not `r`
  obtain ⟨b, br, ab⟩ : ∃ b, b ≠ r ∧ R4.excl.perp a.1 b := by
    obtain ⟨u, hu, ea⟩ := exists_line a.1
    obtain ⟨s, s0, h1, -⟩ := R4_big u u u
    obtain ⟨t, t0, h2, h3, -⟩ := R4_big u s s
    by_cases k : line ℝ s s0 = r
    · refine ⟨line ℝ t t0, fun k' => ?_, by rw [ea]; exact (R4.perp_line _ _).2 h2⟩
      have := (R4.perp_line s0 t0).2 h3
      rw [k, k'] at this; exact R4.excl.irrefl _ this
    · exact ⟨_, k, by rw [ea]; exact (R4.perp_line _ _).2 h1⟩
  obtain ⟨u, ur, au, hu⟩ : ∃ u, u ≠ r ∧ ¬ R4.excl.perp a.1 u ∧ R4.pr a.1 u ≤ 1 / 2 := by
    by_cases k : R4.excl.perp a.1 r
    · obtain ⟨u, h1, h2⟩ := R4_space.exists_half ab
      exact ⟨u, fun e => h1 (by rw [e]; exact k), h1, h2⟩
    · have p := W.pos k
      obtain ⟨u, h1, h2⟩ := R4_space.exists_far ab (ε := min (1 / 2) (R4.pr a.1 r / 2)) (lt_min (by norm_num) (by linarith))
      refine ⟨u, fun e => ?_, h1, h2.trans (min_le_left _ _)⟩
      have h2 : R4.pr a.1 u ≤ min (1 / 2) (R4.pr a.1 r / 2) := h2
      rw [e] at h2
      have := h2.trans (min_le_right _ _); linarith
  refine ⟨⟨b, br⟩, ⟨u, ur⟩, fun k => R4.excl.irrefl a.1 (by
    have : b = a.1 := congrArg Subtype.val k
    rw [this] at ab; exact ab), au, fun y y' hy hy' yy _ _ _ => ?_⟩
  exact (R4_space.half_le ab (without_line R4_big hy) (without_line R4_big hy') yy).imp hu.trans hu.trans

end ChainLaw.Excl
