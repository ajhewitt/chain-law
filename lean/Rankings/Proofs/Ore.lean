import Rankings.Proofs.ImpliedRays

/-!
# Common continuations

`Rankings.common_continuation`, over any division ring and in dimension at least
three: any two sequences from a state have continuations that turn into each other.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open Excl

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Herm D V}

/-- `u` is implied between `v` and `s` for `s ⊥ v - v_u` -/
theorem short {v u s : V} (uv : H.form u v ≠ 0) (sv : H.form s v ≠ 0) (h : H.form s (H.rest u v) = 0) :
    ∃ su : H.form s u ≠ 0, Seq.Eqv (stp sv) ((stp uv).app (stp su)) := by
  rw [form_rest', sub_eq_zero] at h
  have su : H.form s u ≠ 0 := fun k => sv (by rw [h, k, zero_mul, zero_mul])
  exact ⟨su, stp_ins sv uv su h.symm⟩

/-- a vector orthogonal to two vectors and not to a third one that is not in their span -/
theorem exists_sep {a b v : V} (h : v ∉ Submodule.span Dᵐᵒᵖ {a, b}) :
    ∃ s, H.form s a = 0 ∧ H.form s b = 0 ∧ H.form s v ≠ 0 := by
  have fg : (Submodule.span Dᵐᵒᵖ {a, b}).FG := Submodule.fg_span (by simp)
  obtain ⟨p, hp, hp'⟩ := H.exists_proj fg v
  have ne : v - p ≠ 0 := fun k => h (by rw [sub_eq_zero.1 k]; exact hp)
  have ha := hp' a (Submodule.subset_span (by simp))
  have hb := hp' b (Submodule.subset_span (by simp))
  refine ⟨v - p, H.symm0 ha, H.symm0 hb, fun k => ne (H.aniso _ ?_)⟩
  rw [H.sub_right, k, H.symm0 (hp' p hp), sub_zero]

/-- the case that is left -/
theorem not_mem_span {v u w r a b : V} {κ : D} (uv : H.form u v ≠ 0) (ua : H.form u a = 0)
    (rv : H.form r v = 0) (ra : H.form r a = 0) (rw' : H.form r w ≠ 0) (κ0 : κ ≠ 0)
    (hb : ∃ y, b = y - w <• κ ∧ H.form r y = 0) : v ∉ Submodule.span Dᵐᵒᵖ {a, b} := by
  intro h
  obtain ⟨α, β, e⟩ := Submodule.mem_span_pair.1 h
  obtain ⟨y, rfl, ry⟩ := hb
  have sm : ∀ (x z : V) (c : Dᵐᵒᵖ), H.form x (c • z) = H.form x z * c.unop := fun x z c => by
    have := H.smul_right x z c.unop
    rwa [MulOpposite.op_unop] at this
  have h1 := congrArg (H.form r) e
  rw [H.add_right, sm, sm, ra, zero_mul, zero_add, rv, H.sub_right, ry, H.smul_right, zero_sub] at h1
  have b0 : β.unop = 0 := (mul_eq_zero.1 h1).resolve_left (neg_ne_zero.2 (mul_ne_zero rw' κ0))
  have h2 := congrArg (H.form u) e
  rw [H.add_right, sm, sm, ua, zero_mul, b0, mul_zero, add_zero] at h2
  exact uv h2.symm

variable (big : H.Big)

include big

/-- **two steps from the same state** -/
theorem ore_steps {v u w : V} (uv : H.form u v ≠ 0) (wv : H.form w v ≠ 0) :
    ∃ (s : V) (sv : H.form s v ≠ 0) (A : H.excl.Seq (line D u (ne_left H uv)) (line D s (ne_left H sv)))
      (B : H.excl.Seq (line D w (ne_left H wv)) (line D s (ne_left H sv))),
      Seq.Eqv (stp sv) ((stp uv).app A) ∧ Seq.Eqv (stp sv) ((stp wv).app B) := by
  have u0 := ne_left H uv
  have w0 := ne_left H wv
  by_cases h : v ∈ Submodule.span Dᵐᵒᵖ {H.rest u v, H.rest w v}
  · -- replace `w`
    obtain ⟨r, r0, r1, r2⟩ := big (H.rest u v) (H.rest w v)
    have rF : ∀ y ∈ Submodule.span Dᵐᵒᵖ {H.rest u v, H.rest w v}, H.form r y = 0 := by
      have : Submodule.span Dᵐᵒᵖ {H.rest u v, H.rest w v} ≤ H.perp (Submodule.span Dᵐᵒᵖ {r}) := by
        rw [Submodule.span_le]
        rintro y hy
        rcases hy with rfl | hy
        · exact H.mem_perp_span.2 (H.symm0 r1)
        · rw [Set.mem_singleton_iff.1 hy]; exact H.mem_perp_span.2 (H.symm0 r2)
      exact fun y hy => H.mem_perp_span.1 (this hy)
    have rv := rF v h
    have ra := rF _ (Submodule.subset_span (Set.mem_insert _ _))
    have rb := rF _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    set c := H.co w v with hc
    have c0 : c ≠ 0 := H.co_ne wv
    set vw := w <• c with hvw
    have rvw : H.form r vw = 0 := by
      have : vw = v - H.rest w v := by unfold rest; rw [← hc, sub_sub_cancel]
      rw [this, H.sub_right, rv, rb, sub_zero]
    set w' := vw + r with hw'
    -- `w` is implied between `v` and `w'`
    have q1 : H.form w' (H.rest w v) = 0 := by
      rw [hw', H.add_left, rb, add_zero, hvw, H.smul_left, H.form_rest w0, mul_zero]
    have wv' : H.form w' v ≠ 0 := by
      rw [hw', H.add_left, rv, add_zero, hvw, H.smul_left]
      exact mul_ne_zero (star_ne_zero.2 c0) wv
    obtain ⟨ww, e1⟩ := H.short wv wv' q1
    have rw' : H.form r w' ≠ 0 := by rw [hw', H.add_right, rvw, zero_add]; exact H.q_ne r0
    have k0 : H.co w' v ≠ 0 := H.co_ne wv'
    have ns := H.not_mem_span (b := H.rest w' v) (κ := H.co w' v) uv (H.form_rest u0 v) rv ra rw' k0
      ⟨v, rfl, rv⟩
    obtain ⟨s, s1, s2, sv⟩ := H.exists_sep ns
    obtain ⟨su, e2⟩ := H.short uv sv s1
    obtain ⟨sw, e3⟩ := H.short wv' sv s2
    refine ⟨s, sv, stp su, (stp ww).app (stp sw), e2, ?_⟩
    rw [← Seq.app_assoc]
    exact e3.trans (e1.right _)
  · obtain ⟨s, s1, s2, sv⟩ := H.exists_sep h
    obtain ⟨su, e2⟩ := H.short uv sv s1
    obtain ⟨sw, e3⟩ := H.short wv sv s2
    exact ⟨s, sv, stp su, stp sw, e2, e3⟩

/-- **two steps, one after the other, have a continuation that turns into one step** -/
theorem ore_two {v u w : V} (uv : H.form u v ≠ 0) (wu : H.form w u ≠ 0) :
    ∃ (s : V) (sv : H.form s v ≠ 0) (A : H.excl.Seq (line D w (ne_left H wu)) (line D s (ne_left H sv))),
      Seq.Eqv (stp sv) ((stp uv).app ((stp wu).app A)) := by
  have u0 := ne_left H uv
  have w0 := ne_left H wu
  -- if `v` is not in the span
  have good : ∀ {w : V} (wu : H.form w u ≠ 0), v ∉ Submodule.span Dᵐᵒᵖ {H.rest u v, H.rest w u} →
      ∃ (s : V) (sv : H.form s v ≠ 0) (A : H.excl.Seq (line D w (ne_left H wu)) (line D s (ne_left H sv))),
        Seq.Eqv (stp sv) ((stp uv).app ((stp wu).app A)) := by
    intro w wu h
    obtain ⟨s, s1, s2, sv⟩ := H.exists_sep h
    obtain ⟨su, e2⟩ := H.short uv sv s1
    obtain ⟨sw, e3⟩ := H.short wu su s2
    exact ⟨s, sv, stp sw, e2.trans (e3.left _)⟩
  by_cases h : v ∈ Submodule.span Dᵐᵒᵖ {H.rest u v, H.rest w u}
  · obtain ⟨r, r0, r1, r2⟩ := big (H.rest u v) (H.rest w u)
    have rF : ∀ y ∈ Submodule.span Dᵐᵒᵖ {H.rest u v, H.rest w u}, H.form r y = 0 := by
      have : Submodule.span Dᵐᵒᵖ {H.rest u v, H.rest w u} ≤ H.perp (Submodule.span Dᵐᵒᵖ {r}) := by
        rw [Submodule.span_le]
        rintro y hy
        rcases hy with rfl | hy
        · exact H.mem_perp_span.2 (H.symm0 r1)
        · rw [Set.mem_singleton_iff.1 hy]; exact H.mem_perp_span.2 (H.symm0 r2)
      exact fun y hy => H.mem_perp_span.1 (this hy)
    have rv := rF v h
    have ra := rF _ (Submodule.subset_span (Set.mem_insert _ _))
    have rb := rF _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    -- `r` is orthogonal to `u`
    have ru : H.form r u = 0 := by
      have e : u <• H.co u v = v - H.rest u v := by unfold rest; rw [sub_sub_cancel]
      have := congrArg (H.form r) e
      rw [H.smul_right, H.sub_right, rv, ra, sub_zero] at this
      exact (mul_eq_zero.1 this).resolve_right (H.co_ne uv)
    set c := H.co w u with hc
    have c0 : c ≠ 0 := H.co_ne wu
    set uw := w <• c with huw
    have ruw : H.form r uw = 0 := by
      have : uw = u - H.rest w u := by unfold rest; rw [← hc, sub_sub_cancel]
      rw [this, H.sub_right, ru, rb, sub_zero]
    set w' := uw + r with hw'
    have q1 : H.form w' (H.rest w u) = 0 := by
      rw [hw', H.add_left, rb, add_zero, huw, H.smul_left, H.form_rest w0, mul_zero]
    have wu' : H.form w' u ≠ 0 := by
      rw [hw', H.add_left, ru, add_zero, huw, H.smul_left]
      exact mul_ne_zero (star_ne_zero.2 c0) wu
    obtain ⟨ww, e1⟩ := H.short wu wu' q1
    have rw' : H.form r w' ≠ 0 := by rw [hw', H.add_right, ruw, zero_add]; exact H.q_ne r0
    have ns := H.not_mem_span (b := H.rest w' u) (κ := H.co w' u) uv (H.form_rest u0 v) rv ra rw'
      (H.co_ne wu') ⟨u, rfl, ru⟩
    obtain ⟨s, sv, A, hA⟩ := good wu' ns
    refine ⟨s, sv, (stp ww).app A, hA.trans (Seq.Eqv.left _ ?_)⟩
    rw [← Seq.app_assoc]
    exact e1.right A
  · exact good wu h

omit big in
/-- a possible step between rays, with vectors -/
theorem exists_stp {x y : Point (Submodule Dᵐᵒᵖ V)} (h : ¬ H.excl.perp x y) :
    ∃ (v u : V) (uv : H.form u v ≠ 0), x = line D v (ne_right H uv) ∧ y = line D u (ne_left H uv) := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu, rfl⟩ := exists_line y
  exact ⟨v, u, fun k => h ((H.perp_line _ _).2 (H.symm0 k)), rfl, rfl⟩

/-- **every sequence has a continuation that turns into one step** (or no step) -/
theorem ore_one {x y : Point (Submodule Dᵐᵒᵖ V)} (A : H.excl.Seq x y) :
    ∃ (t : Point (Submodule Dᵐᵒᵖ V)) (xt : ¬ H.excl.perp x t) (A' : H.excl.Seq y t),
      Seq.Eqv (Seq.step xt) (A.app A') := by
  refine Seq.ind (P := fun {x y} (A : H.excl.Seq x y) => ∃ (t : Point (Submodule Dᵐᵒᵖ V))
    (xt : ¬ H.excl.perp x t) (A' : H.excl.Seq y t), Seq.Eqv (Seq.step xt) (A.app A')) ?_ ?_ A
  · intro x
    exact ⟨x, H.excl.irrefl x, .nil x, by rw [Seq.step_self]; exact .refl _⟩
  · intro x y z xy S _ ih
    obtain ⟨t, yt, S', hS⟩ := ih
    obtain ⟨u, hu, rfl⟩ := exists_line y
    obtain ⟨v, hv, rfl⟩ := exists_line x
    obtain ⟨w, hw, rfl⟩ := exists_line t
    have uv : H.form u v ≠ 0 := fun k => xy ((H.perp_line _ _).2 (H.symm0 k))
    have wu : H.form w u ≠ 0 := fun k => yt ((H.perp_line _ _).2 (H.symm0 k))
    obtain ⟨s, sv, B, hB⟩ := H.ore_two big uv wu
    refine ⟨_, ne_perp sv, S'.app B, hB.trans ?_⟩
    rw [Seq.app_assoc]
    refine Seq.Eqv.left _ ?_
    rw [← Seq.app_assoc]
    exact hS.right B

/-- **`Rankings.common_continuation`** -/
theorem ore {x y z : Point (Submodule Dᵐᵒᵖ V)} (A : H.excl.Seq x y) (B : H.excl.Seq x z) :
    ∃ (t : Point (Submodule Dᵐᵒᵖ V)) (A' : H.excl.Seq y t) (B' : H.excl.Seq z t),
      Seq.Eqv (A.app A') (B.app B') := by
  obtain ⟨t, xt, A', hA⟩ := H.ore_one big A
  obtain ⟨t', xt', B', hB⟩ := H.ore_one big B
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu, rfl⟩ := exists_line t
  obtain ⟨w, hw, rfl⟩ := exists_line t'
  have uv : H.form u v ≠ 0 := fun k => xt ((H.perp_line _ _).2 (H.symm0 k))
  have wv : H.form w v ≠ 0 := fun k => xt' ((H.perp_line _ _).2 (H.symm0 k))
  obtain ⟨s, sv, C, C', h1, h2⟩ := H.ore_steps big uv wv
  refine ⟨_, A'.app C, B'.app C', ?_⟩
  rw [← Seq.app_assoc, ← Seq.app_assoc]
  exact ((hA.symm.right C).trans h1.symm).trans (h2.trans (hB.right C'))

end ChainLaw.Herm
