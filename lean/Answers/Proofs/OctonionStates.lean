import Answers.Proofs.Answers
import Answers.Words.Cases
import Shared.Table.OctonionStates

/-!
# The states of the octonion case

In the octonion case of `Answers.from_premise1` the states are the points of a dense subplane of the octonion plane.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw

variable {X : Type*} {T : Table X}

/-! ### All states -/

open World

/-- **The octonion plane.**  In this case the states are a dense subplane of `𝕆P²`. -/
theorem Table.OctCase.rep {A : Type*} {W : World A} {ans : W.State → A} {H : W.Premise1 ans}
    {h : H.table.Three} {a b c v₀ : W.State} {C : LengthMul ((h.sys c).Na a)}
    {F : LengthMul.Into (A := Oct) Oct.mul Oct.conj (Oct.mk 1 0) C}
    (O : Table.OctCase h a b c v₀ C F) : ∃ Φ, W.OctonionRep ans Φ := by
  obtain ⟨t, ω, v, d1, d2, d3, -, -⟩ := h.exists_data O.ha
  have n : ∀ x, t x ^ 2 + ‖O.al (ω x)‖ ^ 2 + ‖O.be (ω x)‖ ^ 2 = 1 := fun x => by
    rw [add_assoc, O.norm_eq (O.on (d1 x).1) (d1 x).2.1]; exact (d1 x).2.2
  refine ⟨fun x => OP2.ray (t x) (O.al (ω x)) (O.be (ω x)) (n x), ⟨fun x y => ?_, ?_, ?_, ?_⟩⟩
  · rw [OP2.ray_p, O.inner_eq (O.on (d1 y).1) (d1 y).2.1,
      ← O.along (O.on (d1 x).1) (O.on (d1 y).1) (d1 x).2.1 (d1 y).2.1]
    exact d2 x y
  · refine OP2.dense_of (D := {p | ∃ x, H.table.p x c ≠ 0 ∧ p = (O.al (h.ch c x), O.be (h.ch c x))})
      ?_ ?_
    · rw [Metric.dense_iff]
      rintro ⟨x, y⟩ ε hε
      obtain ⟨g, g1, g2⟩ := O.onto x y
      obtain ⟨z, hz, hd⟩ := h.dense_ch c g hε
      refine ⟨_, ?_, z, hz, rfl⟩
      rw [Metric.mem_ball, dist_comm, Prod.dist_eq, dist_eq_norm, dist_eq_norm, ← g1, ← g2]
      show max ‖O.al g - O.al (h.ch c z)‖ ‖O.be g - O.be (h.ch c z)‖ < ε
      rw [← O.al_sub, ← O.be_sub]
      exact max_lt ((O.le _).1.trans_lt hd) ((O.le _).2.trans_lt hd)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p, e⟩ := d3 x hx
      refine ⟨_, ⟨x, rfl⟩, ?_⟩
      have r0 : (t x)⁻¹ ≠ 0 := inv_ne_zero p.ne'
      rw [← OP2.quot_ray (n x) r0, e, O.al_smul, O.be_smul, smul_smul, smul_smul,
        inv_mul_cancel₀ p.ne', one_smul, one_smul]
  · intro x y hxy
    obtain ⟨z, z1, z2⟩ := h.apart hxy
    exact ⟨z, z1, z2⟩
  · intro Q
    -- if `Q` is certain in one state only, it is the question of this state
    have single : ∀ (Q : A) (y : W.State), (∀ x : W.State, x.prob [Q] = 1 ↔ x = y) →
        ∀ x : W.State, x.prob [Q] = x.prob [ans y] := by
      intro Q y hy x
      by_cases hx : x.prob [Q] = 0
      · rw [hx, H.prob_of_certain_zero ((hy y).2 rfl) x hx]
      · have hx' : 0 < x.prob [Q] := lt_of_le_of_ne (x.prob_nonneg _) (Ne.symm hx)
        rw [← (hy _).1 (Premise1.run_certain x hx'), H.prob_run x hx']
    -- two states in which `Q` is certain give two that exclude one another
    have two : ∀ (Q : A) (r t : W.State), r.prob [Q] = 1 → t.prob [Q] = 1 → r ≠ t →
        ∃ r' : W.State, r'.prob [Q] = 1 ∧ H.table.p r' t = 0 := by
      intro Q r t hr ht hne
      refine ⟨H.table.lv t r, ?_, H.table.lv_perp hne⟩
      have k := (H.no_certain_iff (H.table.lv t r) (W.no Q)).2 fun y hy => by
        have e : ∀ {z : W.State}, z.prob [Q] = 1 → y.prob [ans z] = 0 := fun hz =>
          H.prob_of_certain_zero hz y (by have := y.prob_one Q; linarith)
        exact H.table.perp_lv hne (e ht) (H.table.symm0 (e hr))
      rwa [W.no_no] at k
    by_cases h0 : ∀ x : W.State, x.prob [Q] = 0
    · exact Or.inl (Or.inr h0)
    by_cases h1 : ∀ x : W.State, x.prob [W.no Q] = 0
    · refine Or.inl (Or.inl fun x => ?_)
      have := x.prob_one Q; have := h1 x; linarith
    right
    push Not at h0 h1
    obtain ⟨x, hx⟩ := h0
    obtain ⟨x', hx'⟩ := h1
    have px : 0 < x.prob [Q] := lt_of_le_of_ne (x.prob_nonneg _) (Ne.symm hx)
    have px' : 0 < x'.prob [W.no Q] := lt_of_le_of_ne (x'.prob_nonneg _) (Ne.symm hx')
    set r := x.run [Q] px
    set s := x'.run [W.no Q] px'
    have hr : r.prob [Q] = 1 := Premise1.run_certain x px
    have hs : s.prob [W.no Q] = 1 := Premise1.run_certain x' px'
    by_cases u : ∀ y : W.State, y.prob [Q] = 1 → y = r
    · exact Or.inl ⟨r, single Q r fun y => ⟨u y, fun e => by rw [e]; exact hr⟩⟩
    by_cases u' : ∀ y : W.State, y.prob [W.no Q] = 1 → y = s
    · refine Or.inr ⟨s, fun y => ?_⟩
      have k := single (W.no Q) s (fun y => ⟨u' y, fun e => by rw [e]; exact hs⟩) y
      have k1 := y.prob_one Q; have k2 := y.prob_one (ans s)
      linarith
    push Not at u u'
    obtain ⟨y, hy, hne⟩ := u
    obtain ⟨y', hy', hne'⟩ := u'
    obtain ⟨r', r1, r2⟩ := two Q y r hy hr hne
    obtain ⟨s', s1, s2⟩ := two (W.no Q) y' s hy' hs hne'
    have ex : ∀ {p q : W.State}, p.prob [Q] = 1 → q.prob [W.no Q] = 1 → H.table.p p q = 0 :=
      fun {p q} hp hq => H.prob_of_certain_zero hq p (by have := p.prob_one Q; linarith)
    exact (O.no_four r2 (ex r1 hs) (ex hr hs) (ex r1 s1) (ex hr s1) (H.table.symm0 s2)).elim

end ChainLaw
