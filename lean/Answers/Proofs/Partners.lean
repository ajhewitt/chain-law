import Answers.Proofs.Answers
import Answers.Words.Notions

/-!
# Nothing stands alone: `Answers.nothing_alone`

Only (1) is used.
-/

set_option autoImplicit false

namespace ChainLaw.World

variable {A : Type*} {W : World A} {ans : W.State → A}

/-! ### Changing the names of the answers -/

theorem OpenIn.no {x : W.State} {Q : A} (h : OpenIn x Q) : OpenIn x (W.no Q) :=
  ⟨h.2, by rw [W.no_no]; exact h.1⟩

theorem SameQuestion.no {Q R : A} (h : W.SameQuestion (W.no Q) R) : W.SameQuestion Q R := by
  unfold SameQuestion at h ⊢
  rw [W.no_no] at h
  exact h.elim (fun k => Or.inr ⟨k.2, k.1⟩) fun k => Or.inl ⟨k.2, k.1⟩

theorem NoOrder.no {Q R : A} (h : W.NoOrder (W.no Q) R) : W.NoOrder Q R := by
  intro B₁ B₂ h1 h2
  refine h B₁ B₂ ?_ h2
  rw [W.no_no]; exact h1.symm

theorem Agree.no {x : W.State} {Q R : A} (h : Agree x (W.no Q) R) : Agree x Q R := by
  obtain ⟨h1, h2, h3⟩ := h
  have h1' := h1.no
  rw [W.no_no] at h1' h3
  exact ⟨h1', h2, h3.elim (fun k => Or.inr ⟨k.2, k.1⟩) fun k => Or.inl ⟨k.2, k.1⟩⟩

theorem Partner.no {Q R : A} (h : W.Partner (W.no Q) R) : W.Partner Q R := by
  obtain ⟨h1, h2, x, h3⟩ := h
  refine ⟨fun k => h1 ?_, h2.no, x, h3.no⟩
  refine SameQuestion.no ?_
  rw [W.no_no]; exact k

/-! ### The four statements are equivalent -/

namespace Premise1

variable (H : W.Premise1 ans)
include H

theorem three_iff : W.ThreeStates ans ↔ H.table.Three := Iff.rfl

omit H in
/-- The states that an answer can leave are those in which it is certain. -/
theorem left_iff (H : W.Premise1 ans) (Q : A) (s : W.State) :
    (∃ x, Leads x [Q] s) ↔ s.prob [Q] = 1 := by
  constructor
  · rintro ⟨x, h⟩
    obtain ⟨p, rfl⟩ := leads_iff.1 h
    exact run_certain x p
  · intro h
    refine ⟨s, leads_iff.2 ⟨by rw [h]; exact one_pos, ?_⟩⟩
    exact (H.run_of_certain s h).symm

/-- If `Q` is certain in two states and `Q'` in one, there are three. -/
theorem three_of {Q : A} {r t s : W.State} (hr : r.prob [Q] = 1) (ht : t.prob [Q] = 1)
    (hrt : r ≠ t) (hs : s.prob [W.no Q] = 1) : W.ThreeStates ans := by
  have sr : s.prob [ans r] = 0 := (H.no_certain_iff s Q).1 hs r hr
  have st : s.prob [ans t] = 0 := (H.no_certain_iff s Q).1 hs t ht
  refine ⟨s, t, H.table.lv t r, st, ?_, H.table.symm0 (H.table.lv_perp hrt)⟩
  exact H.table.symm0 (H.table.perp_lv hrt st (H.table.symm0 sr))

theorem iii_iv (h : W.Spares) : W.ThreeStates ans := by
  obtain ⟨Q, ⟨x, y, s, t, h1, h2, hne⟩, z, hz⟩ := h
  exact H.three_of ((H.left_iff Q s).1 ⟨x, h1⟩) ((H.left_iff Q t).1 ⟨y, h2⟩) hne (run_certain z hz)

theorem iv_iii (h : W.ThreeStates ans) : W.Spares := by
  obtain ⟨a, b, c, ab, ac, bc⟩ := h
  have aB : a.prob [W.no (ans b)] = 1 := (State.iff_no _ _).2 ab
  have cB : c.prob [W.no (ans b)] = 1 := (State.iff_no _ _).2 (H.table.symm0 bc)
  obtain ⟨x, hx⟩ := (H.left_iff _ a).2 aB
  obtain ⟨y, hy⟩ := (H.left_iff _ c).2 cB
  refine ⟨W.no (ans b), ⟨x, y, a, c, hx, hy, H.table.ne_of_zero ac⟩, b, ?_⟩
  rw [W.no_no, H.self]; exact one_pos

theorem i_iv (h : W.TwoFree) : W.ThreeStates ans := by
  obtain ⟨Q, R, hne, ⟨x, xQ, xQ'⟩, ⟨y, yR, yR'⟩, ho⟩ := h
  by_contra no
  -- each answer is certain in one state only
  have one : ∀ {Q : A} {r t s : W.State}, r.prob [Q] = 1 → t.prob [Q] = 1 →
      s.prob [W.no Q] = 1 → r = t := by
    intro Q r t s hr ht hs
    by_contra k; exact no (H.three_of hr ht k hs)
  have cQ := run_certain x xQ
  have cQ' := run_certain x xQ'
  have cR := run_certain y yR
  have cR' := run_certain y yR'
  set q := x.run [Q] xQ with hq
  -- `QR` leaves `Q` certain
  have keep : ∀ {R : A}, (R = R ∨ True) → W.NoOrder Q R → ∀ hp : 0 < q.prob [R], q.prob [R] = 1 := by
    intro R _ ho hp
    have h0 := ((H.noOrder_iff_unspoilt Q R).1 ho Q R (Or.inl rfl) (Or.inl rfl) q).1
    have c1 : (q.run [R] hp).prob [Q] = 1 := by
      rw [← State.no_iff]
      rw [q.prob_cons Q _ (by rw [cQ]; exact one_pos)] at h0
      have e := H.run_of_certain q cQ
      rw [e, cQ, one_mul, q.prob_cons R _ hp] at h0
      exact (mul_eq_zero.1 h0).resolve_left hp.ne'
    have : q.run [R] hp = q := one c1 cQ cQ'
    rw [← this]; exact run_certain q hp
  have same : ∀ {R : A} {r r' : W.State}, r.prob [R] = 1 → r'.prob [W.no R] = 1 → q.prob [R] = 1 →
      W.Same Q R ∧ W.Same (W.no Q) (W.no R) := by
    intro R r r' hr hr' hqR
    have e : ∀ z : W.State, z.prob [Q] = 1 ↔ z.prob [R] = 1 := by
      intro z
      constructor
      · intro hz; rw [one hz cQ cQ']; exact hqR
      · intro hz; rw [one hz hqR hr']; exact cQ
    refine ⟨H.same_of_certain e, H.same_of_certain fun z => ?_⟩
    rw [H.no_certain_iff, H.no_certain_iff]
    exact ⟨fun k y hy => k y ((e y).2 hy), fun k y hy => k y ((e y).1 hy)⟩
  apply hne
  rcases (q.prob_nonneg [R]).lt_or_eq with p | p
  · exact Or.inl (same cR cR' (keep (Or.inr trivial) ho p))
  · right
    have h1 : q.prob [W.no R] = 1 := (State.iff_no _ _).2 p.symm
    have := same (R := W.no R) cR' (by rw [W.no_no]; exact cR) h1
    rw [W.no_no] at this; exact this

/-- With a state in which `Q` is certain and that is not the only one, the question of that state is
    a partner. -/
theorem partner_of (h3 : W.ThreeStates ans) {Q : A} {x r : W.State} (xQ : 0 < x.prob [Q])
    (xQ' : 0 < x.prob [W.no Q]) (hr : r.prob [Q] = 1) (hrt : r ≠ x.run [Q] xQ) :
    W.Partner Q (ans (x.run [Q] xQ)) := by
  set t := x.run [Q] xQ with ht
  have cQ : t.prob [Q] = 1 := run_certain x xQ
  have cQ' := run_certain x xQ'
  refine ⟨?_, ?_, x, ⟨xQ, xQ'⟩, ⟨?_, ?_⟩, Or.inl ⟨?_, ?_⟩⟩
  · rintro (⟨k, -⟩ | ⟨k, -⟩)
    · have := k.prob r
      rw [hr] at this
      exact hrt ((H.certain t r).1 this.symm)
    · have := k.prob t
      rw [cQ, H.no_self] at this; exact one_ne_zero this
  · refine H.noOrder_of_certain fun y hy => ?_
    rw [(H.certain t y).1 hy]; exact cQ
  · rw [H.prob_run]; exact xQ
  · have := x.prob_one (ans t); rw [H.prob_run] at this
    have := x.prob_one Q; linarith
  · rw [x.prob_cons Q _ xQ, ← ht, H.no_self, mul_zero]
  · rw [x.prob_cons (W.no Q) _ xQ', (H.no_certain_iff _ Q).1 cQ' t cQ, mul_zero]

theorem iv_ii (h : W.ThreeStates ans) : W.NothingAlone := by
  refine ⟨?_, fun Q ⟨x, xQ, xQ'⟩ => ?_⟩
  · obtain ⟨a, b, c, ab, -, -⟩ := h
    obtain ⟨v, v1, va, vb⟩ := H.table.third ab
    refine ⟨v, ans a, lt_of_le_of_ne (State.prob_nonneg _ _) (Ne.symm va), ?_⟩
    have := v.prob_one (ans a)
    have pb : 0 < v.prob [ans b] := lt_of_le_of_ne (State.prob_nonneg _ _) (Ne.symm vb)
    have e : v.prob [ans a] + v.prob [ans b] = 1 := v1
    linarith
  · have cQ := run_certain x xQ
    have cQ' := run_certain x xQ'
    set t := x.run [Q] xQ with ht
    set s := x.run [W.no Q] xQ' with hs
    have st : s.prob [ans t] = 0 := (H.no_certain_iff s Q).1 cQ' t cQ
    obtain ⟨w, wt, ws⟩ := Table.Three.apart (T := H.table) h
      (H.table.ne_of_zero (show H.table.p s t = 0 from st)).symm
    by_cases k : ∃ r : W.State, r.prob [Q] = 1 ∧ r ≠ t
    · obtain ⟨r, hr, hrt⟩ := k
      exact ⟨_, H.partner_of h xQ xQ' hr hrt⟩
    · -- then `Q'` is certain in `w`
      push Not at k
      have hw : w.prob [W.no Q] = 1 := by
        rw [H.no_certain_iff]; intro y hy; rw [k y hy]; exact wt
      have hws : w ≠ s := H.table.ne_of_zero ws
      have := H.partner_of h (Q := W.no Q) (x := x) xQ' (by rw [W.no_no]; exact xQ) hw hws
      exact ⟨_, this.no⟩

omit H in
theorem ii_i (h : W.NothingAlone) : W.TwoFree := by
  obtain ⟨⟨x, Q, hQ⟩, h⟩ := h
  obtain ⟨R, h1, h2, y, h3, h4, -⟩ := h Q ⟨x, hQ⟩
  exact ⟨Q, R, h1, ⟨x, hQ⟩, ⟨y, h4⟩, h2⟩

/-- **The closing claim of `Answers.nothing_alone`**: under (iv), two questions as in (i) are partners. -/
theorem partners (h3 : W.ThreeStates ans) {Q R : A} (hne : ¬ W.SameQuestion Q R)
    (hQ : ∃ x : W.State, OpenIn x Q) (hR : ∃ x : W.State, OpenIn x R) (ho : W.NoOrder Q R) :
    W.Partner Q R := by
  -- after exchanging `R` and `R'` there are `t` and `s` that settle both in the same way
  have meet : ∀ {Q R : A}, W.NoOrder Q R → ∀ q : W.State, q.prob [Q] = 1 →
      (∃ t : W.State, t.prob [Q] = 1 ∧ t.prob [R] = 1) ∨
        (∃ t : W.State, t.prob [Q] = 1 ∧ t.prob [W.no R] = 1) := by
    intro Q R ho q hq
    rcases (q.prob_nonneg [R]).lt_or_eq with p | p
    · left
      refine ⟨q.run [R] p, ?_, run_certain q p⟩
      have h0 := ((H.noOrder_iff_unspoilt Q R).1 ho Q R (Or.inl rfl) (Or.inl rfl) q).1
      rw [← State.no_iff]
      rw [q.prob_cons Q _ (by rw [hq]; exact one_pos), H.run_of_certain q hq, hq, one_mul,
        q.prob_cons R _ p] at h0
      exact (mul_eq_zero.1 h0).resolve_left p.ne'
    · exact Or.inr ⟨q, hq, (State.iff_no _ _).2 p.symm⟩
  have sym : ∀ {Q R : A}, W.NoOrder Q R → W.NoOrder R Q := by
    intro Q R h B₁ B₂ h1 h2 u v; exact (h B₂ B₁ h2 h1 u v).symm
  have noL : ∀ {Q R : A}, W.NoOrder Q R → W.NoOrder (W.no Q) R := by
    intro Q R h; exact NoOrder.no (by rw [W.no_no]; exact h)
  have noR : ∀ {Q R : A}, W.NoOrder Q R → W.NoOrder Q (W.no R) := fun h => sym (noL (sym h))
  -- the claim if `t` and `s` settle both in the same way
  have fin : ∀ {R : A}, ∀ t s : W.State, t.prob [Q] = 1 → t.prob [R] = 1 → s.prob [W.no Q] = 1 →
      s.prob [W.no R] = 1 → ∃ x : W.State, OpenIn x Q ∧ OpenIn x R ∧
        x.prob [Q, W.no R] = 0 ∧ x.prob [W.no Q, R] = 0 := by
    intro R t s tQ tR sQ sR
    have st : s.prob [ans t] = 0 := (H.no_certain_iff s Q).1 sQ t tQ
    have ts := H.table.symm0 st
    obtain ⟨x, x1, xt, xs⟩ := H.table.third ts
    have pt : 0 < x.prob [ans t] := lt_of_le_of_ne (x.prob_nonneg _) (Ne.symm xt)
    have ps : 0 < x.prob [ans s] := lt_of_le_of_ne (x.prob_nonneg _) (Ne.symm xs)
    have x1' : x.prob [ans t] + x.prob [ans s] = 1 := x1
    -- what the noes to `s` and to `t` leave of `x`
    have use : ∀ {Q : A} (t s : W.State), t.prob [Q] = 1 → s.prob [W.no Q] = 1 →
        t.prob [ans s] = 0 → 0 < x.prob [ans t] → x.prob [ans t] + x.prob [ans s] = 1 →
        ∃ p : 0 < x.prob [Q], x.run [Q] p = t := by
      intro Q t s tQ sQ ts pt x1
      have p : 0 < x.prob [Q] := by
        refine lt_of_le_of_ne (x.prob_nonneg _) fun k => ?_
        have := H.prob_of_certain_zero tQ x k.symm; exact pt.ne' this
      refine ⟨p, ?_⟩
      have e1 := H.prob_of_certain tQ x p
      have hy : (x.run [Q] p).prob [ans s] = 0 :=
        H.prob_of_certain_zero sQ _ ((State.no_iff _ _).2 (run_certain x p))
      have hxs : x ≠ s := by
        intro k; rw [k, H.self] at x1
        have : s.prob [ans t] = 0 := by linarith
        rw [k, this] at pt; exact lt_irrefl _ pt
      have e2 := H.table.single hxs (show H.table.p (x.run [Q] p) s = 0 from hy)
      have e3 : H.table.lv s x = t := H.table.lv_line ts (by rw [add_comm]; exact x1) hxs
      rw [e3] at e2
      have e2' : x.prob [ans (x.run [Q] p)] = (1 - x.prob [ans s]) * t.prob [ans (x.run [Q] p)] := e2
      rw [H.prob_run] at e2'
      have l1 := t.prob_le_one [ans (x.run [Q] p)]
      have l2 := (x.run [Q] p).prob_le_one [ans t]
      have one : (x.run [Q] p).prob [ans t] = 1 := by
        have a : x.prob [Q] ≤ x.prob [ans t] := by
          rw [e2', show 1 - x.prob [ans s] = x.prob [ans t] by linarith]; nlinarith
        have b : x.prob [Q] * (1 - (x.run [Q] p).prob [ans t]) ≤ 0 := by linarith
        nlinarith
      exact (H.certain _ _).1 one
    have x1'' : x.prob [ans s] + x.prob [ans t] = 1 := by linarith
    have nn : ∀ {Q : A} (t : W.State), t.prob [Q] = 1 → t.prob [W.no (W.no Q)] = 1 := by
      intro Q t h; rw [W.no_no]; exact h
    obtain ⟨p1, r1⟩ := use t s tQ sQ ts pt x1'
    obtain ⟨p2, r2⟩ := use s t sQ (nn t tQ) st ps x1''
    obtain ⟨p3, r3⟩ := use t s tR sR ts pt x1'
    obtain ⟨p4, r4⟩ := use s t sR (nn t tR) st ps x1''
    refine ⟨x, ⟨p1, p2⟩, ⟨p3, p4⟩, ?_, ?_⟩
    · rw [x.prob_cons Q _ p1, r1, (State.no_iff _ _).2 tR, mul_zero]
    · rw [x.prob_cons (W.no Q) _ p2, r2, (State.iff_no _ _).1 sR, mul_zero]
  obtain ⟨x, xQ, xQ'⟩ := hQ
  obtain ⟨y, yR, yR'⟩ := hR
  have cQ := run_certain x xQ
  have cQ' := run_certain x xQ'
  have cR := run_certain y yR
  have cR' := run_certain y yR'
  -- each of `Q`, `Q'` meets `R` or `R'`, and conversely
  have good : (∃ t s : W.State, t.prob [Q] = 1 ∧ t.prob [R] = 1 ∧ s.prob [W.no Q] = 1 ∧
        s.prob [W.no R] = 1) ∨
      (∃ t s : W.State, t.prob [Q] = 1 ∧ t.prob [W.no R] = 1 ∧ s.prob [W.no Q] = 1 ∧
        s.prob [R] = 1) := by
    have m1 := meet ho _ cQ
    have m2 := meet (noL ho) _ cQ'
    have m3 := meet (sym ho) _ cR
    have m4 := meet (sym (noR ho)) _ cR'
    rcases m1 with ⟨t, t1, t2⟩ | ⟨t, t1, t2⟩ <;> rcases m2 with ⟨s, s1, s2⟩ | ⟨s, s1, s2⟩
    · rcases m4 with ⟨r, r1, r2⟩ | ⟨r, r1, r2⟩
      · exact Or.inr ⟨r, s, r2, r1, s1, s2⟩
      · exact Or.inl ⟨t, r, t1, t2, r2, r1⟩
    · exact Or.inl ⟨t, s, t1, t2, s1, s2⟩
    · exact Or.inr ⟨t, s, t1, t2, s1, s2⟩
    · rcases m3 with ⟨r, r1, r2⟩ | ⟨r, r1, r2⟩
      · exact Or.inl ⟨r, s, r2, r1, s1, s2⟩
      · exact Or.inr ⟨t, r, t1, t2, r2, r1⟩
  rcases good with ⟨t, s, t1, t2, s1, s2⟩ | ⟨t, s, t1, t2, s1, s2⟩
  · obtain ⟨z, z1, z2, z3, z4⟩ := fin t s t1 t2 s1 s2
    exact ⟨hne, ho, z, z1, z2, Or.inl ⟨z3, z4⟩⟩
  · obtain ⟨z, z1, z2, z3, z4⟩ := fin (R := W.no R) t s t1 t2 s1 (by rw [W.no_no]; exact s2)
    rw [W.no_no] at z3
    have z2' := z2.no
    rw [W.no_no] at z2'
    exact ⟨hne, ho, z, z1, z2', Or.inr ⟨z3, z4⟩⟩

/-- **`Answers.nothing_alone`.** -/
theorem nothing_alone_tfae : List.TFAE [W.TwoFree, W.NothingAlone, W.Spares, W.ThreeStates ans] ∧
    (W.ThreeStates ans → ∀ Q R, ¬ W.SameQuestion Q R → (∃ x : W.State, OpenIn x Q) →
      (∃ x : W.State, OpenIn x R) → W.NoOrder Q R → W.Partner Q R) := by
  constructor
  · tfae_have 1 → 4 := H.i_iv
    tfae_have 4 → 2 := H.iv_ii
    tfae_have 2 → 1 := ii_i
    tfae_have 3 → 4 := H.iii_iv
    tfae_have 4 → 3 := H.iv_iii
    tfae_finish
  · exact fun h Q R h1 h2 h3 h4 => H.partners h h1 h2 h3 h4

end Premise1

end ChainLaw.World
