import Answers.Proofs.Sequences
import Answers.Words.Notions
import Shared.Table.Extend
import Shared.Table.Model

/-!
# From Premise (2) to the imaginary unit

The start of the proof of `Answers.hilbert_space`: an excursion
multiplies the changes by a product of projections, so Premise (2) says of these products what `Sys.exists_I`
asks for.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw

namespace Table

variable {X : Type*} {T : Table X}

theorem Three.ch_inj (h : T.Three) {c u x y : X} (uc : T.p u c = 0)
    (hx : T.p x c + T.p x u = 1) (hxc : T.p x c ≠ 0) (hy : T.p y c + T.p y u = 1)
    (hyc : T.p y c ≠ 0) (e : h.ch c x = h.ch c y) : x = y := by
  have e' : h.nu c x = h.nu c y := by rw [← h.ch_val, e, h.ch_val]
  have k1 := h.pair_nu_line uc hx hxc hy hyc
  have k2 := h.pair_nu_self hxc
  have k3 := h.pair_nu_self hyc
  rw [← e'] at k1 k3
  have k4 : (1 - T.p x y) / (T.p x c * T.p y c) = 0 := by linarith
  have k5 := (div_eq_zero_iff.1 k4).resolve_right (mul_ne_zero hxc hyc)
  exact T.eq_of_one (by linarith)

/-- An excursion with two noes before the no to `b`, on the change at a state of the line of `c`
    and `a`. -/
theorem Three.path (h : T.Three) {c a b u v y z x : X} (R : T.Round c a b v y)
    (R' : T.Round c a b u z) (hx : T.p x c + T.p x a = 1) (hxc : T.p x c ≠ 0) :
    (h.sys c).pr a ((h.sys c).pr u ((h.sys c).pr v ((h.sys c).pr a (h.ch c x)))) =
      h.ch c (T.lv b (T.lv z (T.lv y x))) ∧
    x ≠ y ∧ T.lv y x ≠ z ∧ T.lv z (T.lv y x) ≠ b ∧
    T.p (T.lv b (T.lv z (T.lv y x))) c + T.p (T.lv b (T.lv z (T.lv y x))) a = 1 ∧
    T.p (T.lv b (T.lv z (T.lv y x))) c ≠ 0 := by
  have ac := T.symm0 R.cu
  have bc := T.symm0 R.ct
  have vc := T.symm0 R.cv
  have uc := T.symm0 R'.cv
  have yc := T.symm0 R.cv'
  have zc := T.symm0 R'.cv'
  have H := R.tri
  have hxy : x ≠ y := T.ne_of_ne hxc yc
  have x3 := (H.of_line hx).2
  obtain ⟨_, _, _, p1, p2⟩ := R.half hx hxc
  have x13 := (R.on3 _).1 (R.symm.tri.of_line p1).2
  have h1z : T.lv y x ≠ z := T.ne_of_ne p2 zc
  have x23 := H.lv_on3 x13 R'.on3_v' h1z
  have q2 : T.p (T.lv z (T.lv y x)) c ≠ 0 := by
    intro k; exact p2 (by rw [T.single h1z R'.cv', k, mul_zero])
  have h2b : T.lv z (T.lv y x) ≠ b := T.ne_of_ne q2 bc
  have onb : T.On3 c a b b := by unfold On3; rw [T.self, bc, T.symm0 R.ut]; norm_num
  have x33 := H.lv_on3 x23 onb h2b
  have l3 := Tri.on_line x33 (T.lv_perp h2b)
  have q3 : T.p (T.lv b (T.lv z (T.lv y x))) c ≠ 0 := by
    intro k; exact q2 (by rw [T.single h2b R.ct, k, mul_zero])
  refine ⟨?_, hxy, h1z, h2b, l3, q3⟩
  have e0 : (h.sys c).pr a (h.ch c x) = h.ch c x := (h.sys c).pr_nu ac hx hxc
  have e1 : (h.sys c).pr v (h.ch c x) = h.ch c (T.lv y x) :=
    Ch.ext (by
      show (h.proj c v (h.ch c x)).val = _
      rw [h.proj_ch vc, h.part R.symm.tri ((R.on3 x).2 x3) hxc]; rfl)
  have e2 : (h.sys c).pr u (h.ch c (T.lv y x)) = h.ch c (T.lv z (T.lv y x)) :=
    Ch.ext (by
      show (h.proj c u (h.ch c _)).val = _
      rw [h.proj_ch uc, h.part R'.symm.tri ((R'.on3 _).2 x13) p2]; rfl)
  have e3 : (h.sys c).pr a (h.ch c (T.lv z (T.lv y x))) = h.ch c (T.lv b (T.lv z (T.lv y x))) :=
    Ch.ext (by
      show (h.proj c a (h.ch c _)).val = _
      rw [h.proj_ch ac, h.part H x23 q2]; rfl)
  rw [e0, e1, e2, e3]

/-- Products that begin with `pr a` are known from the changes on the line of `c` and `a`. -/
theorem Three.eq_of_line (h : T.Three) {c a : X} (ac : T.p a c = 0)
    {A B : Module.End ℝ (h.Ch c)}
    (e : ∀ x, T.p x c + T.p x a = 1 → T.p x c ≠ 0 → A (h.ch c x) = B (h.ch c x)) :
    A * (h.sys c).pr a = B * (h.sys c).pr a := by
  ext g
  show A ((h.sys c).pr a g) = B ((h.sys c).pr a g)
  refine Submodule.span_induction (p := fun g _ => A g = B g) ?_ ?_ ?_ ?_ ((h.sys c).gen ac g)
  · rintro _ ⟨x, hx, hxc, rfl⟩; exact e x hx hxc
  · rw [map_zero, map_zero]
  · intro x y _ _ h1 h2; rw [map_add, map_add, h1, h2]
  · intro r x _ h1; rw [map_smul, map_smul, h1]

/-- On the line of `a` and `b`, noes to states of it lead from `a` round to `a`. -/
theorem round_trip {a b y z : X} (ab : T.p a b = 0) (hy : T.p y a + T.p y b = 1)
    (hz : T.p z a + T.p z b = 1) (h1 : a ≠ y) (h2 : T.lv y a ≠ z)
    (h3 : T.lv z (T.lv y a) ≠ b) : T.lv b (T.lv z (T.lv y a)) = a := by
  have on : ∀ {x w : X}, T.p x a + T.p x b = 1 → T.p w a + T.p w b = 1 → x ≠ w →
      T.p (T.lv w x) a + T.p (T.lv w x) b = 1 := by
    intro x w hx hw hne
    refine (T.line_iff ab _).2 fun s sa sb => ?_
    exact T.symm0 (T.perp_lv hne ((T.line_iff ab w).1 hw s sa sb)
      (T.symm0 ((T.line_iff ab x).1 hx s sa sb)))
  have a0 : T.p a a + T.p a b = 1 := by rw [T.self, ab, add_zero]
  have b0 : T.p b a + T.p b b = 1 := by rw [T.self, T.symm0 ab, zero_add]
  have a3 := on (on (on a0 hy h1) hz h2) b0 h3
  rw [T.lv_perp h3, add_zero] at a3
  exact T.eq_of_one a3

end Table

namespace World

open Table

variable {A : Type*} {W : World A} {ans : W.State → A}

theorem Premise1.between (H : W.Premise1 ans) {a b y : W.State} (hab : Excludes ans a b) :
    Between ans a b y ↔ H.table.p y a + H.table.p y b = 1 := by
  rw [H.table.line_iff hab]
  constructor
  · intro h w wa wb; exact H.table.symm0 (h w wa wb)
  · intro h w wa wb; exact H.table.symm0 (h w wa wb)

theorem Premise1.leads_noes (H : W.Premise1 ans) {x y z b s : W.State} :
    Leads x (noes ans [y, z] b) s ↔ x ≠ y ∧ H.table.lv y x ≠ z ∧
      H.table.lv z (H.table.lv y x) ≠ b ∧
      s = H.table.lv b (H.table.lv z (H.table.lv y x)) := by
  show Leads x [W.no (ans y), W.no (ans z), W.no (ans b)] s ↔ _
  rw [H.leads_no, H.leads_no, H.leads_no, leads_nil]

theorem leads_append {x s : W.State} {v u : List A} :
    Leads x (v ++ u) s ↔ ∃ t, Leads x v t ∧ Leads t u s := by
  induction v generalizing x with
  | nil => simp [leads_nil]
  | cons Q v ih =>
    rw [List.cons_append, leads_cons]
    constructor
    · rintro ⟨h, h2⟩
      obtain ⟨t, t1, t2⟩ := ih.1 h2
      exact ⟨t, leads_cons.2 ⟨h, t1⟩, t2⟩
    · rintro ⟨t, t1, t2⟩
      obtain ⟨h, h2⟩ := leads_cons.1 t1
      exact ⟨h, ih.2 ⟨t, h2, t2⟩⟩

theorem leads_unique {x s t : W.State} {v : List A} (h1 : Leads x v s) (h2 : Leads x v t) :
    s = t := State.ext fun u => by rw [h1.2, h2.2]

/-- On the line of `a` and `b` every state has an opposite. -/
theorem Premise1.opps (H : W.Premise1 ans) {a b c : W.State} (ab : Excludes ans a b) (ac : Excludes ans a c)
    (bc : Excludes ans b c) {w : W.State} (hw : H.table.p w a + H.table.p w b = 1) :
    ∃ w', H.table.p w' a + H.table.p w' b = 1 ∧ H.table.Round c a b w' w := by
  obtain ⟨w', R⟩ := Round.of (T := H.table) (H.table.symm0 ac) (H.table.symm0 bc) ab hw
  exact ⟨w', (R.on w').1 (by rw [H.table.self, H.table.symm0 R.vv, zero_add]), R.swap⟩

/-- If `a` excludes `b`, then noes to two states between them, and then to `b`, are a round trip from `a` if they are possible in `a`. -/
theorem Premise1.returns (H : W.Premise1 ans) {a b y z : W.State} (ab : Excludes ans a b) (hy : Between ans a b y)
    (hz : Between ans a b z) (E : Excursion ans a b (noes ans [y, z] b)) : RoundTrip ans a b y z := by
  obtain ⟨-, -, -, p⟩ := E
  obtain ⟨s, l⟩ : ∃ s, Leads a (noes ans [y, z] b) s := ⟨_, leads_iff.2 ⟨p, rfl⟩⟩
  obtain ⟨h1, h2, h3, e⟩ := H.leads_noes.1 l
  have ab' : H.table.p a b = 0 := ab
  rw [e, round_trip ab' ((H.between ab).1 hy) ((H.between ab).1 hz) h1 h2 h3] at l
  exact ⟨hy, hz, l⟩

/-- Either the product of the projections is zero, or the round trip that belongs to it is possible
    in `a`. -/
theorem Premise1.dich (H : W.Premise1 ans) (h : H.table.Three) {a b c : W.State} (ab : Excludes ans a b)
    (ac : Excludes ans a c) (bc : Excludes ans b c) {u v u' v' : W.State}
    (hu : H.table.p u a + H.table.p u b = 1) (hv : H.table.p v a + H.table.p v b = 1)
    (hu' : H.table.p u' a + H.table.p u' b = 1) (hv' : H.table.p v' a + H.table.p v' b = 1)
    (Ru : H.table.Round c a b u' u) (Rv : H.table.Round c a b v' v) :
    (h.sys c).pr a * ((h.sys c).pr u * ((h.sys c).pr v * (h.sys c).pr a)) = 0 ∨
      Excursion ans a b (noes ans [v', u'] b) := by
  set T := H.table with hT
  have ab' : T.p a b = 0 := ab
  have ac' : T.p a c = 0 := ac
  have bc' : T.p b c = 0 := bc
  have vc := Sys.perp_of ac' bc' ab' hv
  have uc := Sys.perp_of ac' bc' ab' hu
  by_cases h1 : T.p a v = 0
  · left; rw [(h.sys c).nul vc ac' h1]; simp
  by_cases h2 : T.p v u = 0
  · left; rw [← mul_assoc ((h.sys c).pr u), (h.sys c).nul uc vc h2]; simp
  by_cases h3 : T.p u a = 0
  · left; rw [← mul_assoc ((h.sys c).pr a), (h.sys c).nul ac' uc h3]; simp
  right
  have a1 : a ≠ v' := by
    rintro rfl; exact h1 Rv.vv
  have aon : T.p a v' + T.p a v = 1 := (Rv.on a).2 (by rw [T.self, ab', add_zero])
  have e1 : T.lv v' a = v := T.lv_line (T.symm0 Rv.vv) aon a1
  have a2 : v ≠ u' := by rintro rfl; exact h2 Ru.vv
  have von : T.p v u' + T.p v u = 1 := (Ru.on v).2 hv
  have e2 : T.lv u' v = u := T.lv_line (T.symm0 Ru.vv) von a2
  have a3 : u ≠ b := by rintro rfl; exact h3 (T.symm0 ab')
  refine ⟨[v', u'], ?_, rfl, ?_⟩
  · intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact (H.between ab).2 hv'
    · exact (H.between ab).2 hu'
  · exact ((H.leads_noes (s := T.lv b (T.lv u' (T.lv v' a)))).2
      ⟨a1, by rw [← hT, e1]; exact a2, by rw [← hT, e1, e2]; exact a3, rfl⟩).1

/-- **Two sequences that can be exchanged in one state**, for the changes. -/
theorem Premise1.exchange_at (H : W.Premise1 ans) (h : H.table.Three) {a b c x u v w r y z s t : W.State}
    (ac : Excludes ans a c) (Ry : H.table.Round c a b v y) (Rz : H.table.Round c a b u z)
    (Rs : H.table.Round c a b r s) (Rt : H.table.Round c a b w t) (hx : H.table.p x c + H.table.p x a = 1)
    (hxc : H.table.p x c ≠ 0) (ex : Exchange x (noes ans [y, z] b) (noes ans [s, t] b)) :
    (h.sys c).pr a ((h.sys c).pr w ((h.sys c).pr r ((h.sys c).pr a ((h.sys c).pr a ((h.sys c).pr u ((h.sys c).pr v ((h.sys c).pr a (h.ch c x)))))))) =
      (h.sys c).pr a ((h.sys c).pr u ((h.sys c).pr v ((h.sys c).pr a ((h.sys c).pr a ((h.sys c).pr w ((h.sys c).pr r ((h.sys c).pr a (h.ch c x)))))))) := by
  set T := H.table with hT
  have ac' : T.p a c = 0 := ac
  obtain ⟨p1, _, _, _, p5, p6⟩ := h.path Ry Rz hx hxc
  obtain ⟨q1, _, _, _, q5, q6⟩ := h.path Rs Rt hx hxc
  obtain ⟨p1', _⟩ := h.path Rs Rt p5 p6
  obtain ⟨q1', _⟩ := h.path Ry Rz q5 q6
  rw [p1, q1, p1', q1']
  obtain ⟨s, s1, s2⟩ := ex
  obtain ⟨t1, t2, t3⟩ := leads_append.1 s1
  obtain ⟨t4, t5, t6⟩ := leads_append.1 s2
  have w1 := (H.leads_noes.1 t2).2.2.2
  have w2 := (H.leads_noes.1 t5).2.2.2
  rw [w1] at t3
  rw [w2] at t6
  have w3 := (H.leads_noes.1 t3).2.2.2
  have w4 := (H.leads_noes.1 t6).2.2.2
  rw [← hT] at w3 w4
  rw [← w3, ← w4]

/-- If any two round trips can be exchanged in every state, any two of the products commute. -/
theorem Premise1.exchange_pairs (H : W.Premise1 ans) (h : H.table.Three) {a b c : W.State}
    (ab : Excludes ans a b) (ac : Excludes ans a c) (bc : Excludes ans b c)
    (hex : RoundTripsExchange ans a b c) : ∀ u v w r, H.table.p u a + H.table.p u b = 1 →
      H.table.p v a + H.table.p v b = 1 → H.table.p w a + H.table.p w b = 1 →
      H.table.p r a + H.table.p r b = 1 →
      ((h.sys c).pr a * ((h.sys c).pr u * ((h.sys c).pr v * (h.sys c).pr a))) *
        ((h.sys c).pr a * ((h.sys c).pr w * ((h.sys c).pr r * (h.sys c).pr a))) =
      ((h.sys c).pr a * ((h.sys c).pr w * ((h.sys c).pr r * (h.sys c).pr a))) *
        ((h.sys c).pr a * ((h.sys c).pr u * ((h.sys c).pr v * (h.sys c).pr a))) := by
  intro u v w r hu hv hw hr
  have ac' : H.table.p a c = 0 := ac
  obtain ⟨v', hv', Rv⟩ := H.opps ab ac bc hv
  obtain ⟨u', hu', Ru⟩ := H.opps ab ac bc hu
  obtain ⟨w', hw', Rw⟩ := H.opps ab ac bc hw
  obtain ⟨r', hr', Rr⟩ := H.opps ab ac bc hr
  rcases H.dich h ab ac bc hu hv hu' hv' Ru Rv with h0 | E1
  · rw [h0, zero_mul, mul_zero]
  rcases H.dich h ab ac bc hw hr hw' hr' Rw Rr with h0 | E2
  · rw [h0, zero_mul, mul_zero]
  have idem := (h.sys c).idem ac'
  have fold' : ∀ u v w z : W.State,
      ((h.sys c).pr a * ((h.sys c).pr u * ((h.sys c).pr v * (h.sys c).pr a))) *
        ((h.sys c).pr a * ((h.sys c).pr w * ((h.sys c).pr z * (h.sys c).pr a))) =
      (((h.sys c).pr a * ((h.sys c).pr u * ((h.sys c).pr v * (h.sys c).pr a))) *
        ((h.sys c).pr a * ((h.sys c).pr w * ((h.sys c).pr z * (h.sys c).pr a)))) *
          (h.sys c).pr a := by
    intro u v w z; simp only [mul_assoc, idem]
  rw [fold', fold' w r u v]
  refine h.eq_of_line ac' fun x hx hxc => ?_
  exact H.exchange_at h ac Rr.swap Rw.swap Rv.swap Ru.swap hx hxc
    (hex _ _ E2 E1 x ((H.between ac).2 (by linarith)))

/-- A state in which the order of two noes matters is not `a`: this is led to itself. -/
theorem Premise1.not_a (H : W.Premise1 ans) {a b c x y z : W.State} (ab : Excludes ans a b) (ac : Excludes ans a c)
    (hx : Between ans a c x) (hy : Between ans a b y) (hz : Between ans a b z) (om : OrderMatters ans b x y z) :
    H.table.p x c + H.table.p x a = 1 ∧ H.table.p x c ≠ 0 := by
  have ab' : H.table.p a b = 0 := ab
  have hx' := (H.between ac).1 hx
  refine ⟨by linarith, fun hxc => ?_⟩
  obtain ⟨s, t, ls, lt, hst⟩ := om
  obtain ⟨s1, s2, s3, s4⟩ := H.leads_noes.1 ls
  obtain ⟨t1, t2, t3, t4⟩ := H.leads_noes.1 lt
  have : x = a := H.table.eq_of_one (by linarith)
  subst this
  exact hst (by rw [s4, t4, round_trip ab' ((H.between ab).1 hy) ((H.between ab).1 hz) s1 s2 s3,
    round_trip ab' ((H.between ab).1 hz) ((H.between ab).1 hy) t1 t2 t3])

/-- **The order of two noes in one state**, for the changes. -/
theorem Premise1.order_at (H : W.Premise1 ans) (h : H.table.Three) {a b c x y z u v : W.State}
    (ac : Excludes ans a c) (Ry : H.table.Round c a b v y) (Rz : H.table.Round c a b u z)
    (hx : H.table.p x c + H.table.p x a = 1) (hxc : H.table.p x c ≠ 0) (om : OrderMatters ans b x y z) :
    (h.sys c).pr a ((h.sys c).pr u ((h.sys c).pr v ((h.sys c).pr a (h.ch c x)))) ≠
      (h.sys c).pr a ((h.sys c).pr v ((h.sys c).pr u ((h.sys c).pr a (h.ch c x)))) := by
  have ac' : H.table.p a c = 0 := ac
  obtain ⟨s, t, ls, lt, hst⟩ := om
  have s4 := (H.leads_noes.1 ls).2.2.2
  have t4 := (H.leads_noes.1 lt).2.2.2
  obtain ⟨p1, _, _, _, p5, p6⟩ := h.path Ry Rz hx hxc
  obtain ⟨q1, _, _, _, q5, q6⟩ := h.path Rz Ry hx hxc
  intro e
  rw [p1, q1] at e
  exact hst (by rw [s4, t4]; exact h.ch_inj ac' p5 p6 q5 q6 e)

/-- If the order of two noes matters in a state, both orders are round trips. -/
theorem Premise1.round_trips (H : W.Premise1 ans) {a b c x y z : W.State} (ab : Excludes ans a b) (ac : Excludes ans a c)
    (bc : Excludes ans b c) (hx : Between ans a c x) (hy : Between ans a b y) (hz : Between ans a b z)
    (om : OrderMatters ans b x y z) :
    Excursion ans a b (noes ans [y, z] b) ∧ Excursion ans a b (noes ans [z, y] b) := by
  have h : H.table.Three := ⟨a, b, c, ab, ac, bc⟩
  have ac' : H.table.p a c = 0 := ac
  obtain ⟨xon, hxc⟩ := H.not_a ab ac hx hy hz om
  have hy' := (H.between ab).1 hy
  have hz' := (H.between ab).1 hz
  obtain ⟨v, hv, Ry⟩ := H.opps ab ac bc hy'
  obtain ⟨u, hu, Rz⟩ := H.opps ab ac bc hz'
  have uc := Sys.perp_of ac' (show H.table.p b c = 0 from bc) (show H.table.p a b = 0 from ab) hu
  have vc := Sys.perp_of ac' (show H.table.p b c = 0 from bc) (show H.table.p a b = 0 from ab) hv
  -- if one of the products is zero, so is the other
  have adj : ∀ {u v}, H.table.p u c = 0 → H.table.p v c = 0 →
      (h.sys c).pr a * ((h.sys c).pr u * ((h.sys c).pr v * (h.sys c).pr a)) = 0 →
      (h.sys c).pr a * ((h.sys c).pr v * ((h.sys c).pr u * (h.sys c).pr a)) = 0 := by
    intro u v uc vc h0
    ext x
    refine ext_inner_left ℝ fun y => ?_
    show ⟪y, (h.sys c).pr a ((h.sys c).pr v ((h.sys c).pr u ((h.sys c).pr a x)))⟫_ℝ = ⟪y, 0⟫_ℝ
    rw [← (h.sys c).adj ac', ← (h.sys c).adj vc, ← (h.sys c).adj uc, ← (h.sys c).adj ac',
      show (h.sys c).pr a ((h.sys c).pr u ((h.sys c).pr v ((h.sys c).pr a y))) = 0 from
        congrArg (fun A : Module.End ℝ (h.Ch c) => A y) h0, inner_zero_left, inner_zero_right]
  have both : ¬ ((h.sys c).pr a * ((h.sys c).pr u * ((h.sys c).pr v * (h.sys c).pr a)) = 0 ∧
      (h.sys c).pr a * ((h.sys c).pr v * ((h.sys c).pr u * (h.sys c).pr a)) = 0) := fun k =>
    H.order_at h ac Ry Rz xon hxc om ((congrArg (fun A : Module.End ℝ (h.Ch c) => A (h.ch c x)) k.1).trans
      (congrArg (fun A : Module.End ℝ (h.Ch c) => A (h.ch c x)) k.2).symm)
  exact ⟨(H.dich h ab ac bc hu hv hz' hy' Rz.swap Ry.swap).resolve_left fun k => both ⟨k, adj uc vc k⟩,
    (H.dich h ab ac bc hv hu hy' hz' Ry.swap Rz.swap).resolve_left fun k => both ⟨adj vc uc k, k⟩⟩

/-- The order of two noes can matter exactly if that of two projections does. -/
theorem Premise1.order_pairs (H : W.Premise1 ans) (h : H.table.Three) {a b c : W.State}
    (ab : Excludes ans a b) (ac : Excludes ans a c) (bc : Excludes ans b c) :
    OrderCanMatter ans a b c ↔ ∃ u v, H.table.p u a + H.table.p u b = 1 ∧
      H.table.p v a + H.table.p v b = 1 ∧
      (h.sys c).pr a * ((h.sys c).pr u * ((h.sys c).pr v * (h.sys c).pr a)) ≠
        (h.sys c).pr a * ((h.sys c).pr v * ((h.sys c).pr u * (h.sys c).pr a)) := by
  have ac' : H.table.p a c = 0 := ac
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, om⟩
    obtain ⟨xon, hxc⟩ := H.not_a ab ac hx hy hz om
    obtain ⟨v, hv, Ry⟩ := H.opps ab ac bc ((H.between ab).1 hy)
    obtain ⟨u, hu, Rz⟩ := H.opps ab ac bc ((H.between ab).1 hz)
    exact ⟨u, v, hu, hv, fun k => H.order_at h ac Ry Rz xon hxc om
      (congrArg (fun A : Module.End ℝ (h.Ch c) => A (h.ch c x)) k)⟩
  · rintro ⟨u, v, hu, hv, hne⟩
    obtain ⟨u', hu', Ru⟩ := H.opps ab ac bc hu
    obtain ⟨v', hv', Rv⟩ := H.opps ab ac bc hv
    -- some change on the line of `c` and `a` shows the difference
    obtain ⟨x, hx, hxc, hx'⟩ : ∃ x, H.table.p x c + H.table.p x a = 1 ∧ H.table.p x c ≠ 0 ∧
        (h.sys c).pr a ((h.sys c).pr u ((h.sys c).pr v ((h.sys c).pr a (h.ch c x)))) ≠
          (h.sys c).pr a ((h.sys c).pr v ((h.sys c).pr u ((h.sys c).pr a (h.ch c x)))) := by
      by_contra hall
      push Not at hall
      refine hne ?_
      have idem := (h.sys c).idem ac'
      have k := h.eq_of_line ac'
        (A := (h.sys c).pr a * ((h.sys c).pr u * ((h.sys c).pr v * (h.sys c).pr a)))
        (B := (h.sys c).pr a * ((h.sys c).pr v * ((h.sys c).pr u * (h.sys c).pr a))) hall
      simpa only [mul_assoc, idem] using k
    obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.path Rv.swap Ru.swap hx hxc
    obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h.path Ru.swap Rv.swap hx hxc
    refine ⟨x, v', u', (H.between ac).2 (by linarith), (H.between ab).2 hv', (H.between ab).2 hu', _, _,
      H.leads_noes.2 ⟨p2, p3, p4, rfl⟩, H.leads_noes.2 ⟨q2, q3, q4, rfl⟩, fun e => hx' ?_⟩
    rw [p1, q1]
    exact congrArg (h.ch c) e

/-- **The imaginary unit, from one state and one round trip.**  Let (1) hold, let `a`, `b`, `c` exclude one another, and let
    the order of `y'` and `z'` before `b'` matter in the state `x` between `a` and `c`.  If `y' z' b'` can be exchanged in
    `x` with every round trip `y' r' b'`, there is a linear map `I` of the changes with `I² = -1` that keeps lengths,
    commutes with all the projections, and with `ω` spans the changes along any `v`. -/
theorem Premise1.exists_unit_of (H : W.Premise1 ans) {a b c x y z : W.State} (ab : Excludes ans a b)
    (ac : Excludes ans a c) (bc : Excludes ans b c) (hx : Between ans a c x) (hy : Between ans a b y)
    (hz : Between ans a b z) (om : OrderMatters ans b x y z) (ex : ∀ r, Between ans a b r →
      Excursion ans a b (noes ans [y, r] b) → Exchange x (noes ans [y, z] b) (noes ans [y, r] b)) :
    ∃ (h : H.table.Three) (c : W.State) (I : Module.End ℝ (h.Ch c)), I * I = -1 ∧
      (∀ x y, ⟪I x, I y⟫_ℝ = ⟪x, y⟫_ℝ) ∧
      (∀ v, H.table.p v c = 0 → I * (h.sys c).pr v = (h.sys c).pr v * I) ∧
      ∀ v, H.table.p v c = 0 → ∀ ω ω', (h.sys c).pr v ω = ω → ω ≠ 0 →
        (h.sys c).pr v ω' = ω' → ω' ∈ Submodule.span ℝ {ω, I ω} := by
  have h : H.table.Three := ⟨a, b, c, ab, ac, bc⟩
  obtain ⟨xon, hxc⟩ := H.not_a ab ac hx hy hz om
  have hy' := (H.between ab).1 hy
  obtain ⟨v, hv, Ry⟩ := H.opps ab ac bc hy'
  obtain ⟨u, hu, Rz⟩ := H.opps ab ac bc ((H.between ab).1 hz)
  refine ⟨h, c, (h.sys c).exists_I (a := a) (b := b) ac bc ab
    ⟨x, u, v, xon, hxc, hu, hv, H.order_at h ac Ry Rz xon hxc om, fun w hw => ?_⟩⟩
  obtain ⟨r, hr, Rr⟩ := H.opps ab ac bc hw
  rcases H.dich h ab ac bc hw hv hr hy' Rr Ry.swap with h0 | E
  · -- a round trip that is not possible in `a`
    have zero : ∀ ζ, (h.sys c).pr a ((h.sys c).pr w ((h.sys c).pr v ((h.sys c).pr a (ζ)))) = 0 := fun ζ =>
      congrArg (fun A : Module.End ℝ (h.Ch c) => A ζ) h0
    show (h.sys c).pr a ((h.sys c).pr w ((h.sys c).pr v ((h.sys c).pr a ((h.sys c).pr a ((h.sys c).pr u ((h.sys c).pr v ((h.sys c).pr a (h.ch c x)))))))) =
      (h.sys c).pr a ((h.sys c).pr u ((h.sys c).pr v ((h.sys c).pr a ((h.sys c).pr a ((h.sys c).pr w ((h.sys c).pr v ((h.sys c).pr a (h.ch c x))))))))
    rw [zero, zero]; simp only [map_zero]
  · exact H.exchange_at h ac Ry Rz Ry Rr.swap xon hxc (ex r ((H.between ab).2 hr) E)

/-- **The imaginary unit**, from (1) and (2). -/
theorem Premise1.exists_unit (H : W.Premise1 ans) (H2 : W.Premise2 ans) :
    ∃ (h : H.table.Three) (c : W.State) (I : Module.End ℝ (h.Ch c)), I * I = -1 ∧
      (∀ x y, ⟪I x, I y⟫_ℝ = ⟪x, y⟫_ℝ) ∧
      (∀ v, H.table.p v c = 0 → I * (h.sys c).pr v = (h.sys c).pr v * I) ∧
      ∀ v, H.table.p v c = 0 → ∀ ω ω', (h.sys c).pr v ω = ω → ω ≠ 0 →
        (h.sys c).pr v ω' = ω' → ω' ∈ Submodule.span ℝ {ω, I ω} := by
  obtain ⟨a, b, c, x, y, z, ⟨ab, ac, bc⟩, hx, hy, hz, om, ex⟩ := H2
  exact H.exists_unit_of ab ac bc hx hy hz om fun r hr _ => ex r hr

end World

end ChainLaw
