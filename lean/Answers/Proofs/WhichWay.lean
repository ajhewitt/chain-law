import Answers.Proofs.Choice
import Answers.Proofs.HilbertSpace
import Shared.Table.Swap

/-!
# All states agree which way a round trip went

Two parts of a state between `a` and `c` make a round trip each: `y' z' b'` leads `a` back to `a`, and `s' t' b'` leads `c` back to `c`.  If the
state is more likely to be found again in the one order of `y` and `z`, and if no other state disagrees, then the order of the two noes
matters, and the trip can be exchanged with every other (`Premise1.of_agree`).  For the proof a no to `b` is
put before the answer that asks for `x` again.  By the chain law it makes no difference, and the two noes become a round trip, too.  In a
complex space all states agree (`Rep.agree`): the difference is four times a product of the imaginary parts of two amplitudes.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw

namespace World

open Table

variable {A : Type*} {W : World A} {ans : W.State → A}

/-- The probability of noes to the states of a list, and of `t` after them -/
theorem Premise1.prob_noes (H : W.Premise1 ans) (h : H.table.Three) (t : W.State) : ∀ (L : List W.State) (x : W.State),
    x.prob (L.map (fun b => W.no (ans b)) ++ [ans t]) = (h.noes L (H.table.f t) : W.State → ℝ) x
  | [], x => h.sym x t
  | b :: L, x => by
    show x.prob (W.no (ans b) :: (L.map (fun b => W.no (ans b)) ++ [ans t])) =
      (1 - H.table.p x b) * (h.noes L (H.table.f t) : W.State → ℝ) (H.table.lv b x)
    rw [← H.prob_noes h t L]
    by_cases e : x = b
    · subst e; rw [State.prob_cons_zero _ _ _ (H.no_self x), H.table.self]; ring
    · rw [State.prob_cons _ _ _ (H.no_pos e)]
      have e1 : x.prob [W.no (ans b)] = 1 - H.table.p x b := by
        have := x.prob_one (ans b); show _ = 1 - x.prob [ans b]; linarith
      have e2 : H.table.lv b x = x.run _ (H.no_pos e) := by show leave ans b x = _; unfold leave; rw [dif_pos (H.no_pos e)]
      rw [e1, e2]

/-- If the products of the projections agree in a state, the two round trips can be exchanged in it. -/
theorem Premise1.exchange_of (H : W.Premise1 ans) (h : H.table.Three) {a b c x u v w r y z s t : W.State}
    (Ry : H.table.Round c a b v y) (Rz : H.table.Round c a b u z) (Rs : H.table.Round c a b r s) (Rt : H.table.Round c a b w t)
    (hx : H.table.p x c + H.table.p x a = 1) (hxc : H.table.p x c ≠ 0)
    (e : (h.sys c).pr a ((h.sys c).pr w ((h.sys c).pr r ((h.sys c).pr a ((h.sys c).pr a ((h.sys c).pr u ((h.sys c).pr v ((h.sys c).pr a (h.ch c x)))))))) =
      (h.sys c).pr a ((h.sys c).pr u ((h.sys c).pr v ((h.sys c).pr a ((h.sys c).pr a ((h.sys c).pr w ((h.sys c).pr r ((h.sys c).pr a (h.ch c x))))))))) :
    Exchange x (noes ans [y, z] b) (noes ans [s, t] b) := by
  have ac := H.table.symm0 Ry.cu
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.path Ry Rz hx hxc
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h.path Rs Rt hx hxc
  obtain ⟨r1, r2, r3, r4, r5, r6⟩ := h.path Rs Rt p5 p6
  obtain ⟨t1, t2, t3, t4, t5, t6⟩ := h.path Ry Rz q5 q6
  rw [p1, q1, r1, t1] at e
  have same := h.ch_inj ac r5 r6 t5 t6 e
  exact ⟨_, leads_append.2 ⟨_, H.leads_noes.2 ⟨p2, p3, p4, rfl⟩, H.leads_noes.2 ⟨r2, r3, r4, rfl⟩⟩,
    leads_append.2 ⟨_, H.leads_noes.2 ⟨q2, q3, q4, rfl⟩, H.leads_noes.2 ⟨t2, t3, t4, same⟩⟩⟩

/-- If `x` excludes `b`, a no to `b` before the answer that asks for `x` makes no difference.  This is the chain law. -/
theorem Premise1.drop_no (H : W.Premise1 ans) {x b : W.State} (xb : Excludes ans x b) (L : List A) (u : W.State) :
    u.prob (L ++ [W.no (ans b)] ++ [ans x]) = u.prob (L ++ [ans x]) := by
  have cert : x.prob [W.no (ans b)] = 1 := by
    have h1 := x.prob_one (ans b)
    have h2 : x.prob [ans b] = 0 := xb
    linarith
  refine states_of_P (fun w => ?_) u
  have := H.chain x _ cert (w ++ L)
  simpa using this

/-- **There is a state strictly between `a` and `c`.** -/
theorem Premise1.exists_third (H : W.Premise1 ans) {a b c y z s t : W.State} (S : Seven ans a b c y z s t) :
    ∃ x, StrictlyBetween ans a c x := by
  obtain ⟨⟨ab, ac, bc⟩, ⟨⟨hy, ya, yb⟩, -⟩, ⟨⟨hs, sb, sc⟩, -⟩⟩ := S
  have cb : Excludes ans c b := H.excludes_symm bc
  obtain ⟨v, -, Ry⟩ := H.opps ab ac bc ((H.between ab).1 hy)
  obtain ⟨u, -, Rs⟩ := H.opps cb (H.excludes_symm ac) (H.excludes_symm ab) ((H.between cb).1 fun z h1 h2 => hs z h2 h1)
  obtain ⟨x, hx, xa, xc⟩ := Three.exists_between Ry Rs ya yb sb sc
  exact ⟨x, (H.between ac).2 (by linarith), xa, xc⟩

/-- The probability to find `x` again, in the functions of `Shared/Table`.  A no to `b` is put before the answer that asks for `x`: it makes no
    difference, because `x` excludes `b`. -/
theorem Premise1.found_eq (H : W.Premise1 ans) (h : H.table.Three) {a b c x : W.State} (ab : Excludes ans a b) (bc : Excludes ans b c)
    (hx : Between ans a c x) (y z s t : W.State) :
    found ans y z b s t x = (h.no y (h.no z (h.no b (h.noes [s, t, b] (H.table.f x)))) : W.State → ℝ) x := by
  have xb : H.table.p x b = 0 := hx b (H.excludes_symm ab) bc
  show _ = (h.no y (h.no z (h.no b (h.no s (h.no t (h.no b (H.table.f x)))))) : W.State → ℝ) x
  rw [h.no_fix xb]
  refine Eq.trans ?_ (H.prob_noes h x [y, z, b, s, t] x)
  simp [found, noes]

/-- If the turn of a round trip is not zero at the change of `x`, the order of its two noes matters in `x`. -/
theorem Premise1.order_of_turn (H : W.Premise1 ans) (h : H.table.Three) {a b c x y z u v : W.State} (Ry : H.table.Round c a b v y)
    (Rz : H.table.Round c a b u z) (hx : H.table.p x c + H.table.p x a = 1) (hxc : H.table.p x c ≠ 0)
    (ne : (h.sys c).turn a u v (h.ch c x) ≠ 0) : OrderMatters ans b x y z := by
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h.path Ry Rz hx hxc
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h.path Rz Ry hx hxc
  refine ⟨_, _, H.leads_noes.2 ⟨p2, p3, p4, rfl⟩, H.leads_noes.2 ⟨q2, q3, q4, rfl⟩, fun e => ne ?_⟩
  refine sub_eq_zero.2 ?_
  show (h.sys c).pr a ((h.sys c).pr u ((h.sys c).pr v ((h.sys c).pr a (h.ch c x)))) =
    (h.sys c).pr a ((h.sys c).pr v ((h.sys c).pr u ((h.sys c).pr a (h.ch c x))))
  rw [p1, q1]; exact congrArg (h.ch c) e

/-- The converse -/
theorem Premise1.turn_of_order (H : W.Premise1 ans) (h : H.table.Three) {a b c x y z u v : W.State} (ac : H.table.p a c = 0)
    (Ry : H.table.Round c a b v y) (Rz : H.table.Round c a b u z) (hx : H.table.p x c + H.table.p x a = 1) (hxc : H.table.p x c ≠ 0)
    (om : OrderMatters ans b x y z) : (h.sys c).turn a u v ≠ 0 := by
  obtain ⟨p1, -, -, -, p5, p6⟩ := h.path Ry Rz hx hxc
  obtain ⟨q1, -, -, -, q5, q6⟩ := h.path Rz Ry hx hxc
  obtain ⟨s, t, ls, lt, ne⟩ := om
  intro e
  have e1 : (h.sys c).turn a u v (h.ch c x) = 0 := by rw [e]; rfl
  have e2 : (h.sys c).pr a ((h.sys c).pr u ((h.sys c).pr v ((h.sys c).pr a (h.ch c x)))) =
    (h.sys c).pr a ((h.sys c).pr v ((h.sys c).pr u ((h.sys c).pr a (h.ch c x)))) := sub_eq_zero.1 e1
  rw [p1, q1] at e2
  have same := h.ch_inj ac p5 p6 q5 q6 e2
  exact ne (by rw [(H.leads_noes.1 ls).2.2.2, (H.leads_noes.1 lt).2.2.2]; exact same)

/-- **If the order never matters, no state can tell which way the trip went.** -/
theorem Premise1.no_gain (H : W.Premise1 ans) {a b c y z s t x : W.State} (S : Seven ans a b c y z s t) (no : ¬ OrderCanMatter ans a b c)
    (hx : StrictlyBetween ans a c x) : found ans y z b s t x = found ans z y b s t x := by
  obtain ⟨⟨ab, ac, bc⟩, ⟨⟨hy, -⟩, ⟨hz, -⟩⟩, ⟨⟨hs, -⟩, ⟨ht, -⟩⟩⟩ := S
  have h : H.table.Three := ⟨a, b, c, ab, ac, bc⟩
  have cb : Excludes ans c b := H.excludes_symm bc
  obtain ⟨v, -, Ry⟩ := H.opps ab ac bc ((H.between ab).1 hy)
  obtain ⟨u, -, Rz⟩ := H.opps ab ac bc ((H.between ab).1 hz)
  obtain ⟨_, _, Rs⟩ := H.opps cb (H.excludes_symm ac) (H.excludes_symm ab) ((H.between cb).1 fun z h1 h2 => hs z h2 h1)
  obtain ⟨_, _, Rt⟩ := H.opps cb (H.excludes_symm ac) (H.excludes_symm ab) ((H.between cb).1 fun z h1 h2 => ht z h2 h1)
  have on : H.table.p x c + H.table.p x a = 1 := by have := (H.between ac).1 hx.1; linarith
  have hxc : H.table.p x c ≠ 0 := fun k => hx.2.1 (H.table.eq_of_one (by linarith))
  have g := h.gain_form ac Ry Rz Rs Rt on hxc
  have z0 : (h.sys c).turn a u v (h.ch c x) = 0 := by
    by_contra ne
    exact no ⟨x, y, z, hx.1, hy, hz, H.order_of_turn h Ry Rz on hxc ne⟩
  rw [z0, inner_zero_left, mul_zero, neg_zero, ← H.found_eq h ab bc hx.1, ← H.found_eq h ab bc hx.1] at g
  linarith

/-- **If the order can matter in round trips between `a` and `b` and in those between `c` and `b`, some state can tell which way they went.**
    Whether another state disagrees is left open. -/
theorem Premise1.some_state (H : W.Premise1 ans) {a b c : W.State} (ab : Excludes ans a b) (ac : Excludes ans a c) (bc : Excludes ans b c)
    (O : OrderCanMatter ans a b c) (O' : OrderCanMatter ans c b a) : ∃ y z s t x, Seven ans a b c y z s t ∧ StrictlyBetween ans a c x ∧
      found ans z y b s t x < found ans y z b s t x := by
  have h : H.table.Three := ⟨a, b, c, ab, ac, bc⟩
  have ba := H.excludes_symm ab; have ca := H.excludes_symm ac; have cb := H.excludes_symm bc
  -- the turn of a round trip whose order matters, and that its states are not at an end
  have turn : ∀ {a b c : W.State}, Excludes ans a b → Excludes ans a c → Excludes ans b c → OrderCanMatter ans a b c →
      ∃ y z v w, StrictlyBetween ans a b y ∧ StrictlyBetween ans a b z ∧ H.table.Round c a b v y ∧ H.table.Round c a b w z ∧
        (h.sys c).turn a w v ≠ 0 := by
    intro a b c ab ac bc ⟨x, y, z, hx, hy, hz, om⟩
    obtain ⟨v, hv, Ry⟩ := H.opps ab ac bc ((H.between ab).1 hy)
    obtain ⟨w, hw, Rz⟩ := H.opps ab ac bc ((H.between ab).1 hz)
    have on : H.table.p x c + H.table.p x a = 1 := by have := (H.between ac).1 hx; linarith
    have hxc : H.table.p x c ≠ 0 := fun k => by
      -- the state `a` is led back to itself
      have xa : x = a := H.table.eq_of_one (by linarith)
      obtain ⟨s, t, ls, lt, ne⟩ := om
      rw [xa] at ls lt
      obtain ⟨h1, h2, h3, e⟩ := H.leads_noes.1 ls
      obtain ⟨k1, k2, k3, e'⟩ := H.leads_noes.1 lt
      have ab' : H.table.p a b = 0 := ab
      exact ne (by rw [e, e', round_trip ab' ((H.between ab).1 hy) ((H.between ab).1 hz) h1 h2 h3,
        round_trip ab' ((H.between ab).1 hz) ((H.between ab).1 hy) k1 k2 k3])
    have T := H.turn_of_order h ac Ry Rz on hxc om
    have T' : (h.sys c).turn a v w ≠ 0 := fun k => T (by
      rw [show (h.sys c).turn a w v = -(h.sys c).turn a v w by unfold Sys.turn; rw [neg_sub], k, neg_zero])
    exact ⟨y, z, v, w, ⟨hy, h.not_end ac Ry T⟩, ⟨hz, h.not_end ac Rz T'⟩, Ry, Rz, T⟩
  obtain ⟨y, z, v, w, hy, hz, Ry, Rz, hU⟩ := turn ab ac bc O
  obtain ⟨s, t, u, q, hs, ht, Rs, Rt, hH⟩ := turn cb ca ba O'
  obtain ⟨x, on, hxc, ne⟩ := h.some_state ac Ry Rs Rt (Three.opp_on Rz) hU hH
  have hx : StrictlyBetween ans a c x := by
    refine ⟨(H.between ac).2 (by linarith), fun e => hxc (e ▸ ac), fun e => ne ?_⟩
    have z0 : h.ch c x = 0 := Three.Ch.ext (by rw [e, h.ch_val, h.nu_self, map_zero])
    rw [z0, map_zero, inner_zero_left]
  have turned : ∀ {s}, StrictlyBetween ans c b s → StrictlyBetween ans b c s := fun ⟨h1, h2, h3⟩ => ⟨fun z k1 k2 => h1 z k2 k1, h3, h2⟩
  have g := h.gain_form ac Ry Rz Rs Rt on hxc
  rw [← H.found_eq h ab bc hx.1, ← H.found_eq h ab bc hx.1] at g
  have p0 : 0 < H.table.p x c ^ 2 := by positivity
  rcases lt_or_gt_of_ne ne with n | n
  · exact ⟨y, z, s, t, x, ⟨⟨ab, ac, bc⟩, ⟨hy, hz⟩, turned hs, turned ht⟩, hx, by nlinarith⟩
  · exact ⟨z, y, s, t, x, ⟨⟨ab, ac, bc⟩, ⟨hz, hy⟩, turned hs, turned ht⟩, hx, by nlinarith⟩

/-- **From states that agree to (2)**: for this trip, and for every state strictly between `a` and `c` -/
theorem Premise1.of_agree (H : W.Premise1 ans) {a b c y z s t x₀ : W.State} (S : Seven ans a b c y z s t)
    (hx₀ : StrictlyBetween ans a c x₀) (lt : found ans z y b s t x₀ < found ans y z b s t x₀)
    (pos : ∀ x, StrictlyBetween ans a c x → found ans z y b s t x ≤ found ans y z b s t x) :
    ∀ x, StrictlyBetween ans a c x → OrderMatters ans b x y z ∧
      ∀ r s, Between ans a b r → Between ans a b s → Exchange x (noes ans [y, z] b) (noes ans [r, s] b) := by
  obtain ⟨⟨ab, ac, bc⟩, ⟨⟨hy, -⟩, ⟨hz, -⟩⟩, ⟨⟨hs, -⟩, ⟨ht, -⟩⟩⟩ := S
  have h : H.table.Three := ⟨a, b, c, ab, ac, bc⟩
  have ac' : H.table.p a c = 0 := ac
  have bc' : H.table.p b c = 0 := bc
  have ab' : H.table.p a b = 0 := ab
  have cb : Excludes ans c b := H.excludes_symm bc
  obtain ⟨v, hv, Ry⟩ := H.opps ab ac bc ((H.between ab).1 hy)
  obtain ⟨u, hu, Rz⟩ := H.opps ab ac bc ((H.between ab).1 hz)
  obtain ⟨_, _, Rs⟩ := H.opps cb (H.excludes_symm ac) (H.excludes_symm ab) ((H.between cb).1 fun z h1 h2 => hs z h2 h1)
  obtain ⟨_, _, Rt⟩ := H.opps cb (H.excludes_symm ac) (H.excludes_symm ab) ((H.between cb).1 fun z h1 h2 => ht z h2 h1)
  have bet : ∀ {x}, H.table.p x c + H.table.p x a = 1 ↔ Between ans a c x := fun {x} => by rw [H.between ac, add_comm]
  have on : ∀ {x}, Between ans a c x → x ≠ a → H.table.p x c ≠ 0 := fun hx xa h0 =>
    xa (H.table.eq_of_one (by have := bet.2 hx; linarith))
  have pr := fun {x : W.State} (hx : Between ans a c x) (y z : W.State) => H.found_eq h ab bc hx y z s t
  obtain ⟨⟨k, k0, sq⟩, mult⟩ := h.agree ac' Ry Rz Rs Rt (fun x h1 h2 => by
      by_cases xc : x = c
      · -- in `c` the two orders are equally likely
        have g := h.gain_form ac' Ry Rz Rs Rt h1 h2
        have z0 : h.ch c x = 0 := Three.Ch.ext (by rw [xc, h.ch_val, h.nu_self, map_zero])
        rw [z0, map_zero, inner_zero_left, mul_zero, neg_zero] at g
        linarith
      · rw [← pr (bet.1 h1), ← pr (bet.1 h1)]
        exact pos x ⟨bet.1 h1, fun e => h2 (e ▸ ac'), xc⟩)
    ⟨x₀, bet.2 hx₀.1, on hx₀.1 hx₀.2.1, by rw [← pr hx₀.1, ← pr hx₀.1]; exact lt⟩
  intro x ⟨hx, xa, xc⟩
  have xon := bet.2 hx
  have hxc := on hx xa
  have w0 : h.ch c x ≠ 0 := by
    intro h0
    have h1 := h.pair_nu_self hxc
    rw [← h.ch_val, h0, map_zero, map_zero] at h1
    have h2 := H.table.lt_one xc
    have h3 : 0 < H.table.p x c := lt_of_le_of_ne (H.table.nonneg _ _) hxc.symm
    have h4 := (one_lt_inv₀ h3).2 h2
    linarith
  have fix : (h.sys c).pr a (h.ch c x) = h.ch c x := (h.sys c).pr_nu ac' xon hxc
  have ne' : (h.sys c).turn a u v (h.ch c x) ≠ 0 := by
    intro e1
    have e2 := congrArg (fun A : Module.End ℝ (h.Ch c) => A (h.ch c x)) sq
    simp only [Module.End.mul_apply, LinearMap.smul_apply, e1, map_zero, fix] at e2
    exact w0 ((smul_eq_zero.1 e2.symm).resolve_left k0.ne)
  have ne : (h.sys c).pr a ((h.sys c).pr u ((h.sys c).pr v ((h.sys c).pr a (h.ch c x)))) ≠
      (h.sys c).pr a ((h.sys c).pr v ((h.sys c).pr u ((h.sys c).pr a (h.ch c x)))) := fun e => ne' (sub_eq_zero.2 e)
  refine ⟨H.order_of_turn h Ry Rz xon hxc ne', ?_⟩
  -- all products are numbers, and numbers commute
  have idem := (h.sys c).idem ac'
  obtain ⟨J, JJ, PJ, JP, -, num⟩ := (h.sys c).exists_J ac' bc' ab' ⟨x, u, v, xon, hxc, hu, hv, ne, fun w hw => by
    obtain ⟨l, hl⟩ := mult w hw
    obtain ⟨r, hr⟩ := (h.sys c).trip_eq ac' bc' ab' hu hv
    obtain ⟨r', hr'⟩ := (h.sys c).trip_eq ac' bc' ab' hw hv
    rw [hl] at hr'
    have PU := (h.sys c).turn_left ac' u v
    have UP := (h.sys c).turn_right ac' u v
    refine congrArg (fun A : Module.End ℝ (h.Ch c) => A (h.ch c x)) (show
      ((h.sys c).pr a * ((h.sys c).pr w * ((h.sys c).pr v * (h.sys c).pr a))) *
        ((h.sys c).pr a * ((h.sys c).pr u * ((h.sys c).pr v * (h.sys c).pr a))) =
      ((h.sys c).pr a * ((h.sys c).pr u * ((h.sys c).pr v * (h.sys c).pr a))) *
        ((h.sys c).pr a * ((h.sys c).pr w * ((h.sys c).pr v * (h.sys c).pr a))) from ?_)
    rw [hr, hr']
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, PU, UP, idem]
    module⟩
  intro s t hs ht
  obtain ⟨r, hr, Rs⟩ := H.opps ab ac bc ((H.between ab).1 hs)
  obtain ⟨w, hw, Rt⟩ := H.opps ab ac bc ((H.between ab).1 ht)
  refine H.exchange_of h Ry Rz Rs Rt xon hxc ?_
  obtain ⟨α, β, n1⟩ := num u v hu hv
  obtain ⟨α', β', n2⟩ := num w r hw hr
  refine congrArg (fun A : Module.End ℝ (h.Ch c) => A (h.ch c x)) (show
    ((h.sys c).pr a * ((h.sys c).pr w * ((h.sys c).pr r * (h.sys c).pr a))) *
      ((h.sys c).pr a * ((h.sys c).pr u * ((h.sys c).pr v * (h.sys c).pr a))) =
    ((h.sys c).pr a * ((h.sys c).pr u * ((h.sys c).pr v * (h.sys c).pr a))) *
      ((h.sys c).pr a * ((h.sys c).pr w * ((h.sys c).pr r * (h.sys c).pr a))) from ?_)
  rw [n1, n2]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, PJ, JP, JJ, idem]
  module

namespace Rep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : H} {Qh : A → H →L[ℂ] H} (R : Rep W e Qh)
include R

open scoped ComplexConjugate

omit R [CompleteSpace H] in
theorem prod_real (u v : H) : (⟪u, v⟫_ℂ * ⟪v, u⟫_ℂ).im = 0 := by
  rw [← inner_conj_symm u v, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]

/-- The amplitude of a trip, and that of the same trip the other way round, which is its conjugate -/
theorem both_ways {a b c y z : W.State} (hab : ⟪R.vec a, R.vec b⟫_ℂ = 0) (hac : ⟪R.vec a, R.vec c⟫_ℂ = 0)
    (hbc : ⟪R.vec b, R.vec c⟫_ℂ = 0) (hy : Between R.ans a b y) (hz : Between R.ans a b z) :
    ∃ l : ℂ, l.im = tri (R.vec a) (R.vec y) (R.vec z) ∧
      (apply Qh (noes R.ans [y, z] b) (R.vec a) = l • R.vec a ∧ apply Qh (noes R.ans [y, z] b) (R.vec c) = R.vec c) ∧
      apply Qh (noes R.ans [z, y] b) (R.vec a) = conj l • R.vec a ∧ apply Qh (noes R.ans [z, y] b) (R.vec c) = R.vec c := by
  obtain ⟨l, la, lc⟩ := R.amplitude' hab hac hbc [y, z] (by simp [hy, hz])
  obtain ⟨m, ma, mc⟩ := R.amplitude' hab hac hbc [z, y] (by simp [hy, hz])
  have hl := R.amp hab la
  have hm := R.amp hab ma
  have e1 : m = conj l := by
    rw [hl, hm]; simp only [map_add, map_sub, map_mul, map_one, inner_conj_symm]; ring
  refine ⟨l, ?_, ⟨la, lc⟩, e1 ▸ ma, mc⟩
  rw [hl, Complex.add_im, Complex.sub_im, Complex.sub_im, prod_real, prod_real]
  unfold tri; simp

omit R [CompleteSpace H] in
/-- If the triple product of `a`, `u` and `v` is not real, neither `u` nor `v` is one of `a` and `b`, for a vector `b` at a right angle to `a`. -/
theorem tri_ends {a b u v : H} (hab : ⟪a, b⟫_ℂ = 0) (h : tri a u v ≠ 0) : (u ≠ a ∧ u ≠ b) ∧ v ≠ a ∧ v ≠ b := by
  have self : ∀ u : H, ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := fun u => by rw [inner_self_eq_norm_sq_to_K]; norm_num
  have hba : ⟪b, a⟫_ℂ = 0 := by rw [← inner_conj_symm, hab, map_zero]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rintro rfl <;> refine h ?_ <;> unfold tri
  · rw [self u, mul_comm, Complex.im_ofReal_mul, prod_real, mul_zero]
  · rw [hba, mul_zero, Complex.zero_im]
  · rw [self v, mul_assoc, Complex.im_ofReal_mul, prod_real, mul_zero]
  · rw [hab, zero_mul, zero_mul, Complex.zero_im]

/-- **In a complex space all states agree.**  For all `a`, `b` and `c` that exclude one another there are `y`, `z`, `s` and `t` such that every
    state strictly between `a` and `c` is more likely to be found again in the same order of `y` and `z`. -/
theorem agree {a b c : W.State} (hab : ⟪R.vec a, R.vec b⟫_ℂ = 0) (hac : ⟪R.vec a, R.vec c⟫_ℂ = 0) (hbc : ⟪R.vec b, R.vec c⟫_ℂ = 0) :
    ∃ y z s t, Seven R.ans a b c y z s t ∧ ∀ x, StrictlyBetween R.ans a c x → found R.ans z y b s t x < found R.ans y z b s t x := by
  have ex : ∀ {x y : W.State}, ⟪R.vec x, R.vec y⟫_ℂ = 0 → Excludes R.ans x y := fun {x y} h =>
    (R.excludes x y).2 (by rw [← inner_conj_symm, h, map_zero])
  have flip : ∀ {x y : W.State}, ⟪R.vec x, R.vec y⟫_ℂ = 0 → ⟪R.vec y, R.vec x⟫_ℂ = 0 := fun h => by
    rw [← inner_conj_symm, h, map_zero]
  obtain ⟨y, hy, z, hz, t1⟩ := R.exists_tri hab
  -- one of the two orders of `m` and `n` makes the product positive
  obtain ⟨m, hm, n, hn, pos⟩ : ∃ m, Between R.ans c b m ∧ ∃ n, Between R.ans c b n ∧
      0 < tri (R.vec a) (R.vec y) (R.vec z) * tri (R.vec c) (R.vec m) (R.vec n) := by
    obtain ⟨m, hm, n, hn, t2⟩ := R.exists_tri (flip hbc)
    rcases lt_or_gt_of_ne (mul_ne_zero t1 t2) with h | h
    · exact ⟨n, hn, m, hm, by rw [tri_flip (R.vec c) (R.vec m)]; linarith⟩
    · exact ⟨m, hm, n, hn, h⟩
  obtain ⟨l, l1, ⟨la, lc⟩, la', lc'⟩ := R.both_ways hab hac hbc hy hz
  obtain ⟨k, k1, ⟨kc, ka⟩, -⟩ := R.both_ways (flip hbc) (flip hac) (flip hab) hm hn
  have t2 := pos
  rw [← l1, ← k1] at pos
  have val : ∀ {x}, Between R.ans a c x → ∀ (L : List A) (l : ℂ), apply Qh L (R.vec a) = l • R.vec a → apply Qh L (R.vec c) = R.vec c →
      x.prob (L ++ noes R.ans [m] n ++ [R.ans x]) =
        ‖(Complex.normSq ⟪R.vec a, R.vec x⟫_ℂ : ℂ) * l + (Complex.normSq ⟪R.vec c, R.vec x⟫_ℂ : ℂ) * k‖ ^ 2 := by
    intro x hx L l la lc
    rw [← R.one.drop_no (hx b (ex (flip hab)) (ex hbc)), show L ++ noes R.ans [m] n ++ [W.no (R.ans b)] = L ++ noes R.ans [m, n] b by simp [noes]]
    have ex := R.in_plane ((R.between_iff hac).1 hx)
    have run : apply Qh (L ++ noes R.ans [m, n] b) (R.vec x) =
        (⟪R.vec a, R.vec x⟫_ℂ * l) • R.vec a + (⟪R.vec c, R.vec x⟫_ℂ * k) • R.vec c := by
      rw [apply_append]
      conv_lhs => rw [ex]
      rw [apply_add, apply_smul, apply_smul, la, lc, apply_add, apply_smul, apply_smul, apply_smul, ka, kc]; module
    rw [R.prob_vec, apply_append, run]
    show ‖Qh (R.ans x) _‖ ^ 2 = _
    rw [R.op_ans, norm_smul, R.norm_vec, mul_one, inner_add_right, inner_smul_right, inner_smul_right, ← inner_conj_symm (R.vec x) (R.vec a),
      ← inner_conj_symm (R.vec x) (R.vec c), Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
    congr 2; ring
  have diff : ∀ {x}, Between R.ans a c x → found R.ans y z b m n x - found R.ans z y b m n x =
        4 * (Complex.normSq ⟪R.vec a, R.vec x⟫_ℂ * Complex.normSq ⟪R.vec c, R.vec x⟫_ℂ) * (l.im * k.im) := by
    intro x hx
    show x.prob (noes R.ans [y, z] b ++ noes R.ans [m] n ++ [R.ans x]) - x.prob (noes R.ans [z, y] b ++ noes R.ans [m] n ++ [R.ans x]) = _
    rw [val hx _ _ la lc, val hx _ _ la' lc', Complex.sq_norm, Complex.sq_norm]
    generalize Complex.normSq ⟪R.vec a, R.vec x⟫_ℂ = p
    generalize Complex.normSq ⟪R.vec c, R.vec x⟫_ℂ = q
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have apart : ∀ {u v : W.State}, R.vec u ≠ R.vec v → u ≠ v := fun h e => h (e ▸ rfl)
  obtain ⟨⟨ya, yb⟩, za, zb⟩ := tri_ends hab (left_ne_zero_of_mul t2.ne')
  obtain ⟨⟨mc, mb⟩, nc, nb⟩ := tri_ends (flip hbc) (right_ne_zero_of_mul t2.ne')
  refine ⟨y, z, m, n, ⟨⟨ex hab, ex hac, ex hbc⟩, ⟨⟨hy, apart ya, apart yb⟩, hz, apart za, apart zb⟩,
    ⟨fun w h1 h2 => hm w h2 h1, apart mb, apart mc⟩, fun w h1 h2 => hn w h2 h1, apart nb, apart nc⟩, fun x ⟨hx, xa, xc⟩ => ?_⟩
  have e := R.in_plane ((R.between_iff hac).1 hx)
  have a0 : ⟪R.vec a, R.vec x⟫_ℂ ≠ 0 := fun k => xc (R.eq_of_ray (by rwa [k, zero_smul, zero_add] at e))
  have c0 : ⟪R.vec c, R.vec x⟫_ℂ ≠ 0 := fun k => xa (R.eq_of_ray (by rwa [k, zero_smul, add_zero] at e))
  have h1 := diff hx
  have h2 := mul_pos (mul_pos (Complex.normSq_pos.2 a0) (Complex.normSq_pos.2 c0)) pos
  linarith

end Rep

/-- It does not matter which answers are taken for the states. -/
theorem found_choice {ans' : W.State → A} (H : W.Premise1 ans) (H' : W.Premise1 ans') (y z b s t x : W.State) :
    found ans y z b s t x = found ans' y z b s t x := by
  refine states_of_P (fun u => ?_) x
  have h2 := (H.same H' x).1 (u ++ noes ans' [y, z, b, s] t) []
  rw [noes_same H H' [y, z, b, s] t u]
  simpa using h2

/-- **With (2) all states agree**, whatever three states exclude one another. -/
theorem Premise1.exists_agree_at (H : W.Premise1 ans) (H2 : W.Premise2 ans) {a b c : W.State} (ab : Excludes ans a b) (ac : Excludes ans a c)
    (bc : Excludes ans b c) :
    ∃ y z s t, Seven ans a b c y z s t ∧ ∀ x, StrictlyBetween ans a c x → found ans z y b s t x < found ans y z b s t x := by
  obtain ⟨_, _, _, _, _, _, R, -⟩ := premises_iff.1 ⟨ans, H, H2⟩
  have be : ∀ {a b y : W.State}, StrictlyBetween ans a b y ↔ StrictlyBetween R.ans a b y := and_congr_left fun _ => between_choice H R.one
  have orth : ∀ {x y : W.State}, Excludes ans x y → ⟪R.vec x, R.vec y⟫_ℂ = 0 := fun {x y} h => by
    rw [← inner_conj_symm, (R.excludes x y).1 ((excludes_choice H R.one).1 h), map_zero]
  obtain ⟨y, z, s, t, ⟨-, ⟨hy, hz⟩, hs, ht⟩, h⟩ := R.agree (orth ab) (orth ac) (orth bc)
  refine ⟨y, z, s, t, ⟨⟨ab, ac, bc⟩, ⟨be.2 hy, be.2 hz⟩, be.2 hs, be.2 ht⟩, fun x hx => ?_⟩
  rw [found_choice H R.one, found_choice H R.one]; exact h x (be.1 hx)

theorem Premise1.exists_agree (H : W.Premise1 ans) (H2 : W.Premise2 ans) : ∃ a b c y z s t, Seven ans a b c y z s t ∧
    ∀ x, StrictlyBetween ans a c x → found ans z y b s t x < found ans y z b s t x := by
  obtain ⟨a, b, c, -, -, -, ⟨ab, ac, bc⟩, -⟩ := id H2
  exact ⟨a, b, c, H.exists_agree_at H2 ab ac bc⟩

/-- **If some state can tell and none disagrees, (2) holds.** -/
theorem Premise1.two_of_agree (H : W.Premise1 ans) {a b c y z s t x : W.State} (S : Seven ans a b c y z s t) (hx : StrictlyBetween ans a c x)
    (lt : found ans z y b s t x < found ans y z b s t x)
    (le : ∀ x, StrictlyBetween ans a c x → found ans z y b s t x ≤ found ans y z b s t x) : W.Premise2 ans := by
  obtain ⟨om, ex⟩ := H.of_agree S hx lt le x hx
  exact ⟨a, b, c, x, y, z, S.exclude, hx.1, S.way.1.1, S.way.2.1, om, fun r hr => ex y r S.way.1.1 hr⟩

end World

end ChainLaw
