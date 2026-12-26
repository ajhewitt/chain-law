import Shared.Table.Symmetry

/-!
# Lines in the plane of three states

Facts on the lines of a plane, in the form in which they are used.  With symmetry the
probabilities that three states of a plane give can be counted twice, and a plane has no four
states that exclude one another.
-/

set_option autoImplicit false

namespace ChainLaw.Table

variable {X : Type*} {T : Table X}

/-- Three states that exclude one another. -/
structure Tri (T : Table X) (a b c : X) : Prop where
  ab : T.p a b = 0
  ac : T.p a c = 0
  bc : T.p b c = 0

/-- The state `z` is in the plane of `a`, `b` and `c`. -/
def On3 (T : Table X) (a b c z : X) : Prop := T.p z a + T.p z b + T.p z c = 1

theorem Tri.three {a b c : X} (h : T.Tri a b c) : T.Three := ⟨a, b, c, h.ab, h.ac, h.bc⟩

theorem Tri.on3_iff {a b c : X} (h : T.Tri a b c) (z : X) :
    T.On3 a b c z ↔ ∀ w, T.p w a = 0 → T.p w b = 0 → T.p w c = 0 → T.p w z = 0 := by
  have := T.on_iff (T.triple h.ab h.ac h.bc) z
  simpa [On3, add_assoc] using this

/-- A plane is the plane of any three states of it that exclude one another. -/
theorem Tri.change {a b c a' b' c' : X} (h : T.Tri a b c) (h' : T.Tri a' b' c')
    (ha : T.On3 a b c a') (hb : T.On3 a b c b') (hc : T.On3 a b c c') {z : X}
    (hz : T.On3 a b c z) : T.On3 a' b' c' z := by
  by_contra hne
  obtain ⟨h1, _, h3⟩ := T.rem z _ (T.triple h'.ab h'.ac h'.bc)
  simp only [sum_cons, sum_nil, add_zero] at h1 h3
  have hlt : T.p z a' + (T.p z b' + T.p z c') < 1 := by
    refine lt_of_le_of_ne h1 fun k => hne ?_
    show T.p z a' + T.p z b' + T.p z c' = 1
    linarith
  obtain ⟨w, hw1, _, hw3⟩ := h3 hlt
  have wa := hw1 a' (by simp)
  have wb := hw1 b' (by simp)
  have wc := hw1 c' (by simp)
  have hw : T.On3 a b c w := by
    refine (h.on3_iff w).2 fun s sa sb sc => ?_
    have s1 := (h.on3_iff a').1 ha s sa sb sc
    have s2 := (h.on3_iff b').1 hb s sa sb sc
    have s3 := (h.on3_iff c').1 hc s sa sb sc
    have s4 := T.symm0 ((h.on3_iff z).1 hz s sa sb sc)
    have k := hw3 s (by simp [s1, s2, s3])
    rw [s4] at k
    exact T.symm0 ((mul_eq_zero.1 k.symm).resolve_left (by intro q; linarith))
  have four : ∀ e, T.p e w + (T.p e a' + (T.p e b' + T.p e c')) ≤ 1 := by
    intro e
    have := (T.rem e [w, a', b', c'] (by simp [wa, wb, wc, h'.ab, h'.ac, h'.bc])).1
    simpa using this
  have sym := h.three.sym
  have f1 := four a; have f2 := four b; have f3 := four c
  unfold On3 at ha hb hc hw
  rw [sym a w, sym a a', sym a b', sym a c'] at f1
  rw [sym b w, sym b a', sym b b', sym b c'] at f2
  rw [sym c w, sym c a', sym c b', sym c c'] at f3
  linarith

theorem Tri.lv_on3 {a b c x y : X} (h : T.Tri a b c) (hx : T.On3 a b c x) (hy : T.On3 a b c y)
    (hne : x ≠ y) : T.On3 a b c (T.lv y x) := by
  refine (h.on3_iff _).2 fun w wa wb wc => ?_
  have w1 := (h.on3_iff x).1 hx w wa wb wc
  have w2 := (h.on3_iff y).1 hy w wa wb wc
  exact T.symm0 (T.perp_lv hne w2 (T.symm0 w1))

theorem Tri.on_line {a b c z : X} (hz : T.On3 a b c z) (h : T.p z c = 0) :
    T.p z a + T.p z b = 1 := by
  unfold On3 at hz; linarith

theorem Tri.of_line {a b c z : X} (h : T.Tri a b c) (hz : T.p z a + T.p z b = 1) :
    T.p z c = 0 ∧ T.On3 a b c z := by
  have k : T.p z c = 0 := T.symm0 ((T.line_iff h.ab z).1 hz c (T.symm0 h.ac) (T.symm0 h.bc))
  exact ⟨k, by unfold On3; linarith⟩

/-- `lv` is the only state of a line that excludes a given one. -/
theorem eq_of_opp {a b x q z : X}
    (on : ∀ z, T.p z x + T.p z q = 1 ↔ T.p z a + T.p z b = 1)
    (hz : T.p z a + T.p z b = 1) (hq : T.p z q = 0) : z = x := by
  have := (on z).2 hz
  exact T.eq_of_one (by linarith)

/-- **Two states of a plane are excluded by a state of it.** -/
theorem Tri.meet {a b c q r : X} (h : T.Tri a b c) (hq : T.On3 a b c q) (hr : T.On3 a b c r)
    (hne : r ≠ q) : ∃ x, T.On3 a b c x ∧ T.p x q = 0 ∧ T.p x r = 0 := by
  have sym := h.three.sym
  set d := T.lv q r with hd
  have hdq : T.p d q = 0 := T.lv_perp hne
  have hdo : T.On3 a b c d := h.lv_on3 hr hq hne
  have hqd := T.symm0 hdq
  have use : ∀ e, T.On3 a b c e → T.p e q + T.p e d ≠ 1 →
      ∃ x, T.On3 a b c x ∧ T.p x q = 0 ∧ T.p x r = 0 := by
    intro e he hsum
    obtain ⟨x, h1, h2, _, hlt, h5⟩ := T.line_rem hqd hsum
    refine ⟨x, (h.on3_iff x).2 fun w wa wb wc => ?_, h1, ?_⟩
    · have w1 := (h.on3_iff q).1 hq w wa wb wc
      have w2 := (h.on3_iff d).1 hdo w wa wb wc
      have w3 := T.symm0 ((h.on3_iff e).1 he w wa wb wc)
      have k := h5 w w1 w2
      rw [w3] at k
      exact T.symm0 ((mul_eq_zero.1 k.symm).resolve_left (by intro q; linarith))
    · exact T.symm0 (by rw [T.single hne h1, ← hd, T.symm0 h2, mul_zero])
  have oa : T.On3 a b c a := by unfold On3; rw [T.self, h.ab, h.ac]; norm_num
  have ob : T.On3 a b c b := by unfold On3; rw [T.self, T.symm0 h.ab, h.bc]; norm_num
  have oc : T.On3 a b c c := by unfold On3; rw [T.self, T.symm0 h.ac, T.symm0 h.bc]; norm_num
  by_cases ha : T.p a q + T.p a d = 1
  swap
  · exact use a oa ha
  by_cases hb : T.p b q + T.p b d = 1
  swap
  · exact use b ob hb
  refine use c oc fun hc => ?_
  unfold On3 at hq hdo
  rw [sym a q, sym a d] at ha
  rw [sym b q, sym b d] at hb
  rw [sym c q, sym c d] at hc
  linarith

/-- For a state of the line of `c` and `u` and one of the line of `c` and `t` there is a state of
    the plane of which the noes to `t` and to `u` leave them. -/
theorem Tri.join {c u t x₁ x₂ : X} (h : T.Tri c u t) (h1 : T.p x₁ c + T.p x₁ u = 1)
    (h1c : T.p x₁ c ≠ 0) (h2 : T.p x₂ c + T.p x₂ t = 1) (h2c : T.p x₂ c ≠ 0) :
    ∃ x, T.On3 c u t x ∧ T.p x c ≠ 0 ∧ x ≠ t ∧ x ≠ u ∧ T.lv t x = x₁ ∧ T.lv u x = x₂ := by
  have h' : T.Tri c t u := ⟨h.ac, h.ab, T.symm0 h.bc⟩
  obtain ⟨q, q1, qs, qo⟩ := T.opp h.ab h1
  obtain ⟨r, r1, rs, ro⟩ := T.opp h.ac h2
  have qline : T.p q c + T.p q u = 1 := (qo q).1 (by rw [T.symm0 q1, T.self, zero_add])
  have rline : T.p r c + T.p r t = 1 := (ro r).1 (by rw [T.symm0 r1, T.self, zero_add])
  obtain ⟨qt, qon⟩ := h.of_line qline
  obtain ⟨ru, ron'⟩ := h'.of_line rline
  have ron : T.On3 c u t r := by unfold On3 at *; linarith
  have hne : r ≠ q := by
    rintro rfl
    rw [qt, add_zero] at rline
    have := T.eq_of_one rline
    subst this
    exact h1c q1
  obtain ⟨x, xon, xq, xr⟩ := h.meet qon ron hne
  have tline : T.p t c + T.p t t = 1 := by rw [T.self, T.symm0 h.ac, zero_add]
  have uline : T.p u c + T.p u u = 1 := by rw [T.self, T.symm0 h.ab, zero_add]
  have xt : x ≠ t := by
    rintro rfl
    have := eq_of_opp ro tline xr
    subst this
    exact h2c (T.symm0 h.ac)
  have xu : x ≠ u := by
    rintro rfl
    have := eq_of_opp qo uline xq
    subst this
    exact h1c (T.symm0 h.ab)
  have onu : T.On3 c u t u := by unfold On3; rw [T.self, T.symm0 h.ab, h.bc]; norm_num
  have ont : T.On3 c u t t := by
    unfold On3; rw [T.self, T.symm0 h.ac, T.symm0 h.bc]; norm_num
  have e1 : T.lv t x = x₁ := by
    refine eq_of_opp qo (Tri.on_line (h.lv_on3 xon ont xt) (T.lv_perp xt)) ?_
    exact T.perp_lv xt qt xq
  have e2 : T.lv u x = x₂ := by
    have k := h.lv_on3 xon onu xu
    have k2 : T.p (T.lv u x) u = 0 := T.lv_perp xu
    refine eq_of_opp ro (by unfold On3 at k; linarith) ?_
    exact T.perp_lv xu ru xr
  refine ⟨x, xon, ?_, xt, xu, e1, e2⟩
  rw [T.single xt h.ac, e1]
  have := T.lt_one xt
  exact mul_ne_zero (by intro k; linarith) h1c

namespace Round

variable {c u t v v' : X}

theorem tri (R : T.Round c u t v v') : T.Tri c u t := ⟨R.cu, R.ct, R.ut⟩

/-- The two families span the same plane with `c`. -/
theorem on3 (R : T.Round c u t v v') (z : X) : T.On3 c v v' z ↔ T.On3 c u t z := by
  rw [R.tri.on3_iff, R.symm.tri.on3_iff]
  constructor
  · intro h w wc wu wt
    have := (R.same w).1 ⟨wu, wt⟩
    exact h w wc this.1 this.2
  · intro h w wc wu wt
    have := (R.same w).2 ⟨wu, wt⟩
    exact h w wc this.1 this.2

theorem on3_v (R : T.Round c u t v v') : T.On3 c u t v := by
  rw [← R.on3]; unfold On3; rw [T.self, R.vv, T.symm0 R.cv]; norm_num
theorem on3_v' (R : T.Round c u t v v') : T.On3 c u t v' := by
  rw [← R.on3]; unfold On3; rw [T.self, T.symm0 R.vv, T.symm0 R.cv']; norm_num

/-- With a third state of the line of `u` and `t`. -/
theorem ofThird (h : T.Tri c u t) :
    ∃ v v', T.Round c u t v v' ∧ T.p v u ≠ 0 ∧ T.p v t ≠ 0 := by
  obtain ⟨v, h1, h2, h3⟩ := T.third h.bc
  obtain ⟨v', R⟩ := Round.of h.ab h.ac h.bc h1
  exact ⟨v, v', R, h2, h3⟩

/-- Half a round can be undone. -/
theorem lift (R : T.Round c u t v v') (hvu : T.p v u ≠ 0) {y : X}
    (hy : T.p y c + T.p y u = 1) (hc : T.p y c ≠ 0) :
    ∃ x, T.p x c + T.p x v = 1 ∧ T.p x c ≠ 0 ∧ T.lv t x = y := by
  have h := R.tri
  obtain ⟨q, q1, qs, qo⟩ := T.opp h.ab hy
  have qline : T.p q c + T.p q u = 1 := (qo q).1 (by rw [T.symm0 q1, T.self, zero_add])
  obtain ⟨qt, qon⟩ := h.of_line qline
  have hne : v' ≠ q := by
    rintro rfl
    rw [T.symm0 R.cv', zero_add] at qline
    have := T.eq_of_one qline
    subst this
    exact hvu R.vv
  obtain ⟨x, xon, xq, xv⟩ := h.meet qon R.on3_v' hne
  have xline : T.p x c + T.p x v = 1 := Tri.on_line ((R.on3 x).2 xon) xv
  have xt : x ≠ t := by
    rintro rfl
    have := R.tv
    rw [xv, add_zero] at this
    have := T.eq_of_one this
    subst this
    exact hvu (T.symm0 R.ut)
  have ont : T.On3 c u t t := by
    unfold On3; rw [T.self, T.symm0 h.ac, T.symm0 h.bc]; norm_num
  have e1 : T.lv t x = y := by
    refine eq_of_opp qo (Tri.on_line (h.lv_on3 xon ont xt) (T.lv_perp xt)) ?_
    exact T.perp_lv xt qt xq
  refine ⟨x, xline, ?_, e1⟩
  rw [T.single xt h.ac, e1]
  have := T.lt_one xt
  exact mul_ne_zero (by intro k; linarith) hc

/-- What half a round does to the probabilities between the states of a line. -/
theorem foc (R : T.Round c u t v v') {x y : X} (hx : T.p x c + T.p x u = 1)
    (hxc : T.p x c ≠ 0) (hy : T.p y c + T.p y u = 1) (hyc : T.p y c ≠ 0) :
    (1 - T.p x v') * (1 - T.p y v') * (1 - T.p (T.lv v' x) (T.lv v' y)) =
      T.p u v * (1 - T.p x y) := by
  have h := R.tri
  have sym := h.three.sym
  obtain ⟨xv, _, _, x3, _⟩ := R.half hx hxc
  obtain ⟨yv, _, _, y3, _⟩ := R.half hy hyc
  obtain ⟨xt, xon⟩ := h.of_line hx
  obtain ⟨yt, yon⟩ := h.of_line hy
  -- `g` is opposite to what is left of `y`, and `q` is opposite to `y`
  obtain ⟨g, g1, gs, go⟩ := T.opp R.cv y3
  obtain ⟨q, q1, qs, qo⟩ := T.opp h.ab hy
  have gv' : T.p g v' = 0 := T.symm0 ((gs v').1 ⟨T.symm0 R.cv', T.symm0 R.vv⟩).2
  have yg : T.p y g = 0 := by rw [T.single yv gv', g1, mul_zero]
  have gline : T.p g c + T.p g v = 1 := (go g).1 (by rw [T.symm0 g1, T.self, zero_add])
  have gon : T.On3 c u t g := (R.on3 g).1 (R.symm.tri.of_line gline).2
  have qline : T.p q c + T.p q u = 1 := (qo q).1 (by rw [T.symm0 q1, T.self, zero_add])
  obtain ⟨qt, qon⟩ := h.of_line qline
  have ont : T.On3 c u t t := by
    unfold On3; rw [T.self, T.symm0 h.ac, T.symm0 h.bc]; norm_num
  have A : T.p x g = (1 - T.p x v') * (1 - T.p (T.lv v' x) (T.lv v' y)) := by
    rw [T.single xv gv']
    have := (go (T.lv v' x)).2 x3
    congr 1; linarith
  have B : T.p x g = T.p x q * T.p q g := by
    by_cases hgt : g = t
    · subst hgt; rw [xt, qt, mul_zero]
    · have e : T.lv t g = q := by
        refine eq_of_opp (T := T) (a := c) (b := u) (x := q) (q := y) (fun z => ?_) ?_ ?_
        · rw [← qo z, add_comm]
        · exact Tri.on_line (h.lv_on3 gon ont hgt) (T.lv_perp hgt)
        · exact T.perp_lv hgt yt (T.symm0 yg)
      rw [T.both xt hgt, e]
  have xq : T.p x q = 1 - T.p x y := by have := (qo x).2 hx; linarith
  -- the polar of `y`
  have v'y : v' ≠ y := yv.symm
  set w := T.lv y v' with hw
  have wy : T.p w y = 0 := T.lv_perp v'y
  have wg : T.p w g = 0 := T.perp_lv v'y (T.symm0 yg) (T.symm0 gv')
  have won : T.On3 c u t w := h.lv_on3 R.on3_v' yon v'y
  have t1 : T.Tri y g w := ⟨yg, T.symm0 wy, T.symm0 wg⟩
  have t2 : T.Tri y q t := ⟨q1, yt, qt⟩
  have s1 := h.change t1 yon gon won qon
  have s2 := h.change t2 yon qon ont won
  unfold On3 at s1 s2
  rw [T.symm0 q1, zero_add] at s1
  rw [wy, zero_add, sym w q] at s2
  have C : (1 - T.p y v') * T.p q g = T.p u v := by
    have k1 := T.single v'y (T.symm0 yt)
    have k2 := R.tv
    have k3 := R.symm.uv
    have k4 : T.p q g = T.p w t := by linarith
    rw [k4, sym y v', ← k1, sym v' t]
    rw [sym v t] at k3
    rw [sym u v]; linarith
  calc _ = (1 - T.p y v') * ((1 - T.p x v') * (1 - T.p (T.lv v' x) (T.lv v' y))) := by ring
    _ = (1 - T.p x y) * ((1 - T.p y v') * T.p q g) := by rw [← A, B, xq]; ring
    _ = _ := by rw [C]; ring

end Round

end ChainLaw.Table
