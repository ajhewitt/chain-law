import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Answers.Proofs.Pairs
import Answers.Proofs.Partners
import Shared.Table.Model

/-!
# The law of a qubit: `Answers.qubit_law`

Only (1) is used.  The unit vectors are made directly from the changes: in a
state `x` the answer `Z` gives the vector `p(x, Z) (1, ν(xZ))` of `ℝ ⊕ N`, and the inner products of
these vectors are given by the probabilities.
-/

set_option autoImplicit false

open scoped InnerProductSpace

universe u

namespace ChainLaw

namespace Table

variable {X : Type*} (T : Table X)

/-- The probabilities of two states that exclude one another have the same sum on every such pair of
    their line. -/
theorem sum_line {a b c d : X} (hab : T.p a b = 0) (hcd : T.p c d = 0)
    (same : ∀ w, (T.p w a = 0 ∧ T.p w b = 0) ↔ (T.p w c = 0 ∧ T.p w d = 0)) (z : X) :
    T.p z a + T.p z b = T.p z c + T.p z d := by
  have le : ∀ {a b c d : X}, T.p a b = 0 → T.p c d = 0 →
      (∀ w, (T.p w a = 0 ∧ T.p w b = 0) ↔ (T.p w c = 0 ∧ T.p w d = 0)) →
      T.p z c + T.p z d ≤ T.p z a + T.p z b := by
    intro a b c d hab hcd same
    by_cases h : T.p z a + T.p z b = 1
    · have : T.p z c + T.p z d = 1 := by
        rw [T.line_iff hcd]
        rw [T.line_iff hab] at h
        intro w wc wd
        exact h w ((same w).2 ⟨wc, wd⟩).1 ((same w).2 ⟨wc, wd⟩).2
      rw [h, this]
    · obtain ⟨s, sa, sb, hs, hlt, -⟩ := T.line_rem hab h
      by_cases k : T.p z c + T.p z d = 1
      · have := (T.line_iff hcd z).1 k s ((same s).1 ⟨sa, sb⟩).1 ((same s).1 ⟨sa, sb⟩).2
        rw [T.symm0 this] at hs; linarith
      · obtain ⟨r, rc, rd, hr, hlt', hall⟩ := T.line_rem hcd k
        have := hall s ((same s).1 ⟨sa, sb⟩).1 ((same s).1 ⟨sa, sb⟩).2
        rw [hs] at this
        have := T.le_one r s
        nlinarith
  exact le_antisymm (le hcd hab fun w => (same w).symm) (le hab hcd same)

end Table

namespace World

variable {A : Type u} {W : World A} {ans : W.State → A}

namespace Premise1

variable (H : W.Premise1 ans)
include H

/-- What an answer adds to the state that it leaves, on a line through the state `x` in which it is
    put. -/
theorem over {x u y : W.State} (ux : H.table.p u x = 0) (hy : H.table.p y x + H.table.p y u = 1)
    {Q : A} (hQ : 0 < x.prob [Q]) :
    y.prob [Q] - y.prob [ans (x.run [Q] hQ)] =
      y.prob [ans u] * (u.prob [Q] - u.prob [ans (x.run [Q] hQ)]) := by
  set w := x.run [Q] hQ with hw
  have cw : w.prob [Q] = 1 := run_certain x hQ
  have ord : W.NoOrder Q (ans w) := H.noOrder_of_certain fun z hz => by
    rw [(H.certain w z).1 hz]; exact cw
  -- the probability of `Q` beside `w`
  have g : ∀ y : W.State, y ≠ w →
      y.prob [Q] - y.prob [ans w] = (1 - y.prob [ans w]) * (H.table.lv w y).prob [Q] := by
    intro y hne
    have e1 := y.prob_split [Q] (ans w)
    have e2 := states_of_P (fun u => ord Q (ans w) (Or.inl rfl) (Or.inl rfl) u []) y
    have e3 := states_of_P (fun u => ord Q (W.no (ans w)) (Or.inl rfl) (Or.inr rfl) u []) y
    have e4 : y.prob [ans w, Q] = y.prob [ans w] := by
      rcases (y.prob_nonneg [ans w]).lt_or_eq with p | p
      · have : y.run [ans w] p = w := (H.certain _ _).1 (run_certain y p)
        rw [y.prob_cons _ _ p, this, cw, mul_one]
      · rw [y.prob_cons_zero _ _ p.symm, ← p]
    have e5 : y.prob [W.no (ans w), Q] = (1 - y.prob [ans w]) * (H.table.lv w y).prob [Q] := by
      have p := H.no_pos hne
      have l : H.table.lv w y = y.run _ p := by
        show leave ans w y = _
        unfold leave; rw [dif_pos p]
      rw [y.prob_cons _ _ p, l]
      have := y.prob_one (ans w)
      congr 1; linarith
    have e1' : y.prob [Q, ans w] + y.prob [Q, W.no (ans w)] = y.prob [Q] := e1
    rw [e2, e3, e4, e5] at e1'
    linarith
  have gw : w.prob [Q] - w.prob [ans w] = 0 := by rw [cw, H.self]; ring
  -- (A) every state of `Q` beside `w` is below, (B) and some state is there
  have below : ∀ y z : W.State, z.prob [Q] = 1 → H.table.p z w = 0 →
      H.table.p y z ≤ y.prob [Q] - y.prob [ans w] := by
    intro y z hz zw
    by_cases hne : y = w
    · rw [hne, gw, H.table.symm0 zw]
    · rw [g y hne, H.table.single hne zw]
      refine mul_le_mul_of_nonneg_left ?_ (by have := H.table.le_one y w; linarith)
      rcases ((H.table.lv w y).prob_nonneg [Q]).lt_or_eq with p | p
      · show (H.table.lv w y).prob [ans z] ≤ _
        rw [H.prob_of_certain hz _ p]
        have := ((H.table.lv w y).run [Q] p).prob_le_one [ans z]
        nlinarith
      · show (H.table.lv w y).prob [ans z] ≤ _
        rw [H.prob_of_certain_zero hz _ p.symm, ← p]
  have there : ∀ y : W.State, y.prob [Q] - y.prob [ans w] = 0 ∨
      ∃ z : W.State, z.prob [Q] = 1 ∧ H.table.p z w = 0 ∧
        y.prob [Q] - y.prob [ans w] = H.table.p y z := by
    intro y
    by_cases hne : y = w
    · rw [hne]; exact Or.inl gw
    rw [g y hne]
    rcases ((H.table.lv w y).prob_nonneg [Q]).lt_or_eq with p | p
    · right
      refine ⟨(H.table.lv w y).run [Q] p, run_certain _ p, ?_, ?_⟩
      · have e := H.prob_of_certain cw _ p
        have : (H.table.lv w y).prob [ans w] = 0 := H.table.lv_perp hne
        rw [this] at e
        exact (mul_eq_zero.1 e.symm).resolve_left p.ne'
      · have zw : H.table.p ((H.table.lv w y).run [Q] p) w = 0 := by
          have e := H.prob_of_certain cw _ p
          have : (H.table.lv w y).prob [ans w] = 0 := H.table.lv_perp hne
          rw [this] at e
          exact (mul_eq_zero.1 e.symm).resolve_left p.ne'
        rw [H.table.single hne zw]
        show _ = _ * (H.table.lv w y).prob [ans _]
        rw [H.prob_run]; rfl
    · left; rw [← p, mul_zero]
  have nonneg : ∀ y : W.State, 0 ≤ y.prob [Q] - y.prob [ans w] := by
    intro y
    rcases there y with h | ⟨z, -, -, h⟩
    · rw [h]
    · rw [h]; exact H.table.nonneg _ _
  -- the states of `Q` beside `w` exclude `x`
  have beside : ∀ z : W.State, z.prob [Q] = 1 → H.table.p z w = 0 → H.table.p z x = 0 := by
    intro z hz zw
    apply H.table.symm0
    show x.prob [ans z] = 0
    rw [H.prob_of_certain hz x hQ, ← hw]
    have : w.prob [ans z] = 0 := H.table.symm0 zw
    rw [this, mul_zero]
  have pu : 0 ≤ y.prob [ans u] := y.prob_nonneg _
  apply le_antisymm
  · rcases there y with h | ⟨z, hz, zw, h⟩
    · rw [h]; exact mul_nonneg pu (nonneg u)
    · rw [h, H.table.on_mul ux hy (beside z hz zw)]
      exact mul_le_mul_of_nonneg_left (below u z hz zw) pu
  · rcases there u with h | ⟨z, hz, zw, h⟩
    · rw [h, mul_zero]; exact nonneg y
    · rw [h]
      have := H.table.on_mul ux hy (beside z hz zw)
      show H.table.p y u * H.table.p u z ≤ _
      rw [← this]
      exact below y z hz zw

/-- The product of the vectors of two answers, in terms of probabilities.  `a = p(x, Z)` and
    `b = p(x, Q)`. -/
theorem product (h3 : W.ThreeStates ans) {x : W.State} {Z Q : A} (hZ : 0 < x.prob [Z])
    (hZ' : 0 < x.prob [W.no Z]) (hQ : 0 < x.prob [Q]) :
    2 * (x.prob [Z] * x.prob [Q] *
      (1 + (show H.table.Three from h3).pair ((show H.table.Three from h3).nu x (x.run [Z] hZ))
        ((show H.table.Three from h3).nu x (x.run [Q] hQ)))) =
      x.prob [Q] + x.prob [Z] * (x.run [Z] hZ).prob [Q] -
        x.prob [W.no Z] * (x.run [W.no Z] hZ').prob [Q] := by
  have h : H.table.Three := h3
  set T := H.table with hT
  set t := x.run [Z] hZ with ht
  set t' := x.run [W.no Z] hZ' with ht'
  set w := x.run [Q] hQ with hw
  have a1 : x.prob [Z] + x.prob [W.no Z] = 1 := x.prob_one Z
  have ct : t.prob [Z] = 1 := run_certain x hZ
  have ct' : t'.prob [W.no Z] = 1 := run_certain x hZ'
  have tt' : T.p t t' = 0 := T.symm0 ((H.no_certain_iff t' Z).1 ct' t ct)
  have xt : T.p x t = x.prob [Z] := H.prob_run x hZ
  have xt' : T.p x t' = x.prob [W.no Z] := H.prob_run x hZ'
  have xw : T.p x w = x.prob [Q] := H.prob_run x hQ
  have xon : T.p x t + T.p x t' = 1 := by rw [xt, xt']; exact a1
  obtain ⟨u, xu, same, on⟩ := T.opp tt' xon
  have ux := T.symm0 xu
  have tx : T.p t x = x.prob [Z] := by rw [h.sym, xt]
  have t'x : T.p t' x = x.prob [W.no Z] := by rw [h.sym, xt']
  have ton : T.p t x + T.p t u = 1 := (on t).2 (by rw [T.self, tt', add_zero])
  have t'on : T.p t' x + T.p t' u = 1 := (on t').2 (by rw [T.self, T.symm0 tt', zero_add])
  have tne : t ≠ x := by
    intro k; rw [k, T.self] at tx; linarith
  have tl : T.lv x t = u := T.lv_line ux ton tne
  -- (3) the two decompositions
  have o1 : t.prob [Q] - T.p t w = T.p t u * (u.prob [Q] - T.p u w) := H.over ux ton hQ
  have o2 : t'.prob [Q] - T.p t' w = T.p t' u * (u.prob [Q] - T.p u w) := H.over ux t'on hQ
  have s := T.sum_line tt' xu same w
  have wx : T.p w x = x.prob [Q] := by rw [h.sym, xw]
  have wt : T.p w t = T.p t w := h.sym _ _
  have wt' : T.p w t' = T.p t' w := h.sym _ _
  have wu : T.p w u = T.p u w := h.sym _ _
  -- what the no to `x` leaves of `w`
  have r1 : T.p u w = (1 - x.prob [Q]) * T.p u (T.lv x w) := by
    have := T.no_eq (b := x) (x := w) (y := u) ux
    rw [wx] at this
    rw [← wu, this, h.sym]
  have ne1 : T.p t x ≠ 0 := by rw [tx]; exact hZ.ne'
  have ne2 : T.p w x ≠ 0 := by rw [wx]; exact hQ.ne'
  have pr := h.pair_nu_nu ne1 ne2
  rw [tl, tx, wx] at pr
  have na := hZ.ne'
  have nb := hQ.ne'
  have pr' : 2 * (x.prob [Z] * x.prob [Q] * (1 + h.pair (h.nu x t) (h.nu x w))) =
      x.prob [Z] * x.prob [Q] + T.p t w -
        (1 - x.prob [Z]) * ((1 - x.prob [Q]) * T.p u (T.lv x w)) := by
    have : 2 * (x.prob [Z] * x.prob [Q] * (1 + h.pair (h.nu x t) (h.nu x w))) =
        x.prob [Z] * x.prob [Q] * (2 + 2 * h.pair (h.nu x t) (h.nu x w)) := by ring
    rw [this, pr]; field_simp; ring
  show 2 * (x.prob [Z] * x.prob [Q] * (1 + h.pair (h.nu x t) (h.nu x w))) = _
  rw [pr', ← r1]
  have e1 : x.prob [W.no Z] = 1 - x.prob [Z] := by linarith
  have tu : T.p t u = 1 - x.prob [Z] := by linarith
  have t'u : T.p t' u = x.prob [Z] := by linarith
  rw [tu] at o1
  rw [t'u] at o2
  rw [wt, wt', wx, wu] at s
  rw [e1]
  linear_combination (-x.prob [Z]) * o1 + (1 - x.prob [Z]) * o2 + (1 - x.prob [Z]) * s

/-- In a qubit the probabilities are symmetric, and an answer to it and back leaves the state. -/
theorem qubit_symm (h3 : W.ThreeStates ans) {S : Set A} {q : A → A → ℝ} (hS : W.Qubit S q)
    {Y Z : A} (hY : Y ∈ S) (hZ : Z ∈ S) : q Y Z = q Z Y := by
  have h : H.table.Three := h3
  have le : ∀ {Y Z : A}, Y ∈ S → Z ∈ S → q Y Z ≤ q Z Y := by
    intro Y Z hY hZ
    obtain ⟨x₀, h0, -⟩ := hS.openIn Y hY
    set x := x₀.run [Y] h0
    have cx : x.prob [Y] = 1 := run_certain x₀ h0
    rw [← hS.prob Y hY Z hZ x cx]
    rcases (x.prob_nonneg [Z]).lt_or_eq with p | p
    · set y := x.run [Z] p
      have cy : y.prob [Z] = 1 := run_certain x p
      have e1 : H.table.p x y = x.prob [Z] := H.prob_run x p
      rw [← hS.prob Z hZ Y hY y cy, ← e1, h.sym]
      show y.prob [ans x] ≤ _
      rcases (y.prob_nonneg [Y]).lt_or_eq with p' | p'
      · rw [H.prob_of_certain cx y p']
        have := (y.run [Y] p').prob_le_one [ans x]
        nlinarith
      · rw [H.prob_of_certain_zero cx y p'.symm, ← p']
    · rw [← p]
      obtain ⟨y₀, h0, -⟩ := hS.openIn Z hZ
      rw [← hS.prob Z hZ Y hY _ (run_certain y₀ h0)]
      exact State.prob_nonneg _ _
  exact le_antisymm (le hY hZ) (le hZ hY)

/-- **`Answers.qubit_law` (a)**, from (1) alone. -/
theorem qubit_rule (h3 : W.ThreeStates ans) {S : Set A} {q : A → A → ℝ} (hS : W.Qubit S q) :
    W.Rule S q := by
  classical
  have h : H.table.Three := h3
  have sym := fun {Y Z : A} => H.qubit_symm h3 hS (Y := Y) (Z := Z)
  have qno : ∀ {Y Z : A}, Y ∈ S → Z ∈ S → q Y (W.no Z) = 1 - q Y Z := by
    intro Y Z hY hZ
    obtain ⟨x₀, h0, -⟩ := hS.openIn Y hY
    have cx := run_certain x₀ h0
    rw [← hS.prob Y hY Z hZ _ cx, ← hS.prob Y hY _ (hS.closed Z hZ) _ cx]
    have := (x₀.run [Y] h0).prob_one Z; linarith
  have qno' : ∀ {Y Z : A}, Y ∈ S → Z ∈ S → q (W.no Y) Z = 1 - q Y Z := by
    intro Y Z hY hZ
    rw [sym (hS.closed Y hY) hZ, qno hZ hY, sym hZ hY]
  have qself : ∀ {Y : A}, Y ∈ S → q Y Y = 1 := by
    intro Y hY
    obtain ⟨x₀, h0, -⟩ := hS.openIn Y hY
    have cx := run_certain x₀ h0
    rw [← hS.prob Y hY Y hY _ cx, cx]
  -- any state will do
  let x := own W
  let V := WithLp 2 (ℝ × h.Ch x)
  let one : V := WithLp.toLp 2 (1, 0)
  let v : A → V := fun Z => if hZ : 0 < x.prob [Z] then
    (x.prob [Z]) • WithLp.toLp 2 ((1 : ℝ), h.ch x (x.run [Z] hZ)) else 0
  have oneone : ⟪one, one⟫_ℝ = 1 := by
    simp only [one]
    rw [WithLp.prod_inner_apply]
    show ⟪(1 : ℝ), 1⟫_ℝ + ⟪(0 : h.Ch x), 0⟫_ℝ = 1
    rw [inner_zero_left]; simp
  have onev : ∀ Z, ⟪one, v Z⟫_ℝ = x.prob [Z] := by
    intro Z
    simp only [v]
    split_ifs with hZ
    · simp only [one]
      rw [inner_smul_right, WithLp.prod_inner_apply]
      show x.prob [Z] * (⟪(1 : ℝ), 1⟫_ℝ + ⟪(0 : h.Ch x), h.ch x _⟫_ℝ) = _
      rw [inner_zero_left]; simp
    · rw [inner_zero_right]; exact le_antisymm (x.prob_nonneg _) (not_lt.1 hZ)
  have vv : ∀ Z ∈ S, ∀ Q ∈ S, 2 * ⟪v Z, v Q⟫_ℝ = x.prob [Z] + x.prob [Q] + q Z Q - 1 := by
    intro Z sZ Q sQ
    have zero : ∀ {Z Q : A}, Z ∈ S → Q ∈ S → ¬ 0 < x.prob [Z] →
        x.prob [Z] + x.prob [Q] + q Z Q - 1 = 0 := by
      intro Z Q sZ sQ hZ
      have z : x.prob [Z] = 0 := le_antisymm (not_lt.1 hZ) (x.prob_nonneg _)
      have := hS.prob _ (hS.closed Z sZ) Q sQ x ((x.iff_no Z).2 z)
      rw [qno' sZ sQ] at this
      rw [z, this]; ring
    by_cases hZ : 0 < x.prob [Z]
    swap
    · rw [zero sZ sQ hZ]; simp only [v]; rw [dif_neg hZ, inner_zero_left, mul_zero]
    by_cases hQ : 0 < x.prob [Q]
    swap
    · have := zero sQ sZ hQ
      rw [sym sQ sZ] at this
      simp only [v]; rw [dif_neg hQ, inner_zero_right]; linarith
    have e1 : ⟪v Z, v Q⟫_ℝ = x.prob [Z] * x.prob [Q] *
        (1 + h.pair (h.nu x (x.run [Z] hZ)) (h.nu x (x.run [Q] hQ))) := by
      simp only [v]
      rw [dif_pos hZ, dif_pos hQ, inner_smul_left, inner_smul_right, WithLp.prod_inner_apply]
      show x.prob [Z] * (x.prob [Q] * (⟪(1 : ℝ), 1⟫_ℝ +
        ⟪h.ch x (x.run [Z] hZ), h.ch x (x.run [Q] hQ)⟫_ℝ)) = _
      rw [Table.Three.inner_eq, h.ch_val, h.ch_val]
      simp; ring
    rw [e1]
    by_cases hZ' : 0 < x.prob [W.no Z]
    · have p := H.product h3 hZ hZ' hQ
      have c1 := hS.prob Z sZ Q sQ _ (run_certain x hZ)
      have c2 := hS.prob _ (hS.closed Z sZ) Q sQ _ (run_certain x hZ')
      rw [qno' sZ sQ] at c2
      rw [c1, c2] at p
      have := x.prob_one Z
      have e2 : x.prob [W.no Z] = 1 - x.prob [Z] := by linarith
      rw [e2] at p
      refine p.trans ?_
      ring
    · have z : x.prob [W.no Z] = 0 := le_antisymm (not_lt.1 hZ') (x.prob_nonneg _)
      have one' := (x.no_iff Z).1 z
      have : x.run [Z] hZ = x := H.run_of_certain x one'
      have := hS.prob Z sZ Q sQ x one'
      rw [‹x.run [Z] hZ = x›, h.nu_self, map_zero, LinearMap.zero_apply, one', this]; ring
  let n : A → V := fun Z => (2 : ℝ) • v Z - one
  have nn : ∀ Z ∈ S, ∀ Q ∈ S, ⟪n Z, n Q⟫_ℝ = 2 * q Z Q - 1 := by
    intro Z sZ Q sQ
    have e := vv Z sZ Q sQ
    simp only [n]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, oneone, onev, real_inner_comm one (v Z), onev]
    simp only [conj_trivial]
    linarith
  have n1 : ∀ Z ∈ S, ‖n Z‖ = 1 := by
    intro Z sZ
    have : ‖n Z‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, nn Z sZ Z sZ, qself sZ]; ring
    have h0 := norm_nonneg (n Z)
    nlinarith
  have n2 : ∀ Z ∈ S, n (W.no Z) = - n Z := by
    intro Z sZ
    have sZ' := hS.closed Z sZ
    rw [← sub_eq_zero, sub_neg_eq_add, ← norm_eq_zero, ← sq_eq_zero_iff, norm_add_sq_real, n1 Z sZ,
      n1 _ sZ', nn _ sZ' Z sZ, qno' sZ sZ, qself sZ]
    ring
  refine ⟨UniformSpace.Completion V, inferInstance, inferInstance, inferInstance,
    fun Z => (n Z : UniformSpace.Completion V), fun Y hY => ⟨?_, ?_⟩, fun Y hY Z hZ => ?_⟩
  · rw [UniformSpace.Completion.norm_coe]; exact n1 Y hY
  · show ((n (W.no Y) : V) : UniformSpace.Completion V) = -(n Y : UniformSpace.Completion V)
    rw [n2 Y hY]; exact UniformSpace.Completion.coe_neg _
  · have e1 : ⟪(n Y : UniformSpace.Completion V), (n Z : UniformSpace.Completion V)⟫_ℝ =
        2 * q Y Z - 1 := by rw [UniformSpace.Completion.inner_coe]; exact nn Y hY Z hZ
    refine ⟨by rw [e1]; ring, ?_⟩
    rw [Real.cos_sq, mul_div_cancel₀ _ (two_ne_zero), InnerProductGeometry.cos_angle, e1,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe, n1 Y hY, n1 Z hZ]
    ring

/-- Different questions of a qubit have an order. -/
theorem qubit_order (h3 : W.ThreeStates ans) {S : Set A} {q : A → A → ℝ} (hS : W.Qubit S q)
    {Y Z : A} (hY : Y ∈ S) (hZ : Z ∈ S) (hne : ¬ W.SameQuestion Y Z) : ¬ W.NoOrder Y Z := by
  intro ho
  apply hne
  obtain ⟨x₀, h0, -⟩ := hS.openIn Y hY
  have cx := run_certain x₀ h0
  -- if `q Y Z = 1`, the two answers are certain in the same states
  have use : ∀ {Y Z : A}, Y ∈ S → Z ∈ S → q Y Z = 1 → W.Same Y Z := by
    intro Y Z hY hZ e
    refine H.same_of_certain fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rw [hS.prob Y hY Z hZ z hz, e]
    · rw [hS.prob Z hZ Y hY z hz, ← H.qubit_symm h3 hS hY hZ, e]
  have qno : ∀ {Y Z : A}, Y ∈ S → Z ∈ S → q Y (W.no Z) = 1 - q Y Z := by
    intro Y Z hY hZ
    obtain ⟨x₀, h0, -⟩ := hS.openIn Y hY
    have cx := run_certain x₀ h0
    rw [← hS.prob Y hY Z hZ _ cx, ← hS.prob Y hY _ (hS.closed Z hZ) _ cx]
    have := (x₀.run [Y] h0).prob_one Z; linarith
  have qno' : ∀ {Y Z : A}, Y ∈ S → Z ∈ S → q (W.no Y) Z = 1 - q Y Z := by
    intro Y Z hY hZ
    rw [H.qubit_symm h3 hS (hS.closed Y hY) hZ, qno hZ hY, H.qubit_symm h3 hS hZ hY]
  rcases ((x₀.run [Y] h0).prob_nonneg [Z]).lt_or_eq with p | p
  · -- `Z` is possible, and leaves `Y` certain
    have k := ((H.noOrder_iff_unspoilt Y Z).1 ho Y Z (Or.inl rfl) (Or.inl rfl) (x₀.run [Y] h0)).1
    have c1 : (((x₀.run [Y] h0)).run [Z] p).prob [Y] = 1 := by
      rw [← State.no_iff]
      rw [State.prob_cons _ Y _ (by rw [cx]; exact one_pos), H.run_of_certain _ cx, cx, one_mul,
        State.prob_cons _ Z _ p] at k
      exact (mul_eq_zero.1 k).resolve_left p.ne'
    have e : q Y Z = 1 := by
      rw [← hS.prob Y hY Z hZ _ c1]; exact run_certain _ p
    refine Or.inl ⟨use hY hZ e, use (hS.closed Y hY) (hS.closed Z hZ) ?_⟩
    rw [qno' hY (hS.closed Z hZ), qno hY hZ, e]; ring
  · have e : q Y Z = 0 := by rw [← hS.prob Y hY Z hZ _ cx, ← p]
    refine Or.inr ⟨use hY (hS.closed Z hZ) ?_, use (hS.closed Y hY) hZ ?_⟩
    · rw [qno hY hZ, e]; ring
    · rw [qno' hY hZ, e]; ring

/-- **`Answers.qubit_law`.** -/
theorem qubit_has_law {S : Set A} {q : A → A → ℝ} (hS : W.Qubit S q) :
    (W.NothingAlone → W.Rule S q) ∧
    (∀ B, (∃ x : W.State, OpenIn x B) → (∀ Y ∈ S, W.NoOrder B Y) →
      W.Rule S q ∧ ∀ Y ∈ S, W.Partner Y B) ∧
    (¬ W.NothingAlone → ∀ y : W.State, ∃ z : W.State, (∀ x, Excludes ans y x ↔ x = z) ∧
        ∀ x : W.State, x.prob [ans y] + x.prob [ans z] = 1) := by
  have tfae := H.nothing_alone_tfae.1
  have e24 : W.NothingAlone ↔ W.ThreeStates ans := tfae.out 1 3
  have e14 : W.TwoFree ↔ W.ThreeStates ans := tfae.out 0 3
  refine ⟨fun h => H.qubit_rule (e24.1 h) hS, fun B hB ho => ?_, fun h => ?_⟩
  · -- it differs from some question of the qubit, so there are three states
    obtain ⟨Y, hY, Z, hZ, hne⟩ := hS.two
    have sameNo : ∀ {Q R : A}, W.SameQuestion Q R → W.SameQuestion R Q := by
      rintro Q R (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl ⟨fun u v => (h1 u v).symm, fun u v => (h2 u v).symm⟩
      · exact Or.inr ⟨fun u v => (h2 u v).symm, fun u v => (h1 u v).symm⟩
    -- a question that is the same as `B` has no order with the others either
    have move : ∀ {Y Z : A}, Z ∈ S → W.SameQuestion B Y → W.NoOrder Y Z := by
      intro Y Z hZ hs B₁ B₂ h1 h2 u v
      obtain ⟨C, hC, hsame⟩ : ∃ C, (C = B ∨ C = W.no B) ∧ W.Same C B₁ := by
        rcases hs with ⟨s1, s2⟩ | ⟨s1, s2⟩ <;> rcases h1 with rfl | rfl
        · exact ⟨B, Or.inl rfl, s1⟩
        · exact ⟨_, Or.inr rfl, s2⟩
        · exact ⟨_, Or.inr rfl, s2⟩
        · exact ⟨B, Or.inl rfl, s1⟩
      have a := hsame u (B₂ :: v)
      have b := hsame (u ++ [B₂]) v
      simp only [List.append_assoc, List.singleton_append] at b
      rw [← a, ← b]
      exact ho Z hZ C B₂ hC h2 u v
    have three : W.ThreeStates ans := by
      by_cases k : W.SameQuestion B Y
      · exact e14.1 ⟨Y, Z, hne, hS.openIn Y hY, hS.openIn Z hZ, move hZ k⟩
      · exact e14.1 ⟨B, Y, k, hB, hS.openIn Y hY, ho Y hY⟩
    refine ⟨H.qubit_rule three hS, fun T hT => ?_⟩
    refine H.partners three (fun k => ?_) (hS.openIn T hT) hB
      (fun B₁ B₂ h1 h2 u v => (ho T hT B₂ B₁ h2 h1 u v).symm)
    -- some question of the qubit differs from `T`, and has an order with it
    obtain ⟨U, hU, hTU⟩ : ∃ U ∈ S, ¬ W.SameQuestion T U := by
      by_contra no
      push Not at no
      apply hne
      have s1 := no Y hY
      have s2 := no Z hZ
      rcases s1 with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases s2 with ⟨c, d⟩ | ⟨c, d⟩
      · exact Or.inl ⟨fun u v => (a u v).symm.trans (c u v), fun u v => (b u v).symm.trans (d u v)⟩
      · exact Or.inr ⟨fun u v => (a u v).symm.trans (c u v), fun u v => (b u v).symm.trans (d u v)⟩
      · exact Or.inr ⟨fun u v => (b u v).symm.trans (d u v), fun u v => (a u v).symm.trans (c u v)⟩
      · exact Or.inl ⟨fun u v => (b u v).symm.trans (d u v), fun u v => (a u v).symm.trans (c u v)⟩
    exact H.qubit_order three hS hT hU hTU (move hU (sameNo k))
  · have h3 : ¬ W.ThreeStates ans := fun k => h (e24.2 k)
    refine (H.pairs h3).resolve_left fun all => ?_
    obtain ⟨Y, hY, -⟩ := hS.two
    obtain ⟨x, h1, h2⟩ := hS.openIn Y hY
    have a := run_certain x h1
    have b := run_certain x h2
    rw [all (x.run [Y] h1)] at a
    rw [all (x.run [W.no Y] h2)] at b
    have := (own W).prob_one Y
    rw [a, b] at this; norm_num at this

end Premise1

end World

end ChainLaw
