import Answers.Proofs.HilbertSpace
import Reconstruction.Further
import Reconstruction.Proofs.Exclusive
import Reconstruction.Proofs.SameStates
import Reconstruction.Proofs.Ties
import Shared.Space.TableSpace

/-!
# The numbers come out

A ranking with the two premises, in which an advantage adds up, is the order of the probabilities of a `World` with the two premises.
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped InnerProductSpace RightActions

namespace ChainLaw

/-- vectors of a complex Hilbert space, as vectors of a space over `ℂ` with numbers from the right -/
theorem Table.rays_of_vectors {X : Type u} {T : Table X} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ψ : X → H) (born : ∀ x y, ‖⟪ψ x, ψ y⟫_ℂ‖ ^ 2 = T.p x y) (dense : Dense {v : H | ∃ (x : X) (z : ℂ), v = z • ψ x}) : T.Rays ℂ := by
  have one : ∀ x, ‖ψ x‖ = 1 := fun x => by
    have h := born x x
    rw [T.self, inner_self_eq_norm_sq_to_K] at h
    have h2 : (‖ψ x‖ ^ 2) ^ 2 = 1 := by rw [← h]; simp
    have h3 := norm_nonneg (ψ x)
    have h4 : ‖ψ x‖ ^ 2 = 1 := by nlinarith [sq_nonneg (‖ψ x‖ ^ 2 - 1), sq_nonneg ‖ψ x‖]
    nlinarith
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let R : RightMul ℂ H :=
    { rt := LinearMap.mk₂ ℝ (fun (q : ℂ) (v : H) => q • v) (fun p q v => add_smul p q v) (fun c q v => smul_assoc c q v)
        (fun q v w => smul_add q v w) (fun c q v => smul_comm q c v)
      one := fun v => one_smul ℂ v
      mul := fun p q v => by show (p * q) • v = q • p • v; rw [mul_comm, mul_smul]
      norm := fun q v => by show ‖q • v‖ = _; rw [norm_smul, mul_comm] }
  refine ⟨H, inferInstance, inferInstance, inferInstance, R, ψ, ⟨one, fun x y => ⟨⟪ψ x, ψ y⟫_ℂ, fun k => ?_, born x y⟩, ?_⟩⟩
  · show ⟪k • ψ x, ψ y - ⟪ψ x, ψ y⟫_ℂ • ψ x⟫_ℝ = 0
    rw [real_inner_eq_re_inner ℂ, inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_self_eq_norm_sq_to_K,
      one x]
    simp [mul_comm]
  · exact dense

/-- two states that exclude no third one do not exist, if three states exclude one another -/
theorem Table.exists_third {X : Type*} {T : Table X} (sym : ∀ x y, T.p x y = T.p y x) (h : T.Three) {y s : X} (ne : y ≠ s) :
    ∃ w, T.p w y = 0 ∧ T.p w s = 0 := by
  obtain ⟨b, c, d, bc, bd, cd⟩ := h
  by_contra no
  push Not at no
  have ty : T.p (T.lv y s) y = 0 := T.lv_perp (Ne.symm ne)
  have hl : [y, T.lv y s].Pairwise (fun a b => T.p a b = 0) := by simp [T.symm0 ty]
  have full : ∀ w, T.sum w [y, T.lv y s] = 1 := fun w => (T.on_iff hl w).2 fun z hz => by
    have h1 := hz y (by simp)
    have h2 := hz (T.lv y s) (by simp)
    exact absurd (T.symm0 (by rw [T.no_eq (x := s) h1, T.symm0 h2, mul_zero])) (no z h1)
  have hm : [b, c, d].Pairwise (fun a b => T.p a b = 0) := by simp [bc, bd, cd]
  have f1 := full b; have f2 := full c; have f3 := full d
  have l1 := (T.rem y _ hm).1; have l2 := (T.rem (T.lv y s) _ hm).1
  simp only [Table.sum_cons, Table.sum_nil, add_zero] at f1 f2 f3 l1 l2
  rw [sym y b, sym y c, sym y d] at l1
  rw [sym _ b, sym _ c, sym _ d] at l2
  linarith

namespace Plausibility

open Reconstruction (OpenTrips)

variable {A : Type u} {R : Plausibility A} {ans : R.State → A}

/-- **From Premise (2) to the imaginary unit**, once there are numbers. -/
theorem Fit.unit_of {W : World A} (F : Fit R W) [R.Ranked] (H : R.Premise1 ans) (H2 : OpenTrips ans)
    (H1 : W.Premise1 (F.ask ans)) : ∃ (h : H1.table.Three) (c : W.State) (I : Module.End ℝ (h.Ch c)), I * I = -1 ∧
      (∀ x y, ⟪I x, I y⟫_ℝ = ⟪x, y⟫_ℝ) ∧ (∀ v, H1.table.p v c = 0 → I * (h.sys c).pr v = (h.sys c).pr v * I) ∧
      ∀ v, H1.table.p v c = 0 → ∀ ω ω', (h.sys c).pr v ω = ω → ω ≠ 0 → (h.sys c).pr v ω' = ω' → ω' ∈ Submodule.span ℝ {ω, I ω} := by
  obtain ⟨a, b, c, x, y, z, ⟨ab, ac, bc⟩, hx, hy, hz, ⟨s, t, h1, h2, ne⟩, ex⟩ := H.exclusive H2
  have e2 := F.trip_eq ans
  refine H1.exists_unit_of ((F.excludes_iff ans _ _).1 ab) ((F.excludes_iff ans _ _).1 ac) ((F.excludes_iff ans _ _).1 bc)
    ((F.between_iff ans _ _ _).1 hx) ((F.between_iff ans _ _ _).1 hy) ((F.between_iff ans _ _ _).1 hz)
    ⟨F.states s, F.states t, by rw [← e2]; exact (F.leads_iff _ _ _).1 h1, by rw [← e2]; exact (F.leads_iff _ _ _).1 h2,
      fun k => ne (F.states.injective k)⟩ fun r hr E => ?_
  obtain ⟨r, rfl⟩ := F.states.surjective r
  obtain ⟨-, -, -, p⟩ := E
  rw [← e2] at p
  rw [← e2, ← e2]
  exact (F.same_iff _ _ _).1 (ex r ((F.between_iff ans _ _ _).2 hr) ((F.possible _ _).2 p))

/-- A round trip of any length is empty, or it ends with the no to `b`. -/
theorem Fit.long_trip {W : World A} (F : Fit R W) [R.Ranked] (H : R.Premise1 ans) {a b : R.State} (ab : Excludes ans a b) {L : List A}
    (T : Reconstruction.LongTrip ans a b L) : L = [] ∨ World.Excursion (F.ask ans) (F.states a) (F.states b) L := by
  obtain ⟨⟨ys, hy, rfl⟩, l⟩ := T
  rcases List.eq_nil_or_concat ys with rfl | ⟨zs, t, rfl⟩
  · exact .inl rfl
  · refine .inr ⟨zs.map F.states, fun s hs => ?_, ?_, (F.possible _ _).1 l.1⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hs
      exact (F.between_iff ans _ _ _).1 (hy z (by simp [hz]))
    · have at_ : Excludes ans a t := H.certain_no_iff.1 (H.no_certain (v := zs.map fun y => R.no (ans y)) (by simpa using l))
      have tb : t = b := Excl.line_unique H.ex (H.between_iff.1 (hy t (by simp))) (H.excl.right_mem a b) (H.excl.left_mem a b)
        (H.symm at_) (H.symm ab)
      subst tb
      unfold World.noes
      simp [List.map_map, Function.comp_def, F.ask_states, F.no]

/-- **From Premise (2) to the complex space**, once there are numbers. -/
theorem Fit.complex_of {W : World A} (F : Fit R W) [R.Ranked] (H : R.Premise1 ans) (H2 : OpenTrips ans)
    (H1 : W.Premise1 (F.ask ans)) : W.IsComplex := by
  obtain ⟨h3, c, I, I1, I2, I3, I4⟩ := F.unit_of H H2 H1
  exact World.rep_of_unit H1 { I := I, sq := I1, iso := I2, comm := I3, line := I4 : h3.Unit c }

/-- **The numbers come out.** -/
theorem Premise1.exists_numbers [R.Ranked] (H : R.Premise1 ans) (H2 : OpenTrips ans) (ad : R.AddsUp) :
    ∃ (W : World A) (F : Fit R W), (∀ w v, R.ge w v ↔ W.P v ≤ W.P w) ∧ W.Premise1 (F.ask ans) ∧ W.IsComplex := by
  have three : ∃ a b c : R.State, Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c := by
    obtain ⟨a, b, c, -, -, -, h, -⟩ := H.exclusive H2; exact ⟨a, b, c, h⟩
  have two := H.two_of_three three
  obtain ⟨x₀, -⟩ := id two
  set o := ownOf R x₀.nil_possible with ho
  obtain ⟨T, zero, -, sym, ret, gt⟩ := H.exists_table o ad three
  let W := H.world zero o ad two gt
  have poss : ∀ w, R.Possible w ↔ 0 < W.P w := fun w => (H.run_pos (T := T) (x := o) zero).symm
  have none : ∀ {w}, ¬ R.Possible w → W.P w = 0 := fun h => H.run_zero (T := T) (x := o) zero h
  have least : ∀ {v}, ¬ R.Possible v → ∀ w, R.ge w v := fun h w => o.least h w
  have tie : ∀ w v, R.ge w v → R.ge v w → W.P w = W.P v := fun w v h1 h2 => by
    by_cases p : R.Possible w
    · have p' : R.Possible v := State.Possible.mono (x := o) p h2
      exact le_antisymm (not_lt.1 fun k => H.run_gt ad two gt p p' k h2) (not_lt.1 fun k => H.run_gt ad two gt p' p k h1)
    · have p' : ¬ R.Possible v := fun k => p (State.Possible.mono (x := o) k h1)
      rw [none p, none p']
  -- the ranking and the numbers have the same states
  have F : Fit R W :=
    { ranked := inferInstance
      no := rfl
      pos := poss
      same := fun w w' pw pw' => by
        have l := o.leads_after w pw
        have l' := o.leads_after w' pw'
        have e : ∀ {w} (pw : R.Possible w) (v : List A), W.P (w ++ v) / W.P w = run T (o.after w pw) v := fun {w} pw v => by
          show run T o (w ++ v) / run T o w = _
          have p0 : run T o w ≠ 0 := ((poss w).1 pw).ne'
          rw [H.run_append (o.leads_after w pw), mul_div_cancel_left₀ _ p0]
        constructor
        · intro h v
          have : o.after w pw = o.after w' pw' := State.ext' h
          rw [e pw, e pw', this]
        · intro h
          have h1 : run T (o.after w pw) [ans (o.after w pw)] = run T (o.after w' pw') [ans (o.after w pw)] := by
            rw [← e pw, ← e pw', h]
          rw [H.run_ans zero, H.run_ans zero, T.self] at h1
          have : o.after w' pw' = o.after w pw := T.eq_of_one h1.symm
          intro v v'
          have h2 : (o.after w pw).1 v v' ↔ (o.after w' pw').1 v v' := by rw [this]
          exact h2
      certain := fun w Q pw => by
        have l := o.leads_after w pw
        have e1 : R.ge (w ++ [Q]) w ↔ (o.after w pw).Certain Q := by
          show o.1 (w ++ [Q]) w ↔ (o.after w pw).1 [Q] []
          rw [l.2, List.append_nil]
        have e2 : W.P (w ++ [Q]) = W.P w * run T (o.after w pw) [Q] := H.run_append l [Q]
        rw [e1, e2]
        have p0 := ((poss w).1 pw).ne'
        constructor
        · intro c
          rw [run_one (H.leads_of_certain c), T.self, mul_one]
        · intro h
          have h1 : run T (o.after w pw) [Q] = 1 := mul_left_cancel₀ p0 (h.trans (mul_one _).symm)
          have pQ : (o.after w pw).Possible [Q] := by
            by_contra k; rw [run_none k] at h1; exact zero_ne_one h1
          have lQ := (o.after w pw).leads_after _ pQ
          rw [run_one lQ] at h1
          have := H.certain_after lQ
          rwa [← T.eq_of_one h1] at this }
  have H1' : W.Premise1 (F.ask ans) := F.one_of ans tie H
  refine ⟨W, F, fun w v => ?_, H1', F.complex_of H H2 H1'⟩
  -- the states are rays of a complex space
  obtain ⟨h3, c, I, u1, u2, u3, u4⟩ := F.unit_of H H2 H1'
  obtain ⟨Hs, i1, i2, i3, ψ, born, dense⟩ := Table.Three.Unit.exists_space (h := h3) (c := c)
    { I := I, sq := u1, iso := u2, comm := u3, line := u4 }
  have eqp : ∀ x y, H1'.table.p (F.states x) (F.states y) = T.p x y := by
    intro x y
    show (F.states x).prob [F.ask ans (F.states y)] = _
    rw [F.ask_states]
    obtain ⟨u, hu, h1, h2⟩ := F.rel x
    rw [h2]
    have l : Leads o u x := ⟨hu, h1⟩
    show run T o (u ++ [ans y]) / run T o u = _
    have p0 : run T o u ≠ 0 := ((poss u).1 hu).ne'
    rw [H.run_append l, H.run_ans zero, mul_div_cancel_left₀ _ p0]
  have rays : T.Rays ℂ := Table.rays_of_vectors (fun x => ψ (F.states x)) (fun x y => (born _ _).trans (eqp x y)) (by
    refine dense.mono ?_
    rintro _ ⟨s, z, rfl⟩
    exact ⟨F.states.symm s, z, by rw [Equiv.apply_symm_apply]⟩)
  obtain ⟨V, _, _, Hf, C, H₀, φ, M, wte⟩ := T.exists_space (perp := H.excl.perp) zero sym three o rays
  have N : Excl.Nearly (H.rank o) T :=
    { conn := H.exists_seq
      total := H.rank_total o
      r4 := H.rank_R4 o ad two
      zero := zero
      symm := sym
      ret := ret
      rev := fun {x y s} P xy xs xy' xs' ny ns h => by
        have L : ∀ {b : R.State}, x ≠ b → ¬ H.excl.perp x (T.lv b x) → H.excl.Leaves x b (T.lv b x) := fun {b} nb k => by
          refine ⟨(zero _ _).1 (T.lv_perp nb), k, fun z hz => ?_⟩
          have h1 := T.no_eq (x := x) ((zero z b).2 hz)
          have n : 1 - T.p x b ≠ 0 := by have := T.lt_one nb; linarith
          rw [show H.excl.perp (T.lv b x) z ↔ T.p (T.lv b x) z = 0 from (zero _ _).symm,
            show H.excl.perp x z ↔ T.p x z = 0 from (zero _ _).symm, h1, mul_eq_zero, or_iff_right n]
        exact H.rank_reverse o P ny ns (L ny xy') (L ns xs') xy xs h }
  have T3 : T.Three := by
    obtain ⟨a, b, c, ab, ac, bc⟩ := three
    exact ⟨a, b, c, (zero _ _).2 ab, (zero _ _).2 ac, (zero _ _).2 bc⟩
  have ord := N.order M wte (fun y s ne => by
    obtain ⟨w, h1, h2⟩ := Table.exists_third sym T3 ne
    exact ⟨w, (zero _ _).1 h1, (zero _ _).1 h2⟩) gt
  by_cases pw : R.Possible w
  · by_cases pv : R.Possible v
    · obtain ⟨S, hS, s1, s2⟩ := H.exists_states (T := T) ad two (o.leads_after w pw)
      obtain ⟨S', hS', t1, t2⟩ := H.exists_states (T := T) ad two (o.leads_after v pv)
      have := ord ⟨_, S⟩ ⟨_, S'⟩
      rw [show W.P v = S'.val T.p from hS'.symm, show W.P w = S.val T.p from hS.symm, ← this]
      exact ⟨fun h => o.trans s2 (o.trans h t1), fun h => o.trans s1 (o.trans h t2)⟩
    · rw [none pv]; exact iff_of_true (least pv w) (W.nonneg w)
  · rw [none pw]
    constructor
    · intro h
      rw [none fun k => pw (State.Possible.mono (x := o) k h)]
    · intro h
      exact least (fun k => absurd ((poss v).1 k) (not_lt.2 h)) w

end Plausibility

end ChainLaw
