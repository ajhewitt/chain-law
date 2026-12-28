import Answers.Proofs.Apply
import Answers.Proofs.ImaginaryUnit
import Answers.Words.Cases
import Shared.Table.Hilbert

/-!
# From the premises to the space

One half of `Answers.hilbert_space`: under (1) and (2) every answer is a
projection of the complex Hilbert space, and the probabilities are given by the Born rule.
-/

set_option autoImplicit false

open scoped InnerProductSpace

universe u

namespace ChainLaw.World

variable {A : Type u} {W : World A} {ans : W.State → A}
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The states are unit vectors of a Hilbert space with the right transition probabilities. -/
structure Vectors (W : World A) (ans : W.State → A) (ψ : W.State → H) : Prop where
  born : ∀ x y : W.State, ‖⟪ψ x, ψ y⟫_ℂ‖ ^ 2 = x.prob [ans y]
  dense : Dense {v : H | ∃ (x : W.State) (z : ℂ), v = z • ψ x}

/-- The closed space spanned by the states in which `Q` is certain. -/
def range (ψ : W.State → H) (Q : A) : Submodule ℂ H :=
  (Submodule.span ℂ (ψ '' {x | x.prob [Q] = 1})).topologicalClosure

instance (ψ : W.State → H) (Q : A) : CompleteSpace (range ψ Q) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The projection of an answer. -/
noncomputable def op (ψ : W.State → H) (Q : A) : H →L[ℂ] H := (range ψ Q).starProjection

/-- A unit vector with all its length in two orthogonal directions. -/
theorem two_parts {x u w : H} (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) (o : ⟪u, w⟫_ℂ = 0)
    (h : ‖⟪x, u⟫_ℂ‖ ^ 2 + ‖⟪x, w⟫_ℂ‖ ^ 2 = 1) : x = ⟪u, x⟫_ℂ • u + ⟪w, x⟫_ℂ • w := by
  rw [← sub_eq_zero]
  have o' : ⟪w, u⟫_ℂ = 0 := by rw [← inner_conj_symm, o, map_zero]
  have uu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have ww : ⟪w, w⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw]; simp
  have xx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; simp
  have a1 : ⟪x, u⟫_ℂ * ⟪u, x⟫_ℂ = ((‖⟪x, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm u x, RCLike.mul_conj]; norm_cast
  have a2 : ⟪x, w⟫_ℂ * ⟪w, x⟫_ℂ = ((‖⟪x, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm w x, RCLike.mul_conj]; norm_cast
  have key : ⟪x - (⟪u, x⟫_ℂ • u + ⟪w, x⟫_ℂ • w), x - (⟪u, x⟫_ℂ • u + ⟪w, x⟫_ℂ • w)⟫_ℂ =
      1 - ⟪x, u⟫_ℂ * ⟪u, x⟫_ℂ - ⟪x, w⟫_ℂ * ⟪w, x⟫_ℂ := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_conj_symm, uu, ww, xx, o, o']
    ring
  have h2 : (1 : ℂ) - ((‖⟪x, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) - ((‖⟪x, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [sub_sub, ← Complex.ofReal_add, h]; simp
  rw [a1, a2, h2] at key
  exact inner_self_eq_zero.1 key

namespace Vectors

variable {ψ : W.State → H} (V : Vectors W ans ψ) (H1 : W.Premise1 ans)
include V

omit [CompleteSpace H] in
include H1 in
theorem norm_one (x : W.State) : ‖ψ x‖ = 1 := by
  have h := V.born x x
  rw [H1.self, inner_self_eq_norm_sq_to_K] at h
  have h2 : (‖ψ x‖ ^ 2) ^ 2 = 1 := by
    rw [← h]; simp
  have h3 := norm_nonneg (ψ x)
  have h4 : ‖ψ x‖ ^ 2 = 1 := by nlinarith [sq_nonneg (‖ψ x‖ ^ 2 - 1), sq_nonneg ‖ψ x‖]
  nlinarith

omit V [CompleteSpace H] in
theorem mem_range {x : W.State} {Q : A} (hx : x.prob [Q] = 1) : ψ x ∈ range ψ Q :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, hx, rfl⟩)

include H1 in
omit [CompleteSpace H] in
/-- A state in which the no to `Q` is certain is orthogonal to the range of `Q`. -/
theorem perp_range {x : W.State} {Q : A} (hx : x.prob [Q] = 0) : ψ x ∈ (range ψ Q)ᗮ := by
  unfold range
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  intro v hv
  refine Submodule.span_induction (p := fun v _ => ⟪v, ψ x⟫_ℂ = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨y, hy, rfl⟩
    have h1 := V.born x y
    rw [H1.prob_of_certain_zero hy x hx] at h1
    have h2 : ⟪ψ x, ψ y⟫_ℂ = 0 := by
      rw [← norm_eq_zero]; exact pow_eq_zero_iff (two_ne_zero) |>.1 h1
    rw [← inner_conj_symm, h2, map_zero]
  · exact inner_zero_left _
  · intro a b _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
  · intro a b _ h1; rw [inner_smul_left, h1, mul_zero]

include H1 in
theorem op_zero {x : W.State} {Q : A} (hx : x.prob [Q] = 0) : op ψ Q (ψ x) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).2 (V.perp_range H1 hx)

include H1 in
/-- The answer `Q` leaves the ray of the state `xQ`. -/
theorem op_pos {x : W.State} {Q : A} (hx : 0 < x.prob [Q]) :
    op ψ Q (ψ x) = ⟪ψ (x.run [Q] hx), ψ x⟫_ℂ • ψ (x.run [Q] hx) := by
  have hq := x.prob_one Q
  have cQ := Premise1.run_certain x hx
  by_cases h1 : x.prob [Q] = 1
  · have e : x.run [Q] hx = x := H1.run_of_certain x h1
    rw [e, inner_self_eq_norm_sq_to_K, V.norm_one H1]
    have : op ψ Q (ψ x) = ψ x := Submodule.starProjection_eq_self_iff.2 (mem_range h1)
    rw [this]; simp
  · have hx' : 0 < x.prob [W.no Q] := by
      have := lt_of_le_of_ne (x.prob_le_one [Q]) h1; linarith
    have cN := Premise1.run_certain x hx'
    set u := x.run [Q] hx with hu
    set w := x.run [W.no Q] hx' with hw
    have w0 : w.prob [Q] = 0 := by have := w.prob_one Q; linarith
    have o : ⟪ψ u, ψ w⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).1 (V.perp_range H1 w0) _ (mem_range cQ)
    have s : ‖⟪ψ x, ψ u⟫_ℂ‖ ^ 2 + ‖⟪ψ x, ψ w⟫_ℂ‖ ^ 2 = 1 := by
      rw [V.born, V.born, H1.prob_run, H1.prob_run]; exact hq
    have e := two_parts (V.norm_one H1 x) (V.norm_one H1 u) (V.norm_one H1 w) o s
    have e1 : op ψ Q (ψ u) = ψ u := Submodule.starProjection_eq_self_iff.2 (mem_range cQ)
    conv_lhs => rw [e]
    rw [map_add, map_smul, map_smul, e1, V.op_zero H1 w0, smul_zero, add_zero]

include H1 in
theorem op_no (Q : A) : op ψ (W.no Q) = 1 - op ψ Q := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine congrFun (Continuous.ext_on V.dense (op ψ (W.no Q)).continuous
    (1 - op ψ Q : H →L[ℂ] H).continuous ?_) v
  rintro _ ⟨x, z, rfl⟩
  show op ψ (W.no Q) (z • ψ x) = z • ψ x - op ψ Q (z • ψ x)
  rw [map_smul, map_smul, ← smul_sub]
  congr 1
  have hq := x.prob_one Q
  have fix : ∀ {R : A}, x.prob [R] = 1 → op ψ R (ψ x) = ψ x := fun h =>
    Submodule.starProjection_eq_self_iff.2 (mem_range h)
  by_cases h0 : x.prob [Q] = 0
  · rw [V.op_zero H1 h0, sub_zero]; exact fix (by linarith)
  by_cases h1 : x.prob [Q] = 1
  · rw [fix h1, sub_self]; exact V.op_zero H1 (by linarith)
  have hx : 0 < x.prob [Q] := lt_of_le_of_ne (x.prob_nonneg _) (Ne.symm h0)
  have hx' : 0 < x.prob [W.no Q] := by
    have := lt_of_le_of_ne (x.prob_le_one [Q]) h1; linarith
  have cQ := Premise1.run_certain x hx
  have cN := Premise1.run_certain x hx'
  rw [V.op_pos H1 hx, V.op_pos H1 hx']
  have w0 : (x.run [W.no Q] hx').prob [Q] = 0 := by
    have := (x.run [W.no Q] hx').prob_one Q; linarith
  have o := (Submodule.mem_orthogonal _ _).1 (V.perp_range H1 w0) _ (mem_range (ψ := ψ) cQ)
  have s : ‖⟪ψ x, ψ (x.run [Q] hx)⟫_ℂ‖ ^ 2 + ‖⟪ψ x, ψ (x.run [W.no Q] hx')⟫_ℂ‖ ^ 2 = 1 := by
    rw [V.born, V.born, H1.prob_run, H1.prob_run]; exact hq
  have e := two_parts (V.norm_one H1 x) (V.norm_one H1 _) (V.norm_one H1 _) o s
  exact eq_sub_of_add_eq' e.symm

include H1 in
/-- The Born rule for sequences, and the states that they leave. -/
theorem apply_state (w : List A) (x : W.State) :
    x.prob w = ‖apply (op ψ) w (ψ x)‖ ^ 2 ∧
      ∀ hw : 0 < x.prob w, ∃ z : ℂ, z ≠ 0 ∧ apply (op ψ) w (ψ x) = z • ψ (x.run w hw) := by
  induction w generalizing x with
  | nil =>
    refine ⟨?_, fun hw => ⟨1, one_ne_zero, ?_⟩⟩
    · show _ = ‖ψ x‖ ^ 2
      rw [V.norm_one H1, x.prob_nil, one_pow]
    · have : x.run [] hw = x := leads_nil.1 (leads_iff.2 ⟨hw, rfl⟩)
      rw [this, one_smul]; rfl
  | cons Q w ih =>
    have split : Q :: w = [Q] ++ w := rfl
    by_cases hx : x.prob [Q] = 0
    · have h0 : x.prob (Q :: w) = 0 := by
        have := x.prob_append_le [Q] w
        rw [hx] at this
        exact le_antisymm this (x.prob_nonneg _)
      refine ⟨?_, fun hw => absurd h0 hw.ne'⟩
      show _ = ‖apply (op ψ) w (op ψ Q (ψ x))‖ ^ 2
      rw [V.op_zero H1 hx, apply_zero, h0]; simp
    · have hx' : 0 < x.prob [Q] := lt_of_le_of_ne (x.prob_nonneg _) (Ne.symm hx)
      set u := x.run [Q] hx' with hu
      obtain ⟨i1, i2⟩ := ih u
      have n : ‖⟪ψ u, ψ x⟫_ℂ‖ ^ 2 = x.prob [Q] := by
        rw [norm_inner_symm, V.born, H1.prob_run]
      have e : apply (op ψ) (Q :: w) (ψ x) = ⟪ψ u, ψ x⟫_ℂ • apply (op ψ) w (ψ u) := by
        show apply (op ψ) w (op ψ Q (ψ x)) = _
        rw [V.op_pos H1 hx', apply_smul]
      have pu : u.prob w = x.prob (Q :: w) / x.prob [Q] := rfl
      refine ⟨?_, fun hw => ?_⟩
      · rw [e, norm_smul, mul_pow, n, ← i1, pu, mul_div_cancel₀ _ hx]
      · have hu' : 0 < u.prob w := by rw [pu]; exact div_pos hw hx'
        obtain ⟨z, z0, hz⟩ := i2 hu'
        have same : x.run (Q :: w) hw = u.run w hu' := by
          refine State.ext fun v => ?_
          rw [State.run_prob, State.run_prob, State.run_prob, State.run_prob]
          show x.prob ([Q] ++ w ++ v) / x.prob ([Q] ++ w) = _
          have h3 : x.prob ([Q] ++ w) ≠ 0 := hw.ne'
          rw [List.append_assoc]; field_simp
        refine ⟨⟪ψ u, ψ x⟫_ℂ * z, mul_ne_zero ?_ z0, by rw [e, hz, smul_smul, same]⟩
        intro k; rw [k] at n; simp at n; exact hx n.symm

include H1 in
theorem state_eq (x : W.State) : ∃ (w : List A) (hw : 0 < (own W).prob w),
    x = (own W).run w hw := by
  obtain ⟨w, hw, h⟩ := x.2
  exact ⟨w, hw, State.ext h⟩

include H1 in
/-- **The answers are projections, with (i) and (ii).** -/
theorem rep : Rep W (ψ (own W)) (op ψ) where
  unit := V.norm_one H1 _
  proj Q := isStarProjection_starProjection
  no := V.op_no H1
  born w := (V.apply_state H1 w (own W)).1
  dense := by
    refine V.dense.mono ?_
    rintro _ ⟨x, z, rfl⟩
    obtain ⟨w, hw, rfl⟩ := V.state_eq H1 x
    obtain ⟨a, a0, ha⟩ := (V.apply_state H1 w (own W)).2 hw
    exact ⟨w, z * a⁻¹, by rw [ha, smul_smul, mul_assoc, inv_mul_cancel₀ a0, mul_one]⟩
  ray := by
    intro w hw
    obtain ⟨h1, h2⟩ := V.apply_state H1 w (own W)
    have p : 0 < (own W).prob w := by
      rw [h1]; have := norm_pos_iff.2 hw; positivity
    obtain ⟨a, a0, ha⟩ := h2 p
    refine ⟨ans ((own W).run w p), ?_⟩
    have e : range ψ (ans ((own W).run w p)) =
        Submodule.span ℂ {apply (op ψ) w (ψ (own W))} := by
      have s : {x : W.State | x.prob [ans ((own W).run w p)] = 1} = {(own W).run w p} := by
        ext y; exact H1.certain _ _
      unfold range
      rw [s, Set.image_singleton, ha, Submodule.span_singleton_smul_eq (IsUnit.mk0 a a0)]
      exact IsClosed.submodule_topologicalClosure_eq (Submodule.closed_of_finiteDimensional _)
    show (range ψ (ans ((own W).run w p))).starProjection = _
    simp only [e]

end Vectors

/-- The complex space, from the imaginary unit. -/
theorem rep_of_unit (H1 : W.Premise1 ans) {h3 : H1.table.Three} {c : W.State} (U : h3.Unit c) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (e : H) (Qh : A → H →L[ℂ] H), Rep W e Qh ∧ 3 ≤ Module.rank ℂ H := by
  obtain ⟨H, i1, i2, i3, ψ, h4, h5⟩ := U.exists_space
  have V : Vectors W ans ψ := ⟨h4, h5⟩
  refine ⟨H, i1, i2, i3, ψ (own W), op ψ, V.rep H1, ?_⟩
  obtain ⟨a, b, c, ab, ac, bc⟩ := h3
  have zero : ∀ {x y : W.State}, H1.table.p x y = 0 → ⟪ψ x, ψ y⟫_ℂ = 0 := by
    intro x y k
    have := V.born x y
    rw [show x.prob [ans y] = 0 from k] at this
    rw [← norm_eq_zero]; exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have on : Orthonormal ℂ ![ψ a, ψ b, ψ c] := by
    constructor
    · intro i; fin_cases i <;> exact V.norm_one H1 _
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact zero ab
        | exact zero ac
        | exact zero bc
        | exact zero (H1.table.symm0 ab)
        | exact zero (H1.table.symm0 ac)
        | exact zero (H1.table.symm0 bc)
  have := on.linearIndependent.cardinal_lift_le_rank
  simpa using this

/-- **One state and one round trip are enough**, together with (1), for the complex space. -/
theorem Premise1.complex_of {ans : W.State → A} (H1 : W.Premise1 ans) {a b c x y z : W.State} (ab : Excludes ans a b)
    (ac : Excludes ans a c) (bc : Excludes ans b c) (hx : Between ans a c x) (hy : Between ans a b y)
    (hz : Between ans a b z) (om : OrderMatters ans b x y z) (ex : ∀ r, Between ans a b r →
      Excursion ans a b (noes ans [y, r] b) → Exchange x (noes ans [y, z] b) (noes ans [y, r] b)) : W.IsComplex := by
  obtain ⟨h3, c, I, I1, I2, I3, I4⟩ := H1.exists_unit_of ab ac bc hx hy hz om ex
  exact rep_of_unit H1 { I := I, sq := I1, iso := I2, comm := I3, line := I4 : h3.Unit c }

/-- **`Answers.hilbert_space`, from the premises to the space.** -/
theorem forward (h : ∃ ans, W.Premise1 ans ∧ W.Premise2 ans) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (e : H) (Qh : A → H →L[ℂ] H), Rep W e Qh ∧ 3 ≤ Module.rank ℂ H := by
  obtain ⟨ans, H1, H2⟩ := h
  obtain ⟨h3, c, I, I1, I2, I3, I4⟩ := H1.exists_unit H2
  exact rep_of_unit H1 { I := I, sq := I1, iso := I2, comm := I3, line := I4 : h3.Unit c }

end ChainLaw.World
