import Rankings.Further
import Rankings.Limits
import Rankings.Proofs.DimensionFour
import Rankings.Proofs.FromRules
import Rankings.Proofs.Observers
import Rankings.Proofs.PowerOne
import Rankings.Proofs.RuleSixWithoutGaps
import Rankings.Proofs.ThreeStates
import Rankings.Proofs.TriangleExact
import Rankings.Proofs.Unique

/-!
# Rankings: the proofs

For every statement `foo` of `Results.lean`, `Further.lean` and `Limits.lean` the theorem `foo_proved` proves
it.  The work is done in the folder `Rankings/Proofs/` and in `Shared/`.  At the end Lean prints the axioms that
each proof uses.
-/

set_option autoImplicit false

universe u v w

open scoped RightActions Quaternion

namespace Rankings

open ChainLaw ChainLaw.Excl ChainLaw.Herm

theorem left_state_proved : left_state.{u, v} := by
  intro D V _ _ _ _ H z v hz hv ne
  have hr := H.rest_ne hz hv ne
  refine ⟨hr, fun w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨w', hw, rfl⟩ := exists_line w
    obtain ⟨a, a0, e⟩ := H.leaves_unique hz hv hw ne h
    subst e
    exact line_smul hr a0
  · rw [h]; exact H.leaves_rest hz hv hr

theorem implied_rays_proved : implied_rays.{u, v} := fun _ _ _ _ hz hv hu =>
  ⟨implied_iff hz hv hu, ⟨implied_symm, implied_symm⟩⟩

theorem chain_law_proved : chain_law.{v} := fun _ I =>
  ⟨fun h => by rw [mul_comm]; exact (pr_chain h).symm, fun _ _ h => pi_eqv I h⟩

theorem picture_proved : picture.{v} := by
  intro K _ _ _ _ V _ _ H I e r s e0 r0 s0 ee er es
  exact ⟨by rw [one_div]; exact pr_around I ee e0 es s0, implied_right I ee er es e0 r0 s0⟩

theorem three_boxes_proved : three_boxes := ChainLaw.Herm.three_boxes

theorem born_order_proved : born_order.{v} := by
  intro K _ _ _ _ V _ _ H I d a R h1 h2
  refine ⟨fun U W h => born_a I (H.big_of_rank d) h1 h2 h, fun y y' h h' lt => born_a I (H.big_of_rank d) h1 h2 ?_⟩
  show H.pi (Seq.step h') < H.pi (Seq.step h)
  rwa [pi_step I, pi_step I]

theorem born_ranking_proved : born_ranking.{v} := fun H I d _ _ t => born_b I (H.big_of_rank d) t

theorem turning_proved : turning.{v} := fun H I d _ _ _ U W h => turn I (H.big_of_rank d) U W h

theorem powers_proved : powers.{v} := by
  intro K _ _ _ _ V _ _ H I d g hg chain
  exact numbers I (H.big_of_rank d) (fun h => (hg h).1) (fun h => (hg h).2.1) (fun h => (hg h).2.2) chain

theorem one_sum_proved : one_sum.{v} :=
  fun _ I _ _ _ _ κ0 yy h hy hy' hs => power_one I κ0 yy h hy hy' hs

theorem looking_back_proved : looking_back.{v} :=
  fun H I d _ _ => ⟨fun h1 h2 _ _ h => back_a I (H.big_of_rank d) h1 h2 h, fun t => back_b I (H.big_of_rank d) t⟩

theorem dimension_two_proved : dimension_two.{u, v} :=
  ⟨fun _ _ _ p0 q0 pq all _ _ _ h => implied_two p0 q0 pq all h, ChainLaw.Herm.dimension_two⟩

theorem second_system_proved : second_system := ChainLaw.Herm.second_system

theorem amplitude_rules_proved : amplitude_rules.{v} := by
  intro K _ _ _ _ V _ _ H I r hr
  refine ⟨fun r' hr' _ _ U ex ey => amp_ends hr.reps hr'.reps U ex ey, fun U => pi_amp hr U, fun U W => ?_, fun {x y} h => ?_⟩
  · exact Seq.val_app _ U W
  · have : H.amp r (Seq.step h) = H.co (r y) (r x) := Seq.val_step _ h fun x => H.co_self (hr.reps.ne x)
    rw [this]; unfold co; rw [show H.q (r y) = 1 from (hr y).2, inv_one, one_mul]

theorem amplitudes_proved : amplitudes.{v} := fun H I d _ hr _ _ U W => same_amplitude I hr (H.big4_of_rank d) U W

theorem returns_proved : returns.{v} := by
  refine ⟨fun H I d a => ?_, fun H I d a => returns_complex I (H.big4_of_rank d) a, fun H I d a => returns_quat I (H.big4_of_rank d) a⟩
  obtain ⟨h1, h2⟩ := returns_real I (H.big4_of_rank d) a
  exact ⟨h1, fun U => by by_contra k; exact h2 ⟨U, k⟩⟩

theorem common_continuation_proved : common_continuation.{u, v} := fun H d _ _ _ A B => H.ore (H.big_of_rank d) A B

theorem returns_as_numbers_proved : returns_as_numbers.{u} := by
  intro D V _ _ _ _ H d r hr a T h
  have big := H.big_of_rank d
  have ore : ∀ U W : H.excl.Seq a a, ∃ A B : H.excl.Seq a a, Seq.Eqv (U.app A) (W.app B) := by
    intro U W
    obtain ⟨t, A, B, k⟩ := H.ore big U W
    obtain ⟨G⟩ := H.exists_ways big t a
    exact ⟨A.app G, B.app G, by rw [← Seq.app_assoc, ← Seq.app_assoc]; exact k.right G⟩
  obtain ⟨Γ, i, φ, mul, sep⟩ := h.exists_group ore
  have eqv : ∀ {U W : H.excl.Seq a a}, Seq.Eqv U W → φ U = φ W := fun k => (sep _ _).2 (h.of_eqv k)
  obtain ⟨ω, self, imp, val⟩ := exists_values φ mul eqv (H.exists_ways big) fun A B => H.ore big A B
  obtain ⟨c, hc, hv⟩ := value_amp hr big φ mul eqv
  exact ⟨Γ, i, φ, sep, mul, ⟨ω, self, val, imp⟩, c, hc, hv⟩

theorem detours_proved : detours.{v} := by
  intro K _ _ _ _ V _ _ H I d
  have big := H.big4_of_rank d
  refine ⟨fun h h' e => back_same I big h h' e, fun {x y y' y''} h h' h'' e => ?_, fun {x z y y'} A h h' e => ?_⟩
  · have := fp_mul I big x (pr_pos I h) (pr_le_one I x y) (pr_pos I h') (pr_le_one I x y')
    rw [← e] at this
    exact ((fp_back I big h).symm.app (fp_back I big h').symm).trans (this.trans (fp_back I big h''))
  · have p0 := pr_pos I h
    have p1 := pr_le_one I x y
    have c := fp_comm I big A p0 p1
    have b := fp_back I big h'
    rw [← e] at b
    exact ((fp_back I big h).symm.right A).trans (c.symm.trans (Seq.Eqv.left A b))

theorem triangle_proved : triangle.{v} := by
  intro K _ _ _ _ V _ _ H I d u k v u0 k0 v0 a b c uu kk vv a0 b0 c0 ku vk vu uk kv uv y hy
  have ne : ∀ {r : ℝ}, 0 < r → algebraMap ℝ K r ≠ 0 := fun h => rk_ne h.ne'
  obtain ⟨h1, h2⟩ := triangle_exact I (H.big4_of_rank d) uu kk vv ku vk vu a0 b0 c0 (by rw [ku]; exact ne a0) (by rw [vk]; exact ne b0) (by rw [vu]; exact ne c0)
  exact ⟨h1 hy, h2 hy⟩

theorem nothing_to_cancel_proved : nothing_to_cancel.{v} :=
  fun H I d => ⟨fun A _ _ h => cancel_left I (H.big4_of_rank d) A h, fun A _ _ h => cancel_right I (H.big4_of_rank d) A h⟩

theorem dimension_three_proved : dimension_three.{u, v} :=
  fun H d _ hr a U W => amp_iff_least hr (H.big_of_rank d) a U W

theorem hilbert_space_proved : hilbert_space.{u} := by
  intro X E rich a R t
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact space_of_rules rich t h1 h2 h3 h4 h5 h6
  · rintro (⟨V, _, _, H, C, H₀, φ, M, B⟩ | ⟨V, _, _, H, C, H₀, φ, M, B⟩ | ⟨V, _, _, H, C, H₀, φ, M, B⟩) <;> exact (rules_of_space rich M B).2

theorem unique_proved : unique.{u, v, w} := by
  intro X E rich a R
  refine ⟨fun H H' C C' H₀ H₀' φ φ' M M' B B' => ⟨same_kind M M' rich B B', fun x y => bw_same M M' rich B B' x y⟩,
    fun H H' C C' H₀ H₀' φ φ' M M' B B' => unique_real rich M M' B B', fun H H' C C' H₀ H₀' φ φ' M M' B B' => unique_complex rich M M' B B',
    fun H H' C C' H₀ H₀' φ φ' M M' B B' => unique_quat rich M M' B B'⟩

theorem every_ray_proved : every_ray.{u, v} := by
  intro X E rich a R K _ _ _ _ _ V _ _ H C H₀ φ M B
  exact allRays_iff M rich B

theorem dense_states_proved : dense_states.{u, v} := by
  intro K _ _ _ _ D V _ _ _ _ H φ pos d dense a
  obtain ⟨r, hr⟩ : ∃ r : Point (Submodule Dᵐᵒᵖ V) → V, Reps r := ⟨rep, fun x => ⟨((Submodule.ne_bot_iff x.1).1 x.2.1).choose_spec.1, ((Submodule.ne_bot_iff x.1).1 x.2.1).choose_spec.2⟩⟩
  exact ⟨exchange_dense hr pos (H.big_of_rank d) dense a, sense_dense hr pos (H.big_of_rank d) dense a⟩

theorem numbers_of_returns_proved : numbers_of_returns.{u} := by
  intro X E a R t h2 h3 h4 h5 d
  obtain ⟨ν, add, ord, pos, pos'⟩ := Ranking.exists_numbers t h2 h3 h4 h5 d
  refine ⟨⟨fun U => Real.exp (-ν U), fun U => ⟨Real.exp_pos _, Real.exp_le_one_iff.2 (neg_nonpos.2 (pos U))⟩, fun U W => by show Real.exp (-ν (U.app W)) = Real.exp (-ν U) * Real.exp (-ν W); rw [add, neg_add, Real.exp_add],
    fun U W => by show _ ↔ Real.exp (-ν W) ≤ Real.exp (-ν U); rw [ord, Real.exp_le_exp, neg_le_neg_iff]⟩, ?_⟩
  rintro g g' ⟨p, m, o⟩ ⟨p', m', o'⟩
  obtain ⟨L, L0⟩ := d
  -- a detour has a number less than one
  have lt : g L < 1 := by
    refine lt_of_le_of_ne (p L).2 fun e => ?_
    have nil1 : g (.nil a) = 1 := by
      have := m (.nil a) (.nil a); rw [Seq.nil_app] at this
      exact (mul_eq_left₀ (p _).1.ne').1 this.symm
    have gt := h2.many (.nil a) L L0
    rw [Seq.nil_app] at gt
    exact gt.2 ((o L (.nil a)).2 (by rw [nil1, e]))
  obtain ⟨κ, κ0, h⟩ := Ranking.numbers_unique (R := R) (ν := fun U => -Real.log (g U)) (ν' := fun U => -Real.log (g' U))
    (fun U W => by rw [m, Real.log_mul (p U).1.ne' (p W).1.ne', neg_add]) (fun U W => by rw [m', Real.log_mul (p' U).1.ne' (p' W).1.ne', neg_add])
    (fun U W => by rw [o, neg_le_neg_iff, Real.log_le_log_iff (p W).1 (p U).1]) (fun U W => by rw [o', neg_le_neg_iff, Real.log_le_log_iff (p' W).1 (p' U).1])
    (L := L) (neg_pos.2 (Real.log_neg (p L).1 lt)) (fun U => neg_nonneg.2 (Real.log_nonpos (p U).1.le (p U).2))
  refine ⟨κ, κ0, fun U => ?_⟩
  have := h U
  rw [Real.rpow_def_of_pos (p U).1, ← Real.exp_log (p' U).1]
  congr 1
  beta_reduce at this
  linarith

theorem three_states_proved : three_states.{u} :=
  fun _ rich _ _ t h1 h2 h3 h4 h5 h6 => ChainLaw.Excl.three_states rich t h1 h2 h3 h4 h5 h6

theorem octonion_plane_proved : octonion_plane := OP2.rules

theorem two_observers_proved : two_observers.{u, v} := by
  intro X E rich a R K _ _ _ _ _ V _ _ H C H₀ φ M B no b R' t
  exact ChainLaw.Excl.two_observers M rich B no R' t

theorem observers_differ_proved : observers_differ := ChainLaw.Herm.observers_differ

theorem needed_R1_proved : needed_R1 := ChainLaw.Excl.needed_R1

theorem needed_R2_proved : needed_R2 := ChainLaw.Excl.needed_R2

theorem needed_R3_proved : needed_R3.{u} := fun o oi => ChainLaw.Excl.needed_R3 o oi

theorem needed_R4_proved : needed_R4 := ChainLaw.Excl.needed_R4

theorem needed_R5_proved : needed_R5 := ChainLaw.needed_R5

theorem needed_R6_proved : needed_R6 := ChainLaw.Excl.needed_R6

theorem needed_R6_without_gaps_proved : needed_R6_without_gaps := ChainLaw.needed_R6_without_gaps

theorem needed_X1_proved : needed_X1 := ChainLaw.Excl.needed_X1

theorem needed_X2_proved : needed_X2 := ChainLaw.Excl.needed_X2

end Rankings

/-! ### The axioms on which the proofs rest -/

#print axioms Rankings.left_state_proved
#print axioms Rankings.implied_rays_proved
#print axioms Rankings.chain_law_proved
#print axioms Rankings.picture_proved
#print axioms Rankings.three_boxes_proved
#print axioms Rankings.born_order_proved
#print axioms Rankings.born_ranking_proved
#print axioms Rankings.turning_proved
#print axioms Rankings.powers_proved
#print axioms Rankings.one_sum_proved
#print axioms Rankings.looking_back_proved
#print axioms Rankings.dimension_two_proved
#print axioms Rankings.second_system_proved
#print axioms Rankings.amplitude_rules_proved
#print axioms Rankings.amplitudes_proved
#print axioms Rankings.returns_proved
#print axioms Rankings.common_continuation_proved
#print axioms Rankings.returns_as_numbers_proved
#print axioms Rankings.detours_proved
#print axioms Rankings.triangle_proved
#print axioms Rankings.nothing_to_cancel_proved
#print axioms Rankings.dimension_three_proved
#print axioms Rankings.hilbert_space_proved
#print axioms Rankings.unique_proved
#print axioms Rankings.every_ray_proved
#print axioms Rankings.dense_states_proved
#print axioms Rankings.numbers_of_returns_proved
#print axioms Rankings.three_states_proved
#print axioms Rankings.octonion_plane_proved
#print axioms Rankings.two_observers_proved
#print axioms Rankings.observers_differ_proved
#print axioms Rankings.needed_R1_proved
#print axioms Rankings.needed_R2_proved
#print axioms Rankings.needed_R3_proved
#print axioms Rankings.needed_R4_proved
#print axioms Rankings.needed_R5_proved
#print axioms Rankings.needed_R6_proved
#print axioms Rankings.needed_R6_without_gaps_proved
#print axioms Rankings.needed_X1_proved
#print axioms Rankings.needed_X2_proved
