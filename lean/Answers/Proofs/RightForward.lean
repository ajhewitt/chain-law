import Answers.Proofs.Apply
import Answers.Proofs.Sequences
import Answers.Words.Cases
import Shared.Table.RightHilbert

/-!
# The answers are projections of the space over the numbers

As in `Answers/Proofs/Forward.lean`, but over a division ring `K`, for `Answers.from_premise1`.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem RightMul.continuous (R : RightMul K H) (q : K) : Continuous (R.rt q) :=
  ((R.rt q).mkContinuous ‖q‖ fun v => by rw [R.norm, mul_comm]).continuous

namespace World

variable {A : Type*} {W : World A} {ans : W.State → A}

/-- The closed space spanned by the rays of the states in which `Q` is certain. -/
def rrange (R : RightMul K H) (ψ : W.State → H) (Q : A) : Submodule ℝ H :=
  (Submodule.span ℝ {v | ∃ x k, x.prob [Q] = 1 ∧ v = R.rt k (ψ x)}).topologicalClosure

variable [CompleteSpace H]

instance (R : RightMul K H) (ψ : W.State → H) (Q : A) : CompleteSpace (rrange R ψ Q) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The projection of an answer. -/
def rop (R : RightMul K H) (ψ : W.State → H) (Q : A) : H →L[ℝ] H := (rrange R ψ Q).starProjection

end World

open World

variable {A : Type*} {W : World A} {ans : W.State → A}

namespace Vecs

variable {H1 : W.Premise1 ans} {R : RightMul K H} {ψ : W.State → H} (V : Vecs H1.table R ψ)

theorem mem_range {x : W.State} {Q : A} (hx : x.prob [Q] = 1) (k : K) :
    R.rt k (ψ x) ∈ rrange R ψ Q :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨x, k, hx, rfl⟩)

include V

theorem perp {x y : W.State} (h : x.prob [ans y] = 0) : R.Perp (ψ x) (ψ y) := by
  obtain ⟨m, h1, h2⟩ := V.part x y
  rw [show H1.table.p x y = 0 from h] at h2
  have : m = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
  rw [this] at h1
  intro k
  have := h1 k
  rwa [map_zero, LinearMap.zero_apply, sub_zero] at this

theorem perp_range {x : W.State} {Q : A} (hx : x.prob [Q] = 0) (k : K) :
    R.rt k (ψ x) ∈ (rrange R ψ Q)ᗮ := by
  unfold rrange
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  intro v hv
  refine Submodule.span_induction (p := fun v _ => ⟪v, R.rt k (ψ x)⟫_ℝ = 0) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨y, l, hy, rfl⟩
    exact (V.perp (H1.prob_of_certain_zero hy x hx)).symm.rt l k
  · exact inner_zero_left _
  · intro a b _ _ h1 h2; rw [inner_add_left, h1, h2, add_zero]
  · intro a b _ h1; rw [real_inner_smul_left, h1, mul_zero]

variable [CompleteSpace H]

theorem op_zero {x : W.State} {Q : A} (hx : x.prob [Q] = 0) (k : K) :
    rop R ψ Q (R.rt k (ψ x)) = 0 :=
  (Submodule.starProjection_apply_eq_zero_iff _).2 (V.perp_range hx k)

omit V in
theorem op_fix {x : W.State} {Q : A} (hx : x.prob [Q] = 1) (k : K) :
    rop R ψ Q (R.rt k (ψ x)) = R.rt k (ψ x) :=
  Submodule.starProjection_eq_self_iff.2 (mem_range hx k)

/-- A state is a sum of what the two answers to a question leave. -/
theorem parts {x : W.State} {Q : A} (hx : 0 < x.prob [Q]) (hx' : 0 < x.prob [W.no Q]) :
    ∃ m n, ψ x = R.rt m (ψ (x.run [Q] hx)) + R.rt n (ψ (x.run [W.no Q] hx')) ∧
      ‖m‖ ^ 2 = x.prob [Q] ∧ ‖n‖ ^ 2 = x.prob [W.no Q] := by
  have cQ := Premise1.run_certain x hx
  have cN := Premise1.run_certain x hx'
  set u := x.run [Q] hx
  set w := x.run [W.no Q] hx'
  have w0 : w.prob [Q] = 0 := by have := w.prob_one Q; linarith
  obtain ⟨m', a1, a2⟩ := V.part x u
  obtain ⟨n', b1, b2⟩ := V.part x w
  obtain ⟨m, c1, c2⟩ := a1.symm (R := R) (V.norm_one _) (V.norm_one _)
  obtain ⟨n, d1, d2⟩ := b1.symm (R := R) (V.norm_one _) (V.norm_one _)
  have e1 : ‖m‖ ^ 2 = x.prob [Q] := by rw [c2, a2]; exact H1.prob_run x hx
  have e2 : ‖n‖ ^ 2 = x.prob [W.no Q] := by rw [d2, b2]; exact H1.prob_run x hx'
  refine ⟨m, n, R.two_parts (V.norm_one _) (V.norm_one _) (V.norm_one _) ?_ c1 d1
    (by rw [e1, e2]; exact x.prob_one Q), e1, e2⟩
  exact (V.perp (H1.prob_of_certain_zero cQ w w0)).symm

/-- The answer `Q` leaves the ray of the state `xQ`. -/
theorem op_pos {x : W.State} {Q : A} (hx : 0 < x.prob [Q]) : ∃ m, ‖m‖ ^ 2 = x.prob [Q] ∧
    ∀ k, rop R ψ Q (R.rt k (ψ x)) = R.rt k (R.rt m (ψ (x.run [Q] hx))) := by
  have cQ := Premise1.run_certain x hx
  by_cases h1 : x.prob [Q] = 1
  · have e : x.run [Q] hx = x := H1.run_of_certain x h1
    refine ⟨1, by rw [h1, NormOneClass.norm_one, one_pow], fun k => ?_⟩
    rw [e, R.one]; exact op_fix h1 k
  · have hx' : 0 < x.prob [W.no Q] := by
      have := lt_of_le_of_ne (x.prob_le_one [Q]) h1
      have := x.prob_one Q; linarith
    have cN := Premise1.run_certain x hx'
    have w0 : (x.run [W.no Q] hx').prob [Q] = 0 := by
      have := (x.run [W.no Q] hx').prob_one Q; linarith
    obtain ⟨m, n, e, e1, _⟩ := V.parts hx hx'
    refine ⟨m, e1, fun k => ?_⟩
    conv_lhs => rw [e]
    rw [map_add, map_add, ← R.mul, ← R.mul, op_fix cQ, V.op_zero w0, add_zero, R.mul]

omit [CompleteSpace H] in
theorem ext_dense {f g : H → H} (hf : Continuous f) (hg : Continuous g)
    (e : ∀ x k, f (R.rt k (ψ x)) = g (R.rt k (ψ x))) (v : H) : f v = g v := by
  refine congrFun (Continuous.ext_on V.dense hf hg ?_) v
  rintro _ ⟨x, k, rfl⟩; exact e x k

/-- The projections commute with the multiplication from the right. -/
theorem op_rt (Q : A) (q : K) (v : H) : rop R ψ Q (R.rt q v) = R.rt q (rop R ψ Q v) := by
  refine V.ext_dense (f := fun v => rop R ψ Q (R.rt q v)) (g := fun v => R.rt q (rop R ψ Q v))
    ((rop R ψ Q).continuous.comp (R.continuous q)) ((R.continuous q).comp (rop R ψ Q).continuous)
    (fun x k => ?_) v
  show rop R ψ Q (R.rt q (R.rt k (ψ x))) = R.rt q (rop R ψ Q (R.rt k (ψ x)))
  rw [← R.mul]
  by_cases hx : x.prob [Q] = 0
  · rw [V.op_zero hx, V.op_zero hx, map_zero]
  · obtain ⟨m, _, h⟩ := V.op_pos (lt_of_le_of_ne (x.prob_nonneg _) (Ne.symm hx))
    rw [h, h, R.mul]

theorem op_no (Q : A) : rop R ψ (W.no Q) = 1 - rop R ψ Q := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine V.ext_dense (rop R ψ (W.no Q)).continuous (1 - rop R ψ Q : H →L[ℝ] H).continuous
    (fun x k => ?_) v
  show rop R ψ (W.no Q) (R.rt k (ψ x)) = R.rt k (ψ x) - rop R ψ Q (R.rt k (ψ x))
  have hq := x.prob_one Q
  by_cases h0 : x.prob [Q] = 0
  · rw [V.op_zero h0, sub_zero]; exact op_fix (by linarith) k
  by_cases h1 : x.prob [Q] = 1
  · rw [op_fix h1, sub_self]; exact V.op_zero (by linarith) k
  have hx : 0 < x.prob [Q] := lt_of_le_of_ne (x.prob_nonneg _) (Ne.symm h0)
  have hx' : 0 < x.prob [W.no Q] := by
    have := lt_of_le_of_ne (x.prob_le_one [Q]) h1; linarith
  have cQ := Premise1.run_certain x hx
  have cN := Premise1.run_certain x hx'
  have w0 : (x.run [W.no Q] hx').prob [Q] = 0 := by
    have := (x.run [W.no Q] hx').prob_one Q; linarith
  have u0 : (x.run [Q] hx).prob [W.no Q] = 0 := by
    have := (x.run [Q] hx).prob_one Q; linarith
  obtain ⟨m, n, e, _, _⟩ := V.parts hx hx'
  rw [e]
  simp only [map_add, ← R.mul]
  rw [op_fix cQ, op_fix cN, V.op_zero w0, V.op_zero u0]
  abel

theorem apply_rt (w : List A) (q : K) (v : H) :
    World.apply (rop R ψ) w (R.rt q v) = R.rt q (World.apply (rop R ψ) w v) := by
  induction w generalizing v with
  | nil => rfl
  | cons Q w ih =>
    show World.apply (rop R ψ) w (rop R ψ Q (R.rt q v)) = _
    rw [V.op_rt, ih]; rfl

/-- The Born rule for sequences, and the states that they leave. -/
theorem apply_state (w : List A) (x : W.State) :
    x.prob w = ‖World.apply (rop R ψ) w (ψ x)‖ ^ 2 ∧
      ∀ hw : 0 < x.prob w, ∃ z : K, z ≠ 0 ∧
        World.apply (rop R ψ) w (ψ x) = R.rt z (ψ (x.run w hw)) := by
  induction w generalizing x with
  | nil =>
    refine ⟨?_, fun hw => ⟨1, one_ne_zero, ?_⟩⟩
    · show _ = ‖ψ x‖ ^ 2
      rw [V.norm_one, x.prob_nil, one_pow]
    · have : x.run [] hw = x := leads_nil.1 (leads_iff.2 ⟨hw, rfl⟩)
      rw [this, R.one]; rfl
  | cons Q w ih =>
    by_cases hx : x.prob [Q] = 0
    · have h0 : x.prob (Q :: w) = 0 := by
        have := x.prob_append_le [Q] w
        rw [hx] at this
        exact le_antisymm this (x.prob_nonneg _)
      refine ⟨?_, fun hw => absurd h0 hw.ne'⟩
      show _ = ‖World.apply (rop R ψ) w (rop R ψ Q (ψ x))‖ ^ 2
      have := V.op_zero hx 1
      rw [R.one] at this
      rw [this, apply_zero, h0]; simp
    · have hx' : 0 < x.prob [Q] := lt_of_le_of_ne (x.prob_nonneg _) (Ne.symm hx)
      obtain ⟨m, n, hm⟩ := V.op_pos hx'
      set u := x.run [Q] hx' with hu
      obtain ⟨i1, i2⟩ := ih u
      have e : World.apply (rop R ψ) (Q :: w) (ψ x) = R.rt m (World.apply (rop R ψ) w (ψ u)) := by
        show World.apply (rop R ψ) w (rop R ψ Q (ψ x)) = _
        have := hm 1
        rw [R.one, R.one] at this
        rw [this, V.apply_rt]
      have pu : u.prob w = x.prob (Q :: w) / x.prob [Q] := rfl
      refine ⟨?_, fun hw => ?_⟩
      · rw [e, R.norm, mul_pow, n, ← i1, pu, div_mul_cancel₀ _ hx]
      · have hu' : 0 < u.prob w := by rw [pu]; exact div_pos hw hx'
        obtain ⟨z, z0, hz⟩ := i2 hu'
        have same : x.run (Q :: w) hw = u.run w hu' := by
          refine State.ext fun v => ?_
          rw [State.run_prob, State.run_prob, State.run_prob, State.run_prob]
          show x.prob ([Q] ++ w ++ v) / x.prob ([Q] ++ w) = _
          have h3 : x.prob ([Q] ++ w) ≠ 0 := hw.ne'
          rw [List.append_assoc]; field_simp
        refine ⟨z * m, mul_ne_zero z0 ?_, by rw [e, hz, R.mul, same]⟩
        intro k; rw [k] at n; simp at n; exact hx n.symm

/-- **The answers are projections of the space over `K`.** -/
theorem rep [FiniteDimensional ℝ K] : RightRep W R (ψ (own W)) (rop R ψ) where
  unit := V.norm_one _
  proj Q := isStarProjection_starProjection
  lin Q q v := V.op_rt Q q v
  no := V.op_no
  born w := (V.apply_state w (own W)).1
  dense := by
    refine V.dense.mono ?_
    rintro _ ⟨x, k, rfl⟩
    obtain ⟨w, hw, h⟩ := x.2
    have hx : x = (own W).run w hw := State.ext h
    obtain ⟨a, a0, ha⟩ := (V.apply_state w (own W)).2 hw
    refine ⟨w, a⁻¹ * k, ?_⟩
    rw [ha, ← R.mul, mul_inv_cancel_left₀ a0, hx]
  ray := by
    intro w hw
    obtain ⟨h1, h2⟩ := V.apply_state w (own W)
    have p : 0 < (own W).prob w := by
      rw [h1]; have := norm_pos_iff.2 hw; positivity
    obtain ⟨a, a0, ha⟩ := h2 p
    set x := (own W).run w p with hx
    refine ⟨ans x, fun v => ?_⟩
    have e1 : rrange R ψ (ans x) = LinearMap.range (R.rt.flip (ψ x)) := by
      have s : {v : H | ∃ (y : W.State) (k : K), y.prob [ans x] = 1 ∧ v = R.rt k (ψ y)} =
          (LinearMap.range (R.rt.flip (ψ x)) : Set H) := by
        ext v
        constructor
        · rintro ⟨y, k, hy, rfl⟩
          rw [(H1.certain _ _).1 hy]; exact ⟨k, rfl⟩
        · rintro ⟨k, rfl⟩; exact ⟨x, k, (H1.certain _ _).2 rfl, rfl⟩
      unfold rrange
      rw [s, Submodule.span_eq]
      exact IsClosed.submodule_topologicalClosure_eq (Submodule.closed_of_finiteDimensional _)
    show (rrange R ψ (ans x)).starProjection v = v ↔ _
    rw [Submodule.starProjection_eq_self_iff, e1, ha]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨a⁻¹ * k, by rw [← R.mul, mul_inv_cancel_left₀ a0]; rfl⟩
    · rintro ⟨q, rfl⟩; exact ⟨a * q, R.mul _ _ _⟩

end Vecs

end ChainLaw
