import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Answers.Proofs.Apply
import Answers.Proofs.Sequences
import Answers.Words.Notions

/-!
# From the space to Premise (1)

One part of the converse in `Answers.hilbert_space`: a world whose answers are projections of a
Hilbert space, with (i) and (ii), has (1).  This holds for real scalars as well as for complex
ones, `𝕜` is `ℝ` or `ℂ`.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw.World

variable {A : Type*} {W : World A}
variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A vector with all its length along a unit vector is a multiple of it. -/
theorem along_unit {v u : H} (hu : ‖u‖ = 1) (h : ‖⟪u, v⟫_𝕜‖ ^ 2 = ‖v‖ ^ 2) :
    v = ⟪u, v⟫_𝕜 • u := by
  rw [← sub_eq_zero]
  have uu : ⟪u, u⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  have a1 : ⟪v, u⟫_𝕜 * ⟪u, v⟫_𝕜 = ((‖⟪u, v⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
    rw [← inner_conj_symm v u, RCLike.conj_mul]; norm_cast
  have vv : ⟪v, v⟫_𝕜 = ((‖v‖ ^ 2 : ℝ) : 𝕜) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have key : ⟪v - ⟪u, v⟫_𝕜 • u, v - ⟪u, v⟫_𝕜 • u⟫_𝕜 = ⟪v, v⟫_𝕜 - ⟪v, u⟫_𝕜 * ⟪u, v⟫_𝕜 := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_conj_symm, uu]
    ring
  rw [vv, a1, h, sub_self] at key
  exact inner_self_eq_zero.1 key

namespace Rep

variable [CompleteSpace H] {e : H} {Qh : A → H →L[𝕜] H} (R : Rep W e Qh)
include R

theorem state_vec (x : W.State) : ∃ (w : List A) (v : H), apply Qh w e ≠ 0 ∧ ‖v‖ = 1 ∧
    (∃ z : 𝕜, z ≠ 0 ∧ v = z • apply Qh w e) ∧ ∀ u, x.prob u = ‖apply Qh u v‖ ^ 2 := by
  obtain ⟨w, hw, h⟩ := x.2
  have n : apply Qh w e ≠ 0 := by
    intro k; rw [R.born, k] at hw; simp at hw
  have n' : (‖apply Qh w e‖ : 𝕜) ≠ 0 := by simpa using n
  refine ⟨w, (‖apply Qh w e‖ : 𝕜)⁻¹ • apply Qh w e, n, ?_, ⟨_, inv_ne_zero n', rfl⟩, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 n)]
  · intro u
    show x.1 u = _
    rw [h, R.born, R.born, apply_append, apply_smul, norm_smul, mul_pow, norm_inv,
      RCLike.norm_ofReal, abs_norm]
    field_simp

/-- A unit vector on the ray of a state. -/
noncomputable def vec (x : W.State) : H := Classical.choose (Classical.choose_spec (R.state_vec x))

theorem vec_spec (x : W.State) : ∃ w, apply Qh w e ≠ 0 ∧ ‖R.vec x‖ = 1 ∧
    (∃ z : 𝕜, z ≠ 0 ∧ R.vec x = z • apply Qh w e) ∧
      ∀ u, x.prob u = ‖apply Qh u (R.vec x)‖ ^ 2 :=
  ⟨_, Classical.choose_spec (Classical.choose_spec (R.state_vec x))⟩

theorem norm_vec (x : W.State) : ‖R.vec x‖ = 1 := by
  obtain ⟨_, _, h, _⟩ := R.vec_spec x; exact h

theorem prob_vec (x : W.State) (u : List A) : x.prob u = ‖apply Qh u (R.vec x)‖ ^ 2 := by
  obtain ⟨_, _, _, _, h⟩ := R.vec_spec x; exact h u

theorem exists_ans (x : W.State) : ∃ Q, ∀ v, Qh Q v = ⟪R.vec x, v⟫_𝕜 • R.vec x := by
  obtain ⟨w, h0, h1, ⟨z, z0, hz⟩, _⟩ := R.vec_spec x
  obtain ⟨Q, hQ⟩ := R.ray w h0
  refine ⟨Q, fun v => ?_⟩
  have s : Submodule.span 𝕜 {apply Qh w e} = Submodule.span 𝕜 {R.vec x} := by
    rw [hz, Submodule.span_singleton_smul_eq (IsUnit.mk0 z z0)]
  rw [hQ]
  simp only [s]
  exact Submodule.starProjection_unit_singleton 𝕜 h1 v

/-- The answer that asks for a state. -/
noncomputable def ans (x : W.State) : A := Classical.choose (R.exists_ans x)

theorem op_ans (x : W.State) (v : H) : Qh (R.ans x) v = ⟪R.vec x, v⟫_𝕜 • R.vec x :=
  Classical.choose_spec (R.exists_ans x) v

theorem op_no (x : W.State) (v : H) :
    Qh (W.no (R.ans x)) v = v - ⟪R.vec x, v⟫_𝕜 • R.vec x := by
  rw [R.no]; show v - Qh (R.ans x) v = _; rw [R.op_ans]

theorem prob_ans (x y : W.State) : x.prob [R.ans y] = ‖⟪R.vec y, R.vec x⟫_𝕜‖ ^ 2 := by
  rw [R.prob_vec]
  show ‖Qh (R.ans y) (R.vec x)‖ ^ 2 = _
  rw [R.op_ans, norm_smul, R.norm_vec, mul_one]

theorem excludes (x y : W.State) : Excludes R.ans x y ↔ ⟪R.vec y, R.vec x⟫_𝕜 = 0 := by
  unfold Excludes
  rw [R.prob_ans]; simp

theorem vec_self (x : W.State) : ⟪R.vec x, R.vec x⟫_𝕜 = 1 := by
  rw [inner_self_eq_norm_sq_to_K, R.norm_vec]; simp

/-- A state is known by its ray. -/
theorem eq_of_ray {x y : W.State} {z : 𝕜} (h : R.vec y = z • R.vec x) : y = x := by
  have hz : ‖z‖ = 1 := by
    have := congrArg norm h
    rw [norm_smul, R.norm_vec, R.norm_vec, mul_one] at this; exact this.symm
  refine State.ext fun u => ?_
  rw [R.prob_vec, R.prob_vec, h, apply_smul, norm_smul, hz, one_mul]

/-- The ray to which a sequence leads. -/
theorem ray_of {s : W.State} {v : H} (hv : v ≠ 0)
    (h : ∀ u, s.prob u = ‖apply Qh u v‖ ^ 2 / ‖v‖ ^ 2) : ∃ z : 𝕜, z ≠ 0 ∧ v = z • R.vec s := by
  have n : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have h1 := h [R.ans s]
  rw [R.prob_ans, R.vec_self] at h1
  have h2 : ‖apply Qh [R.ans s] v‖ ^ 2 = ‖⟪R.vec s, v⟫_𝕜‖ ^ 2 := by
    show ‖Qh (R.ans s) v‖ ^ 2 = _
    rw [R.op_ans, norm_smul, R.norm_vec, mul_one]
  rw [h2, eq_div_iff n] at h1
  have h3 := along_unit (R.norm_vec s) (v := v) (by rw [← h1]; simp)
  refine ⟨_, fun k => hv ?_, h3⟩
  rw [h3, k, zero_smul]

theorem leads {x s : W.State} {L : List A} (h : Leads x L s) :
    ∃ z : 𝕜, z ≠ 0 ∧ apply Qh L (R.vec x) = z • R.vec s := by
  obtain ⟨h1, h2⟩ := h
  have n : apply Qh L (R.vec x) ≠ 0 := by
    intro k; rw [R.prob_vec, k] at h1; simp at h1
  refine R.ray_of n fun u => ?_
  rw [h2, R.prob_vec, R.prob_vec, apply_append]

/-- **(1) holds.** -/
theorem one : W.Premise1 R.ans where
  certain x y := by
    rw [R.prob_ans]
    constructor
    · intro h
      exact R.eq_of_ray (along_unit (R.norm_vec x) (v := R.vec y) (by rw [h, R.norm_vec]; norm_num))
    · rintro rfl; rw [R.vec_self]; simp
  chain x Q hQ w := by
    have fix : Qh Q (R.vec x) = R.vec x := by
      rw [R.prob_vec] at hQ
      have hQ' : ‖Qh Q (R.vec x)‖ ^ 2 = 1 := hQ
      have P := R.proj Q
      have idem : Qh Q (Qh Q (R.vec x)) = Qh Q (R.vec x) :=
        congrArg (fun B : H →L[𝕜] H => B (R.vec x)) P.isIdempotentElem.eq
      have sa : ∀ u v, ⟪Qh Q u, v⟫_𝕜 = ⟪u, Qh Q v⟫_𝕜 := fun u v => by
        have := P.isSelfAdjoint
        rw [ContinuousLinearMap.isSelfAdjoint_iff'] at this
        conv_lhs => rw [← this]
        exact ContinuousLinearMap.adjoint_inner_left _ _ _
      have n1 : ‖Qh Q (R.vec x)‖ = 1 := by
        have := norm_nonneg (Qh Q (R.vec x)); nlinarith
      have e1 : ⟪Qh Q (R.vec x), R.vec x⟫_𝕜 = 1 := by
        have : ⟪Qh Q (R.vec x), Qh Q (R.vec x)⟫_𝕜 = 1 := by
          rw [inner_self_eq_norm_sq_to_K, n1]; simp
        rwa [sa, idem, ← sa] at this
      have h3 := along_unit n1 (v := R.vec x) (by rw [e1, R.norm_vec]; simp)
      rw [e1, one_smul] at h3; exact h3.symm
    have sa : ∀ v, ⟪R.vec x, Qh Q v⟫_𝕜 = ⟪R.vec x, v⟫_𝕜 := by
      intro v
      have := (R.proj Q).isSelfAdjoint
      rw [ContinuousLinearMap.isSelfAdjoint_iff'] at this
      conv_rhs => rw [← fix]
      conv_rhs => rw [← this]
      exact (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
    rw [R.born, R.born, apply_append, apply_append]
    show ‖Qh (R.ans x) (Qh Q (apply Qh w e))‖ ^ 2 = ‖Qh (R.ans x) (apply Qh w e)‖ ^ 2
    rw [R.op_ans, R.op_ans, sa]

theorem dense_vec : Dense {v : H | ∃ (x : W.State) (z : 𝕜), v = z • R.vec x} := by
  refine R.dense.mono ?_
  rintro _ ⟨w, z, rfl⟩
  by_cases h : apply Qh w e = 0
  · exact ⟨own W, 0, by rw [h]; simp⟩
  · have p : 0 < (own W).prob w := by
      show 0 < W.P w
      rw [R.born]; have := norm_pos_iff.2 h; positivity
    obtain ⟨a, _, ha⟩ := R.ray_of (s := (own W).run w p) h (fun u => by
      rw [State.run_prob]
      show W.P (w ++ u) / W.P w = _
      rw [R.born, R.born, apply_append])
    exact ⟨(own W).run w p, z * a, by rw [ha, smul_smul]⟩

/-- What the noes to two states leave of a vector. -/
noncomputable def rest (a b : W.State) (v : H) : H :=
  v - ⟪R.vec a, v⟫_𝕜 • R.vec a - ⟪R.vec b, v⟫_𝕜 • R.vec b

theorem rest_inner {a b : W.State} (hab : ⟪R.vec a, R.vec b⟫_𝕜 = 0) (v : H) :
    ⟪R.vec a, R.rest a b v⟫_𝕜 = 0 ∧ ⟪R.vec b, R.rest a b v⟫_𝕜 = 0 := by
  have hba : ⟪R.vec b, R.vec a⟫_𝕜 = 0 := by rw [← inner_conj_symm, hab, map_zero]
  unfold rest
  constructor <;>
  · simp only [inner_sub_right, inner_smul_right, R.vec_self, hab, hba]; ring

/-- If something is left of a state, it is a state. -/
theorem rest_state {a b y : W.State} (hab : ⟪R.vec a, R.vec b⟫_𝕜 = 0)
    (h : R.rest a b (R.vec y) ≠ 0) :
    ∃ (c : W.State) (z : 𝕜), z ≠ 0 ∧ R.rest a b (R.vec y) = z • R.vec c := by
  have hba : ⟪R.vec b, R.vec a⟫_𝕜 = 0 := by rw [← inner_conj_symm, hab, map_zero]
  have e1 : apply Qh [W.no (R.ans a), W.no (R.ans b)] (R.vec y) = R.rest a b (R.vec y) := by
    show Qh (W.no (R.ans b)) (Qh (W.no (R.ans a)) (R.vec y)) = _
    rw [R.op_no, R.op_no, inner_sub_right, inner_smul_right, hba, mul_zero, sub_zero]; rfl
  have p : 0 < y.prob [W.no (R.ans a), W.no (R.ans b)] := by
    rw [R.prob_vec, e1]; have := norm_pos_iff.2 h; positivity
  obtain ⟨z, z0, hz⟩ := R.leads (leads_iff.2 ⟨p, rfl⟩)
  exact ⟨_, z, z0, by rw [← e1]; exact hz⟩

/-- A state is between `a` and `b` if and only if nothing of it is left. -/
theorem between_iff {a b y : W.State} (hab : ⟪R.vec a, R.vec b⟫_𝕜 = 0) :
    Between R.ans a b y ↔ R.rest a b (R.vec y) = 0 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨c, z, z0, hc⟩ := R.rest_state hab hne
    obtain ⟨h1, h2⟩ := R.rest_inner hab (R.vec y)
    rw [hc, inner_smul_right] at h1 h2
    have c1 : ⟪R.vec a, R.vec c⟫_𝕜 = 0 := (mul_eq_zero.1 h1).resolve_left z0
    have c2 : ⟪R.vec b, R.vec c⟫_𝕜 = 0 := (mul_eq_zero.1 h2).resolve_left z0
    have h3 := (R.excludes y c).1 (h c ((R.excludes c a).2 c1) ((R.excludes c b).2 c2))
    have c1' : ⟪R.vec c, R.vec a⟫_𝕜 = 0 := by rw [← inner_conj_symm, c1, map_zero]
    have c2' : ⟪R.vec c, R.vec b⟫_𝕜 = 0 := by rw [← inner_conj_symm, c2, map_zero]
    have h4 : ⟪R.vec c, R.rest a b (R.vec y)⟫_𝕜 = 0 := by
      unfold rest
      rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, h3, c1', c2']
      simp
    rw [hc, inner_smul_right, R.vec_self, mul_one] at h4
    exact z0 h4
  · intro h z za zb
    have h1 := (R.excludes z a).1 za
    have h2 := (R.excludes z b).1 zb
    rw [R.excludes, ← inner_conj_symm]
    have e1 : R.vec y = ⟪R.vec a, R.vec y⟫_𝕜 • R.vec a + ⟪R.vec b, R.vec y⟫_𝕜 • R.vec b := by
      unfold rest at h
      rw [sub_sub, sub_eq_zero] at h; exact h
    rw [e1, inner_add_left, inner_smul_left, inner_smul_left, h1, h2]; simp

theorem in_plane {a b y : W.State} (h : R.rest a b (R.vec y) = 0) :
    R.vec y = ⟪R.vec a, R.vec y⟫_𝕜 • R.vec a + ⟪R.vec b, R.vec y⟫_𝕜 • R.vec b := by
  unfold rest at h; rwa [sub_sub, sub_eq_zero] at h

/-- Noes to states between `a` and `b`, and then to `b`, take `a` to a multiple of itself and leave
    `c` as it is. -/
theorem amplitude' {a b c : W.State} (hab : ⟪R.vec a, R.vec b⟫_𝕜 = 0)
    (hac : ⟪R.vec a, R.vec c⟫_𝕜 = 0) (hbc : ⟪R.vec b, R.vec c⟫_𝕜 = 0) (ys : List W.State)
    (hys : ∀ y ∈ ys, Between R.ans a b y) :
    ∃ l : 𝕜, apply Qh (noes R.ans ys b) (R.vec a) = l • R.vec a ∧
      apply Qh (noes R.ans ys b) (R.vec c) = R.vec c := by
  have hba : ⟪R.vec b, R.vec a⟫_𝕜 = 0 := by rw [← inner_conj_symm, hab, map_zero]
  have key : ∀ (ys : List W.State), (∀ y ∈ ys, Between R.ans a b y) → ∀ α β : 𝕜,
      ∃ l : 𝕜, apply Qh (noes R.ans ys b) (α • R.vec a + β • R.vec b) = l • R.vec a := by
    intro ys
    induction ys with
    | nil =>
      intro _ α β
      refine ⟨α, ?_⟩
      show Qh (W.no (R.ans b)) _ = _
      rw [R.op_no, inner_add_right, inner_smul_right, inner_smul_right, hba, R.vec_self]
      simp
    | cons y ys ih =>
      intro h α β
      have hy := R.in_plane ((R.between_iff hab).1 (h y (by simp)))
      obtain ⟨l, hl⟩ := ih (fun z hz => h z (by simp [hz]))
        (α - ⟪R.vec y, α • R.vec a + β • R.vec b⟫_𝕜 * ⟪R.vec a, R.vec y⟫_𝕜)
        (β - ⟪R.vec y, α • R.vec a + β • R.vec b⟫_𝕜 * ⟪R.vec b, R.vec y⟫_𝕜)
      refine ⟨l, ?_⟩
      rw [← hl]
      show apply Qh (noes R.ans ys b) (Qh (W.no (R.ans y)) _) = _
      congr 1
      rw [R.op_no]
      generalize ⟪R.vec y, α • R.vec a + β • R.vec b⟫_𝕜 = r
      conv_lhs => rw [hy]
      module
  have fixc : ∀ (ys : List W.State), (∀ y ∈ ys, Between R.ans a b y) →
      apply Qh (noes R.ans ys b) (R.vec c) = R.vec c := by
    intro ys
    induction ys with
    | nil =>
      intro _
      show Qh (W.no (R.ans b)) _ = _
      rw [R.op_no, hbc, zero_smul, sub_zero]
    | cons y ys ih =>
      intro h
      have hy := R.in_plane ((R.between_iff hab).1 (h y (by simp)))
      have yc : ⟪R.vec y, R.vec c⟫_𝕜 = 0 := by
        rw [hy, inner_add_left, inner_smul_left, inner_smul_left, hac, hbc]; simp
      show apply Qh (noes R.ans ys b) (Qh (W.no (R.ans y)) _) = _
      rw [R.op_no, yc, zero_smul, sub_zero]
      exact ih fun z hz => h z (by simp [hz])
  obtain ⟨l, hl⟩ := key ys hys 1 0
  rw [one_smul, zero_smul, add_zero] at hl
  exact ⟨l, hl, fixc ys hys⟩

/-- **Amplitudes.**  An excursion takes `a` to a multiple of itself and leaves `c` as it is. -/
theorem amplitude {a b c : W.State} (hab : ⟪R.vec a, R.vec b⟫_𝕜 = 0)
    (hac : ⟪R.vec a, R.vec c⟫_𝕜 = 0) (hbc : ⟪R.vec b, R.vec c⟫_𝕜 = 0) {L : List A}
    (hL : Excursion R.ans a b L) :
    ∃ l : 𝕜, l ≠ 0 ∧ apply Qh L (R.vec a) = l • R.vec a ∧ apply Qh L (R.vec c) = R.vec c := by
  obtain ⟨ys, hys, rfl, pos⟩ := hL
  obtain ⟨l, hl, hc⟩ := R.amplitude' hab hac hbc ys hys
  refine ⟨l, ?_, hl, hc⟩
  rintro rfl
  rw [R.prob_vec, hl, zero_smul] at pos
  simp at pos

end Rep

end ChainLaw.World
