import Mathlib.Tactic.Positivity
import Answers.Proofs.Commute

/-!
# The chain law is needed: an answer that does more than it says

`Answers.needed_chain`: (1) without the chain law.  All projections are answers and
probabilities are as usual, with one exception: the no to `f₃` also changes the sign of the component along
`f₂`.  This question, put again, still gets the same answer, every state has its question, and (2) holds.  But
the no to `f₃` is certain in the state `f₁ + f₂`, and it moves this state.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw.SaysMore

open World World.Rep

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {f₁ f₂ f₃ : H}

/-- Three unit vectors, orthogonal to one another. -/
structure Frame (f₁ f₂ f₃ : H) : Prop where
  n1 : ‖f₁‖ = 1
  n2 : ‖f₂‖ = 1
  n3 : ‖f₃‖ = 1
  o12 : ⟪f₁, f₂⟫_ℂ = 0
  o13 : ⟪f₁, f₃⟫_ℂ = 0
  o23 : ⟪f₂, f₃⟫_ℂ = 0

/-- The change of the sign along `f₂`. -/
noncomputable def flip (f₂ : H) : H →L[ℂ] H := 1 - (2 : ℂ) • (onRay (𝕜 := ℂ) f₂).1

open Classical in
/-- What an answer does to a vector. -/
noncomputable def op (f₂ f₃ : H) (Q : Proj ℂ H) : H →L[ℂ] H :=
  if Q.1 = 1 - (onRay (𝕜 := ℂ) f₃).1 then flip f₂ * Q.1 else Q.1

section

variable (F : Frame f₁ f₂ f₃)
include F

theorem self1 : ⟪f₁, f₁⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, F.n1]; simp
theorem self2 : ⟪f₂, f₂⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, F.n2]; simp
theorem self3 : ⟪f₃, f₃⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, F.n3]; simp

theorem flip_apply (v : H) : flip f₂ v = v - (2 * ⟪f₂, v⟫_ℂ) • f₂ := by
  show v - (2 : ℂ) • (onRay (𝕜 := ℂ) f₂).1 v = _
  rw [onRay_apply F.n2, smul_smul]

theorem flip_flip (v : H) : flip f₂ (flip f₂ v) = v := by
  rw [flip_apply F (flip f₂ v), flip_apply F v, inner_sub_right, inner_smul_right, self2 F]
  module

theorem flip_symm (v w : H) : ⟪flip f₂ v, w⟫_ℂ = ⟪v, flip f₂ w⟫_ℂ := by
  rw [flip_apply F, flip_apply F, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
  simp only [map_mul, Complex.conj_ofNat, inner_conj_symm]; ring

theorem flip_norm (v : H) : ‖flip f₂ v‖ = ‖v‖ := by
  have : (‖flip f₂ v‖ ^ 2 : ℝ) = ‖v‖ ^ 2 := by
    have h : ⟪flip f₂ v, flip f₂ v⟫_ℂ = ⟪v, v⟫_ℂ := by rw [flip_symm F, flip_flip F]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
    exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this

/-- The change of sign commutes with the question of `f₃`. -/
theorem flip_f3 (v : H) :
    (onRay (𝕜 := ℂ) f₃).1 (flip f₂ v) = flip f₂ ((onRay (𝕜 := ℂ) f₃).1 v) := by
  have h32 : ⟪f₃, f₂⟫_ℂ = 0 := by rw [← inner_conj_symm, F.o23, map_zero]
  rw [onRay_apply F.n3, onRay_apply F.n3, flip_apply F, flip_apply F, inner_sub_right,
    inner_smul_right, inner_smul_right, h32, F.o23]
  simp

theorem op_norm (Q : Proj ℂ H) (v : H) : ‖op f₂ f₃ Q v‖ = ‖Q.1 v‖ := by
  unfold op; split_ifs
  · exact flip_norm F _
  · rfl

theorem op_stays (Q : Proj ℂ H) (v : H) : Q.1 (op f₂ f₃ Q v) = op f₂ f₃ Q v := by
  unfold op; split_ifs with h
  · show Q.1 (flip f₂ (Q.1 v)) = flip f₂ (Q.1 v)
    have key : ∀ w, Q.1 (flip f₂ w) = flip f₂ (Q.1 w) := by
      intro w
      rw [h]
      show flip f₂ w - (onRay (𝕜 := ℂ) f₃).1 (flip f₂ w) = flip f₂ (w - (onRay (𝕜 := ℂ) f₃).1 w)
      rw [flip_f3 F, map_sub]
    rw [key, proj_twice Q.2]
  · exact proj_twice Q.2 v

/-- An answer that fixes neither `f₁` nor `f₂`, or none of two vectors, is not the exception. -/
theorem op_ray {v : H} (hv : ‖v‖ = 1) : op f₂ f₃ (onRay v) = (onRay (𝕜 := ℂ) v).1 := by
  unfold op; rw [if_neg]
  intro h
  -- the ray of `v` would contain `f₁` and `f₂`
  have fix : ∀ u : H, ⟪f₃, u⟫_ℂ = 0 → ⟪v, u⟫_ℂ • v = u := by
    intro u hu
    rw [← onRay_apply hv, h]
    show u - (onRay (𝕜 := ℂ) f₃).1 u = u
    rw [onRay_apply F.n3, hu, zero_smul, sub_zero]
  have a := fix f₁ (by rw [← inner_conj_symm, F.o13, map_zero])
  have b := fix f₂ (by rw [← inner_conj_symm, F.o23, map_zero])
  have c : ⟪f₁, f₂⟫_ℂ = (starRingEnd ℂ) ⟪v, f₁⟫_ℂ * ⟪v, f₂⟫_ℂ := by
    conv_lhs => rw [← a, ← b]
    rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]; simp
  rw [F.o12] at c
  rcases mul_eq_zero.1 c.symm with k | k
  · rw [map_eq_zero] at k
    rw [k, zero_smul] at a
    have := F.n1; rw [← a, norm_zero] at this; exact zero_ne_one this
  · rw [k, zero_smul] at b
    have := F.n2; rw [← b, norm_zero] at this; exact zero_ne_one this

end

/-- **The world.** -/
noncomputable def world (F : Frame f₁ f₂ f₃) (e : H) (he : ‖e‖ = 1) : World (Proj ℂ H) where
  no := (allProj (𝕜 := ℂ) e he).no
  no_no := (allProj (𝕜 := ℂ) e he).no_no
  no_ne := (allProj (𝕜 := ℂ) e he).no_ne
  P w := ‖World.apply (op f₂ f₃) w e‖ ^ 2
  nonneg w := by positivity
  le_one w := by
    have : ∀ (w : List (Proj ℂ H)) (v : H), ‖World.apply (op f₂ f₃) w v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      intro w
      induction w with
      | nil => intro v; exact le_rfl
      | cons Q w ih =>
        intro v
        refine (ih _).trans ?_
        have := proj_sq Q.2 v
        have := sq_nonneg ‖(1 - Q.1) v‖
        rw [op_norm F]; linarith
    have := this w e
    rwa [he, one_pow] at this
  nil := by show ‖e‖ ^ 2 = 1; rw [he, one_pow]
  split w Q := by
    rw [World.apply_append, World.apply_append]
    show ‖op f₂ f₃ Q _‖ ^ 2 + ‖op f₂ f₃ _ _‖ ^ 2 = _
    rw [op_norm F, op_norm F]
    exact proj_sq Q.2 _
  again w Q := by
    rw [World.apply_append]
    show ‖op f₂ f₃ ((allProj (𝕜 := ℂ) e he).no Q) (op f₂ f₃ Q _)‖ ^ 2 = 0
    rw [op_norm F]
    show ‖op f₂ f₃ Q _ - Q.1 (op f₂ f₃ Q _)‖ ^ 2 = 0
    rw [op_stays F, sub_self]; simp

section

variable (F : Frame f₁ f₂ f₃) (e : H) (he : ‖e‖ = 1)

/-- Every unit vector gives a state. -/
noncomputable def st (v : H) (hv : ‖v‖ = 1) : (world F e he).State :=
  ⟨fun u => ‖World.apply (op f₂ f₃) u v‖ ^ 2, by
    have use : ∀ (w : List (Proj ℂ H)) (z : ℂ), z ≠ 0 → World.apply (op f₂ f₃) w e = z • v →
        ∃ w, 0 < (world F e he).P w ∧
          ∀ u, ‖World.apply (op f₂ f₃) u v‖ ^ 2 = (world F e he).P (w ++ u) / (world F e he).P w := by
      intro w z hz h
      have hz' := norm_ne_zero_iff.2 hz
      have pw : (world F e he).P w = ‖z‖ ^ 2 := by
        show ‖World.apply (op f₂ f₃) w e‖ ^ 2 = _
        rw [h, norm_smul, hv, mul_one]
      refine ⟨w, by rw [pw]; positivity, fun u => ?_⟩
      rw [pw]
      show _ = ‖World.apply (op f₂ f₃) (w ++ u) e‖ ^ 2 / _
      rw [World.apply_append, h, World.apply_smul, norm_smul]; field_simp
    have ray : ∀ {u : H}, ‖u‖ = 1 → ∀ w, op f₂ f₃ (onRay u) w = ⟪u, w⟫_ℂ • u := fun hu w => by
      rw [op_ray F hu]; exact onRay_apply hu w
    by_cases h : ⟪v, e⟫_ℂ = 0
    · have ev : ⟪e, v⟫_ℂ = 0 := by rw [← inner_conj_symm, h, map_zero]
      have vv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
      have ee : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
      have ns : ‖v + e‖ ^ 2 = 2 := by
        rw [norm_add_sq (𝕜 := ℂ), h, hv, he]; norm_num
      have n0 : ‖v + e‖ ≠ 0 := by intro k; rw [k] at ns; norm_num at ns
      set r : ℂ := (‖v + e‖⁻¹ : ℂ) with hr
      have r0 : r ≠ 0 := by rw [hr]; exact inv_ne_zero (by exact_mod_cast n0)
      have nu : ‖r • (v + e)‖ = 1 := by
        rw [norm_smul, hr, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ n0]
      refine use [onRay (r • (v + e)), onRay v] ((starRingEnd ℂ) r * r)
        (mul_ne_zero ((map_ne_zero _).2 r0) r0) ?_
      show op f₂ f₃ (onRay v) (op f₂ f₃ (onRay (r • (v + e))) e) = _
      rw [ray nu, ray hv, inner_smul_left, inner_add_left, h, ee, inner_smul_right,
        inner_smul_right, inner_add_right, vv, h]
      congr 1; ring
    · exact use [onRay v] _ h (ray hv e)⟩

theorem st_prob (v : H) (hv : ‖v‖ = 1) (u : List (Proj ℂ H)) :
    (st F e he v hv).prob u = ‖World.apply (op f₂ f₃) u v‖ ^ 2 := rfl

/-- Every state is that of a unit vector. -/
theorem st_surj (x : (world F e he).State) : ∃ (v : H) (hv : ‖v‖ = 1), x = st F e he v hv := by
  obtain ⟨w, hw, h⟩ := x.2
  have hw' : 0 < ‖World.apply (op f₂ f₃) w e‖ ^ 2 := hw
  have n : World.apply (op f₂ f₃) w e ≠ 0 := by intro k; rw [k] at hw'; simp at hw'
  have n' := norm_ne_zero_iff.2 n
  refine ⟨(‖World.apply (op f₂ f₃) w e‖⁻¹ : ℂ) • World.apply (op f₂ f₃) w e, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ n']
  · refine World.State.ext fun u => ?_
    rw [st_prob, World.apply_smul, norm_smul, norm_inv, Complex.norm_real, norm_norm]
    show x.1 u = _
    rw [h]
    show ‖World.apply (op f₂ f₃) (w ++ u) e‖ ^ 2 / ‖World.apply (op f₂ f₃) w e‖ ^ 2 = _
    rw [World.apply_append]; field_simp

/-- **What is certain makes a difference**: the no to `f₃` is certain in the state of `f₁ + f₂`, and it moves
    this state. -/
theorem not_settled : ¬ ∀ (x : (world F e he).State) (Q : Proj ℂ H), x.prob [Q] = 1 → Leads x [Q] x := by
  intro h
  let r : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  have rr : ‖r‖ ^ 2 = 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have ns : ‖f₁ + f₂‖ ^ 2 = 2 := by
    rw [norm_add_sq (𝕜 := ℂ), F.o12, F.n1, F.n2]; norm_num
  have nd : ‖f₁ - f₂‖ ^ 2 = 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), F.o12, F.n1, F.n2]; norm_num
  have n1 : ‖r • (f₁ + f₂)‖ = 1 := by
    have : ‖r • (f₁ + f₂)‖ ^ 2 = 1 := by rw [norm_smul, mul_pow, rr, ns]; norm_num
    have := norm_nonneg (r • (f₁ + f₂)); nlinarith
  let x := st F e he _ n1
  let Q : Proj ℂ H := (allProj (𝕜 := ℂ) e he).no (onRay f₃)
  have hQ : ∀ v, op f₂ f₃ Q v = flip f₂ (v - ⟪f₃, v⟫_ℂ • f₃) := by
    intro v
    have e1 : op f₂ f₃ Q = flip f₂ * Q.1 := by
      unfold op; exact if_pos (rfl : Q.1 = 1 - (onRay (𝕜 := ℂ) f₃).1)
    rw [e1]
    show flip f₂ (v - (onRay (𝕜 := ℂ) f₃).1 v) = _
    rw [onRay_apply F.n3]
  have h31 : ⟪f₃, f₁⟫_ℂ = 0 := by rw [← inner_conj_symm, F.o13, map_zero]
  have h32 : ⟪f₃, f₂⟫_ℂ = 0 := by rw [← inner_conj_symm, F.o23, map_zero]
  have h21 : ⟪f₂, f₁⟫_ℂ = 0 := by rw [← inner_conj_symm, F.o12, map_zero]
  have go : op f₂ f₃ Q (r • (f₁ + f₂)) = r • (f₁ - f₂) := by
    rw [hQ, inner_smul_right, inner_add_right, h31, h32, flip_apply F, zero_add, mul_zero, zero_smul,
      sub_zero, inner_smul_right, inner_add_right, h21, self2 F]
    module
  have settled : x.prob [Q] = 1 := by
    show ‖op f₂ f₃ Q (r • (f₁ + f₂))‖ ^ 2 = 1
    rw [go, norm_smul, mul_pow, rr, nd]; norm_num
  -- the question of `x` itself
  have l := (h x Q settled).2 [onRay (r • (f₁ + f₂))]
  rw [settled, div_one] at l
  have a : x.prob [onRay (r • (f₁ + f₂))] = 1 := by
    show ‖op f₂ f₃ (onRay _) (r • (f₁ + f₂))‖ ^ 2 = 1
    rw [op_ray F n1, onRay_apply n1, inner_self_eq_norm_sq_to_K, n1, norm_smul, n1]; simp
  have b : x.prob ([Q] ++ [onRay (r • (f₁ + f₂))]) = 0 := by
    show ‖op f₂ f₃ (onRay _) (op f₂ f₃ Q (r • (f₁ + f₂)))‖ ^ 2 = 0
    rw [go, op_ray F n1, onRay_apply n1, inner_smul_left, inner_smul_right, inner_sub_right,
      inner_add_left, inner_add_left, self1 F, self2 F, F.o12, h21]
    simp
  rw [a, b] at l; exact one_ne_zero l

/-! ### Every state has its question, and (2) holds -/

theorem settled_iff (v : H) (hv : ‖v‖ = 1) (Q : Proj ℂ H) :
    (st F e he v hv).prob [Q] = 1 ↔ Q.1 v = v := by
  show ‖op f₂ f₃ Q v‖ ^ 2 = 1 ↔ _
  rw [op_norm F]
  have a := proj_sq Q.2 v
  rw [hv] at a
  constructor
  · intro h
    have : ‖(1 - Q.1) v‖ ^ 2 = 0 := by linarith
    have h0 : (1 - Q.1) v = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have : v - Q.1 v = 0 := h0
    exact (sub_eq_zero.1 this).symm
  · intro h; rw [h, hv]; norm_num

theorem ask (v w : H) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    (st F e he v hv).prob [onRay w] = ‖⟪w, v⟫_ℂ‖ ^ 2 := by
  show ‖op f₂ f₃ (onRay w) v‖ ^ 2 = _
  rw [op_ray F hw, onRay_apply hw, norm_smul, hw, mul_one]

/-- Two unit vectors give the same state if and only if they are on one ray. -/
theorem st_eq (v w : H) (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    st F e he v hv = st F e he w hw ↔ ‖⟪w, v⟫_ℂ‖ = 1 := by
  constructor
  · intro h
    have a := ask F e he v w hv hw
    rw [h, ask F e he w w hw hw, inner_self_eq_norm_sq_to_K, hw] at a
    have h0 := norm_nonneg ⟪w, v⟫_ℂ
    have : ‖⟪w, v⟫_ℂ‖ ^ 2 = 1 := by rw [← a]; simp
    nlinarith
  · intro h
    have h1 := along_unit hw (v := v) (by rw [h, hv])
    refine World.State.ext fun u => ?_
    rw [st_prob, st_prob]
    conv_lhs => rw [h1]
    rw [World.apply_smul, norm_smul, h, one_mul]

/-- The question of a state is the one for its ray. -/
theorem own_ray {w : H} {hw : ‖w‖ = 1} {b : Proj ℂ H}
    (h : (world F e he).IsOwn b (st F e he w hw)) (u : H) : b.1 u = ⟪w, u⟫_ℂ • w := by
  have fw : b.1 w = w := (settled_iff F e he w hw b).1 ((h _).2 rfl)
  rw [← sub_eq_zero]
  by_contra n
  set d := b.1 u - ⟪w, u⟫_ℂ • w with hd
  have n' := norm_ne_zero_iff.2 n
  have nd : ‖(‖d‖⁻¹ : ℂ) • d‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ n']
  have fd : b.1 ((‖d‖⁻¹ : ℂ) • d) = (‖d‖⁻¹ : ℂ) • d := by
    rw [map_smul, hd, map_sub, map_smul, fw, proj_twice b.2]
  have eq := (h (st F e he _ nd)).1 ((settled_iff F e he _ nd b).2 fd)
  have one := (st_eq F e he _ _ nd hw).1 eq
  have z : ⟪w, d⟫_ℂ = 0 := by
    rw [hd, inner_sub_right, inner_smul_right, ← proj_symm b.2, fw, inner_self_eq_norm_sq_to_K, hw]
    simp
  rw [inner_smul_right, z, mul_zero, norm_zero] at one
  exact zero_ne_one one

/-- Every state has its question, and (2) holds: excursions between `f₁` and `f₂` are as before. -/
theorem exists_two : ∃ ans : (world F e he).State → Proj ℂ H,
    (∀ x, (world F e he).IsOwn (ans x) x) ∧ (world F e he).Premise2 ans := by
  classical
  have R := allProj_rep (𝕜 := ℂ) e he
  -- the states of the usual world, seen here
  let φ : (allProj (𝕜 := ℂ) e he).State → (world F e he).State := fun x =>
    st F e he (R.vec x) (R.norm_vec x)
  have vec : ∀ x : (world F e he).State, ∃ (v : H) (hv : ‖v‖ = 1), x = st F e he v hv :=
    st_surj F e he
  choose vc hvc hst using vec
  let ans : (world F e he).State → Proj ℂ H := fun x => onRay (vc x)
  have own : ∀ x, (world F e he).IsOwn (ans x) x := by
    intro x y
    obtain ⟨w, hw, rfl⟩ := st_surj F e he y
    rw [ask F e he w (vc x) hw (hvc x)]
    have : st F e he w hw = x ↔ ‖⟪vc x, w⟫_ℂ‖ = 1 := by
      rw [← st_eq F e he w (vc x) hw (hvc x), ← hst x]
    rw [this]
    have h0 := norm_nonneg ⟪vc x, w⟫_ℂ
    constructor
    · intro h; nlinarith
    · intro h; rw [h]; norm_num
  -- the answers for the states are the same
  have same : ∀ x, ans (φ x) = R.ans x := by
    intro x
    refine Subtype.ext (ContinuousLinearMap.ext fun u => ?_)
    have h1 := own_ray F e he (hw := R.norm_vec x) (b := ans (φ x)) (own (φ x)) u
    rw [h1]; exact (R.op_ans x u).symm
  have sur : Function.Surjective φ := by
    intro x
    obtain ⟨v, hv, rfl⟩ := st_surj F e he x
    obtain ⟨y, z, hz, h⟩ := R.state_ray (fun P hP => ⟨⟨P, hP⟩, rfl⟩) hv
    refine ⟨y, (st_eq F e he _ _ (R.norm_vec y) hv).2 ?_⟩
    rw [h, inner_smul_left, R.vec_self, mul_one, RCLike.norm_conj, hz]
  have inj : Function.Injective φ := by
    intro x y h
    have h1 := (st_eq F e he _ _ (R.norm_vec x) (R.norm_vec y)).1 h
    refine (R.one.certain y x).1 ?_
    rw [R.prob_ans, h1, one_pow]
  have ex : ∀ x y, Excludes ans (φ x) (φ y) ↔ Excludes R.ans x y := by
    intro x y
    unfold Excludes
    rw [same, R.prob_ans]
    show ‖op f₂ f₃ (R.ans y) (R.vec x)‖ ^ 2 = 0 ↔ _
    have : (R.ans y).1 (R.vec x) = ⟪R.vec y, R.vec x⟫_ℂ • R.vec y := R.op_ans y _
    rw [op_norm F, this, norm_smul, R.norm_vec, mul_one]
  have be : ∀ a b y, Between ans (φ a) (φ b) (φ y) ↔ Between R.ans a b y := by
    intro a b y
    constructor
    · intro h z za zb; exact (ex y z).1 (h (φ z) ((ex z a).2 za) ((ex z b).2 zb))
    · intro h z za zb
      obtain ⟨z, rfl⟩ := sur z
      exact (ex y z).2 (h z ((ex z a).1 za) ((ex z b).1 zb))
  -- the states of `f₁`, `f₂` and `f₃`
  have g : Gapless (fun Q : Proj ℂ H => Q.1) := fun P hP => ⟨⟨P, hP⟩, rfl⟩
  obtain ⟨a, za, ha, h1⟩ := R.state_ray g F.n1
  obtain ⟨b, zb, hb, h2⟩ := R.state_ray g F.n2
  obtain ⟨c, zc, hc, h3⟩ := R.state_ray g F.n3
  have nz : ∀ {z : ℂ}, ‖z‖ = 1 → z ≠ 0 := by rintro _ h rfl; rw [norm_zero] at h; exact zero_ne_one h
  have orth : ∀ {x y : (allProj (𝕜 := ℂ) e he).State} {z w : ℂ} {u v : H}, ‖z‖ = 1 → ‖w‖ = 1 →
      u = z • R.vec x → v = w • R.vec y → ⟪u, v⟫_ℂ = 0 → ⟪R.vec x, R.vec y⟫_ℂ = 0 := by
    intro x y z w u v hz hw hu hv h
    rw [hu, hv, inner_smul_left, inner_smul_right] at h
    have h1 := (mul_eq_zero.1 h).resolve_left ((map_ne_zero _).2 (nz hz))
    exact (mul_eq_zero.1 h1).resolve_left (nz hw)
  have ab := orth ha hb h1 h2 F.o12
  have ac := orth ha hc h1 h3 F.o13
  have bc := orth hb hc h2 h3 F.o23
  have flp : ∀ {x y}, ⟪R.vec x, R.vec y⟫_ℂ = 0 → Excludes R.ans x y := by
    intro x y h; rw [R.excludes, ← inner_conj_symm, h, map_zero]
  obtain ⟨om, rt⟩ := R.two_all (flp ab) (flp ac) (flp bc)
  -- noes to states that `f₃` excludes are as usual
  have good : ∀ y, ⟪R.vec c, R.vec y⟫_ℂ = 0 → op f₂ f₃ ((allProj (𝕜 := ℂ) e he).no (R.ans y)) =
      ((allProj (𝕜 := ℂ) e he).no (R.ans y)).1 := by
    intro y hy
    unfold op; rw [if_neg]
    intro k
    have k1 : (1 : H →L[ℂ] H) - (R.ans y).1 = 1 - (onRay (𝕜 := ℂ) f₃).1 := k
    have k2 : (R.ans y).1 = (onRay (𝕜 := ℂ) f₃).1 := sub_right_injective k1
    have k3 : (R.ans y).1 f₃ = f₃ := by
      rw [k2, onRay_apply F.n3, self3 F, one_smul]
    have k4 : (R.ans y).1 f₃ = ⟪R.vec y, f₃⟫_ℂ • R.vec y := R.op_ans y _
    rw [k4, h3, inner_smul_right, ← inner_conj_symm, hy, map_zero, mul_zero, zero_smul] at k3
    exact smul_ne_zero (nz hc) (R.vec_ne c) k3.symm
  have beC : ∀ y, Between R.ans a b y → ⟪R.vec c, R.vec y⟫_ℂ = 0 := by
    intro y hy
    refine (R.excludes y c).1 (hy c ?_ ?_)
    · exact (R.excludes c a).2 ac
    · exact (R.excludes c b).2 bc
  have apx : ∀ (ys : List (allProj (𝕜 := ℂ) e he).State), (∀ y ∈ ys, Between R.ans a b y) →
      ∀ v, World.apply (op f₂ f₃) (noes R.ans ys b) v =
        World.apply (fun Q : Proj ℂ H => Q.1) (noes R.ans ys b) v := by
    intro ys
    induction ys with
    | nil =>
      intro _ v
      show op f₂ f₃ _ v = _
      rw [good b (by rw [← inner_conj_symm, bc, map_zero])]; rfl
    | cons y ys ih =>
      intro h v
      show World.apply (op f₂ f₃) (noes R.ans ys b) (op f₂ f₃ _ v) = _
      rw [good y (beC y (h y (by simp))), ih (fun z hz => h z (by simp [hz]))]; rfl
  have names : ∀ ys : List (allProj (𝕜 := ℂ) e he).State,
      noes ans (ys.map φ) (φ b) = noes R.ans ys b := by
    intro ys
    unfold noes
    rw [List.map_map, same]
    congr 1
    refine List.map_congr_left fun y _ => ?_
    show (world F e he).no (ans (φ y)) = _
    rw [same]; rfl
  -- a sequence that does the same leads to the same states
  have lead : ∀ {x s} {L : List (Proj ℂ H)}, World.apply (op f₂ f₃) L (R.vec x) =
      World.apply (fun Q : Proj ℂ H => Q.1) L (R.vec x) → Leads x L s → Leads (φ x) L (φ s) := by
    intro x s L hL hs
    obtain ⟨z, z0, hz⟩ := R.leads hs
    rw [hz] at hL
    have p : (φ x).prob L = ‖z‖ ^ 2 := by
      show ‖World.apply (op f₂ f₃) L (R.vec x)‖ ^ 2 = _
      rw [hL, norm_smul, R.norm_vec, mul_one]
    have z1 := norm_ne_zero_iff.2 z0
    refine ⟨by rw [p]; positivity, fun u => ?_⟩
    rw [p]
    show ‖World.apply (op f₂ f₃) u (R.vec s)‖ ^ 2 = ‖World.apply (op f₂ f₃) (L ++ u) (R.vec x)‖ ^ 2 / _
    rw [World.apply_append, hL, World.apply_smul, norm_smul]; field_simp
  have mem : ∀ {y z}, Between R.ans a b y → Between R.ans a b z → ∀ s ∈ [y, z], Between R.ans a b s := by
    intro y z hy hz s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact hy
    · rwa [List.mem_singleton.1 hs]
  have exc : ∀ ys : List (allProj (𝕜 := ℂ) e he).State, (∀ y ∈ ys, Between R.ans a b y) →
      Excursion R.ans a b (noes R.ans ys b) →
      Excursion ans (φ a) (φ b) (noes R.ans ys b) := by
    rintro ys h ⟨-, -, -, p⟩
    refine ⟨ys.map φ, ?_, (names ys).symm, ?_⟩
    · intro y hy
      obtain ⟨y, hy', rfl⟩ := List.mem_map.1 hy
      exact (be a b y).2 (h y hy')
    · show 0 < ‖World.apply (op f₂ f₃) (noes R.ans ys b) (R.vec a)‖ ^ 2
      rw [apx ys h, ← R.prob_vec]; exact p
  refine ⟨ans, own, φ a, φ b, φ c, (ex _ _).2 (flp ab), (ex _ _).2 (flp ac), (ex _ _).2 (flp bc),
    ?_, ?_⟩
  · obtain ⟨y, z, hy, hz, e1, e2, x, s, t, hx, hs, ht, hne⟩ := om
    have n1 := names [y, z]
    have n2 := names [z, y]
    simp only [List.map_cons, List.map_nil] at n1 n2
    refine ⟨φ y, φ z, (be _ _ _).2 hy, (be _ _ _).2 hz, ?_, ?_, φ x, φ s, φ t, (be _ _ _).2 hx, ?_, ?_,
      fun h => hne (inj h)⟩
    · rw [n1]; exact exc _ (mem hy hz) e1
    · rw [n2]; exact exc _ (mem hz hy) e2
    · rw [n1]; exact lead (apx _ (mem hy hz) _) hs
    · rw [n2]; exact lead (apx _ (mem hz hy) _) ht
  · rintro _ _ ⟨ys, hys, rfl, p1⟩ ⟨zs, hzs, rfl, p2⟩ x hx
    -- back to the usual world
    have back : ∀ ys : List (world F e he).State, (∀ y ∈ ys, Between ans (φ a) (φ b) y) →
        0 < (φ a).prob (noes ans ys (φ b)) → ∃ ys₀ : List (allProj (𝕜 := ℂ) e he).State,
          noes ans ys (φ b) = noes R.ans ys₀ b ∧ (∀ y ∈ ys₀, Between R.ans a b y) ∧
          Excursion R.ans a b (noes R.ans ys₀ b) := by
      intro ys h p
      obtain ⟨ys₀, rfl⟩ : ∃ ys₀ : List (allProj (𝕜 := ℂ) e he).State, ys₀.map φ = ys :=
        (List.map_surjective_iff.2 sur) ys
      have h' : ∀ y ∈ ys₀, Between R.ans a b y := fun y hy =>
        (be a b y).1 (h (φ y) (List.mem_map.2 ⟨y, hy, rfl⟩))
      refine ⟨ys₀, names ys₀, h', ys₀, h', rfl, ?_⟩
      rw [names ys₀] at p
      rw [R.prob_vec, ← apx ys₀ h']; exact p
    obtain ⟨y0, n1, b1, e1⟩ := back ys hys p1
    obtain ⟨z0, n2, b2, e2⟩ := back zs hzs p2
    obtain ⟨x, rfl⟩ := sur x
    obtain ⟨s, l1, l2⟩ := rt _ _ e1 e2 x ((be _ _ _).1 hx)
    rw [n1, n2]
    refine ⟨φ s, lead ?_ l1, lead ?_ l2⟩
    · rw [World.apply_append, World.apply_append, apx _ b1, apx _ b2]
    · rw [World.apply_append, World.apply_append, apx _ b2, apx _ b1]

end

end ChainLaw.SaysMore
