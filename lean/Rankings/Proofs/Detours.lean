import Rankings.Proofs.Moves

/-!
# Detours

`Rankings.detours`: in dimension at least four, detours of the same size
are related, their sizes are multiplied, and a detour can be moved along every sequence.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open Excl

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V}

omit [Scalars K] [StarRing K] in
theorem cb_zero (f g : V) (a : ℝ) : cb (K := K) f g a 0 = f <• (rk a : K) := by
  unfold cb
  have : (rk 0 : K) = 0 := map_zero _
  rw [this, smul_zero', add_zero]

omit [Scalars K] [StarRing K] in
/-- turns are composed -/
theorem cb_cb (f g : V) (a b c d : ℝ) :
    cb (K := K) (cb (K := K) f g a b) (cb (K := K) f g (-b) a) c d =
      cb (K := K) f g (a * c - b * d) (b * c + a * d) := by
  unfold cb
  have e1 : (rk (a * c - b * d) : K) = rk a * rk c + rk (-b) * rk d := by
    show algebraMap ℝ K _ = algebraMap ℝ K _ * algebraMap ℝ K _ + algebraMap ℝ K _ * algebraMap ℝ K _
    rw [← map_mul, ← map_mul, ← map_add]; congr 1; ring
  have e2 : (rk (b * c + a * d) : K) = rk b * rk c + rk a * rk d := by
    show algebraMap ℝ K _ = algebraMap ℝ K _ * algebraMap ℝ K _ + algebraMap ℝ K _ * algebraMap ℝ K _
    rw [← map_mul, ← map_mul, ← map_add]
  rw [e1, e2, smul_add, smul_add, ← smul_mul, ← smul_mul, ← smul_mul, ← smul_mul, MulOpposite.op_add,
    add_smul, MulOpposite.op_add, add_smul]
  abel

variable (I : H.Inner) (big : H.Big4)

include I big

/-- a unit vector orthogonal to three vectors -/
theorem exists_unit3 (u v w : V) :
    ∃ g : V, H.form g g = 1 ∧ H.form u g = 0 ∧ H.form v g = 0 ∧ H.form w g = 0 := by
  obtain ⟨t, t0, h1, h2, h3⟩ := big u v w
  obtain ⟨g, hg, e1⟩ := exists_unit I t0
  have n : (rk (H.len t) : K) ≠ 0 := rk_ne (len_pos I t0).ne'
  have z : ∀ x, H.form x t = 0 → H.form x g = 0 := fun x hx => by
    rw [e1, H.smul_right] at hx; exact (mul_eq_zero.1 hx).resolve_right n
  exact ⟨g, unit_form I hg, z u h1, z v h2, z w h3⟩

omit big in
/-- a unit vector and a number for every vector, given a unit vector for the vector zero -/
theorem unit_part (s g₀ : V) (h₀ : H.form g₀ g₀ = 1) : ∃ (g : V) (b : ℝ), H.form g g = 1 ∧ 0 ≤ b ∧
    s = g <• (rk b : K) ∧ ∀ v, H.form v s = 0 → H.form v g₀ = 0 → H.form v g = 0 := by
  by_cases k : s = 0
  · exact ⟨g₀, 0, h₀, le_rfl, by rw [rk_z, smul_zero', k], fun _ _ h => h⟩
  · obtain ⟨g, h1, h2⟩ := exists_unit I k
    refine ⟨g, H.len s, unit_form I h1, len_nonneg s, h2, fun v hv _ => ?_⟩
    rw [h2, H.smul_right] at hv
    exact (mul_eq_zero.1 hv).resolve_right (rk_ne (len_pos I k).ne')

/-- **two directions are connected by two turns** -/
theorem exists_turns {e d f f' : V} (hf : H.form f f = 1) (hf' : H.form f' f' = 1) (ef : H.form e f = 0)
    (df : H.form d f = 0) (ef' : H.form e f' = 0) (df' : H.form d f' = 0) :
    ∃ (g f₁ : V) (θ : ℝ), H.form g g = 1 ∧ H.form f₁ f₁ = 1 ∧ H.form f g = 0 ∧ H.form g f₁ = 0 ∧
      H.form e g = 0 ∧ H.form d g = 0 ∧ H.form e f₁ = 0 ∧ H.form d f₁ = 0 ∧
      f' = cb (K := K) g f₁ (Real.cos θ) (Real.sin θ) := by
  set α := H.form f f' with hα
  set t := f' - f <• α with ht
  have ft : H.form f t = 0 := by rw [ht, H.sub_right, H.smul_right, hf, one_mul, sub_self]
  have et : H.form e t = 0 := by rw [ht, H.sub_right, H.smul_right, ef, ef', zero_mul, sub_zero]
  have dt' : H.form d t = 0 := by rw [ht, H.sub_right, H.smul_right, df, df', zero_mul, sub_zero]
  have e2 : f' = t + f <• α := by rw [ht, sub_add_cancel]
  obtain ⟨g₀, g0, g1, g2, g3⟩ := exists_unit3 I big f e d
  obtain ⟨g, b, hg, -, eb, pg⟩ := unit_part I t g₀ g0
  obtain ⟨f₁, a, hf₁, -, ea, pf⟩ := unit_part I (f <• α) f hf
  have m : ∀ v, H.form v f = 0 → H.form v f₁ = 0 := fun v hv =>
    pf v (by rw [H.smul_right, hv, zero_mul]) hv
  have fg := pg f ft g1
  have eg := pg e et g2
  have dg := pg d dt' g3
  have gf₁ := m g (H.symm0 fg)
  have e3 : f' = cb (K := K) g f₁ b a := by unfold cb; rw [← eb, ← ea]; exact e2
  have ab : b ^ 2 + a ^ 2 = 1 := by
    have := hf'
    rw [e3, cb_form hg hf₁ gf₁] at this
    have := rk_inj (K := K) (this.trans (map_one (algebraMap ℝ K)).symm)
    linarith
  obtain ⟨θ, h1, h2⟩ : ∃ θ : ℝ, b = Real.cos θ ∧ a = Real.sin θ := by
    have b1 : -1 ≤ b := by nlinarith [sq_nonneg a]
    have b2 : b ≤ 1 := by nlinarith [sq_nonneg a]
    rcases le_total 0 a with k | k
    · refine ⟨Real.arccos b, (Real.cos_arccos b1 b2).symm, ?_⟩
      rw [Real.sin_arccos, show 1 - b ^ 2 = a ^ 2 by linarith, Real.sqrt_sq k]
    · refine ⟨-Real.arccos b, ?_, ?_⟩
      · rw [Real.cos_neg, Real.cos_arccos b1 b2]
      · rw [Real.sin_neg, Real.sin_arccos, show 1 - b ^ 2 = (-a) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
        ring
  exact ⟨g, f₁, θ, hg, hf₁, fg, gf₁, eg, dg, m e ef, m d df, by rw [e3, h1, h2]⟩

/-! ### All directions -/

section move

variable {e d : V} {D r E : ℝ} (ee : H.form e e = 1) (dd : H.form d d = 1) (ed : H.form e d = 0)
  (D0 : 0 < D) (r0 : 0 < r) (E0 : 0 < E) (hE : E ^ 2 = 1 + D ^ 2)

omit I big [Scalars K] [NormedAlgebra ℝ K] [NormedDivisionRing K] [StarRing K] [AddCommGroup V] in
variable (H) in
/-- the detour to `⟨e + d D + c r E⟩` moves along the step to `⟨e + d D⟩` and becomes the one to
    `⟨e + c' r⟩` -/
def _root_.ChainLaw.Herm.Mv {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
    [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V) (e d : V) (D r E : ℝ) (c c' : V) : Prop :=
  ∀ (xz : H.form (e + d <• (rk D : K)) e ≠ 0)
    (zy : H.form (e + d <• (rk D : K) + c <• (rk (r * E) : K)) (e + d <• (rk D : K)) ≠ 0)
    (xh : H.form (e + c' <• (rk r : K)) e ≠ 0),
    Seq.Eqv ((stp xz).app (dt zy)) ((dt xh).app (stp xz))

omit big in
include ee dd ed D0 r0 E0 hE in
theorem Mv.small {c g : V} {C S : ℝ} (cc : H.form c c = 1) (gg : H.form g g = 1) (ec : H.form e c = 0)
    (eg : H.form e g = 0) (dc : H.form d c = 0) (dg : H.form d g = 0) (cg : H.form c g = 0)
    (hCS : C ^ 2 + S ^ 2 = 1) (hC : 1 ≤ C * E) : H.Mv e d D r E c (cb (K := K) c g C S) :=
  fun xz zy xh => move_small I ee dd cc gg ed ec eg dc dg cg D0 r0 E0 hE hCS hC rfl rfl rfl rfl xz zy xh

/-- the detours to `⟨e + d D + c r E⟩` and `⟨e + d D + c' r E⟩` can be exchanged after the step -/
def _root_.ChainLaw.Herm.Ax {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
    [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V) (e d : V) (D r E : ℝ) (c c' : V) : Prop :=
  ∀ (xz : H.form (e + d <• (rk D : K)) e ≠ 0)
    (zy : H.form (e + d <• (rk D : K) + c <• (rk (r * E) : K)) (e + d <• (rk D : K)) ≠ 0)
    (zy' : H.form (e + d <• (rk D : K) + c' <• (rk (r * E) : K)) (e + d <• (rk D : K)) ≠ 0),
    Seq.Eqv ((stp xz).app (dt zy)) ((stp xz).app (dt zy'))

omit big in
include ee in
theorem form_h {c : V} (ec : H.form e c = 0) (r : ℝ) : H.form (e + c <• (rk r : K)) e ≠ 0 := by
  rw [from_e ee (by rw [H.smul_right, ec, zero_mul])]; exact one_ne_zero

omit big in
include ee dd ed in
theorem form_y {c : V} (ec : H.form e c = 0) (dc : H.form d c = 0) (a : ℝ) :
    H.form (e + d <• (rk D : K) + c <• (rk a : K)) (e + d <• (rk D : K)) = rk (1 + D ^ 2) := by
  have de := H.symm0 ed
  have ce := H.symm0 ec
  have cd := H.symm0 dc
  rw [H.add_left, H.add_right, H.add_right, H.add_left, H.add_left, H.smul_right, H.smul_right, H.smul_right,
    form_rk_smul, form_rk_smul, form_rk_smul, form_rk_smul, ee, dd, ed, de, ce, cd]
  simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add]
  show 1 + algebraMap ℝ K D * algebraMap ℝ K D = algebraMap ℝ K _
  rw [map_add, map_one, map_pow, pow_two]

omit big in
include ee dd ed in
theorem form_y_ne {c : V} (ec : H.form e c = 0) (dc : H.form d c = 0) (a : ℝ) :
    H.form (e + d <• (rk D : K) + c <• (rk a : K)) (e + d <• (rk D : K)) ≠ 0 := by
  rw [form_y I ee dd ed ec dc]; exact rk_ne (by positivity)

omit big in
include ee dd ed in
theorem Ax.trans {c c' c'' : V} (h : H.Ax e d D r E c c') (h' : H.Ax e d D r E c' c'')
    (ec : H.form e c' = 0) (dc : H.form d c' = 0) : H.Ax e d D r E c c'' := fun xz zy zy' =>
  (h xz zy (form_y_ne I ee dd ed ec dc _)).trans (h' xz _ zy')

include ee dd ed D0 r0 E0 hE

/-- a small turn -/
theorem Ax.small {c g : V} {C S : ℝ} (cc : H.form c c = 1) (gg : H.form g g = 1) (ec : H.form e c = 0)
    (eg : H.form e g = 0) (dc : H.form d c = 0) (dg : H.form d g = 0) (cg : H.form c g = 0)
    (hCS : C ^ 2 + S ^ 2 = 1) (hC : 1 ≤ C * E) : H.Ax e d D r E c (cb (K := K) c g C S) := by
  have E1 : 1 ≤ E := by nlinarith [sq_nonneg D]
  have h1 : H.Mv e d D r E c c := by
    have := Mv.small I (r := r) ee dd ed D0 r0 E0 hE cc gg ec eg dc dg cg (C := 1) (S := 0) (by norm_num) (by linarith)
    rwa [cb_zero, rk_one, smul_one'] at this
  set c₁ := cb (K := K) c g C S with hc₁
  set g₁ := cb (K := K) c g (-S) C with hg₁
  have h2 : H.Mv e d D r E c₁ c := by
    have a1 : H.form c₁ c₁ = 1 := by
      rw [cb_form cc gg cg, show C * C + S * S = 1 by linarith]; exact rk_one
    have a2 : H.form g₁ g₁ = 1 := by
      rw [cb_form cc gg cg, show -S * -S + C * C = 1 by linarith]; exact rk_one
    have a3 : H.form c₁ g₁ = 0 := by
      rw [cb_form cc gg cg, show C * -S + S * C = 0 by ring]; exact rk_z
    have := Mv.small I (r := r) (C := C) (S := -S) ee dd ed D0 r0 E0 hE a1 a2 (cb_perp ec eg _ _)
      (cb_perp ec eg _ _) (cb_perp dc dg _ _) (cb_perp dc dg _ _) a3 (by linarith [neg_sq S]) hC
    rwa [hc₁, hg₁, cb_cb, show C * C - S * -S = 1 by linarith, show S * C + C * -S = 0 by ring,
      cb_zero, rk_one, smul_one'] at this
  exact fun xz zy zy' =>
    (h1 xz zy (form_h I ee ec _)).trans (h2 xz zy' (form_h I ee ec _)).symm

/-- every turn -/
theorem Ax.turn {c g : V} (cc : H.form c c = 1) (gg : H.form g g = 1) (ec : H.form e c = 0)
    (eg : H.form e g = 0) (dc : H.form d c = 0) (dg : H.form d g = 0) (cg : H.form c g = 0) (θ : ℝ) :
    H.Ax e d D r E c (cb (K := K) c g (Real.cos θ) (Real.sin θ)) := by
  have E1 : 1 < E := by nlinarith [sq_pos_of_pos D0]
  -- a small part of the angle
  obtain ⟨N, N0, hN⟩ : ∃ N : ℕ, (N : ℝ) ≠ 0 ∧ 1 ≤ Real.cos (θ / N) * E := by
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (θ ^ 2 / (2 * (1 - 1 / E))))
    have N1 : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
    have N2 : θ ^ 2 / (2 * (1 - 1 / E)) < N := (le_max_right _ _).trans_lt hN
    have N0 : (0 : ℝ) < N := by linarith
    have p : 0 < 1 - 1 / E := by rw [sub_pos, div_lt_one E0]; exact E1
    refine ⟨N, N0.ne', ?_⟩
    have c1 := Real.one_sub_sq_div_two_le_cos (x := θ / N)
    rw [div_lt_iff₀ (by positivity)] at N2
    have c2 : (θ / N) ^ 2 / 2 ≤ 1 - 1 / E := by
      rw [div_pow, div_div, div_le_iff₀ (by positivity)]
      nlinarith
    have c3 : 1 / E ≤ Real.cos (θ / N) := by linarith
    rwa [div_le_iff₀ E0] at c3
  have step : ∀ k : ℕ, H.Ax e d D r E c
      (cb (K := K) c g (Real.cos (k * (θ / N))) (Real.sin (k * (θ / N)))) := by
    intro k
    induction k with
    | zero =>
      have : cb (K := K) c g (Real.cos ((0 : ℕ) * (θ / N))) (Real.sin ((0 : ℕ) * (θ / N))) = c := by
        rw [Nat.cast_zero, zero_mul, Real.cos_zero, Real.sin_zero, cb_zero, rk_one, smul_one']
      rw [this]
      exact fun _ _ _ => .refl _
    | succ k ih =>
      set x := θ / N
      have cs := Real.sin_sq_add_cos_sq (k * x)
      have a1 : H.form (cb (K := K) c g (Real.cos (k * x)) (Real.sin (k * x)))
          (cb (K := K) c g (Real.cos (k * x)) (Real.sin (k * x))) = 1 := by
        rw [cb_form cc gg cg, show Real.cos (k * x) * Real.cos (k * x) + Real.sin (k * x) * Real.sin (k * x) = 1
          by linarith]; exact rk_one
      have a2 : H.form (cb (K := K) c g (-Real.sin (k * x)) (Real.cos (k * x)))
          (cb (K := K) c g (-Real.sin (k * x)) (Real.cos (k * x))) = 1 := by
        rw [cb_form cc gg cg, show -Real.sin (k * x) * -Real.sin (k * x) + Real.cos (k * x) * Real.cos (k * x) = 1
          by linarith]; exact rk_one
      have a3 : H.form (cb (K := K) c g (Real.cos (k * x)) (Real.sin (k * x)))
          (cb (K := K) c g (-Real.sin (k * x)) (Real.cos (k * x))) = 0 := by
        rw [cb_form cc gg cg, show Real.cos (k * x) * -Real.sin (k * x) + Real.sin (k * x) * Real.cos (k * x) = 0
          by ring]; exact rk_z
      have := Ax.small I big (r := r) ee dd ed D0 r0 E0 hE a1 a2 (cb_perp ec eg _ _) (cb_perp ec eg _ _)
        (cb_perp dc dg _ _) (cb_perp dc dg _ _) a3 (C := Real.cos x) (S := Real.sin x)
        (by linarith [Real.sin_sq_add_cos_sq x]) hN
      rw [cb_cb, ← Real.cos_add, ← Real.sin_add] at this
      have e1 : ((k + 1 : ℕ) : ℝ) * x = k * x + x := by push_cast; ring
      rw [e1]
      exact ih.trans I ee dd ed this (cb_perp ec eg _ _) (cb_perp dc dg _ _)
  have := step N
  rwa [mul_div_cancel₀ _ N0] at this

/-- **every two directions** -/
theorem Mv.all {c c' : V} (cc : H.form c c = 1) (cc' : H.form c' c' = 1) (ec : H.form e c = 0)
    (ec' : H.form e c' = 0) (dc : H.form d c = 0) (dc' : H.form d c' = 0) : H.Mv e d D r E c c' := by
  have E1 : 1 ≤ E := by nlinarith [sq_nonneg D]
  obtain ⟨g, f₁, θ, hg, hf₁, fg, gf₁, eg, dg, ef₁, df₁, e1⟩ := exists_turns I big cc cc' ec dc ec' dc'
  have q1 : H.Ax e d D r E c g := by
    have := Ax.turn I big (r := r) ee dd ed D0 r0 E0 hE cc hg ec eg dc dg fg (Real.pi / 2)
    have e2 : cb (K := K) c g (Real.cos (Real.pi / 2)) (Real.sin (Real.pi / 2)) = g := by
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two]
      unfold cb; rw [rk_z, rk_one, smul_zero', smul_one', zero_add]
    rwa [e2] at this
  have q2 : H.Ax e d D r E g c' := by
    have := Ax.turn I big (r := r) ee dd ed D0 r0 E0 hE hg hf₁ eg ef₁ dg df₁ gf₁ θ
    rwa [← e1] at this
  have q3 := q1.trans I ee dd ed q2 eg dg
  obtain ⟨g', g0, g1, g2, g3⟩ := exists_unit3 I big e d c'
  have h1 : H.Mv e d D r E c' c' := by
    have := Mv.small I (r := r) ee dd ed D0 r0 E0 hE cc' g0 ec' g1 dc' g2 g3 (C := 1) (S := 0)
      (by norm_num) (by linarith)
    rwa [cb_zero, rk_one, smul_one'] at this
  exact fun xz zy xh => (q3 xz zy (form_y_ne I ee dd ed ec' dc' _)).trans (h1 xz _ xh)

end move

end ChainLaw.Herm
