import Rankings.Proofs.Segments

/-!
# Nothing has to be cancelled

`Rankings.nothing_to_cancel`: in dimension at least four, `A U ≈ A V` and
`U A ≈ V A` each imply `U ≈ V`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open Excl

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V}

variable (H) in
omit [Scalars K] in
/-- vectors of the same length on two rays, with inner products at least one -/
def AP (x y : Point (Submodule Kᵐᵒᵖ V)) (P Q : V) : Prop :=
  P ∈ x.1 ∧ Q ∈ y.1 ∧ H.len P = H.len Q ∧ H.Al P P ∧ H.Al Q Q ∧ H.Al P Q

variable (H) in
omit [Scalars K] in
/-- the step from `x` to `y` divided into `2^k` parts -/
def Dv (k : ℕ) {x y : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) : Prop :=
  ∃ P Q, H.AP x y P Q ∧ H.Sg k P Q U

variable (I : H.Inner)

include I

/-- the vectors are determined up to a common factor -/
theorem AP.unique {x y : Point (Submodule Kᵐᵒᵖ V)} {P Q P' Q' : V} (h : H.AP x y P Q) (h' : H.AP x y P' Q') :
    ∃ l : K, l ≠ 0 ∧ P' = P <• l ∧ Q' = Q <• l := by
  obtain ⟨hP, hQ, l1, a1, a2, a3⟩ := h
  obtain ⟨hP', hQ', l2, b1, b2, b3⟩ := h'
  have P0 := ne_left H a1.ne
  have Q0 := ne_left H a2.ne
  obtain rfl := line_of_mem P0 hP
  obtain rfl := line_of_mem Q0 hQ
  obtain ⟨a, a0, rfl⟩ := line_eq (ne_left H b1.ne) P0 (line_of_mem (ne_left H b1.ne) hP').symm
  obtain ⟨b, b0, rfl⟩ := line_eq (ne_left H b2.ne) Q0 (line_of_mem (ne_left H b2.ne) hQ').symm
  refine ⟨a, a0, rfl, ?_⟩
  rw [len_smul I, len_smul I, ← l1] at l2
  have nab : ‖a‖ = ‖b‖ := mul_left_cancel₀ (len_pos I P0).ne' l2
  obtain ⟨c, c1, e1⟩ := a3
  obtain ⟨d, d1, e2⟩ := b3
  rw [H.smul_left, H.smul_right, e1, ← mul_assoc, ← rk_comm, mul_assoc] at e2
  -- `star a * b` is a positive real number of absolute value `|a|²`
  have e3 : star a * b = rk (d / c) := by
    have c0 : (rk c : K) ≠ 0 := rk_ne (by linarith)
    refine mul_left_cancel₀ c0 (e2.trans ?_)
    rw [← rk_mul]; congr 1; field_simp
  have e4 : d / c = ‖a‖ ^ 2 := by
    have := congrArg norm e3
    rw [norm_mul, norm_star, ← nab, rk_norm, abs_of_pos (div_pos (by linarith) (by linarith))] at this
    rw [← this, pow_two]
  rw [e4, ← star_mul_self] at e3
  rw [mul_left_cancel₀ (star_ne_zero.2 a0) e3]

/-- three states in a triangle -/
theorem exists_tri {x y z : Point (Submodule Kᵐᵒᵖ V)} (xy : ¬ H.excl.perp x y) (xz : ¬ H.excl.perp x z)
    (zy : ¬ H.excl.perp z y) (i : H.excl.Implied x z y) :
    ∃ P Q R, H.AP x y P Q ∧ H.AP x z P R ∧ H.AP z y R Q := by
  obtain ⟨u, u0, uu, rfl⟩ := exists_uline I x
  -- unit vectors with positive inner products
  have dir : ∀ {u : V} (_ : u ≠ 0) (_ : H.form u u = 1) {y : Point (Submodule Kᵐᵒᵖ V)},
      ¬ H.excl.perp (line K u ‹_›) y → ∃ (k : V) (_ : k ≠ 0) (a : ℝ), H.form k k = 1 ∧ 0 < a ∧ a ≤ 1 ∧
        H.form u k = rk a ∧ y = line K k ‹_› := by
    intro u u0 uu y h
    obtain ⟨v, v0, vv, rfl⟩ := exists_uline I y
    rw [H.perp_line] at h
    have n := norm_pos_iff.2 h
    have hh := rest_unit (H := H) uu vv
    refine ⟨v <• ((H.form u v)⁻¹ * rk ‖H.form u v‖), smul_ne v0 (mul_ne_zero (inv_ne_zero h) (rk_ne n.ne')),
      ‖H.form u v‖, ?_, n, ?_, ?_, ?_⟩
    · have := len_smul I v ((H.form u v)⁻¹ * rk ‖H.form u v‖)
      rw [len_eq_one I vv, one_mul, norm_mul, norm_inv, rk_norm, abs_of_pos n, inv_mul_cancel₀ n.ne'] at this
      exact unit_form I this
    · have h1 := pr_le_one I (line K u u0) (line K v v0)
      rw [pr_line, wt_unit uu vv] at h1
      exact (sq_le_one_iff₀ n.le).1 h1
    · rw [H.smul_right, ← mul_assoc, mul_inv_cancel₀ h, one_mul]
    · exact (line_smul v0 (mul_ne_zero (inv_ne_zero h) (rk_ne n.ne'))).symm
  obtain ⟨k, k0, a, kk, a0, a1, uk, rfl⟩ := dir u0 uu xz
  obtain ⟨v, v0, b, vv, b0, b1, kv, rfl⟩ := dir k0 kk zy
  rw [implied_iff, show H.q k = 1 from kk, inv_one, mul_one] at i
  have uv : H.form u v = rk (a * b) := by
    have h1 : H.form k u = rk a := by rw [H.symm u k, uk, star_rk]
    have h2 : H.form v k = rk b := by rw [H.symm k v, kv, star_rk]
    rw [H.symm v u, ← i, h1, h2, ← rk_mul, star_rk, mul_comm]
  -- a common factor
  have ab0 : 0 < a * b := mul_pos a0 b0
  have ab1 : a * b ≤ 1 := mul_le_one₀ a1 b0.le b1
  set l := √(1 / (a * b)) with hl
  have l2 : l ^ 2 = 1 / (a * b) := Real.sq_sqrt (by positivity)
  have fl : ∀ {s t : V} {c : ℝ}, H.form s t = rk c → H.form (s <• (rk l : K)) (t <• (rk l : K)) = rk (c / (a * b)) := by
    intro s t c h
    rw [form_rk_smul, H.smul_right, h, ← rk_mul, ← rk_mul]; congr 1
    rw [show l * (c * l) = c * l ^ 2 by ring, l2]; ring
  have n1 : ∀ {c : ℝ}, a * b ≤ c → 1 ≤ c / (a * b) := fun h => (one_le_div ab0).2 h
  have one' : ∀ {s : V}, H.form s s = 1 → H.form s s = rk (1 : ℝ) := fun h => h.trans rk_one.symm
  have A : ∀ {s : V}, H.form s s = 1 → H.Al (s <• (rk l : K)) (s <• (rk l : K)) :=
    fun h => ⟨_, n1 ab1, fl (one' h)⟩
  have L : ∀ {s : V}, H.form s s = 1 → H.len (s <• (rk l : K)) = |l| := fun h => by
    rw [len_smul I, len_eq_one I h, one_mul, rk_norm]
  have m : ∀ {s : V} (h : s ≠ 0), s <• (rk l : K) ∈ (line K s h).1 := fun h =>
    Submodule.mem_span_singleton.2 ⟨_, rfl⟩
  refine ⟨u <• (rk l : K), v <• (rk l : K), k <• (rk l : K), ?_, ?_, ?_⟩
  · exact ⟨m u0, m v0, by rw [L uu, L vv], A uu, A vv, _, n1 le_rfl, fl uv⟩
  · exact ⟨m u0, m k0, by rw [L uu, L kk], A uu, A kk, _, n1 (mul_le_of_le_one_right a0.le b1), fl uk⟩
  · exact ⟨m k0, m v0, by rw [L kk, L vv], A kk, A vv, _, n1 (mul_le_of_le_one_left b0.le a1), fl kv⟩

theorem exists_AP {x y : Point (Submodule Kᵐᵒᵖ V)} (xy : ¬ H.excl.perp x y) : ∃ P Q, H.AP x y P Q := by
  obtain ⟨P, Q, R, h, -, -⟩ := exists_tri I xy (H.excl.irrefl x) xy (Or.inl rfl)
  exact ⟨P, Q, h⟩

theorem Dv.exists (k : ℕ) {x y : Point (Submodule Kᵐᵒᵖ V)} (xy : ¬ H.excl.perp x y) :
    ∃ U : H.excl.Seq x y, H.Dv k U := by
  obtain ⟨P, Q, h⟩ := exists_AP I xy
  obtain ⟨U, hU⟩ := Sg.exists (k := k) h.1 h.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  exact ⟨U, P, Q, h, hU⟩

/-- a divided step does not depend on the vectors -/
theorem Dv.eq {k : ℕ} {x y : Point (Submodule Kᵐᵒᵖ V)} {U W : H.excl.Seq x y} {P Q : V} (h : H.AP x y P Q)
    (hU : H.Sg k P Q U) (hW : H.Dv k W) : W = U := by
  obtain ⟨P', Q', h', hW⟩ := hW
  obtain ⟨l, l0, rfl, rfl⟩ := AP.unique I h h'
  exact (Sg.unique h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 l0 hU hW).symm

omit I in
/-- a divided segment without length has no steps -/
theorem Sg.nil {k : ℕ} : ∀ {P : V} {x : Point (Submodule Kᵐᵒᵖ V)}, P ≠ 0 → P ∈ x.1 → H.Sg k P P (Seq.nil x) := by
  induction k with
  | zero => intro P x _ h; exact ⟨h, h, H.excl.irrefl x, (Seq.step_self _).symm⟩
  | succ k ih =>
    intro P x h0 h
    refine ⟨x, .nil x, .nil x, ?_, ?_, rfl⟩ <;> rw [md_self] <;> exact ih h0 h

variable (H) in
omit I [Scalars K] in
open Classical in
/-- **every step divided into `2^k` parts** -/
def dv (k : ℕ) {x y : Point (Submodule Kᵐᵒᵖ V)} : H.excl.Seq x y → H.excl.Seq x y
  | .nil x => .nil x
  | .cons (y := y) x _ h S => (if h' : ∃ U : H.excl.Seq x y, H.Dv k U then h'.choose else Seq.step h).app (dv k S)

omit I [Scalars K] in
theorem dv_app (k : ℕ) {x y z : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) (W : H.excl.Seq y z) :
    H.dv k (U.app W) = (H.dv k U).app (H.dv k W) := by
  induction U with
  | nil => rfl
  | cons x ne h S ih =>
    show Seq.app _ (H.dv k (S.app W)) = Seq.app (Seq.app _ (H.dv k S)) _
    rw [ih, Seq.app_assoc]

theorem dv_step (k : ℕ) {x y : Point (Submodule Kᵐᵒᵖ V)} (h : ¬ H.excl.perp x y) : H.Dv k (H.dv k (Seq.step h)) := by
  by_cases e : x = y
  · subst e
    rw [Seq.step_self]
    obtain ⟨P, Q, hp⟩ := exists_AP I h
    exact ⟨P, P, ⟨hp.1, hp.1, rfl, hp.2.2.2.1, hp.2.2.2.1, hp.2.2.2.1⟩, Sg.nil (ne_left H hp.2.2.2.1.ne) hp.1⟩
  · rw [Seq.step_ne h e]
    have h' := Dv.exists I k h
    classical
    show H.Dv k (Seq.app (dite _ _ _) (.nil y))
    rw [dif_pos h', Seq.app_nil]
    exact h'.choose_spec

/-- the divided step, for any choice of vectors -/
theorem dv_eq (k : ℕ) {x y : Point (Submodule Kᵐᵒᵖ V)} (h : ¬ H.excl.perp x y) {P Q : V} (hp : H.AP x y P Q)
    {U : H.excl.Seq x y} (hU : H.Sg k P Q U) : H.dv k (Seq.step h) = U := Dv.eq I hp hU (dv_step I k h)

variable (big : H.Big4)

include big

/-- the divided sequence compares with the sequence -/
theorem dv_lift (k : ℕ) {x y : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) : H.Cm (H.sz U) U (H.dv k U) := by
  refine Seq.ind (P := fun {x y} (U : H.excl.Seq x y) => H.Cm (H.sz U) U (H.dv k U)) ?_ ?_ U
  · intro x; exact Cm.refl le_rfl
  · intro x y z h S _ ih
    obtain ⟨P, Q, hp, hU⟩ := dv_step I k h
    rw [dv_app, sz_app I]
    exact (hU.lift I big hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 h).app I big ih (sz_pos I _) (sz_pos I _)

variable (H) in
omit I big [Scalars K] in
/-- **`U` and `V` compare at all sizes below one if their steps are divided into small parts.** -/
def Lk {x y : Point (Submodule Kᵐᵒᵖ V)} (U W : H.excl.Seq x y) : Prop :=
  ∀ w : ℝ, 0 < w → w < 1 → ∃ k₀, ∀ k, k₀ ≤ k → H.Cm w (H.dv k U) (H.dv k W)

omit I big [Scalars K] in
theorem Lk.symm {x y : Point (Submodule Kᵐᵒᵖ V)} {U W : H.excl.Seq x y} (h : H.Lk U W) : H.Lk W U :=
  fun w w0 w1 => (h w w0 w1).imp fun _ h k hk => (h k hk).symm

omit I big [Scalars K] in
theorem Lk.trans {x y : Point (Submodule Kᵐᵒᵖ V)} {U W S : H.excl.Seq x y} (h : H.Lk U W) (h' : H.Lk W S) :
    H.Lk U S := by
  intro w w0 w1
  obtain ⟨k₀, h⟩ := h w w0 w1
  obtain ⟨k₁, h'⟩ := h' w w0 w1
  exact ⟨max k₀ k₁, fun k hk => (h k (le_trans (le_max_left _ _) hk)).trans (h' k (le_trans (le_max_right _ _) hk))⟩

theorem Lk.app {x y z : Point (Submodule Kᵐᵒᵖ V)} {U W : H.excl.Seq x y} {U' W' : H.excl.Seq y z} (h : H.Lk U W)
    (h' : H.Lk U' W') : H.Lk (U.app U') (W.app W') := by
  intro w w0 w1
  have s0 : 0 < √w := Real.sqrt_pos.2 w0
  have s1 : √w < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using w1
  obtain ⟨k₀, h⟩ := h _ s0 s1
  obtain ⟨k₁, h'⟩ := h' _ s0 s1
  refine ⟨max k₀ k₁, fun k hk => ?_⟩
  have := (h k (le_trans (le_max_left _ _) hk)).app I big (h' k (le_trans (le_max_right _ _) hk)) s0 s0
  rwa [Real.mul_self_sqrt w0.le, ← dv_app, ← dv_app] at this

omit I big [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] [AddCommGroup V]
  [Module Kᵐᵒᵖ V] in
/-- small parts -/
theorem small (δ : ℝ) {w : ℝ} (w1 : w < 1) : ∃ k₀ : ℕ, ∀ k, k₀ ≤ k → w ≤ 1 - δ ^ 2 / 2 ^ k := by
  obtain ⟨k₀, hk⟩ := pow_unbounded_of_one_lt (δ ^ 2 / (1 - w)) (one_lt_two (α := ℝ))
  refine ⟨k₀, fun k h => ?_⟩
  have p : 0 < 1 - w := by linarith
  have h1 : (2 : ℝ) ^ k₀ ≤ 2 ^ k := pow_le_pow_right₀ one_le_two h
  have h2 : δ ^ 2 / 2 ^ k ≤ 1 - w := by
    rw [div_lt_iff₀ p] at hk
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- two ways around a triangle -/
theorem Lk.tri {x y z : Point (Submodule Kᵐᵒᵖ V)} (xy : ¬ H.excl.perp x y) (xz : ¬ H.excl.perp x z)
    (zy : ¬ H.excl.perp z y) {P Q R : V} (h1 : H.AP x y P Q) (h2 : H.AP x z P R) (h3 : H.AP z y R Q) :
    H.Lk (Seq.step xy) ((Seq.step xz).app (Seq.step zy)) := by
  intro w w0 w1
  set δ := max (H.len (P - Q)) (max (H.len (P - R)) (H.len (R - Q))) with hδ
  obtain ⟨k₀, hk⟩ := small δ w1
  refine ⟨k₀, fun k h => ?_⟩
  obtain ⟨A, hA⟩ := Sg.exists (k := k) h1.1 h1.2.1 h1.2.2.2.1 h1.2.2.2.2.1 h1.2.2.2.2.2
  obtain ⟨B, hB⟩ := Sg.exists (k := k) h2.1 h2.2.1 h2.2.2.2.1 h2.2.2.2.2.1 h2.2.2.2.2.2
  obtain ⟨C, hC⟩ := Sg.exists (k := k) h3.1 h3.2.1 h3.2.2.2.1 h3.2.2.2.2.1 h3.2.2.2.2.2
  rw [dv_app, dv_eq I k xy h1 hA, dv_eq I k xz h2 hB, dv_eq I k zy h3 hC]
  exact Sg.flat I big h1.2.2.2.1 h1.2.2.2.2.1 h2.2.2.2.2.1 h1.2.2.2.2.2 h2.2.2.2.2.2 h3.2.2.2.2.2
    (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
    hA hB hC w w0 (hk k h)

/-- a detour compares with staying -/
theorem Lk.back {x y : Point (Submodule Kᵐᵒᵖ V)} (h : ¬ H.excl.perp x y) : H.Lk (Seq.nil x) (Seq.back h) := by
  obtain ⟨P, Q, hp⟩ := exists_AP I h
  have := Lk.tri I big (H.excl.irrefl x) h (fun k => h (H.excl.symm k)) (P := P) (Q := P) (R := Q)
    ⟨hp.1, hp.1, rfl, hp.2.2.2.1, hp.2.2.2.1, hp.2.2.2.1⟩ hp
    ⟨hp.2.1, hp.1, hp.2.2.1.symm, hp.2.2.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2.symm⟩
  rwa [Seq.step_self] at this

theorem Lk.refl {x y : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) : H.Lk U U := by
  refine Seq.ind (P := fun {x y} (U : H.excl.Seq x y) => H.Lk U U) ?_ ?_ U
  · intro x
    exact fun w w0 w1 => ⟨0, fun k _ => Cm.refl (by
      show w ≤ √(H.pi (Seq.nil x))
      rw [show H.pi (Seq.nil x) = 1 from rfl, Real.sqrt_one]; exact w1.le)⟩
  · intro x y z h S _ ih
    obtain ⟨P, Q, R, h1, h2, h3⟩ := exists_tri I h (H.excl.irrefl x) h (Or.inl rfl)
    have := Lk.tri I big h (H.excl.irrefl x) h h1 h2 h3
    exact (this.trans this.symm).app I big ih

/-- **related sequences compare at all sizes below one** -/
theorem Lk.of_eqv {x y : Point (Submodule Kᵐᵒᵖ V)} {U W : H.excl.Seq x y} (h : Seq.Eqv U W) : H.Lk U W := by
  induction h with
  | refl U => exact Lk.refl I big U
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | ins P S xy xz zy i =>
    obtain ⟨_, _, _, h1, h2, h3⟩ := exists_tri I xy xz zy i
    have := (Lk.tri I big xy xz zy h1 h2 h3).app I big (Lk.refl I big S)
    rw [Seq.app_assoc] at this
    exact (Lk.refl I big P).app I big this

/-- sequences of the same size that compare at all sizes below one are related -/
theorem Lk.eqv {x y : Point (Submodule Kᵐᵒᵖ V)} {U W : H.excl.Seq x y} (h : H.Lk U W) (e : H.sz U = H.sz W) :
    Seq.Eqv U W := by
  by_cases s1 : H.sz U < 1
  · obtain ⟨k, hk⟩ := h _ (sz_pos I U) s1
    have c1 := dv_lift I big k U
    have c2 := dv_lift I big k W
    rw [← e] at c2
    exact (c1.trans ((hk k le_rfl).trans c2.symm)).eqv I big rfl e
  · -- no steps
    have len0 : ∀ {W : H.excl.Seq x y}, 1 ≤ H.sz W → W.length = 0 := by
      intro W h1
      by_contra n
      have h2 := pi_lt_one I W n
      have : H.sz W < 1 := by unfold sz; rw [Real.sqrt_lt' one_pos]; simpa using h2
      linarith
    push Not at s1
    have n1 := len0 s1
    have n2 := len0 (W := W) (by rw [← e]; exact s1)
    cases U with
    | nil => rw [Seq.eq_nil W n2]; exact .refl _
    | cons _ _ _ S => exact absurd n1 (Nat.succ_ne_zero _)

theorem cancel_fp {x y : Point (Submodule Kᵐᵒᵖ V)} {U W : H.excl.Seq x y} {q : ℝ} (q0 : 0 < q) (q1 : q ≤ 1)
    (h : Seq.Eqv ((H.fp x q).app U) ((H.fp x q).app W)) : Seq.Eqv U W := by
  obtain ⟨y', h', -, e⟩ := fp_spec I big x q0 q1
  have c : ∀ U : H.excl.Seq x y, H.Lk U ((H.fp x q).app U) := by
    intro U; rw [e]
    exact (Lk.back I big h').app I big (Lk.refl I big U)
  refine ((c U).trans ((Lk.of_eqv I big h).trans (c W).symm)).eqv I big ?_
  have := sz_eqv I h
  rw [sz_app I, sz_app I] at this
  exact mul_left_cancel₀ (sz_pos I _).ne' this

/-- a sequence and then the same backwards is a detour -/
theorem rev_app_self {x y : Point (Submodule Kᵐᵒᵖ V)} (A : H.excl.Seq x y) :
    Seq.Eqv (A.rev.app A) (H.fp y (H.pi A)) := by
  refine Seq.ind (P := fun {x y} (A : H.excl.Seq x y) => Seq.Eqv (A.rev.app A) (H.fp y (H.pi A))) ?_ ?_ A
  · intro x; exact (fp_one I big x).symm
  · intro x y z h S _ ih
    have h' : ¬ H.excl.perp y x := fun k => h (H.excl.symm k)
    have p0 := pr_pos I h'
    have p1 := pr_le_one I y x
    have q0 := pi_pos I S
    have q1 := pi_le_one I S
    have m1 := ((fp_back I big h').symm.right S).left S.rev
    have m2 := (fp_comm I big S.rev p0 p1).right S
    have m3 := ih.left (H.fp z (H.pr y x))
    have m4 := fp_mul I big z p0 p1 q0 q1
    rw [Seq.rev_app, Seq.rev_step, pi_app, pi_step I, pr_comm x y]
    simp only [Seq.app_assoc] at m1 m2 ⊢
    refine Seq.Eqv.trans (.of_eq ?_) (m1.trans (m2.trans (m3.trans m4)))
    unfold Seq.back; rw [Seq.app_assoc]

/-- **`Rankings.nothing_to_cancel`**, common beginnings -/
theorem cancel_left {x y z : Point (Submodule Kᵐᵒᵖ V)} (A : H.excl.Seq x y) {U W : H.excl.Seq y z}
    (h : Seq.Eqv (A.app U) (A.app W)) : Seq.Eqv U W := by
  have h1 := h.left A.rev
  have h2 := rev_app_self I big A
  rw [← Seq.app_assoc, ← Seq.app_assoc] at h1
  exact cancel_fp I big (pi_pos I A) (pi_le_one I A) ((h2.symm.right U).trans (h1.trans (h2.right W)))

/-- **`Rankings.nothing_to_cancel`**, common ends -/
theorem cancel_right {x y z : Point (Submodule Kᵐᵒᵖ V)} (A : H.excl.Seq y z) {U W : H.excl.Seq x y}
    (h : Seq.Eqv (U.app A) (W.app A)) : Seq.Eqv U W := by
  have h1 := Eqv_rev h
  rw [Seq.rev_app, Seq.rev_app] at h1
  have h2 := Eqv_rev (cancel_left I big _ h1)
  rwa [Seq.rev_rev, Seq.rev_rev] at h2

end ChainLaw.Herm
