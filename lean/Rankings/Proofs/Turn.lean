import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Rankings.Proofs.ImpliedRays
import Shared.Space.Real

/-!
# Turning a step

The main step of `Rankings.turning`: a step from `x` to `y` turns into a sequence that
begins with the step to any state that is more probable than `y`.  Many small turns cost almost nothing.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open Excl

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V}

/-- `f a + g b` with real `a`, `b` -/
def cb (f g : V) (a b : ℝ) : V := f <• (rk a : K) + g <• (rk b : K)

theorem cb_form {f g : V} (hf : H.form f f = 1) (hg : H.form g g = 1) (fg : H.form f g = 0)
    (a b c d : ℝ) : H.form (cb (K := K) f g a b) (cb (K := K) f g c d) = rk (a * c + b * d) := by
  have gf := H.symm0 fg
  unfold cb
  rw [H.add_left, H.add_right, H.add_right, H.smul_right, H.smul_right, H.smul_right, H.smul_right,
    form_rk_smul, form_rk_smul, form_rk_smul, form_rk_smul, hf, hg, fg, gf]
  simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add]
  show algebraMap ℝ K a * algebraMap ℝ K c + algebraMap ℝ K b * algebraMap ℝ K d = algebraMap ℝ K _
  rw [map_add, map_mul, map_mul]

theorem cb_perp {e f g : V} (ef : H.form e f = 0) (eg : H.form e g = 0) (a b : ℝ) :
    H.form e (cb (K := K) f g a b) = 0 := by
  unfold cb; rw [H.add_right, H.smul_right, H.smul_right, ef, eg, zero_mul, zero_mul, add_zero]

variable (H) in
/-- the step from `⟨e⟩` to `⟨e + s⟩` turns into one that begins with the step to `⟨e + r⟩` -/
def Rch (e s r : V) : Prop :=
  ∃ (hs : H.form (e + s) e ≠ 0) (hr : H.form (e + r) e ≠ 0)
    (L : H.excl.Seq (line K (e + r) (ne_left H hr)) (line K (e + s) (ne_left H hs))),
    Seq.Eqv (stp hs) ((stp hr).app L)

theorem Rch.trans {e s r t : V} (h : H.Rch e s r) (h' : H.Rch e r t) : H.Rch e s t := by
  obtain ⟨hs, hr, L, h⟩ := h
  obtain ⟨hr', ht, L', h'⟩ := h'
  exact ⟨hs, ht, L'.app L, h.trans (by rw [← Seq.app_assoc]; exact h'.right L)⟩

variable (I : H.Inner) {e : V} (he : H.form e e = 1)

include he in
omit [NormedAlgebra ℝ K] [Scalars K] in
theorem from_e {s : V} (hs : H.form e s = 0) : H.form (e + s) e = 1 := by
  rw [H.add_left, he, H.symm0 hs, add_zero]

include I in
theorem one_add_q (r : V) : (1 : K) + H.form r r ≠ 0 := by
  have : (1 : K) + H.form r r = rk (1 + H.len r ^ 2) := by
    rw [show H.form r r = rk (H.len r ^ 2) from q_eq I r]
    show 1 + algebraMap ℝ K _ = algebraMap ℝ K _
    rw [map_add, map_one]
  rw [this]
  intro k
  have := rk_zero.1 k
  have := sq_nonneg (H.len r)
  linarith

include I he

/-- one turn: the projection `r` of `s` on its ray -/
theorem Rch.one {s r : V} (hs : H.form e s = 0) (hr : H.form e r = 0) (h : H.form s r = H.form r r) :
    H.Rch e s r := by
  have a1 := from_e he hs
  have a2 := from_e he hr
  have a3 : H.form (e + s) (e + r) = 1 + H.form r r := by
    rw [H.add_left, H.add_right, H.add_right, he, hr, H.symm0 hs, h, add_zero, zero_add]
  have a4 : H.q (e + r) = 1 + H.form r r := by
    show H.form (e + r) (e + r) = _
    rw [H.add_left, H.add_right, H.add_right, he, hr, H.symm0 hr, add_zero, zero_add]
  have n := one_add_q I r
  have h1 : H.form (e + s) e ≠ 0 := by rw [a1]; exact one_ne_zero
  have h2 : H.form (e + r) e ≠ 0 := by rw [a2]; exact one_ne_zero
  have h3 : H.form (e + s) (e + r) ≠ 0 := by rw [a3]; exact n
  exact ⟨h1, h2, stp h3, stp_ins h1 h2 h3 (by rw [a3, a4, a1, a2, mul_inv_cancel₀ n, one_mul])⟩

section plane

variable {f g : V} (hf : H.form f f = 1) (hg : H.form g g = 1) (fg : H.form f g = 0)
  (ef : H.form e f = 0) (eg : H.form e g = 0)

include hf hg fg ef eg

/-- **a turn by the angle `θ` in `N` parts** -/
theorem Rch.turn (l θ : ℝ) (N : ℕ) (k : ℕ) :
    H.Rch e (cb (K := K) f g l 0) (cb (K := K) f g (l * Real.cos (θ / N) ^ k * Real.cos (k * (θ / N)))
      (l * Real.cos (θ / N) ^ k * Real.sin (k * (θ / N)))) := by
  induction k with
  | zero =>
    have : cb (K := K) f g (l * Real.cos (θ / N) ^ 0 * Real.cos ((0 : ℕ) * (θ / N)))
        (l * Real.cos (θ / N) ^ 0 * Real.sin ((0 : ℕ) * (θ / N))) = cb (K := K) f g l 0 := by
      congr 1 <;> simp
    rw [this]
    exact Rch.one I he (cb_perp ef eg _ _) (cb_perp ef eg _ _) rfl
  | succ k ih =>
    refine ih.trans (Rch.one I he (cb_perp ef eg _ _) (cb_perp ef eg _ _) ?_)
    rw [cb_form hf hg fg, cb_form hf hg fg]
    congr 1
    set x := θ / N
    set c := Real.cos x
    have e1 : Real.cos ((k + 1 : ℕ) * x) = Real.cos (k * x) * c - Real.sin (k * x) * Real.sin x := by
      rw [← Real.cos_add]; congr 1; push_cast; ring
    have e2 : Real.sin ((k + 1 : ℕ) * x) = Real.sin (k * x) * c + Real.cos (k * x) * Real.sin x := by
      rw [← Real.sin_add]; congr 1; push_cast; ring
    have h1 := Real.sin_sq_add_cos_sq (k * x)
    have h2 := Real.sin_sq_add_cos_sq x
    have h3 : Real.sin x ^ 2 = 1 - c ^ 2 := by linarith
    rw [e1, e2, pow_succ]
    linear_combination (l ^ 2 * (c ^ k) ^ 2 * c ^ 2 * (1 - c ^ 2 - Real.sin x ^ 2)) * h1 -
      (l ^ 2 * (c ^ k) ^ 2 * c ^ 2) * h2

/-- **a turn to every direction of a quarter circle, at almost no cost** -/
theorem Rch.rot {l θ ε : ℝ} (hε : 0 < ε) : ∃ c, 1 - ε < c ∧ 0 < c ∧ c ≤ 1 ∧
    H.Rch e (cb (K := K) f g l 0) (cb (K := K) f g (l * c * Real.cos θ) (l * c * Real.sin θ)) := by
  -- many parts
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (max (θ ^ 2) (θ ^ 2 / ε)))
  have N1 : (1 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have N2 : θ ^ 2 < N := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
  have N3 : θ ^ 2 / ε < N := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN
  have N0 : (0 : ℝ) < N := by linarith
  set x := θ / N with hx
  have x2 : x ^ 2 * N = θ ^ 2 / N := by rw [hx]; field_simp
  have b1 : θ ^ 2 / N < 1 := by rw [div_lt_one N0]; exact N2
  have b2 : θ ^ 2 / N < ε := by rw [div_lt_iff₀ N0]; rw [div_lt_iff₀ hε] at N3; linarith
  have x1 : x ^ 2 ≤ 1 := by
    have : x ^ 2 ≤ x ^ 2 * N := le_mul_of_one_le_right (sq_nonneg _) N1.le
    linarith
  have c1 := Real.one_sub_sq_div_two_le_cos (x := x)
  have c0 : 0 < Real.cos x := by linarith
  have low : 1 - θ ^ 2 / N / 2 ≤ Real.cos x ^ N := by
    have h1 : 1 + (N : ℝ) * (-(x ^ 2 / 2)) ≤ (1 + -(x ^ 2 / 2)) ^ N :=
      one_add_mul_le_pow (by linarith) N
    have h2 : (1 + -(x ^ 2 / 2)) ^ N ≤ Real.cos x ^ N :=
      pow_le_pow_left₀ (by linarith) (by linarith) N
    have h3 : 1 + (N : ℝ) * (-(x ^ 2 / 2)) = 1 - θ ^ 2 / N / 2 := by rw [← x2]; ring
    linarith
  have sq0 : 0 ≤ θ ^ 2 / N := by positivity
  refine ⟨Real.cos x ^ N, by linarith, pow_pos c0 N, pow_le_one₀ c0.le (Real.cos_le_one x), ?_⟩
  have h := Rch.turn I he hf hg fg ef eg l θ N N
  have : (N : ℝ) * (θ / N) = θ := by field_simp
  rwa [this] at h

/-- **every smaller length in the same direction** -/
theorem Rch.shrink {l l' : ℝ} (h0 : 0 < l') (h1 : l' ≤ l) :
    H.Rch e (cb (K := K) f g l 0) (cb (K := K) f g l' 0) := by
  have l0 : 0 < l := h0.trans_le h1
  set C := √(l' / l) with hC
  have C2 : C ^ 2 = l' / l := Real.sq_sqrt (by positivity)
  have C1 : l' / l ≤ 1 := (div_le_one l0).2 h1
  have S2 : √(1 - C ^ 2) ^ 2 = 1 - C ^ 2 := Real.sq_sqrt (by linarith)
  set S := √(1 - C ^ 2)
  have e1 : l * C ^ 2 = l' := by rw [C2]; field_simp
  refine (Rch.one I he (r := cb (K := K) f g (l * C * C) (l * C * S)) (cb_perp ef eg _ _)
    (cb_perp ef eg _ _) ?_).trans (Rch.one I he (cb_perp ef eg _ _) (cb_perp ef eg _ _) ?_)
  · rw [cb_form hf hg fg, cb_form hf hg fg]
    congr 1
    linear_combination (-(l ^ 2 * C ^ 2)) * S2
  · rw [cb_form hf hg fg, cb_form hf hg fg]
    congr 1
    rw [← e1]; ring

end plane

/-- a unit vector orthogonal to two vectors -/
theorem exists_perp_unit (big : H.Big) (u v : V) : ∃ g : V, H.form g g = 1 ∧ H.form u g = 0 ∧ H.form v g = 0 := by
  obtain ⟨t, t0, h1, h2⟩ := big u v
  obtain ⟨g, hg, e1⟩ := exists_unit I t0
  have n : (rk (H.len t) : K) ≠ 0 := fun k => (len_pos I t0).ne' (rk_zero.1 k)
  refine ⟨g, unit_form I hg, ?_, ?_⟩
  · rw [e1, H.smul_right] at h1; exact (mul_eq_zero.1 h1).resolve_right n
  · rw [e1, H.smul_right] at h2; exact (mul_eq_zero.1 h2).resolve_right n

omit he in
/-- a vector as a multiple of a unit vector, in the plane with another one -/
theorem eq_cb {s : V} (h : s ≠ 0) (g : V) :
    ∃ f : V, H.form f f = 1 ∧ s = cb (K := K) f g (H.len s) 0 ∧ ∀ v, H.form v s = 0 → H.form v f = 0 := by
  obtain ⟨f, hf, e1⟩ := exists_unit I h
  have n : (rk (H.len s) : K) ≠ 0 := fun k => (len_pos I h).ne' (rk_zero.1 k)
  refine ⟨f, unit_form I hf, ?_, fun v hv => ?_⟩
  · unfold cb
    have : (rk 0 : K) = 0 := map_zero _
    rw [this, smul_zero', add_zero]; exact e1
  · rw [e1, H.smul_right] at hv; exact (mul_eq_zero.1 hv).resolve_right n

/-- **The main step of `Rankings.turning`**: every state `⟨e + s'⟩` with `s'` shorter than `s` can be put at the
    beginning. -/
theorem Rch.all (big : H.Big) {s s' : V} (hs : H.form e s = 0) (hs' : H.form e s' = 0) (s0 : s' ≠ 0)
    (lt : H.len s' < H.len s) : H.Rch e s s' := by
  have sn : s ≠ 0 := fun k => by
    rw [k, (len_zero I).2 rfl] at lt; exact absurd (len_nonneg s') (not_le.2 lt)
  -- the direction of `s`
  obtain ⟨f, hf, es, pf⟩ := eq_cb I sn (0 : V)
  have ef := pf e hs
  obtain ⟨f', hf', es', pf'⟩ := eq_cb I s0 (0 : V)
  have ef' := pf' e hs'
  set l := H.len s
  set l' := H.len s'
  have l0 : 0 < l := len_pos I sn
  have l0' : 0 < l' := len_pos I s0
  have cb0 : ∀ (f g g' : V) (a : ℝ), cb (K := K) f g a 0 = cb (K := K) f g' a 0 := by
    intro f g g' a; unfold cb
    have : (rk 0 : K) = 0 := map_zero _
    rw [this, smul_zero', smul_zero']
  -- `f' = f α + g β` with a unit vector `g` orthogonal to `f`
  obtain ⟨g, b, a, f₁, hg, fg, eg, hf₁, f₁g, ef₁, e1, ab⟩ : ∃ (g : V) (b a : ℝ) (f₁ : V), H.form g g = 1 ∧
      H.form f g = 0 ∧ H.form e g = 0 ∧ H.form f₁ f₁ = 1 ∧ H.form g f₁ = 0 ∧ H.form e f₁ = 0 ∧
      f' = cb (K := K) g f₁ b a ∧ b ^ 2 + a ^ 2 = 1 := by
    set α := H.form f f' with hα
    set t := f' - f <• α with ht
    have ft : H.form f t = 0 := by rw [ht, H.sub_right, H.smul_right, hf, one_mul, sub_self]
    have et : H.form e t = 0 := by rw [ht, H.sub_right, H.smul_right, ef, ef', zero_mul, sub_zero]
    have e2 : f' = t + f <• α := by rw [ht, sub_add_cancel]
    -- a unit vector on the ray of `f α`
    obtain ⟨f₁, hf₁, a, ea, pf₁⟩ : ∃ f₁ : V, H.form f₁ f₁ = 1 ∧ ∃ a : ℝ, f <• α = f₁ <• (rk a : K) ∧
        ∀ v, H.form v f = 0 → H.form v f₁ = 0 := by
      by_cases k : f <• α = 0
      · refine ⟨f, hf, 0, ?_, fun v hv => hv⟩
        have : (rk 0 : K) = 0 := map_zero _
        rw [this, smul_zero', k]
      · obtain ⟨f₁, h1, h2⟩ := exists_unit I k
        have n : (rk (H.len (f <• α)) : K) ≠ 0 := fun k' => (len_pos I k).ne' (rk_zero.1 k')
        refine ⟨f₁, unit_form I h1, _, h2, fun v hv => ?_⟩
        have : H.form v (f <• α) = 0 := by rw [H.smul_right, hv, zero_mul]
        rw [h2, H.smul_right] at this
        exact (mul_eq_zero.1 this).resolve_right n
    obtain ⟨g, hg, b, eb, pg⟩ : ∃ g : V, H.form g g = 1 ∧ ∃ b : ℝ, t = g <• (rk b : K) ∧
        H.form f g = 0 ∧ H.form e g = 0 := by
      by_cases k : t = 0
      · obtain ⟨g, h1, h2, h3⟩ := exists_perp_unit I he big f e
        refine ⟨g, h1, 0, ?_, h2, h3⟩
        have : (rk 0 : K) = 0 := map_zero _
        rw [this, smul_zero', k]
      · obtain ⟨g, h1, h2⟩ := exists_unit I k
        have n : (rk (H.len t) : K) ≠ 0 := fun k' => (len_pos I k).ne' (rk_zero.1 k')
        rw [h2, H.smul_right] at ft et
        exact ⟨g, unit_form I h1, _, h2, (mul_eq_zero.1 ft).resolve_right n,
          (mul_eq_zero.1 et).resolve_right n⟩
    have gf₁ := pf₁ g (H.symm0 pg.1)
    have e3 : f' = cb (K := K) g f₁ b a := by unfold cb; rw [← eb, ← ea]; exact e2
    refine ⟨g, b, a, f₁, hg, pg.1, pg.2, hf₁, gf₁, pf₁ e ef, e3, ?_⟩
    have := hf'
    rw [e3, cb_form hg hf₁ gf₁] at this
    have := rk_inj (K := K) (this.trans (map_one (algebraMap ℝ K)).symm)
    linarith
  -- the angle of `f'`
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
  -- a quarter circle to `g`, then to `f'`, then the length
  set ε := (1 - l' / l) / 2 with hε
  have r1 : l' / l < 1 := (div_lt_one l0).2 lt
  have ε0 : 0 < ε := by linarith
  obtain ⟨c, c1, c0, -, q1⟩ := Rch.rot I he hf hg fg ef eg (l := l) (θ := Real.pi / 2) ε0
  obtain ⟨c', c1', c0', -, q2⟩ := Rch.rot I he hg hf₁ f₁g eg ef₁ (l := l * c) (θ := θ) ε0
  have q1 : H.Rch e s (cb (K := K) g f₁ (l * c) 0) := by
    have e2 : cb (K := K) f g (l * c * Real.cos (Real.pi / 2)) (l * c * Real.sin (Real.pi / 2)) =
        cb (K := K) g f₁ (l * c) 0 := by
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, mul_zero, mul_one]
      unfold cb
      have : (rk 0 : K) = 0 := map_zero _
      rw [this, smul_zero', smul_zero', zero_add, add_zero]
    rw [e2, cb0 f g 0, ← es] at q1; exact q1
  have q2 : H.Rch e (cb (K := K) g f₁ (l * c) 0) (cb (K := K) f' g (l * c * c') 0) := by
    have e2 : cb (K := K) g f₁ (l * c * c' * Real.cos θ) (l * c * c' * Real.sin θ) =
        cb (K := K) f' g (l * c * c') 0 := by
      have z : (rk 0 : K) = 0 := map_zero _
      have m : ∀ x y : ℝ, (rk (x * y) : K) = rk y * rk x := fun x y => by
        show algebraMap ℝ K (x * y) = algebraMap ℝ K y * algebraMap ℝ K x
        rw [← map_mul, mul_comm]
      rw [← h1, ← h2, e1]
      unfold cb
      rw [z, smul_zero', add_zero, m (l * c * c') b, m (l * c * c') a, smul_mul, smul_mul, ← smul_add]
    rwa [e2] at q2
  -- a unit vector orthogonal to `f'`
  obtain ⟨g', hg', fg', eg'⟩ := exists_perp_unit I he big f' e
  have big' : l' ≤ l * c * c' := by
    have h3 : (1 - ε) * (1 - ε) ≤ c * c' := by
      have : 0 ≤ 1 - ε := by
        have : 0 < l' / l := by positivity
        linarith
      exact mul_le_mul c1.le c1'.le this c0.le
    have h4 : l' / l ≤ (1 - ε) * (1 - ε) := by nlinarith [sq_nonneg ε]
    have h5 : l' = l * (l' / l) := by field_simp
    rw [h5, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans h3) l0.le
  have q3 := Rch.shrink I he hf' hg' fg' ef' eg' l0' big'
  rw [cb0 f' g' g, cb0 f' g' 0, ← es'] at q3
  exact (q1.trans q2).trans q3

end ChainLaw.Herm
