import Rankings.Proofs.ToRules
import Shared.Space.AmemiyaAraki

/-!
# When every ray is a state

`Rankings.every_ray`: every ray of the complete space is a state if and only
if the ranking has no gaps and the exclusion of every set of states leaves a state.
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped RightActions

namespace ChainLaw.Excl

open Herm RightMul

variable {X : Type u} {E : Excl X} {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} {C : Subfield K} {H₀ : AddSubgroup V} {φ : X → V}
  (M : E.IsSpace H C H₀ φ) {a : X} {R : E.Ranking a}

include M

omit [Scalars K] [NormedAlgebra ℝ K] in
omit M in
variable (φ) in
/-- every ray is a state -/
def AllRays (K : Type*) {V : Type*} [NormedDivisionRing K] [AddCommGroup V] [Module Kᵐᵒᵖ V] (φ : X → V) : Prop :=
  ∀ v, v ≠ 0 → ∃ x, ∃ q : K, v = φ x <• q

/-- a step from `a` is ranked by the Born weight -/
theorem step_ge (B : R.IsBornBy H φ) {y m : X} (hy : ¬ E.perp a y) (hm : ¬ E.perp a m) :
    R.ge (Seq.step hy).fr (Seq.step hm).fr ↔ bw H φ a m ≤ bw H φ a y := by
  rw [B]
  show (Seq.step hm).val _ ≤ (Seq.step hy).val _ ↔ _
  rw [Seq.val_step _ _ M.bw_self, Seq.val_step _ _ M.bw_self]

/-- the lines through `a` in terms of an orthogonal state -/
theorem line_eq_perp (rich : E.Rich) {b : X} (ba : b ≠ a) : ∃ c, E.perp a c ∧ E.Line a b = E.Line a c := by
  obtain ⟨c, h1, h2, h3⟩ := rich.leaves ba
  refine ⟨c, E.symm h1, Set.ext fun z => ⟨fun h t ta tc => h t ta ?_, fun h t ta tb => h t ta ?_⟩⟩
  · exact E.symm ((h3 t ta).1 (E.symm tc))
  · exact E.symm ((h3 t ta).2 (E.symm tb))

omit [Scalars K] in
/-- a state whose vector is a combination of those of `a` and `b` is on their line -/
theorem mem_line {b y : X} {p q : K} (e : φ y = φ a <• p + φ b <• q) : y ∈ E.Line a b := by
  intro t ta tb
  rw [M.perp, e, H.add_right, H.smul_right, H.smul_right, (M.perp t a).1 ta, (M.perp t b).1 tb, zero_mul, zero_mul, add_zero]

/-- a state of a line at a given distance, for a number of `C` -/
theorem exists_on {b : X} (ab : E.perp a b) {c : K} (hc : c ∈ C) : ∃ y, y ∈ E.Line a b ∧ ¬ E.perp a y ∧
    bw H φ a y = H.len (φ a) ^ 2 / (H.len (φ a) ^ 2 + (H.len (φ b) * ‖c‖) ^ 2) := by
  have hx := M.mem a
  have hb := M.mem b
  have o := (M.perp a b).1 ab
  have h1 : φ a + φ b <• c ∈ H₀ := add_mem hx.1 (M.smul_mem _ hb.1 c hc)
  have f1 : H.form (φ a) (φ a + φ b <• c) = rk (H.len (φ a) ^ 2) := by
    rw [H.add_right, H.smul_right, o, zero_mul, add_zero]; exact q_eq M.inner _
  have p1 := len_pos M.inner hx.2
  have p0 : (rk (H.len (φ a) ^ 2) : K) ≠ 0 := rk_ne (by positivity)
  have n : φ a + φ b <• c ≠ 0 := fun k => by rw [k, H.zero_right] at f1; exact p0 f1.symm
  obtain ⟨y, d, -, e⟩ := M.ray _ h1 n
  have d0 : d ≠ 0 := fun k => n (by rw [e, k, smul_zero'])
  have e2 : bw H φ a y = H.wt (φ a) (φ a + φ b <• c) := by
    have := wt_smul (H := H) (u := φ a) (v := φ y) one_ne_zero d0
    rw [smul_one', ← e] at this; exact this.symm
  refine ⟨y, mem_line M (p := d⁻¹) (q := c * d⁻¹) ?_, fun k => ?_, ?_⟩
  · have : φ y = (φ a + φ b <• c) <• d⁻¹ := by rw [e, ← smul_mul, mul_inv_cancel₀ d0, smul_one']
    rw [this, smul_add, smul_mul]
  · rw [M.perp] at k
    rw [e, H.smul_right, k, zero_mul] at f1; exact p0 f1.symm
  · rw [e2]
    unfold wt
    have q2 : H.q (φ a + φ b <• c) = rk (H.len (φ a) ^ 2 + (H.len (φ b) * ‖c‖) ^ 2) := by
      rw [H.q_add (by rw [H.smul_right, o, zero_mul]), q_eq M.inner, q_eq M.inner, len_smul M.inner]
      exact (map_add (algebraMap ℝ K) _ _).symm
    rw [f1, q_eq M.inner, q2, rk_norm, rk_norm, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp

/-! ### If every ray is a state -/

omit M in
/-- the numbers of a line fill the interval, if the real numbers are in `C` -/
theorem exists_weight (M : E.IsSpace H C H₀ φ) (real : ∀ r : ℝ, (rk r : K) ∈ C) {b : X} (ab : E.perp a b) {r : ℝ}
    (r0 : 0 < r) (r1 : r ≤ 1) : ∃ y, y ∈ E.Line a b ∧ ¬ E.perp a y ∧ bw H φ a y = r := by
  have la := len_pos M.inner (M.mem a).2
  have lb := len_pos M.inner (M.mem b).2
  have i : 0 ≤ 1 / r - 1 := by rw [sub_nonneg, le_div_iff₀ r0]; linarith
  obtain ⟨y, h1, h2, h3⟩ := exists_on M ab (real (H.len (φ a) * √(1 / r - 1) / H.len (φ b)))
  refine ⟨y, h1, h2, ?_⟩
  rw [h3, rk_norm, abs_of_nonneg (by positivity)]
  have : (H.len (φ b) * (H.len (φ a) * √(1 / r - 1) / H.len (φ b))) ^ 2 = H.len (φ a) ^ 2 * (1 / r - 1) := by
    rw [mul_div_cancel₀ _ lb.ne', mul_pow, Real.sq_sqrt i]
  rw [this]; field_simp; ring

/-- the space is all of `V`, up to scalars -/
theorem AllRays.real (h : AllRays K φ) {b : X} (ab : E.perp a b) (r : ℝ) : (rk r : K) ∈ C := by
  -- the vector `φ a + φ b r`
  by_cases r0 : r = 0
  · rw [r0, rk_z]; exact zero_mem C
  have ha := M.mem a
  have hb := M.mem b
  have o := (M.perp a b).1 ab
  have n : φ a + φ b <• (rk r : K) ≠ 0 := fun k => by
    have : H.form (φ a) (φ a + φ b <• (rk r : K)) = H.q (φ a) := by
      rw [H.add_right, H.smul_right, o, zero_mul, add_zero]; rfl
    rw [k, H.zero_right] at this; exact H.q_ne ha.2 this.symm
  obtain ⟨y, q, e⟩ := h _ n
  have q0 : q ≠ 0 := fun k => n (by rw [e, k, smul_zero'])
  have hy := M.mem y
  -- the quotient of the two components
  have f1 : H.form (φ a) (φ y) * q = H.q (φ a) := by
    rw [← H.smul_right, ← e, H.add_right, H.smul_right, o, zero_mul, add_zero]; rfl
  have f2 : H.form (φ b) (φ y) * q = H.q (φ b) * rk r := by
    rw [← H.smul_right, ← e, H.add_right, H.symm0 o, zero_add, H.smul_right]; rfl
  have qa := H.q_ne ha.2
  have qb := H.q_ne hb.2
  have m1 := M.form_mem _ ha.1 _ hy.1
  have m2 := M.form_mem _ hb.1 _ hy.1
  have m3 : H.q (φ a) ∈ C := M.form_mem _ ha.1 _ ha.1
  have m4 : H.q (φ b) ∈ C := M.form_mem _ hb.1 _ hb.1
  have a0 : H.form (φ a) (φ y) ≠ 0 := fun k => by rw [k, zero_mul] at f1; exact qa f1.symm
  have qe : q = (H.form (φ a) (φ y))⁻¹ * H.q (φ a) := by rw [← f1, inv_mul_cancel_left₀ a0]
  have re : rk r = (H.q (φ b))⁻¹ * (H.form (φ b) (φ y) * q) := by rw [f2, inv_mul_cancel_left₀ qb]
  rw [re, qe]
  exact mul_mem (inv_mem m4) (mul_mem m2 (mul_mem (inv_mem m1) m3))

/-- **If every ray is a state, the ranking has no gaps.** -/
theorem AllRays.noGaps (rich : E.Rich) (h : AllRays K φ) (B : R.IsBornBy H φ) : R.NoGaps := by
  obtain ⟨b, ab⟩ : ∃ b, E.perp a b := by
    obtain ⟨b, c, _, _, bc, -⟩ := rich.four
    by_cases k : a = b
    · exact ⟨c, by rw [k]; exact bc⟩
    · obtain ⟨w, h1, -, -⟩ := rich.leaves (Ne.symm k)
      exact ⟨w, E.symm h1⟩
  have real := h.real M ab
  refine ⟨b, fun k => E.irrefl a (by rw [k] at ab; exact ab), ?_⟩
  intro on le
  rintro S ⟨y₀, h0⟩ hS ⟨m, hm, low⟩
  -- the infimum of the weights
  set P := (fun y => bw H φ a y) '' S with hP
  have ne : P.Nonempty := ⟨_, y₀, h0, rfl⟩
  have lb : ∀ r ∈ P, bw H φ a m ≤ r := by
    rintro _ ⟨y, hy, rfl⟩
    exact (step_ge M B (hS y hy).2 hm.2).1 (low y hy (hS y hy).2 hm.2)
  have bd : BddBelow P := ⟨_, lb⟩
  have r0 : 0 < sInf P := (M.bw_pos hm.2).trans_le (le_csInf ne lb)
  have r1 : sInf P ≤ 1 := (csInf_le bd ⟨y₀, h0, rfl⟩).trans (M.bw_le_one _ _)
  obtain ⟨z, z1, z2, z3⟩ := exists_weight M real ab r0 r1
  refine ⟨z, ⟨z1, z2⟩, fun y hy hy' _ => (step_ge M B hy' z2).2 ?_, fun m' hm' low' _ _ => (step_ge M B z2 hm'.2).2 ?_⟩
  · rw [z3]; exact csInf_le bd ⟨y, hy, rfl⟩
  · rw [z3]
    refine le_csInf ne ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (step_ge M B (hS y hy).2 hm'.2).1 (low' y hy (hS y hy).2 hm'.2)

/-- **If every ray is a state, the exclusion of every set of states leaves a state.** -/
theorem AllRays.leaves (h : AllRays K φ) : E.LeavesSets := by
  intro S x hx
  obtain ⟨p, q, e, h1, h2⟩ := split M.inner M.complete (φ '' S) (φ x)
  have cancel : ∀ {u w : V} {k : K}, k ≠ 0 → H.form u (w <• k) = 0 → H.form u w = 0 := fun {u w k} k0 h => by
    rw [H.smul_right] at h; exact (mul_eq_zero.1 h).resolve_right k0
  have xq : ∀ y, (∀ s ∈ S, E.perp s y) → H.form (φ y) q = 0 := fun y hy => h2 _ (by
    rintro _ ⟨s, hs, rfl⟩; exact (M.perp s y).1 (hy s hs))
  have p0 : p ≠ 0 := by
    rintro rfl
    apply hx
    intro y hy
    rw [M.perp, e, zero_add]
    exact H.symm0 (xq y hy)
  obtain ⟨w, k, hw⟩ := h p p0
  have k0 : k ≠ 0 := fun h => p0 (by rw [hw, h, smul_zero'])
  have pp : ∀ y, H.form (φ y) p = 0 ↔ H.form (φ y) (φ w) = 0 := fun y =>
    ⟨fun h => cancel k0 (by rw [← hw]; exact h), fun h => by rw [hw, H.smul_right, h, zero_mul]⟩
  refine ⟨w, fun s hs => (M.perp s w).2 ((pp s).1 (h1 _ ⟨s, hs, rfl⟩)), fun k' => ?_, fun y hy => ?_⟩
  · -- `⟨p, φ x⟩ = ⟨p, p⟩`
    have h3 : H.form (φ x) p = 0 := (pp x).2 ((M.perp x w).1 k')
    have h4 : H.form p q = 0 := h2 p h1
    have h5 : H.form p p = 0 := by
      have := H.symm0 h3
      rw [e, H.add_right, h4, add_zero] at this; exact this
    exact p0 (H.aniso _ h5)
  · rw [M.perp, M.perp]
    have h3 : H.form (φ y) (φ x) = H.form (φ y) p := by rw [e, H.add_right, xq y hy, add_zero]
    constructor
    · intro h; exact H.symm0 (by rw [h3]; exact (pp y).2 (H.symm0 h))
    · intro h; exact H.symm0 ((pp y).1 (by rw [← h3]; exact H.symm0 h))

/-! ### The converse -/

/-- **Without gaps `C` contains the real numbers.** -/
theorem NoGaps.real (rich : E.Rich) (g : R.NoGaps) (B : R.IsBornBy H φ) (r : ℝ) : (rk r : K) ∈ C := by
  obtain ⟨b, ba, g⟩ := g
  obtain ⟨c, ac, line⟩ := line_eq_perp M rich ba
  have ha := M.mem a
  have hc := M.mem c
  have la := len_pos M.inner ha.2
  have lc := len_pos M.inner hc.2
  -- the weights are dense
  have dense : ∀ s t : ℝ, 0 < s → s < t → t ≤ 1 → ∃ y, y ∈ E.Line a b ∧ ¬ E.perp a y ∧ s < bw H φ a y ∧ bw H φ a y < t := by
    intro s t s0 st t1
    have t0 := s0.trans st
    -- two bounds for the number
    set u := H.len (φ a) * √(1 / t - 1) / H.len (φ c) with hu
    set v := H.len (φ a) * √(1 / s - 1) / H.len (φ c) with hv
    have i1 : 0 ≤ 1 / t - 1 := by rw [sub_nonneg, le_div_iff₀ t0]; linarith
    have i2 : 1 / t - 1 < 1 / s - 1 := by have := one_div_lt_one_div_of_lt s0 st; linarith
    have uv : u < v := by
      rw [hu, hv]
      have := Real.sqrt_lt_sqrt i1 i2
      gcongr
    have u0 : 0 ≤ u := by positivity
    obtain ⟨d, hd, l⟩ := M.dense_C (rk ((u + v) / 2)) ((v - u) / 2) (by linarith)
    have n1 : ‖(rk ((u + v) / 2) : K)‖ = (u + v) / 2 := by rw [rk_norm, abs_of_pos (by linarith)]
    have d1 : ‖d‖ < v := by
      have := norm_le_norm_add_norm_sub' d (rk ((u + v) / 2))
      rw [n1, norm_sub_rev] at this; linarith
    have d2 : u < ‖d‖ := by
      have := norm_le_norm_add_norm_sub' (rk ((u + v) / 2)) d
      rw [n1] at this; linarith
    obtain ⟨y, h1, h2, h3⟩ := exists_on M ac hd
    have sq : ∀ {x : ℝ}, 0 < x → x ≤ 1 → (H.len (φ c) * (H.len (φ a) * √(1 / x - 1) / H.len (φ c))) ^ 2 = H.len (φ a) ^ 2 * (1 / x - 1) := by
      intro x x0 x1
      have i : 0 ≤ 1 / x - 1 := by rw [sub_nonneg, le_div_iff₀ x0]; linarith
      rw [mul_div_cancel₀ _ lc.ne', mul_pow, Real.sq_sqrt i]
    refine ⟨y, by rw [line]; exact h1, h2, ?_, ?_⟩
    · have h4 : (H.len (φ c) * ‖d‖) ^ 2 < H.len (φ a) ^ 2 * (1 / s - 1) := by
        rw [← sq s0 (st.le.trans t1)]; exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left d1 lc) (by positivity) two_ne_zero
      rw [h3, lt_div_iff₀ (by positivity)]
      have h5 : s * (H.len (φ a) ^ 2 + H.len (φ a) ^ 2 * (1 / s - 1)) = H.len (φ a) ^ 2 := by field_simp; ring
      have := mul_lt_mul_of_pos_left h4 s0
      nlinarith
    · have h4 : H.len (φ a) ^ 2 * (1 / t - 1) < (H.len (φ c) * ‖d‖) ^ 2 := by
        rw [← sq t0 t1]; exact pow_lt_pow_left₀ (mul_lt_mul_of_pos_left d2 lc) (by positivity) two_ne_zero
      rw [h3, div_lt_iff₀ (by positivity)]
      have h5 : t * (H.len (φ a) ^ 2 + H.len (φ a) ^ 2 * (1 / t - 1)) = H.len (φ a) ^ 2 := by field_simp; ring
      have := mul_lt_mul_of_pos_left h4 t0
      nlinarith
  -- so they are all numbers of the interval
  have full : ∀ s : ℝ, 0 < s → s < 1 → ∃ y, y ∈ E.Line a b ∧ ¬ E.perp a y ∧ bw H φ a y = s := by
    intro s s0 s1
    by_contra no
    push Not at no
    set S : Set X := {y | (y ∈ E.Line a b ∧ ¬ E.perp a y) ∧ s < bw H φ a y} with hS
    obtain ⟨y₀, p1, p2, p3, -⟩ := dense s 1 s0 s1 le_rfl
    obtain ⟨m₀, q1, q2, -, q3⟩ := dense (s / 2) s (by positivity) (by linarith) s1.le
    obtain ⟨m, m1, m2, m3⟩ := g S ⟨y₀, ⟨p1, p2⟩, p3⟩ (fun y hy => hy.1)
      ⟨m₀, ⟨q1, q2⟩, fun y hy hy' _ => (step_ge M B hy' q2).2 (q3.trans hy.2).le⟩
    have low : bw H φ a m ≤ s := by
      by_contra k
      push Not at k
      obtain ⟨y, r1, r2, r3, r4⟩ := dense s (bw H φ a m) s0 k (M.bw_le_one _ _)
      have := (step_ge M B r2 m1.2).1 (m2 y ⟨⟨r1, r2⟩, r3⟩ r2 m1.2)
      linarith
    have low : bw H φ a m < s := lt_of_le_of_ne low (no m m1.1 m1.2)
    obtain ⟨m', r1, r2, r3, r4⟩ := dense (bw H φ a m) s (M.bw_pos m1.2) low s1.le
    have := (step_ge M B m1.2 r2).1 (m3 m' ⟨r1, r2⟩ (fun y hy hy' _ => (step_ge M B hy' r2).2 (r4.trans hy.2).le) m1.2 r2)
    linarith
  -- every positive real number is a norm from `C`
  have pos : ∀ t : ℝ, 0 < t → (rk t : K) ∈ C := by
    intro t t0
    obtain ⟨y, y1, y2, y3⟩ := full (1 / (1 + t)) (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
    rw [line] at y1
    have sy := M.line_span ac y1
    have hy := M.mem y
    have o := (M.perp a c).1 ac
    -- the components of `φ y`
    set p := H.co (φ a) (φ y)
    set q := H.co (φ c) (φ y)
    have hp : p ∈ C := M.co_mem ha.1 hy.1
    have hq : q ∈ C := M.co_mem hc.1 hy.1
    have e : φ y = φ a <• p + φ c <• q := by
      obtain ⟨p', q', e⟩ := sy
      have h1 : p = p' := by
        show H.co _ _ = _
        rw [e]
        apply H.co_of ha.2
        rw [add_sub_cancel_left, H.smul_right, o, zero_mul]
      have h2 : q = q' := by
        show H.co _ _ = _
        rw [e]
        apply H.co_of hc.2
        rw [add_sub_cancel_right, H.smul_right, H.symm0 o, zero_mul]
      rw [h1, h2]; exact e
    have p0 : p ≠ 0 := by
      intro k
      rw [k, smul_zero', zero_add] at e
      exact y2 ((M.perp a y).2 (by rw [e, H.smul_right, o, zero_mul]))
    have qs : H.len (φ y) ^ 2 = (H.len (φ a) * ‖p‖) ^ 2 + (H.len (φ c) * ‖q‖) ^ 2 := by
      apply rk_inj (K := K)
      rw [← q_eq M.inner]
      nth_rw 1 [e]
      rw [H.q_add (by rw [H.smul_left, H.smul_right, o, zero_mul, mul_zero]), q_eq M.inner, q_eq M.inner,
        len_smul M.inner, len_smul M.inner]
      exact (map_add (algebraMap ℝ K) _ _).symm
    have np := norm_pos_iff.2 p0
    have w1 : bw H φ a y = (H.len (φ a) * ‖p‖) ^ 2 / H.len (φ y) ^ 2 := by
      show H.wt _ _ = _
      have f1 : H.form (φ a) (φ y) = H.q (φ a) * p := (mul_inv_cancel_left₀ (H.q_ne ha.2) _).symm
      have ly := len_pos M.inner hy.2
      unfold wt
      rw [f1, q_eq M.inner, q_eq M.inner, norm_mul, rk_norm, rk_norm, abs_of_pos (by positivity), abs_of_pos (by positivity)]
      field_simp
    rw [w1, qs, div_eq_div_iff (by positivity) (by positivity), one_mul] at y3
    have te : t = (‖p‖ ^ 2)⁻¹ * (H.len (φ a) ^ 2)⁻¹ * (H.len (φ c) ^ 2 * ‖q‖ ^ 2) := by field_simp; nlinarith
    -- all factors are in `C`
    have n1 : ∀ z ∈ C, (rk (‖z‖ ^ 2) : K) ∈ C := fun z hz => by
      rw [← star_mul_self]; exact mul_mem (M.star_mem z hz) hz
    have n2 : ∀ x, (rk (H.len (φ x) ^ 2) : K) ∈ C := fun x => by
      rw [← q_eq M.inner]; exact M.form_mem _ (M.mem x).1 _ (M.mem x).1
    have inv : ∀ {z : ℝ}, (rk z : K) ∈ C → (rk z⁻¹ : K) ∈ C := fun {z} h => by
      have : (rk z⁻¹ : K) = (rk z)⁻¹ := map_inv₀ (algebraMap ℝ K) z
      rw [this]; exact inv_mem h
    rw [te, rk_mul, rk_mul, rk_mul]
    exact mul_mem (mul_mem (inv (n1 p hp)) (inv (n2 a))) (mul_mem (n2 c) (n1 q hq))
  rcases lt_trichotomy r 0 with h | h | h
  · have := neg_mem (pos (-r) (by linarith))
    have e : -(rk (-r) : K) = rk r := by
      show -algebraMap ℝ K (-r) = _; rw [map_neg, neg_neg]
    rwa [e] at this
  · rw [h, rk_z]; exact zero_mem C
  · exact pos r h

/-- **Without gaps `C = K`.** -/
theorem NoGaps.top [FiniteDimensional ℝ K] (rich : E.Rich) (g : R.NoGaps) (B : R.IsBornBy H φ) (z : K) : z ∈ C := by
  have real := NoGaps.real M rich g B
  let S : Submodule ℝ K :=
    { carrier := C
      add_mem' := fun h h' => add_mem h h'
      zero_mem' := zero_mem C
      smul_mem' := fun r x hx => by rw [Algebra.smul_def]; exact mul_mem (real r) hx }
  have closed : IsClosed (S : Set K) := S.closed_of_finiteDimensional
  have : z ∈ closure (S : Set K) := Metric.mem_closure_iff.2 fun ε hε => by
    obtain ⟨c, hc, l⟩ := M.dense_C z ε hε
    exact ⟨c, hc, by rw [dist_eq_norm]; exact l⟩
  rwa [closed.closure_eq] at this

/-- **If there are no gaps and the exclusion of every set of states leaves a state, every ray is a state.** -/
theorem allRays_of [FiniteDimensional ℝ K] (rich : E.Rich) (g : R.NoGaps) (B : R.IsBornBy H φ) (l : E.LeavesSets) : AllRays K φ := by
  have top := NoGaps.top M rich g B
  let S₀ : Submodule Kᵐᵒᵖ V :=
    { carrier := H₀
      add_mem' := fun h h' => add_mem h h'
      zero_mem' := zero_mem H₀
      smul_mem' := fun q x hx => by
        have := M.smul_mem x hx q.unop (top _)
        rwa [MulOpposite.op_unop] at this }
  have proj : H.Projects S₀ := by
    intro S hS g hg
    by_cases g0 : g = 0
    · exact ⟨0, zero_mem _, fun s _ => H.zero_right s, fun y _ _ => by rw [g0, sub_zero, H.zero_right]⟩
    obtain ⟨x, c, hc, e⟩ := M.ray g hg g0
    have c0 : c ≠ 0 := fun k => g0 (by rw [e, k, smul_zero'])
    -- the states of the vectors of `S`
    let S' : Set X := {s | ∃ v ∈ S, ∃ q : K, q ≠ 0 ∧ v = φ s <• q}
    have eq : ∀ y : V, (∀ s ∈ S', H.form (φ s) y = 0) ↔ ∀ v ∈ S, H.form v y = 0 := by
      intro y
      constructor
      · intro h v hv
        by_cases v0 : v = 0
        · rw [v0, H.zero_left]
        obtain ⟨s, q, -, e⟩ := M.ray v (hS hv) v0
        have q0 : q ≠ 0 := fun k => v0 (by rw [e, k, smul_zero'])
        rw [e, H.smul_left, h s ⟨v, hv, q, q0, e⟩, mul_zero]
      · rintro h s ⟨v, hv, q, q0, e⟩
        have := h v hv
        rw [e, H.smul_left] at this
        exact (mul_eq_zero.1 this).resolve_left (star_ne_zero.2 q0)
    have eqs : ∀ t, (∀ s ∈ S', E.perp s t) ↔ ∀ v ∈ S, H.form v (φ t) = 0 := fun t => by
      rw [← eq]; exact forall₂_congr fun s _ => M.perp s t
    by_cases triv : ∀ y, (∀ s ∈ S', E.perp s y) → E.perp x y
    · refine ⟨0, zero_mem _, fun s _ => H.zero_right s, fun y hy h => ?_⟩
      rw [sub_zero]
      by_cases y0 : y = 0
      · rw [y0, H.zero_left]
      obtain ⟨t, q, -, e'⟩ := M.ray y hy y0
      have q0 : q ≠ 0 := fun k => y0 (by rw [e', k, smul_zero'])
      have h1 : ∀ v ∈ S, H.form v (φ t) = 0 := fun v hv => by
        have := h v hv
        rw [e', H.smul_right] at this; exact (mul_eq_zero.1 this).resolve_right q0
      have := (M.perp x t).1 (triv t ((eqs t).2 h1))
      rw [e, e', H.smul_left, H.smul_right, H.symm0 this, zero_mul, mul_zero]
    · obtain ⟨w, w1, w2, w3⟩ := l S' x triv
      have hw := M.mem w
      have xw : H.form (φ w) g ≠ 0 := by
        rw [e, H.smul_right]
        exact mul_ne_zero (fun k => w2 ((M.perp x w).2 (H.symm0 k))) c0
      refine ⟨φ w <• H.co (φ w) g, S₀.smul_mem _ hw.1, fun s hs => ?_, fun y hy h => ?_⟩
      · rw [H.smul_right, (eqs w).1 w1 s hs, zero_mul]
      · -- the part of `y` orthogonal to `φ w` is orthogonal to `g`
        set y' := H.rest (φ w) y with hy'
        have hy1 : y' ∈ H₀ := M.rest_mem hw.1 hy
        have wy : H.form (φ w) y' = 0 := H.form_rest hw.2 y
        have gy : H.form y' g = 0 := by
          by_cases y0 : y' = 0
          · rw [y0, H.zero_left]
          obtain ⟨t, q, -, e'⟩ := M.ray y' hy1 y0
          have q0 : q ≠ 0 := fun k => y0 (by rw [e', k, smul_zero'])
          have h1 : ∀ v ∈ S, H.form v (φ t) = 0 := fun v hv => by
            have : H.form v y' = 0 := by
              rw [hy']; unfold Herm.rest
              rw [H.sub_right, h v hv, H.smul_right, (eqs w).1 w1 v hv, zero_mul, sub_zero]
            rw [e', H.smul_right] at this; exact (mul_eq_zero.1 this).resolve_right q0
          have wt : E.perp w t := (M.perp w t).2 (by
            rw [e', H.smul_right] at wy; exact (mul_eq_zero.1 wy).resolve_right q0)
          have := (M.perp x t).1 ((w3 t ((eqs t).2 h1)).1 wt)
          rw [e, e', H.smul_left, H.smul_right, H.symm0 this, zero_mul, mul_zero]
        have ey : y = φ w <• H.co (φ w) y + y' := by rw [hy']; unfold Herm.rest; abel
        have h2 : H.form (φ w) (g - φ w <• H.co (φ w) g) = 0 := H.form_co hw.2 g
        have h3 : H.form y' (g - φ w <• H.co (φ w) g) = 0 := by
          rw [H.sub_right, gy, H.smul_right, H.symm0 wy, zero_mul, sub_zero]
        rw [ey, H.add_left, H.smul_left, h2, h3, mul_zero, add_zero]
  intro v v0
  have := proj.eq_top M.inner M.complete (H₀ := S₀) (fun v ε hε => M.dense v ε hε) v
  obtain ⟨x, c, -, e⟩ := M.ray v this v0
  exact ⟨x, c, e⟩

/-- **`Rankings.every_ray`** -/
theorem allRays_iff [FiniteDimensional ℝ K] (rich : E.Rich) (B : R.IsBornBy H φ) :
    AllRays K φ ↔ R.NoGaps ∧ E.LeavesSets :=
  ⟨fun h => ⟨h.noGaps M rich B, h.leaves M⟩, fun h => allRays_of M rich h.1 B h.2⟩

end ChainLaw.Excl
