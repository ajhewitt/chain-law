import Shared.Space.ClosedRays

/-!
# The division ring and the space of a closed set of rays

The second half of the geometric part: the numbers `l` with `w l ∈ W` form a division ring `C` with the
conjugation, the inner products of `W` are in `C`, and the rays of the set are the rays of `e C + W`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V}

/-- **Cauchy–Schwarz** -/
theorem norm_form_le (I : H.Inner) (u v : V) : ‖H.form u v‖ ≤ H.len u * H.len v := by
  by_cases hu : u = 0
  · rw [hu, H.zero_left, norm_zero]; exact mul_nonneg (len_nonneg _) (len_nonneg _)
  have h1 := len_pos I hu
  have h2 := H.form_rest hu v
  -- the rest has a square that is not negative
  have h3 : H.form (H.rest u v) (H.rest u v) = H.form v v - H.form v u * H.co u v := by
    have : H.form (H.rest u v) (H.rest u v) = H.form v (H.rest u v) - H.form (u <• H.co u v) (H.rest u v) := H.sub_left _ _ _
    rw [this, H.smul_left, h2, mul_zero, sub_zero]
    unfold Herm.rest; rw [H.sub_right, H.smul_right]
  have h4 : H.form v u * H.co u v = rk (‖H.form u v‖ ^ 2 / H.len u ^ 2) := by
    unfold co
    rw [q_eq I u, H.symm u v]
    have : (rk (H.len u ^ 2) : K)⁻¹ = rk (H.len u ^ 2)⁻¹ := (map_inv₀ (algebraMap ℝ K) _).symm
    rw [this, ← mul_assoc, ← rk_comm, mul_assoc, star_mul_self, ← rk_mul, div_eq_inv_mul]
  rw [h4, show H.form v v = rk (H.len v ^ 2) from q_eq I v,
    show H.form (H.rest u v) (H.rest u v) = rk (H.len (H.rest u v) ^ 2) from q_eq I _] at h3
  have h5 : H.len (H.rest u v) ^ 2 = H.len v ^ 2 - ‖H.form u v‖ ^ 2 / H.len u ^ 2 := by
    apply rk_inj (K := K); rw [h3]; exact (map_sub (algebraMap ℝ K) _ _).symm
  have h6 : ‖H.form u v‖ ^ 2 / H.len u ^ 2 ≤ H.len v ^ 2 := by linarith [sq_nonneg (H.len (H.rest u v))]
  rw [div_le_iff₀ (by positivity)] at h6
  have h7 : ‖H.form u v‖ ^ 2 ≤ (H.len u * H.len v) ^ 2 := by rw [mul_pow]; linarith
  exact le_of_sq_le_sq h7 (mul_nonneg h1.le (len_nonneg _))

/-- the triangle inequality -/
theorem len_add_le (I : H.Inner) (u v : V) : H.len (u + v) ≤ H.len u + H.len v := by
  have h1 : H.form (u + v) (u + v) = H.form u u + H.form v v + (H.form u v + star (H.form u v)) := by
    rw [H.add_left, H.add_right, H.add_right, H.symm u v]; abel
  have h2 : ‖H.form u v + star (H.form u v)‖ ≤ 2 * (H.len u * H.len v) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_star]; linarith [norm_form_le I u v]
  have h3 : ‖H.form (u + v) (u + v)‖ ≤ (H.len u + H.len v) ^ 2 := by
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    have h4 : ‖H.form u u + H.form v v‖ = H.len u ^ 2 + H.len v ^ 2 := by
      rw [show H.form u u = rk (H.len u ^ 2) from q_eq I u, show H.form v v = rk (H.len v ^ 2) from q_eq I v]
      have : (rk (H.len u ^ 2) : K) + rk (H.len v ^ 2) = rk (H.len u ^ 2 + H.len v ^ 2) := (map_add (algebraMap ℝ K) _ _).symm
      rw [this, rk_norm, abs_of_nonneg (by positivity)]
    rw [h4]; nlinarith
  have h5 : H.len (u + v) ^ 2 = ‖H.form (u + v) (u + v)‖ := Real.sq_sqrt (norm_nonneg _)
  exact le_of_sq_le_sq (by rw [h5]; exact h3) (add_nonneg (len_nonneg _) (len_nonneg _))

namespace Rayed

variable {S : Set V} (R : H.Rayed S) (I : H.Inner) {e : V} (ee : H.form e e = 1) (he : e ∈ S)
  (big : ∀ u ∈ R.W S e, ∃ w ∈ R.W S e, w ≠ 0 ∧ H.form u w = 0)

include I ee he big

theorem W_neg {w : V} (hw : w ∈ R.W S e) : w <• (-1 : K) ∈ R.W S e := by
  by_cases w0 : w = 0
  · rw [w0, smul_zero]; exact R.W_zero he
  obtain ⟨w₁, h1, n1, o⟩ := big w hw
  exact R.W_move I ee he h1 hw (H.symm0 o) n1 w0 (by rw [smul_one']; exact h1)

theorem W_smul_add {w : V} (hw : w ∈ R.W S e) {l m : K} (hl : w <• l ∈ R.W S e) (hm : w <• m ∈ R.W S e) :
    w <• (l + m) ∈ R.W S e := by
  by_cases w0 : w = 0
  · rw [w0, smul_zero]; exact R.W_zero he
  obtain ⟨w₂, h2, n2, o⟩ := big w hw
  exact R.W_mult_add I ee he hw h2 o w0 n2 (R.W_neg I ee he big h2) hl hm

/-- a vector of `W` in the direction of another one -/
theorem W_parts {w w' : V} (hw : w ∈ R.W S e) (hw' : w' ∈ R.W S e) (w0 : w ≠ 0) :
    H.rest w w' ∈ R.W S e ∧ w <• H.co w w' ∈ R.W S e := by
  have we := H.symm0 hw.1
  have mw := R.W_mem ee he hw
  have c1 : H.co w (e + w') = H.co w w' := by unfold co; rw [H.add_right, we, zero_add]
  have e1 : H.rest w (e + w') = e + H.rest w w' := by unfold Herm.rest; rw [c1]; abel
  have r1 : H.rest w w' ∈ R.W S e := by
    refine ⟨?_, ?_⟩
    · unfold Herm.rest; rw [H.sub_right, H.smul_right, hw'.1, hw.1, zero_mul, sub_zero]
    · rw [← e1]; exact R.rest _ hw'.2 _ mw w0
  refine ⟨r1, ?_⟩
  have e2 : w' = H.rest w w' + w <• H.co w w' := by unfold Herm.rest; rw [sub_add_cancel]
  by_cases r0 : H.rest w w' = 0
  · rw [r0, zero_add] at e2; rw [← e2]; exact hw'
  refine ⟨by rw [H.smul_right, hw.1, zero_mul], ?_⟩
  have rw' : H.form (H.rest w w') w = 0 := H.symm0 (H.form_rest w0 w')
  have c2 : H.co (H.rest w w') (e + w') = 1 := by
    unfold co
    have : H.form (H.rest w w') (e + w') = H.q (H.rest w w') := by
      rw [H.add_right, H.symm0 r1.1, zero_add]
      refine (congrArg (H.form (H.rest w w')) e2).trans ?_
      rw [H.add_right, H.smul_right, rw', zero_mul, add_zero]; rfl
    rw [this, inv_mul_cancel₀ (H.q_ne r0)]
  have := R.rest _ hw'.2 _ (R.W_mem ee he r1) r0
  have e3 : H.rest (H.rest w w') (e + w') = e + w <• H.co w w' := by
    show e + w' - H.rest w w' <• H.co (H.rest w w') (e + w') = _
    rw [c2, smul_one']
    nth_rw 1 [e2]; abel
  rwa [e3] at this

/-- **`W` is closed under addition.** -/
theorem W_add {w w' : V} (hw : w ∈ R.W S e) (hw' : w' ∈ R.W S e) : w + w' ∈ R.W S e := by
  by_cases w0 : w = 0
  · rw [w0, zero_add]; exact hw'
  obtain ⟨r1, r2⟩ := R.W_parts I ee he big hw hw' w0
  have h1 := R.W_smul_add I ee he big hw (l := 1) (by rw [smul_one']; exact hw) r2
  have := R.W_orth I ee he h1 r1 (by rw [H.smul_left, H.form_rest w0, mul_zero])
  have e1 : w <• (1 + H.co w w') + H.rest w w' = w + w' := by
    rw [MulOpposite.op_add, add_smul, MulOpposite.op_one, one_smul]; unfold Herm.rest; abel
  rwa [e1] at this

/-- the numbers do not depend on the vector -/
theorem W_trans {w₁ w₂ : V} (h1 : w₁ ∈ R.W S e) (h2 : w₂ ∈ R.W S e) (n1 : w₁ ≠ 0) {l : K}
    (hl : w₁ <• l ∈ R.W S e) : w₂ <• l ∈ R.W S e := by
  -- for orthogonal vectors
  have orth : ∀ {w w' : V}, w ∈ R.W S e → w' ∈ R.W S e → w ≠ 0 → H.form w w' = 0 → w <• l ∈ R.W S e → w' <• l ∈ R.W S e := by
    intro w w' hw hw' n o h
    by_cases n' : w' = 0
    · rw [n', smul_zero]; exact R.W_zero he
    have := R.W_neg I ee he big (R.W_move I ee he hw hw' o n n' h)
    rwa [← smul_mul, neg_mul_neg, mul_one] at this
  obtain ⟨r1, r2⟩ := R.W_parts I ee he big h1 h2 n1
  obtain ⟨w₃, h3, n3, o3⟩ := big w₁ h1
  have s1 := orth h1 r1 n1 (H.form_rest n1 w₂) hl
  have s2 := orth h3 r2 n3 (by rw [H.smul_right, H.symm0 o3, zero_mul]) (orth h1 h3 n1 o3 hl)
  have e1 : w₂ <• l = H.rest w₁ w₂ <• l + (w₁ <• H.co w₁ w₂) <• l := by
    rw [← smul_add]; congr 1; unfold Herm.rest; rw [sub_add_cancel]
  rw [e1]; exact R.W_add I ee he big s1 s2

/-- the number `|w|²` -/
theorem W_sq {w : V} (hw : w ∈ R.W S e) (w0 : w ≠ 0) : w <• (rk (H.len w ^ 2)⁻¹ : K) ∈ R.W S e := by
  have e0 : e ≠ 0 := fun k => by rw [k, H.zero_right] at ee; exact zero_ne_one ee
  have mw := R.W_mem ee he hw
  have we := H.symm0 hw.1
  set s := H.len w ^ 2 with hs
  have qs : H.form w w = rk s := q_eq I w
  have s0 : s ≠ 0 := fun k => H.q_ne w0 (qs.trans (by rw [k]; exact map_zero _))
  have f0 : e + w ≠ 0 := fun k => by
    have : H.form e (e + w) = 1 := by rw [H.add_right, ee, hw.1, add_zero]
    rw [k, H.zero_right] at this; exact zero_ne_one this
  have h1 : e + w <• (-(rk s⁻¹) : K) ∈ S := by
    refine R.partner he mw hw.2 e0 w0 f0 hw.1 ⟨1, 1, by rw [smul_one', smul_one']⟩ ⟨1, _, by rw [smul_one']⟩ ?_
    rw [H.add_left, H.add_right, H.add_right, H.smul_right, H.smul_right, ee, hw.1, we, qs]
    simp only [mul_neg, zero_mul, neg_zero, add_zero, zero_add]
    rw [← rk_mul, mul_inv_cancel₀ s0, rk_one, add_neg_cancel]
  have h2 : w <• (-(rk s⁻¹) : K) ∈ R.W S e := ⟨by rw [H.smul_right, hw.1, zero_mul], h1⟩
  have h3 := R.W_neg I ee he big h2
  rwa [← smul_mul, neg_mul_neg, mul_one] at h3

/-- **The division ring** -/
def C {w₀ : V} (h0 : w₀ ∈ R.W S e) (n0 : w₀ ≠ 0) : Subfield K where
  carrier := {l | w₀ <• l ∈ R.W S e}
  mul_mem' {l m} hl hm := by
    show w₀ <• (l * m) ∈ R.W S e
    by_cases l0 : l = 0
    · rw [l0, zero_mul, smul_zero']; exact R.W_zero he
    rw [smul_mul]
    exact R.W_trans I ee he big h0 hl n0 hm
  one_mem' := by show w₀ <• (1 : K) ∈ R.W S e; rw [smul_one']; exact h0
  add_mem' hl hm := R.W_smul_add I ee he big h0 hl hm
  zero_mem' := by show w₀ <• (0 : K) ∈ R.W S e; rw [smul_zero']; exact R.W_zero he
  neg_mem' {l} hl := by
    show w₀ <• (-l) ∈ R.W S e
    have := R.W_neg I ee he big hl
    rwa [← smul_mul, mul_neg, mul_one] at this
  inv_mem' l hl := by
    show w₀ <• l⁻¹ ∈ R.W S e
    by_cases l0 : l = 0
    · rw [l0, inv_zero, smul_zero']; exact R.W_zero he
    refine R.W_trans I ee he big hl h0 (smul_ne n0 l0) ?_
    rw [← smul_mul, mul_inv_cancel₀ l0, smul_one']; exact h0

variable {w₀ : V} (h0 : w₀ ∈ R.W S e) (n0 : w₀ ≠ 0)

theorem mem_C {l : K} : l ∈ R.C I ee he big h0 n0 ↔ w₀ <• l ∈ R.W S e := Iff.rfl

theorem C_smul {l : K} (hl : l ∈ R.C I ee he big h0 n0) {w : V} (hw : w ∈ R.W S e) : w <• l ∈ R.W S e :=
  R.W_trans I ee he big h0 hw n0 hl

theorem C_of {l : K} {w : V} (hw : w ∈ R.W S e) (w0 : w ≠ 0) (hl : w <• l ∈ R.W S e) : l ∈ R.C I ee he big h0 n0 :=
  R.W_trans I ee he big hw h0 w0 hl

/-- **the inner products of `W` are in `C`** -/
theorem C_form {w w' : V} (hw : w ∈ R.W S e) (hw' : w' ∈ R.W S e) : H.form w w' ∈ R.C I ee he big h0 n0 := by
  by_cases w1 : w = 0
  · rw [w1, H.zero_left]; exact zero_mem _
  have s1 : (rk (H.len w ^ 2) : K) ∈ R.C I ee he big h0 n0 := by
    have := inv_mem (R.C_of I ee he big h0 n0 hw w1 (R.W_sq I ee he big hw w1))
    have e1 : (rk (H.len w ^ 2)⁻¹ : K)⁻¹ = rk (H.len w ^ 2) := by
      rw [← map_inv₀ (algebraMap ℝ K), inv_inv]
    rwa [e1] at this
  have s2 := R.C_of I ee he big h0 n0 hw w1 (R.W_parts I ee he big hw hw' w1).2
  have := mul_mem s1 s2
  have e2 : rk (H.len w ^ 2) * H.co w w' = H.form w w' := by
    rw [← q_eq I w]; exact mul_inv_cancel_left₀ (H.q_ne w1) _
  rwa [e2] at this

/-- **`C` is closed under conjugation.** -/
theorem C_star {l : K} (hl : l ∈ R.C I ee he big h0 n0) : star l ∈ R.C I ee he big h0 n0 := by
  have h1 := R.C_form I ee he big h0 n0 (R.C_smul I ee he big h0 n0 hl h0) h0
  have h2 := R.C_form I ee he big h0 n0 h0 h0
  rw [H.smul_left] at h1
  have := mul_mem h1 (inv_mem h2)
  rwa [mul_inv_cancel_right₀ (show H.form w₀ w₀ ≠ 0 from H.q_ne n0)] at this

/-- **The space** `e C + W` -/
def space : AddSubgroup V where
  carrier := {v | ∃ c ∈ R.C I ee he big h0 n0, ∃ w ∈ R.W S e, v = e <• c + w}
  add_mem' := by
    rintro _ _ ⟨c, hc, w, hw, rfl⟩ ⟨c', hc', w', hw', rfl⟩
    refine ⟨c + c', add_mem hc hc', w + w', R.W_add I ee he big hw hw', ?_⟩
    rw [MulOpposite.op_add, add_smul]; abel
  zero_mem' := ⟨0, zero_mem _, 0, R.W_zero he, by rw [smul_zero', add_zero]⟩
  neg_mem' := by
    rintro _ ⟨c, hc, w, hw, rfl⟩
    refine ⟨-c, neg_mem hc, w <• (-1 : K), R.W_neg I ee he big hw, ?_⟩
    rw [MulOpposite.op_neg, neg_smul, MulOpposite.op_neg, neg_smul, MulOpposite.op_one, one_smul]; abel

theorem mem_space {v : V} : v ∈ R.space I ee he big h0 n0 ↔ ∃ c ∈ R.C I ee he big h0 n0, ∃ w ∈ R.W S e, v = e <• c + w :=
  Iff.rfl

theorem space_smul {v : V} (hv : v ∈ R.space I ee he big h0 n0) {l : K} (hl : l ∈ R.C I ee he big h0 n0) :
    v <• l ∈ R.space I ee he big h0 n0 := by
  obtain ⟨c, hc, w, hw, rfl⟩ := hv
  exact ⟨c * l, mul_mem hc hl, w <• l, R.C_smul I ee he big h0 n0 hl hw, by rw [smul_add, smul_mul]⟩

theorem space_form {u v : V} (hu : u ∈ R.space I ee he big h0 n0) (hv : v ∈ R.space I ee he big h0 n0) :
    H.form u v ∈ R.C I ee he big h0 n0 := by
  obtain ⟨c, hc, w, hw, rfl⟩ := hu
  obtain ⟨c', hc', w', hw', rfl⟩ := hv
  rw [H.add_left, H.add_right, H.add_right, H.smul_left, H.smul_left, H.smul_right, H.smul_right, ee, hw'.1,
    H.symm0 hw.1, one_mul, mul_zero, add_zero, zero_mul, zero_add]
  exact add_mem (mul_mem (R.C_star I ee he big h0 n0 hc) hc') (R.C_form I ee he big h0 n0 hw hw')

/-- the vectors of the space are in the set -/
theorem space_mem {v : V} (hv : v ∈ R.space I ee he big h0 n0) : v ∈ S := by
  obtain ⟨c, hc, w, hw, rfl⟩ := hv
  by_cases c0 : c = 0
  · rw [c0, smul_zero', zero_add]; exact R.W_mem ee he hw
  have h1 := R.C_smul I ee he big h0 n0 (inv_mem hc) hw
  have := R.smul _ h1.2 c
  rwa [smul_add, ← smul_mul, inv_mul_cancel₀ c0, smul_one'] at this

/-- **every ray of the set is a ray of the space** -/
theorem exists_space (third : ∀ x ∈ S, x ≠ 0 → H.form e x = 0 → ∃ k : K, k ≠ 0 ∧ x <• k ∈ R.W S e) {v : V} (hv : v ∈ S) :
    ∃ h ∈ R.space I ee he big h0 n0, ∃ k : K, v = h <• k := by
  by_cases a0 : H.form e v = 0
  · by_cases v0 : v = 0
    · exact ⟨0, zero_mem _, 0, by rw [smul_zero', v0]⟩
    obtain ⟨k, k0, h1⟩ := third v hv v0 a0
    refine ⟨v <• k, ⟨0, zero_mem _, _, h1, by rw [smul_zero', zero_add]⟩, k⁻¹, ?_⟩
    rw [← smul_mul, mul_inv_cancel₀ k0, smul_one']
  · set a := H.form e v with ha
    have h1 : v <• a⁻¹ - e ∈ R.W S e := by
      refine ⟨by rw [H.sub_right, H.smul_right, ee, mul_inv_cancel₀ a0, sub_self], ?_⟩
      rw [add_sub_cancel]; exact R.smul v hv _
    refine ⟨v <• a⁻¹, ⟨1, one_mem _, _, h1, by rw [smul_one', add_sub_cancel]⟩, a, ?_⟩
    rw [← smul_mul, inv_mul_cancel₀ a0, smul_one']

/-- **`C` is dense.** -/
theorem C_dense (dense : ∀ v, ∀ ε > 0, ∃ u ∈ S, H.len (v - u) < ε) (z : K) {ε : ℝ} (hε : 0 < ε) :
    ∃ c ∈ R.C I ee he big h0 n0, ‖z - c‖ < ε := by
  set s := H.len w₀ ^ 2 with hs
  have l0 := len_pos I n0
  have s0 : s ≠ 0 := by positivity
  have qs : H.form w₀ w₀ = rk s := q_eq I w₀
  -- the number of a vector near `e + w₀ z`
  let F : K × K → K := fun p => rk s⁻¹ * (p.1 * p.2⁻¹)
  have cont : ContinuousAt F (rk s * z, 1) := by
    apply ContinuousAt.mul continuousAt_const
    exact ContinuousAt.mul continuousAt_fst (ContinuousAt.inv₀ continuousAt_snd one_ne_zero)
  have F0 : F (rk s * z, 1) = z := by
    show rk s⁻¹ * (rk s * z * 1⁻¹) = z
    rw [inv_one, mul_one, ← mul_assoc, ← rk_mul, inv_mul_cancel₀ s0, rk_one, one_mul]
  obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 cont ε hε
  set η := min (min δ 1) (δ / H.len w₀) with hη
  have η0 : 0 < η := by positivity
  obtain ⟨u, hu, hlt⟩ := dense (e + w₀ <• z) η η0
  have b1 : ‖H.form e u - 1‖ < min δ 1 := by
    have h1 : H.form e u - 1 = -H.form e (e + w₀ <• z - u) := by
      rw [H.sub_right, H.add_right, H.smul_right, ee, h0.1, zero_mul, add_zero]; abel
    rw [h1, norm_neg]
    refine (norm_form_le I _ _).trans_lt ?_
    rw [len_eq_one I ee, one_mul]
    exact hlt.trans_le (min_le_left _ _)
  have b2 : ‖H.form w₀ u - rk s * z‖ < δ := by
    have h1 : H.form w₀ u - rk s * z = -H.form w₀ (e + w₀ <• z - u) := by
      rw [H.sub_right, H.add_right, H.smul_right, qs, H.symm0 h0.1, zero_add]; abel
    rw [h1, norm_neg]
    refine (norm_form_le I _ _).trans_lt ?_
    have := hlt.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ l0, mul_comm] at this
  have a0 : H.form e u ≠ 0 := fun k => by
    rw [k, zero_sub, norm_neg, norm_one] at b1
    exact absurd (b1.trans_le (min_le_right _ _)) (lt_irrefl _)
  set a := H.form e u with ha
  have h1 : u <• a⁻¹ - e ∈ R.W S e := by
    refine ⟨by rw [H.sub_right, H.smul_right, ee, mul_inv_cancel₀ a0, sub_self], ?_⟩
    rw [add_sub_cancel]; exact R.smul u hu _
  have h2 : F (H.form w₀ u, a) ∈ R.C I ee he big h0 n0 := by
    have s1 : (rk s⁻¹ : K) ∈ R.C I ee he big h0 n0 := R.W_sq I ee he big h0 n0
    have := mul_mem s1 (R.C_form I ee he big h0 n0 h0 h1)
    rwa [H.sub_right, H.smul_right, H.symm0 h0.1, sub_zero] at this
  refine ⟨_, h2, ?_⟩
  have := hδ (x := (H.form w₀ u, a)) (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by rw [dist_eq_norm]; exact b2, by rw [dist_eq_norm]; exact b1.trans_le (min_le_left _ _)⟩)
  rwa [F0, dist_eq_norm, norm_sub_rev] at this

/-- **The space is dense.** -/
theorem space_dense (third : ∀ x ∈ S, x ≠ 0 → H.form e x = 0 → ∃ k : K, k ≠ 0 ∧ x <• k ∈ R.W S e)
    (dense : ∀ v, ∀ ε > 0, ∃ u ∈ S, H.len (v - u) < ε) (v : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ R.space I ee he big h0 n0, H.len (v - h) < ε := by
  obtain ⟨u, hu, h1⟩ := dense v (ε / 2) (half_pos hε)
  obtain ⟨h, hh, k, rfl⟩ := R.exists_space I ee he big h0 n0 third hu
  by_cases h0' : h = 0
  · refine ⟨0, zero_mem _, ?_⟩
    rw [h0', smul_zero] at h1; linarith
  have l0 := len_pos I h0'
  obtain ⟨c, hc, h2⟩ := R.C_dense I ee he big h0 n0 dense k (ε := ε / 2 / H.len h) (by positivity)
  refine ⟨h <• c, R.space_smul I ee he big h0 n0 hh hc, ?_⟩
  have e1 : v - h <• c = (v - h <• k) + h <• (k - c) := by rw [MulOpposite.op_sub, sub_smul]; abel
  rw [e1]
  refine (len_add_le I _ _).trans_lt ?_
  rw [len_smul I, lt_div_iff₀ l0] at *
  linarith [mul_comm (H.len h) ‖k - c‖]

end Rayed

end ChainLaw.Herm
