import Geometry.Proofs.Spaces.Possibilities

/-!
# Gauges with a given scale

`Geometry.gauges_of_a_scale`: a gauge is `c(q(v))^(1/2)`, up to one factor on each type of vectors.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

namespace Herm

local notation "mx" => Max.max (α := ℝ)

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
variable {H : Herm D V} {N : V → ℝ} {c : D → ℝ}

variable (H c) in
/-- **`N_c(v) = c(q(v))^(1/2)`** -/
noncomputable def formGauge (v : V) : ℝ := √(c (H.q v))

/-- the values of the scale are dense in `(0, ∞)` -/
def DenseScale (c : D → ℝ) : Prop := ∀ x > 0, ∀ ε > 0, ∃ l, l ≠ 0 ∧ |c l - x| < ε

/-- the values of the scale are the powers of `γ > 1` -/
structure PowerScale (c : D → ℝ) (γ : ℝ) : Prop where
  gt : 1 < γ
  pow : ∀ l, l ≠ 0 → ∃ k : ℤ, c l = γ ^ k
  all : ∀ k : ℤ, ∃ l, l ≠ 0 ∧ c l = γ ^ k

variable (H c) in
/-- **an even vector**: `c(q(v))` is an even power of `γ` -/
def Even (γ : ℝ) (v : V) : Prop := ∃ k : ℤ, c (H.q v) = γ ^ (2 * k)

/-- **The values of a scale that is not trivial are dense or the powers of one number.** -/
theorem dense_or_power [Nontrivial V] (W : H.IsWeight N c) (tr : ¬ IsTrivialScale c) : DenseScale c ∨ ∃ γ, PowerScale c γ := by
  rcases (logs W).dense_or_cyclic with d | ⟨g, hg⟩
  · left
    intro x hx ε hε
    -- a number near to `log x`
    have cont : ContinuousAt Real.exp (Real.log x) := Real.continuous_exp.continuousAt
    obtain ⟨δ, δ0, hδ⟩ := Metric.continuousAt_iff.1 cont ε hε
    obtain ⟨t, ht, l, l0, rfl⟩ := Metric.dense_iff.1 d (Real.log x) δ δ0
    refine ⟨l, l0, ?_⟩
    have := hδ (Metric.mem_ball.1 ht)
    rwa [Real.exp_log hx, Real.exp_log (W.scale_pos l0), Real.dist_eq] at this
  · right
    have mem : ∀ l, l ≠ 0 → ∃ k : ℤ, k • g = Real.log (c l) := fun l l0 => by
      have : Real.log (c l) ∈ logs W := ⟨l, l0, rfl⟩
      rwa [hg, AddSubgroup.mem_closure_singleton] at this
    have all : ∀ k : ℤ, ∃ l : D, l ≠ 0 ∧ k • g = Real.log (c l) := fun k => by
      have : k • g ∈ logs W := by rw [hg, AddSubgroup.mem_closure_singleton]; exact ⟨k, rfl⟩
      exact this
    have g0 : g ≠ 0 := by
      rintro rfl
      apply tr
      intro a ha
      obtain ⟨k, hk⟩ := mem a ha
      rw [smul_zero] at hk
      exact Real.eq_one_of_pos_of_log_eq_zero (W.scale_pos ha) hk.symm
    have ex : ∀ (k : ℤ) (t : ℝ), Real.exp (k • t) = Real.exp t ^ k := fun k t => by
      rw [zsmul_eq_mul, mul_comm, Real.exp_mul, Real.rpow_intCast]
    refine ⟨Real.exp |g|, Real.one_lt_exp_iff.2 (abs_pos.2 g0), fun l l0 => ?_, fun k => ?_⟩
    · obtain ⟨k, hk⟩ := mem l l0
      rcases abs_choice g with h | h
      · exact ⟨k, by rw [h, ← ex, hk, Real.exp_log (W.scale_pos l0)]⟩
      · exact ⟨-k, by rw [h, ← ex, neg_smul, smul_neg, neg_neg, hk, Real.exp_log (W.scale_pos l0)]⟩
    · rcases abs_choice g with h | h
      · obtain ⟨l, l0, hl⟩ := all k
        exact ⟨l, l0, by rw [h, ← ex, hl, Real.exp_log (W.scale_pos l0)]⟩
      · obtain ⟨l, l0, hl⟩ := all (-k)
        refine ⟨l, l0, ?_⟩
        rw [h, ← ex, show k • (-g) = -k • g by rw [smul_neg, neg_smul], hl, Real.exp_log (W.scale_pos l0)]

variable (G : H.IsGauge N c) {e₁ e₂ : V} (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0) (o₁₂ : H.form e₁ e₂ = 0)

include G h₁ h₂ o₁₂

theorem q_scale (v : V) (l : D) : c (H.q (v <• l)) = c l ^ 2 * c (H.q v) := by
  have : Nontrivial V := ⟨e₁, 0, h₁⟩
  have W := G.toIsWeight
  rw [H.q_smul, W.scale_mul, W.scale_mul, gauge_star G h₁ h₂ o₁₂]; ring

/-- **`Geometry.gauges_of_a_scale` (a)**: `N_c` is a gauge with the same scale. -/
theorem formGauge_gauge : H.IsGauge (H.formGauge c) c := by
  have : Nontrivial V := ⟨e₁, 0, h₁⟩
  have W := G.toIsWeight
  refine ⟨⟨fun v => Real.sqrt_nonneg _, fun v => ?_, W.scale_nonneg, fun v l => ?_⟩, fun u w uw => ?_⟩
  · unfold formGauge
    rw [Real.sqrt_eq_zero (W.scale_nonneg _), W.scale_zero_iff]
    constructor
    · intro h; by_contra hv; exact H.q_ne hv h
    · rintro rfl; exact H.zero_right _
  · unfold formGauge
    rw [q_scale G h₁ h₂ o₁₂, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (W.scale_nonneg _), mul_comm]
  · unfold formGauge
    rw [gauge_q G uw]
    rcases le_total (c (H.q u)) (c (H.q w)) with l | l
    · rw [max_eq_right l, max_eq_right (Real.sqrt_le_sqrt l)]
    · rw [max_eq_left l, max_eq_left (Real.sqrt_le_sqrt l)]

variable (N c) in
omit G h₁ h₂ o₁₂ in
/-- the factor `N/N_c` -/
noncomputable def factor (H : Herm D V) (v : V) : ℝ := N v / H.formGauge c v

omit h₁ h₂ o₁₂ in
theorem formGauge_pos {v : V} (hv : v ≠ 0) : 0 < H.formGauge c v := by
  have : Nontrivial V := ⟨v, 0, hv⟩
  exact Real.sqrt_pos.2 (G.toIsWeight.scale_pos (H.q_ne hv))

omit h₁ h₂ o₁₂ in
theorem formGauge_sq (v : V) : H.formGauge c v ^ 2 = c (H.q v) := Real.sq_sqrt (G.scale_nonneg _)

omit h₁ h₂ o₁₂ in
theorem factor_pos {v : V} (hv : v ≠ 0) : 0 < factor N c H v := div_pos (G.toIsWeight.pos hv) (formGauge_pos G hv)

omit h₁ h₂ o₁₂ in
theorem factor_mul {v : V} (hv : v ≠ 0) : factor N c H v * H.formGauge c v = N v := div_mul_cancel₀ _ (formGauge_pos G hv).ne'

theorem factor_smul {v : V} (hv : v ≠ 0) {l : D} (l0 : l ≠ 0) : factor N c H (v <• l) = factor N c H v := by
  have : Nontrivial V := ⟨v, 0, hv⟩
  have W := G.toIsWeight
  unfold factor
  rw [(formGauge_gauge G h₁ h₂ o₁₂).scale, W.scale, mul_div_mul_right _ _ (W.scale_pos l0).ne']

/-- For `u ⊥ w` the factors at `w` and at `u` differ at most by `s` or `1/s`, for every quotient
    `s = N_c(w l)/N_c(u)`. -/
theorem factor_between {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) (uw : H.form u w = 0) {l : D} (l0 : l ≠ 0) :
    factor N c H w ≤ factor N c H u * mx (H.formGauge c w * c l / H.formGauge c u) (H.formGauge c w * c l / H.formGauge c u)⁻¹ ∧
      factor N c H u ≤ factor N c H w * mx (H.formGauge c w * c l / H.formGauge c u) (H.formGauge c w * c l / H.formGauge c u)⁻¹ := by
  have : Nontrivial V := ⟨u, 0, hu⟩
  have W := G.toIsWeight
  have hwl := smul_ne hw l0
  obtain ⟨-, r1, r2⟩ := gauge_pair G hu hwl (by rw [H.smul_right, uw, zero_mul])
  have e1 : factor N c H w = factor N c H (w <• l) := (factor_smul G h₁ h₂ o₁₂ hw l0).symm
  have e2 : H.formGauge c w * c l = H.formGauge c (w <• l) := ((formGauge_gauge G h₁ h₂ o₁₂).scale w l).symm
  rw [e1, e2]
  set z := w <• l
  have nu := formGauge_pos G hu
  have nz := formGauge_pos G hwl
  have gu := factor_pos G hu
  have gz := factor_pos G hwl
  have k : c ((H.q z)⁻¹ * H.q u) = (H.formGauge c z / H.formGauge c u)⁻¹ ^ 2 := by
    rw [W.scale_mul, W.scale_inv (H.q_ne hwl), ← formGauge_sq G u, ← formGauge_sq G z]; field_simp
  rw [k, ← factor_mul G hu, ← factor_mul G hwl] at r1 r2
  set s := H.formGauge c z / H.formGauge c u with hs
  have s0 : 0 < s := div_pos nz nu
  set f := factor N c H z
  set g := factor N c H u
  have e3 : f * H.formGauge c z / (g * H.formGauge c u) = f / g * s := by rw [hs]; field_simp
  rw [e3] at r1 r2
  have m : s * mx 1 (s⁻¹ ^ 2) = mx s s⁻¹ := by
    rw [mul_max_of_nonneg _ _ s0.le, mul_one]; congr 1; field_simp
  constructor
  · -- `f/g · s · s⁻² ≤ max 1 s⁻²`
    have h1 : f / g * s * s⁻¹ ^ 2 * s = f / g := by field_simp
    have h2 := mul_le_mul_of_nonneg_right r1 s0.le
    rw [h1, mul_comm _ s, m, div_le_iff₀ gu] at h2
    linarith
  · have h2 : 1 ≤ f / g * mx s s⁻¹ := by rw [← m, ← mul_assoc]; exact r2
    rw [div_mul_eq_mul_div, le_div_iff₀ gu, one_mul] at h2; exact h2

omit h₁ h₂ o₁₂ in
/-- if the factors at the two parts of `w = u α + w'` agree, or the second part does not count, the factors at `u` and
    at `w` agree -/
theorem factor_eq_of_parts (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0) (o₁₂ : H.form e₁ e₂ = 0) {u w : V} (hu : u ≠ 0) (hw : w ≠ 0)
    (h : ∀ w', w' ≠ 0 → H.form u w' = 0 → ∀ a : D, w = u <• a + w' →
      factor N c H w' = factor N c H u ∨ a ≠ 0 ∧ H.formGauge c w' ≤ H.formGauge c (u <• a) ∧ N w' ≤ N (u <• a)) :
    factor N c H w = factor N c H u := by
  have : Nontrivial V := ⟨u, 0, hu⟩
  have W := G.toIsWeight
  have G' := formGauge_gauge G h₁ h₂ o₁₂
  set α := H.co u w with hα
  set w' := w - u <• α with hw'
  have o : H.form u w' = 0 := H.form_co hu w
  have o' : H.form (u <• α) w' = 0 := by rw [H.smul_left, o, mul_zero]
  have e : w = u <• α + w' := by rw [hw']; abel
  by_cases w0 : w' = 0
  · have α0 : α ≠ 0 := fun h => hw (by rw [e, w0, h, smul_zero', add_zero])
    rw [e, w0, add_zero, factor_smul G h₁ h₂ o₁₂ hu α0]
  have nw := formGauge_pos G hw
  -- it is enough to know `N(w) = g(u) N_c(w)`
  suffices N w = factor N c H u * H.formGauge c w by
    show N w / H.formGauge c w = _
    rw [this, mul_div_cancel_right₀ _ nw.ne']
  have nu : N (u <• α) = factor N c H u * H.formGauge c (u <• α) := by
    rw [W.scale, G'.scale, ← factor_mul G hu]; ring
  have a1 : N w = mx (N (u <• α)) (N w') := by nth_rw 1 [e]; rw [G.max _ _ o']
  have a2 : H.formGauge c w = mx (H.formGauge c (u <• α)) (H.formGauge c w') := by nth_rw 1 [e]; rw [G'.max _ _ o']
  rcases h w' w0 o α e with k | ⟨-, k1, k2⟩
  · rw [a1, a2, nu, ← factor_mul G w0, k, ← mul_max_of_nonneg _ _ (factor_pos G hu).le]
  · rw [a1, a2, max_eq_left k1, max_eq_left k2, nu]

/-- **`Geometry.gauges_of_a_scale` (b)**: with dense values the gauge is a multiple of `N_c`. -/
theorem dense_types (d : DenseScale c) : ∃ a, 0 < a ∧ ∀ v, N v = a * H.formGauge c v := by
  have : Nontrivial V := ⟨e₁, 0, h₁⟩
  have W := G.toIsWeight
  -- orthogonal vectors
  have orth : ∀ {u w : V}, u ≠ 0 → w ≠ 0 → H.form u w = 0 → factor N c H w ≤ factor N c H u := by
    intro u w hu hw uw
    have gu := factor_pos G hu
    have nu := formGauge_pos G hu
    have nw := formGauge_pos G hw
    refine le_of_forall_pos_le_add fun ε hε => ?_
    -- a scaling with quotient near to one
    set δ := min (1 / 2) (ε / (2 * factor N c H u)) with hδ
    have δ0 : 0 < δ := lt_min (by norm_num) (by positivity)
    have δ1 : δ ≤ 1 / 2 := min_le_left _ _
    have δ2 : δ * (2 * factor N c H u) ≤ ε := by
      have : δ ≤ ε / (2 * factor N c H u) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity)] at this
    obtain ⟨l, l0, hl⟩ := d (H.formGauge c u / H.formGauge c w) (by positivity) (δ * (H.formGauge c u / H.formGauge c w)) (by positivity)
    have h1 := (factor_between G h₁ h₂ o₁₂ hu hw uw l0).1
    set s := H.formGauge c w * c l / H.formGauge c u with hs
    have e : s - 1 = (c l - H.formGauge c u / H.formGauge c w) * (H.formGauge c w / H.formGauge c u) := by
      rw [hs]; field_simp
    have h2 : |s - 1| < δ := by
      rw [e, abs_mul, abs_of_pos (show 0 < H.formGauge c w / H.formGauge c u by positivity)]
      have := mul_lt_mul_of_pos_right hl (show 0 < H.formGauge c w / H.formGauge c u by positivity)
      have k : δ * (H.formGauge c u / H.formGauge c w) * (H.formGauge c w / H.formGauge c u) = δ := by field_simp
      rwa [k] at this
    rw [abs_lt] at h2
    have s0 : 0 < s := by linarith [h2.1]
    have h3 : mx s s⁻¹ ≤ 1 + 2 * δ := by
      refine max_le (by linarith [h2.2]) ?_
      rw [inv_le_comm₀ s0 (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith [h2.1]
    refine h1.trans ?_
    have := mul_le_mul_of_nonneg_left h3 gu.le
    linarith
  have orth' : ∀ {u w : V}, u ≠ 0 → w ≠ 0 → H.form u w = 0 → factor N c H w = factor N c H u := fun hu hw uw =>
    le_antisymm (orth hu hw uw) (orth hw hu (H.symm0 uw))
  refine ⟨factor N c H e₁, factor_pos G h₁, fun v => ?_⟩
  by_cases hv : v = 0
  · rw [hv, (W.zero_iff 0).2 rfl, ((formGauge_gauge G h₁ h₂ o₁₂).zero_iff 0).2 rfl, mul_zero]
  rw [← factor_eq_of_parts G h₁ h₂ o₁₂ h₁ hv fun w' w0 o _ _ => Or.inl (orth' h₁ w0 o), factor_mul G hv]

/-! ### Discrete values -/

section power

variable {γ : ℝ} (P : PowerScale c γ)

include P

omit h₁ h₂ o₁₂ in
/-- `N_c(v)` is a power of `√γ` -/
theorem exists_expo {v : V} (hv : v ≠ 0) : ∃ e : ℤ, H.formGauge c v = √γ ^ e ∧ c (H.q v) = γ ^ e := by
  obtain ⟨k, hk⟩ := P.pow _ (H.q_ne hv)
  refine ⟨k, ?_, hk⟩
  have g0 : 0 < γ := one_pos.trans P.gt
  unfold formGauge
  rw [hk]
  refine (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2 ?_
  rw [← mul_zpow, Real.mul_self_sqrt g0.le]

omit G h₁ h₂ o₁₂ in
theorem even_iff {v : V} {e : ℤ} (h : c (H.q v) = γ ^ e) : H.Even c γ v ↔ e % 2 = 0 := by
  have g0 : 0 < γ := one_pos.trans P.gt
  constructor
  · rintro ⟨k, hk⟩
    rw [h] at hk
    have := zpow_right_injective₀ g0 P.gt.ne' hk
    omega
  · intro h2
    exact ⟨e / 2, by rw [h]; congr 1; omega⟩

omit h₁ h₂ o₁₂ in
theorem sqrt_gt : 1 < √γ := by rw [Real.lt_sqrt zero_le_one, one_pow]; exact P.gt

/-- the factors at two orthogonal vectors: equal if they are of one type, and else they differ at most by `√γ` -/
theorem factor_orth {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) (uw : H.form u w = 0) :
    ((H.Even c γ u ↔ H.Even c γ w) → factor N c H w = factor N c H u) ∧
      factor N c H w ≤ factor N c H u * √γ ∧ factor N c H u ≤ factor N c H w * √γ := by
  have g0 : 0 < γ := one_pos.trans P.gt
  have t1 := sqrt_gt G P
  have t0 : (0 : ℝ) < √γ := one_pos.trans t1
  obtain ⟨e, h1, h2⟩ := exists_expo G P hu
  obtain ⟨e', h1', h2'⟩ := exists_expo G P hw
  -- the quotient after a scaling by `γ^m`
  have key : ∀ m : ℤ, factor N c H w ≤ factor N c H u * mx (√γ ^ (e' + 2 * m - e)) (√γ ^ (e' + 2 * m - e))⁻¹ ∧
      factor N c H u ≤ factor N c H w * mx (√γ ^ (e' + 2 * m - e)) (√γ ^ (e' + 2 * m - e))⁻¹ := by
    intro m
    obtain ⟨l, l0, hl⟩ := P.all m
    have := factor_between G h₁ h₂ o₁₂ hu hw uw l0
    have k : H.formGauge c w * c l / H.formGauge c u = √γ ^ (e' + 2 * m - e) := by
      have g2 : γ ^ m = √γ ^ (2 * m) := by
        rw [zpow_mul]; congr 1
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Real.sq_sqrt g0.le]
      rw [h1, h1', hl, g2, ← zpow_add₀ t0.ne', ← zpow_sub₀ t0.ne']
    rwa [k] at this
  constructor
  · intro same
    rw [even_iff P h2, even_iff P h2'] at same
    have par : (e - e') % 2 = 0 := by omega
    have := key ((e - e') / 2)
    rw [show e' + 2 * ((e - e') / 2) - e = 0 by omega, zpow_zero, inv_one, max_self, mul_one, mul_one] at this
    exact le_antisymm this.1 this.2
  · have fu := factor_pos G hu
    have fw := factor_pos G hw
    -- the exponent is `0` or `1` for a suitable scaling
    have := key ((e - e' + 1) / 2)
    set k := e' + 2 * ((e - e' + 1) / 2) - e with hk
    have k01 : k = 0 ∨ k = 1 := by omega
    have m : mx (√γ ^ k) (√γ ^ k)⁻¹ ≤ √γ := by
      rcases k01 with h | h
      · rw [h, zpow_zero, inv_one, max_self]; exact t1.le
      · rw [h, zpow_one]; exact max_le le_rfl ((inv_le_one_of_one_le₀ t1.le).trans t1.le)
    exact ⟨this.1.trans (mul_le_mul_of_nonneg_left m fu.le), this.2.trans (mul_le_mul_of_nonneg_left m fw.le)⟩

/-- **vectors of one type have one factor** -/
theorem factor_same {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) (same : H.Even c γ u ↔ H.Even c γ w) :
    factor N c H w = factor N c H u := by
  have : Nontrivial V := ⟨u, 0, hu⟩
  have W := G.toIsWeight
  have G' := formGauge_gauge G h₁ h₂ o₁₂
  have g0 : 0 < γ := one_pos.trans P.gt
  have t1 := sqrt_gt G P
  have t0 : (0 : ℝ) < √γ := one_pos.trans t1
  refine factor_eq_of_parts G h₁ h₂ o₁₂ hu hw fun w' w0 o a e => ?_
  obtain ⟨F1, F2, -⟩ := factor_orth G h₁ h₂ o₁₂ P hu w0 o
  by_cases ty : H.Even c γ u ↔ H.Even c γ w'
  · exact Or.inl (F1 ty)
  right
  have o' : H.form (u <• a) w' = 0 := by rw [H.smul_left, o, mul_zero]
  -- `w` is not of the type of `w'`, so the left part is the greater one
  obtain ⟨k, h1, h2⟩ := exists_expo G P hw
  obtain ⟨k', h1', h2'⟩ := exists_expo G P w0
  obtain ⟨j, i1, i2⟩ := exists_expo G P hu
  have a0 : a ≠ 0 := by
    rintro rfl
    rw [smul_zero', zero_add] at e
    subst e; exact ty same
  obtain ⟨m, hm⟩ := P.pow a a0
  have q1 : c (H.q (u <• a)) = γ ^ (2 * m + j) := by
    rw [q_scale G h₁ h₂ o₁₂, hm, i2, zpow_add₀ g0.ne', mul_comm 2 m, zpow_mul]
    rfl
  have mxq : γ ^ k = mx (γ ^ (2 * m + j)) (γ ^ k') := by rw [← h2, ← q1, ← h2', e, gauge_q G o']
  rw [even_iff P h2, even_iff P i2] at same
  rw [even_iff P i2, even_iff P h2'] at ty
  have mono := zpow_right_strictMono₀ P.gt
  have lt : k' < 2 * m + j := by
    by_contra h
    push Not at h
    rw [max_eq_right (mono.monotone h)] at mxq
    have := mono.injective mxq
    omega
  have n1 : H.formGauge c (u <• a) = √γ ^ (2 * m + j) := by
    have := formGauge_sq G (u <• a)
    rw [q1] at this
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).1 (this.trans ?_)
    rw [← zpow_natCast, ← zpow_mul, mul_comm (2 * m + j), zpow_mul]; congr 1
    exact (Real.sq_sqrt g0.le).symm
  have le1 : H.formGauge c w' * √γ ≤ H.formGauge c (u <• a) := by
    rw [n1, h1']
    calc √γ ^ k' * √γ = √γ ^ (k' + 1) := by rw [zpow_add_one₀ t0.ne']
      _ ≤ _ := (zpow_right_strictMono₀ t1).monotone (by omega)
  have nw' := formGauge_pos G w0
  refine ⟨a0, le_trans (by nlinarith) le1, ?_⟩
  have fu := factor_pos G hu
  calc N w' = factor N c H w' * H.formGauge c w' := (factor_mul G w0).symm
    _ ≤ factor N c H u * √γ * H.formGauge c w' := mul_le_mul_of_nonneg_right F2 nw'.le
    _ = factor N c H u * (H.formGauge c w' * √γ) := by ring
    _ ≤ factor N c H u * H.formGauge c (u <• a) := mul_le_mul_of_nonneg_left le1 fu.le
    _ = N (u <• a) := by rw [W.scale, G'.scale, ← factor_mul G hu]; ring

/-- the factors at an even and at an odd vector -/
theorem factor_other {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) (eu : H.Even c γ u) (ow : ¬ H.Even c γ w) :
    factor N c H w ≤ factor N c H u * √γ ∧ factor N c H u ≤ factor N c H w * √γ := by
  -- an odd vector that is orthogonal to `u`
  have : Nontrivial V := ⟨u, 0, hu⟩
  have W := G.toIsWeight
  have g0 : 0 < γ := one_pos.trans P.gt
  set α := H.co u w with hα
  set w' := w - u <• α with hw'
  have o : H.form u w' = 0 := H.form_co hu w
  have o' : H.form (u <• α) w' = 0 := by rw [H.smul_left, o, mul_zero]
  have e : w = u <• α + w' := by rw [hw']; abel
  obtain ⟨j, i1, i2⟩ := exists_expo G P hu
  obtain ⟨k, h1, h2⟩ := exists_expo G P hw
  have pj := (even_iff P i2).1 eu
  have pk : ¬ k % 2 = 0 := fun h => ow ((even_iff P h2).2 h)
  have qa : ∀ {a : D}, a ≠ 0 → ∃ m : ℤ, c (H.q (u <• a)) = γ ^ (2 * m + j) := by
    intro a a0
    obtain ⟨m, hm⟩ := P.pow a a0
    exact ⟨m, by rw [q_scale G h₁ h₂ o₁₂, hm, i2, zpow_add₀ g0.ne', mul_comm 2 m, zpow_mul]; rfl⟩
  have inj := zpow_right_injective₀ g0 P.gt.ne'
  have w0 : w' ≠ 0 := by
    intro w0
    rw [w0, add_zero] at e
    have α0 : α ≠ 0 := fun h => hw (by rw [e, h, smul_zero'])
    obtain ⟨m, hm⟩ := qa α0
    rw [← e, h2] at hm
    have := inj hm; omega
  obtain ⟨k', h1', h2'⟩ := exists_expo G P w0
  have ow' : ¬ H.Even c γ w' := by
    intro ew
    have pk' := (even_iff P h2').1 ew
    by_cases α0 : α = 0
    · rw [α0, smul_zero', zero_add] at e
      rw [e, h2'] at h2; have := inj h2; omega
    · obtain ⟨m, hm⟩ := qa α0
      have : γ ^ k = mx (γ ^ (2 * m + j)) (γ ^ k') := by rw [← h2, ← hm, ← h2', ← gauge_q G o', ← e]
      rcases le_total (γ ^ (2 * m + j)) (γ ^ k') with l | l
      · rw [max_eq_right l] at this; have := inj this; omega
      · rw [max_eq_left l] at this; have := inj this; omega
  have s := factor_same G h₁ h₂ o₁₂ P w0 hw (iff_of_false ow' ow)
  rw [s]
  exact (factor_orth G h₁ h₂ o₁₂ P hu w0 o).2

/-- **`Geometry.gauges_of_a_scale` (c)**: with values `γ^k`, a gauge is `a N_c` at the even vectors and
    `a t N_c` at the odd ones, with `γ^(-1/2) ≤ t ≤ γ^(1/2)`. -/
theorem power_types : ∃ a t, 0 < a ∧ (√γ)⁻¹ ≤ t ∧ t ≤ √γ ∧ (∀ v, H.Even c γ v → N v = a * H.formGauge c v) ∧
    ∀ v, ¬ H.Even c γ v → N v = a * t * H.formGauge c v := by
  have : Nontrivial V := ⟨e₁, 0, h₁⟩
  have W := G.toIsWeight
  have G' := formGauge_gauge G h₁ h₂ o₁₂
  have t1 := sqrt_gt G P
  have t0 : (0 : ℝ) < √γ := one_pos.trans t1
  have g0 : 0 < γ := one_pos.trans P.gt
  have z : ∀ x : ℝ, N 0 = x * H.formGauge c 0 := fun x => by rw [(W.zero_iff 0).2 rfl, (G'.zero_iff 0).2 rfl, mul_zero]
  have use : ∀ {v u : V}, v ≠ 0 → u ≠ 0 → (H.Even c γ u ↔ H.Even c γ v) → N v = factor N c H u * H.formGauge c v :=
    fun hv hu h => by rw [← factor_same G h₁ h₂ o₁₂ P hu hv h, factor_mul G hv]
  by_cases ev : ∃ u, u ≠ 0 ∧ H.Even c γ u
  · obtain ⟨u, hu, eu⟩ := ev
    by_cases od : ∃ w, w ≠ 0 ∧ ¬ H.Even c γ w
    · obtain ⟨w, hw, ow⟩ := od
      obtain ⟨b1, b2⟩ := factor_other G h₁ h₂ o₁₂ P hu hw eu ow
      have fu := factor_pos G hu
      have fw := factor_pos G hw
      refine ⟨factor N c H u, factor N c H w / factor N c H u, fu, ?_, ?_, fun v hv => ?_, fun v hv => ?_⟩
      · rw [le_div_iff₀ fu, inv_mul_le_iff₀ t0]; linarith
      · rw [div_le_iff₀ fu]; linarith
      · by_cases v0 : v = 0
        · rw [v0]; exact z _
        exact use v0 hu (iff_of_true eu hv)
      · by_cases v0 : v = 0
        · rw [v0]; exact z _
        rw [mul_div_cancel₀ _ fu.ne']
        exact use v0 hw (iff_of_false ow hv)
    · push Not at od
      refine ⟨factor N c H u, 1, factor_pos G hu, inv_le_one_of_one_le₀ t1.le, t1.le, fun v hv => ?_, fun v hv => ?_⟩
      · by_cases v0 : v = 0
        · rw [v0]; exact z _
        exact use v0 hu (iff_of_true eu hv)
      · by_cases v0 : v = 0
        · rw [v0]; exact z _
        exact absurd (od v v0) hv
  · push Not at ev
    refine ⟨factor N c H e₁, 1, factor_pos G h₁, inv_le_one_of_one_le₀ t1.le, t1.le, fun v hv => ?_, fun v hv => ?_⟩
    · by_cases v0 : v = 0
      · rw [v0]; exact z _
      exact absurd hv (ev v v0)
    · by_cases v0 : v = 0
      · rw [v0]; exact z _
      rw [mul_one]
      exact use v0 h₁ (iff_of_false (ev e₁ h₁) hv)

end power

end Herm

end ChainLaw
