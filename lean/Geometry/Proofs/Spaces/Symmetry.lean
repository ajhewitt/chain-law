import Geometry.Proofs.Spaces.Types

/-!
# The gauges with a given scale, symmetry, and sizes

`Geometry.symmetric_possibilities` and what belongs to it.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

namespace Herm

local notation "mx" => Max.max (α := ℝ)

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
variable {H : Herm D V} {N : V → ℝ} {c : D → ℝ}

open Classical in
variable (H c) in
/-- **`N_{c,t}`**: `N_c` at the even vectors and `t N_c` at the odd ones -/
noncomputable def typeGauge (γ t : ℝ) (v : V) : ℝ := if H.Even c γ v then H.formGauge c v else t * H.formGauge c v

section orth

variable (G : H.IsGauge N c) {e₁ e₂ : V} (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0) (o₁₂ : H.form e₁ e₂ = 0)

include G h₁ h₂ o₁₂

theorem even_smul {γ : ℝ} (P : PowerScale c γ) {v : V} (hv : v ≠ 0) {l : D} (l0 : l ≠ 0) :
    H.Even c γ (v <• l) ↔ H.Even c γ v := by
  have g0 : 0 < γ := one_pos.trans P.gt
  obtain ⟨j, -, i2⟩ := exists_expo G P hv
  obtain ⟨m, hm⟩ := P.pow l l0
  have : c (H.q (v <• l)) = γ ^ (2 * m + j) := by
    rw [q_scale G h₁ h₂ o₁₂, hm, i2, zpow_add₀ g0.ne', mul_comm 2 m, zpow_mul]; rfl
  rw [even_iff P this, even_iff P i2]; omega

/-- **`Geometry.gauges_of_a_scale` (c), converse**: for `γ^(-1/2) ≤ t ≤ γ^(1/2)` the map `N_{c,t}` is a gauge
    with scale `c`. -/
theorem typeGauge_gauge {γ t : ℝ} (P : PowerScale c γ) (t1 : (√γ)⁻¹ ≤ t) (t2 : t ≤ √γ) :
    H.IsGauge (H.typeGauge c γ t) c := by
  have : Nontrivial V := ⟨e₁, 0, h₁⟩
  have W := G.toIsWeight
  have G' := formGauge_gauge G h₁ h₂ o₁₂
  have g0 : 0 < γ := one_pos.trans P.gt
  have s1 := sqrt_gt G P
  have s0 : (0 : ℝ) < √γ := one_pos.trans s1
  have t0 : 0 < t := (inv_pos.2 s0).trans_le t1
  have nn : ∀ v, 0 ≤ H.typeGauge c γ t v := fun v => by
    unfold typeGauge; split_ifs
    · exact G'.nonneg v
    · exact mul_nonneg t0.le (G'.nonneg v)
  have z : H.typeGauge c γ t 0 = 0 := by
    unfold typeGauge; rw [(G'.zero_iff 0).2 rfl, mul_zero, ite_self]
  refine ⟨⟨nn, fun v => ?_, W.scale_nonneg, fun v l => ?_⟩, ?_⟩
  · constructor
    · intro h
      unfold typeGauge at h
      split_ifs at h
      · exact (G'.zero_iff v).1 h
      · exact (G'.zero_iff v).1 ((mul_eq_zero.1 h).resolve_left t0.ne')
    · rintro rfl; exact z
  · by_cases hv : v = 0
    · rw [hv, smul_zero, z, zero_mul]
    by_cases l0 : l = 0
    · rw [l0, smul_zero', z, W.scale_zero, mul_zero]
    have es := even_smul G h₁ h₂ o₁₂ P hv l0
    unfold typeGauge
    by_cases ev : H.Even c γ v
    · rw [if_pos (es.2 ev), if_pos ev, G'.scale]
    · rw [if_neg fun k => ev (es.1 k), if_neg ev, G'.scale]; ring
  · -- (N2), for `N_c(w) ≤ N_c(u)`
    have key : ∀ {u w : V}, u ≠ 0 → w ≠ 0 → H.form u w = 0 → H.formGauge c w ≤ H.formGauge c u →
        H.typeGauge c γ t (u + w) = mx (H.typeGauge c γ t u) (H.typeGauge c γ t w) := by
      intro u w hu hw uw l
      have nu := formGauge_pos G hu
      have nw := formGauge_pos G hw
      have hs := sum_ne hu uw
      have e1 : H.formGauge c (u + w) = H.formGauge c u := by rw [G'.max _ _ uw, max_eq_left l]
      have e2 : c (H.q (u + w)) = c (H.q u) := by rw [← formGauge_sq G, ← formGauge_sq G, e1]
      have e3 : H.Even c γ (u + w) ↔ H.Even c γ u := by unfold Even; rw [e2]
      have e4 : H.typeGauge c γ t (u + w) = H.typeGauge c γ t u := by
        unfold typeGauge
        by_cases ev : H.Even c γ u
        · rw [if_pos (e3.2 ev), if_pos ev, e1]
        · rw [if_neg fun k => ev (e3.1 k), if_neg ev, e1]
      rw [e4]
      refine (max_eq_left ?_).symm
      by_cases ty : H.Even c γ u ↔ H.Even c γ w
      · unfold typeGauge
        by_cases eu : H.Even c γ u
        · rw [if_pos eu, if_pos (ty.1 eu)]; exact l
        · rw [if_neg eu, if_neg fun k => eu (ty.2 k)]; exact mul_le_mul_of_nonneg_left l t0.le
      · -- different types: the quotient is at most `1/√γ`
        obtain ⟨k, h1, h2⟩ := exists_expo G P hu
        obtain ⟨k', h1', h2'⟩ := exists_expo G P hw
        rw [even_iff P h2, even_iff P h2'] at ty
        have le : k' ≤ k := by
          rw [h1, h1'] at l
          exact (zpow_right_strictMono₀ s1).le_iff_le.1 l
        have lt : k' + 1 ≤ k := by
          rcases le.lt_or_eq with h | h
          · exact h
          · exact absurd (by rw [h]) ty
        have q : H.formGauge c w * √γ ≤ H.formGauge c u := by
          rw [h1, h1', ← zpow_add_one₀ s0.ne']
          exact (zpow_right_strictMono₀ s1).monotone lt
        have t3 : 1 ≤ t * √γ := by
          have := mul_le_mul_of_nonneg_right t1 s0.le
          rwa [inv_mul_cancel₀ s0.ne'] at this
        unfold typeGauge
        by_cases eu : H.Even c γ u
        · have ow : ¬ H.Even c γ w := fun k => ty (by rw [← even_iff P h2, ← even_iff P h2']; exact iff_of_true eu k)
          rw [if_pos eu, if_neg ow]
          have := mul_le_mul_of_nonneg_right t2 nw.le
          linarith
        · have ew : H.Even c γ w := by
            by_contra k
            exact ty (by rw [← even_iff P h2, ← even_iff P h2']; exact iff_of_false eu k)
          rw [if_neg eu, if_pos ew]
          have h3 := mul_le_mul_of_nonneg_right t3 nw.le
          have h4 := mul_le_mul_of_nonneg_left q t0.le
          rw [one_mul] at h3
          linarith
    intro u w uw
    by_cases hu : u = 0
    · rw [hu, zero_add, z, max_eq_right (nn w)]
    by_cases hw : w = 0
    · rw [hw, add_zero, z, max_eq_left (nn u)]
    rcases le_total (H.formGauge c w) (H.formGauge c u) with l | l
    · exact key hu hw uw l
    · rw [add_comm, key hw hu (H.symm0 uw) l, max_comm]

end orth

/-! ### Symmetry -/

variable {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ}

/-- the value at two lines -/
theorem Reads.lines (W : H.IsWeight N c) (h : H.Reads N p) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    p (line D v hv) (line D w hw).1 = N w * c (H.co w v) / N v := by
  rw [h v hv _ _ (H.isProj_line hw v), W.scale]

section symm

variable (G : H.IsGauge N c) {e₁ e₂ : V} (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0) (o₁₂ : H.form e₁ e₂ = 0)

include G h₁ h₂ o₁₂

/-- **`Geometry.symmetric_part`**: `Π_N(x, y) = Π_{N_c}(x, y) g(y)/g(x)` with the symmetric
    `Π_{N_c}(x, y) = c(⟨v, w⟩)/(c(q(v)) c(q(w)))^(1/2)`. -/
theorem gauge_lines (h : H.Reads N p) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    p (line D v hv) (line D w hw).1 =
      c (H.form v w) / (√(c (H.q v)) * √(c (H.q w))) * (factor N c H w / factor N c H v) := by
  have : Nontrivial V := ⟨v, 0, hv⟩
  have W := G.toIsWeight
  have nv := formGauge_pos G hv
  have nw := formGauge_pos G hw
  have fv := factor_pos G hv
  have st : c (H.form w v) = c (H.form v w) := by rw [H.symm v w, gauge_star G h₁ h₂ o₁₂]
  have nq : c (H.q w) = H.formGauge c w ^ 2 := (formGauge_sq G w).symm
  show _ = c (H.form v w) / (H.formGauge c v * H.formGauge c w) * _
  rw [h.lines W hv hw]
  unfold co
  rw [W.scale_mul, W.scale_inv (H.q_ne hw), st, ← factor_mul G hv, ← factor_mul G hw, nq]
  field_simp

/-- **`Geometry.symmetric_part`**: detailed balance with the weights `g²` -/
theorem gauge_balance (h : H.Reads N p) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    p (line D v hv) (line D w hw).1 * factor N c H v ^ 2 = p (line D w hw) (line D v hv).1 * factor N c H w ^ 2 := by
  have fv := factor_pos G hv
  have fw := factor_pos G hw
  have st : c (H.form w v) = c (H.form v w) := by rw [H.symm v w, gauge_star G h₁ h₂ o₁₂]
  rw [gauge_lines G h₁ h₂ o₁₂ h hv hw, gauge_lines G h₁ h₂ o₁₂ h hw hv, st, mul_comm (√(c (H.q w)))]
  field_simp

/-- **`Geometry.symmetric_part`**: the product along a cycle is the product along the reversed cycle. -/
theorem gauge_cycle (h : H.Reads N p) (x : ℕ → Point (Submodule Dᵐᵒᵖ V)) (n : ℕ) (cyc : x n = x 0) :
    ∏ i ∈ Finset.range n, p (x i) (x (i + 1)).1 = ∏ i ∈ Finset.range n, p (x (i + 1)) (x i).1 := by
  choose v hv ex using fun i => exists_line (x i)
  -- the factor on a line
  have fp := fun i => factor_pos G (hv i)
  have step : ∀ i, p (x i) (x (i + 1)).1 = p (x (i + 1)) (x i).1 * (factor N c H (v (i + 1)) ^ 2 / factor N c H (v i) ^ 2) := by
    intro i
    have := gauge_balance G h₁ h₂ o₁₂ h (hv i) (hv (i + 1))
    rw [← ex i, ← ex (i + 1)] at this
    have := fp i
    field_simp
    linarith
  have tel : ∀ n, ∏ i ∈ Finset.range n, p (x i) (x (i + 1)).1 =
      (∏ i ∈ Finset.range n, p (x (i + 1)) (x i).1) * (factor N c H (v n) ^ 2 / factor N c H (v 0) ^ 2) := by
    intro n
    induction n with
    | zero => rw [Finset.prod_range_zero, Finset.prod_range_zero, div_self (pow_pos (fp 0) 2).ne', mul_one]
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ, ih, step]
      have := fp n; have := fp 0
      field_simp
  rw [tel]
  -- the two ends lie on one line
  have e : factor N c H (v n) = factor N c H (v 0) := by
    have : line D (v n) (hv n) = line D (v 0) (hv 0) := by rw [← ex, ← ex, cyc]
    obtain ⟨a, a0, e⟩ := line_eq (hv n) (hv 0) this
    rw [e, factor_smul G h₁ h₂ o₁₂ (hv 0) a0]
  rw [e, div_self (pow_pos (fp 0) 2).ne', mul_one]

/-- symmetry for `N_c` and its multiples -/
theorem symm_of_multiple (h : H.Reads N p) {a : ℝ} (ha : ∀ v, N v = a * H.formGauge c v) (x y : Point (Submodule Dᵐᵒᵖ V)) :
    p x y.1 = p y x.1 := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨w, hw, rfl⟩ := exists_line y
  have f : ∀ {v : V}, v ≠ 0 → factor N c H v = a := fun {v} hv => by
    unfold factor; rw [ha, mul_div_cancel_right₀ _ (formGauge_pos G hv).ne']
  have a0 : a ≠ 0 := by have := factor_pos G hv; rw [f hv] at this; exact this.ne'
  have := gauge_balance G h₁ h₂ o₁₂ h hv hw
  rw [f hv, f hw] at this
  exact mul_right_cancel₀ (pow_ne_zero 2 a0) this

/-- **`Geometry.symmetric_or_two_types`**: with both types and a factor `t ≠ 1` between them the possibility is
    not symmetric. -/
theorem multiple_of_symm (h : H.Reads N p) (sy : ∀ x y : Point (Submodule Dᵐᵒᵖ V), p x y.1 = p y x.1) :
    ∃ a, 0 < a ∧ ∀ v, N v = a * H.formGauge c v := by
  have : Nontrivial V := ⟨e₁, 0, h₁⟩
  have W := G.toIsWeight
  have G' := formGauge_gauge G h₁ h₂ o₁₂
  -- lines that are not orthogonal have one factor
  have near : ∀ {v w : V} (_ : v ≠ 0) (_ : w ≠ 0), H.form v w ≠ 0 → factor N c H v = factor N c H w := by
    intro v w hv hw vw
    have b := gauge_balance G h₁ h₂ o₁₂ h hv hw
    rw [sy] at b
    have pos : p (line D w hw) (line D v hv).1 ≠ 0 := by
      rw [h.lines W hw hv]
      exact div_ne_zero (mul_ne_zero (W.pos hv).ne' (W.scale_pos (mul_ne_zero (inv_ne_zero (H.q_ne hv)) vw)).ne') (W.pos hw).ne'
    have := mul_left_cancel₀ pos b
    exact (sq_eq_sq₀ (factor_pos G hv).le (factor_pos G hw).le).1 this
  -- any two lines have a common line that is orthogonal to neither
  have all : ∀ {v w : V} (_ : v ≠ 0) (_ : w ≠ 0), factor N c H v = factor N c H w := by
    intro v w hv hw
    by_cases vw : H.form v w = 0
    · have hs := sum_ne hv vw
      refine (near hv hs ?_).trans (near hw hs ?_).symm
      · rw [H.add_right, vw, add_zero]; exact H.q_ne hv
      · rw [H.add_right, H.symm0 vw, zero_add]; exact H.q_ne hw
    · exact near hv hw vw
  refine ⟨factor N c H e₁, factor_pos G h₁, fun v => ?_⟩
  by_cases hv : v = 0
  · rw [hv, (W.zero_iff 0).2 rfl, (G'.zero_iff 0).2 rfl, mul_zero]
  rw [all h₁ hv, factor_mul G hv]

/-- **`Geometry.symmetric_or_two_types`**: the values in the two directions, for `N_{c,t}` -/
theorem typeGauge_swap {γ t : ℝ} (P : PowerScale c γ) (t0 : 0 < t) (h : H.Reads (H.typeGauge c γ t) p)
    (G₀ : H.IsGauge (H.typeGauge c γ t) c) {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (ev : H.Even c γ v) (ow : ¬ H.Even c γ w) :
    p (line D v hv) (line D w hw).1 = t ^ 2 * p (line D w hw) (line D v hv).1 := by
  have b := gauge_balance G₀ h₁ h₂ o₁₂ h hv hw
  have fv : factor (H.typeGauge c γ t) c H v = 1 := by
    unfold factor typeGauge; rw [if_pos ev, div_self (formGauge_pos G hv).ne']
  have fw : factor (H.typeGauge c γ t) c H w = t := by
    unfold factor typeGauge; rw [if_neg ow, mul_div_cancel_right₀ _ (formGauge_pos G hw).ne']
  rw [fv, fw, one_pow, mul_one] at b
  rw [b, mul_comm]

end symm

/-! ### Sizes -/

/-- the square root of a non-archimedean absolute value -/
theorem _root_.ChainLaw.IsNonarch.sqrt {c : D → ℝ} (A : IsNonarch c) : IsNonarch fun l => √(c l) where
  nonneg _ := Real.sqrt_nonneg _
  zero_iff a := by rw [Real.sqrt_eq_zero (A.nonneg a), A.zero_iff]
  mul a b := by rw [A.mul, Real.sqrt_mul (A.nonneg a)]
  add a b := by
    rcases le_total (c a) (c b) with l | l
    · rw [max_eq_right (Real.sqrt_le_sqrt l)]
      exact Real.sqrt_le_sqrt ((A.add a b).trans (max_le l le_rfl))
    · rw [max_eq_left (Real.sqrt_le_sqrt l)]
      exact Real.sqrt_le_sqrt ((A.add a b).trans (max_le le_rfl l))

/-- a non-archimedean absolute value `c₀` with `Π(⟨v⟩, P) = c₀(q(v)⁻¹ q(v_P))` -/
def IsSizeOf (H : Herm D V) (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ) (c₀ : D → ℝ) : Prop :=
  IsNonarch c₀ ∧ ∀ (v : V) (hv : v ≠ 0) (P : Submodule Dᵐᵒᵖ V) (u : V), H.IsProj P v u →
    p (line D v hv) P = c₀ ((H.q v)⁻¹ * H.q u)

theorem _root_.ChainLaw.IsNonarch.one {c : D → ℝ} (A : IsNonarch c) : c 1 = 1 := by
  have h := A.mul 1 1
  rw [mul_one] at h
  have : c 1 ≠ 0 := fun k => one_ne_zero ((A.zero_iff 1).1 k)
  exact (mul_eq_left₀ this).1 h.symm

theorem _root_.ChainLaw.IsNonarch.inv {c : D → ℝ} (A : IsNonarch c) {a : D} (ha : a ≠ 0) : c a⁻¹ = (c a)⁻¹ := by
  have := A.mul a a⁻¹
  rw [mul_inv_cancel₀ ha, A.one] at this
  exact eq_inv_of_mul_eq_one_right this.symm

variable [FiniteDimensional Dᵐᵒᵖ V]

/-- **`Geometry.symmetric_possibilities`**: a transition possibility is symmetric if and only if it reads the size of
    `q(v)⁻¹ q(v_P)` for a non-archimedean absolute value; -/
theorem symm_iff_size (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) (hp : H.ortho.IsPossibility p) :
    (∀ x y : Point (Submodule Dᵐᵒᵖ V), p x y.1 = p y x.1) ↔ ∃ c₀, H.IsSizeOf p c₀ := by
  obtain ⟨N, c, G, h⟩ := exists_gauge dim hp
  obtain ⟨e₁, e₂, e₃, h₁, h₂, h₃, o₁₂, o₁₃, o₂₃⟩ := exists_three (H := H) dim
  have : Nontrivial V := ⟨e₁, 0, h₁⟩
  have W := G.toIsWeight
  constructor
  · intro sy
    obtain ⟨a, a0, ha⟩ := multiple_of_symm G h₁ h₂ o₁₂ h sy
    have A := gauge_nonarch G h₁ h₂ h₃ o₁₂ o₁₃ o₂₃
    refine ⟨fun l => √(c l), A.sqrt, fun v hv P u hu => ?_⟩
    rw [h v hv P u hu, ha, ha, mul_div_mul_left _ _ a0.ne']
    unfold formGauge
    beta_reduce
    rw [W.scale_mul, W.scale_inv (H.q_ne hv), Real.sqrt_mul (inv_nonneg.2 (W.scale_nonneg _)), Real.sqrt_inv, inv_mul_eq_div]
  · rintro ⟨c₀, A, hc⟩
    -- the weight `c₀ ∘ q` has the scale `c₀(l*) c₀(l)`
    have W₀ : H.IsWeight (fun v => c₀ (H.q v)) fun l => c₀ (star l) * c₀ l := by
      refine ⟨fun v => A.nonneg _, fun v => ?_, fun l => mul_nonneg (A.nonneg _) (A.nonneg _), fun v l => ?_⟩
      · rw [A.zero_iff]
        exact ⟨fun h => by by_contra hv; exact H.q_ne hv h, fun h => by rw [h]; exact H.zero_right _⟩
      · rw [H.q_smul, A.mul, A.mul]; ring
    have r₀ : H.Reads (fun v => c₀ (H.q v)) p := fun v hv P u hu => by
      rw [hc v hv P u hu, A.mul, A.inv (H.q_ne hv), inv_mul_eq_div]
    -- so the scales agree
    obtain ⟨r, r0, hr⟩ := IsWeight.unique dim W₀ W r₀ h
    have sc : ∀ l, c l = c₀ (star l) * c₀ l := by
      intro l
      have h3 := W.scale e₁ l
      have h4 := W₀.scale e₁ l
      rw [hr, hr, h4] at h3
      have : r * c₀ (H.q e₁) ≠ 0 := mul_ne_zero r0.ne' (W₀.pos h₁).ne'
      exact mul_left_cancel₀ this (by linarith)
    have C := gauge_nonarch G h₁ h₂ h₃ o₁₂ o₁₃ o₂₃
    -- `c₀` is invariant under the involution
    have le : ∀ l, c₀ (star l) ≤ c₀ l := by
      intro l
      by_cases l0 : l = 0
      · rw [l0, star_zero]
      by_contra lt
      push Not at lt
      have s0 : star l ≠ 0 := star_ne_zero.2 l0
      have pl : 0 < c₀ l := lt_of_le_of_ne (A.nonneg _) fun h => l0 ((A.zero_iff l).1 h.symm)
      have ps : 0 < c₀ (star l) := lt_of_le_of_ne (A.nonneg _) fun h => s0 ((A.zero_iff _).1 h.symm)
      set a := l * (star l)⁻¹ with ha
      have a1 : c₀ a < 1 := by rw [ha, A.mul, A.inv s0, ← div_eq_mul_inv, div_lt_one ps]; exact lt
      have a2 : 1 < c₀ (star a) := by
        rw [ha, StarMul.star_mul, star_inv₀, star_star, A.mul, A.inv l0, inv_mul_eq_div, one_lt_div pl]; exact lt
      have a3 : c a = 1 := by
        rw [sc, ha, StarMul.star_mul, star_inv₀, star_star, A.mul, A.mul, A.inv l0, A.inv s0]; field_simp
      -- a strict inequality gives the value of a sum
      have big : ∀ {x : D}, 1 < c₀ x → c₀ (1 + x) = c₀ x := by
        intro x hx
        refine le_antisymm ((A.add 1 x).trans (max_le (by rw [A.one]; exact hx.le) le_rfl)) ?_
        have n1 : c₀ (-1 : D) = 1 := by
          have h := A.mul (-1) (-1)
          rw [neg_one_mul, neg_neg, A.one] at h
          have h0 := A.nonneg (-1 : D)
          nlinarith [sq_nonneg (c₀ (-1 : D) - 1)]
        have h5 := A.add (1 + x) (-1)
        rw [n1, show 1 + x + -1 = x by abel] at h5
        rcases le_max_iff.1 h5 with h | h
        · exact h
        · linarith
      have small : c₀ (1 + a) = 1 := by
        refine le_antisymm ((A.add 1 a).trans (max_le (by rw [A.one]) a1.le)) ?_
        have h5 := A.add (1 + a) (-a)
        have n1 : c₀ (-a) = c₀ a := by
          have h := A.mul (-a) (-a)
          rw [neg_mul_neg, A.mul] at h
          exact ((mul_self_inj (A.nonneg _) (A.nonneg _)).1 h).symm
        rw [n1, show 1 + a + -a = 1 by abel, A.one] at h5
        rcases le_max_iff.1 h5 with h | h
        · exact h
        · linarith
      have h6 := C.add 1 a
      rw [C.one, a3, max_self, sc, star_add, star_one, big a2, small, mul_one] at h6
      linarith
    have st : ∀ l, c₀ (star l) = c₀ l := fun l => le_antisymm (le l) (by have := le (star l); rwa [star_star] at this)
    -- so the weight is `N_c`, up to a factor
    refine symm_of_multiple G h₁ h₂ o₁₂ h (a := r) fun v => ?_
    rw [hr]
    unfold formGauge
    rw [sc, st, Real.sqrt_mul_self (A.nonneg _)]

/-- and it is symmetric if the values of its scale are dense. -/
theorem symm_of_dense (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) (G : H.IsGauge N c) (h : H.Reads N p) (d : DenseScale c)
    (x y : Point (Submodule Dᵐᵒᵖ V)) : p x y.1 = p y x.1 := by
  obtain ⟨e₁, e₂, -, h₁, h₂, -, o₁₂, -⟩ := exists_three (H := H) dim
  obtain ⟨a, -, ha⟩ := dense_types G h₁ h₂ o₁₂ d
  exact symm_of_multiple G h₁ h₂ o₁₂ h ha x y

end Herm

end ChainLaw
