import Mathlib.Topology.Instances.Real.Lemmas
import Shared.Space.Weights

/-!
# Gauges: a maximum in place of the sum

`Geometry.scale_of_a_gauge`: the scale of
a gauge is a non-archimedean absolute value.  Two of three orthogonal vectors are scaled so that the form takes
values of the same size at them, up to a factor near to one; then the inequality of the maximum holds up to
the same factor.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

/-- numbers: two expressions for one maximum -/
theorem max_pair {k r X : ℝ} (k0 : 0 < k) (r0 : 0 < r) (h1 : X = max (max 1 k) (r * k))
    (h2 : X = max (max 1 k) r⁻¹) : X = max 1 k ∧ r * k ≤ max 1 k ∧ 1 ≤ r * max 1 k := by
  have rr : r * r⁻¹ = 1 := mul_inv_cancel₀ r0.ne'
  have m1 : (1 : ℝ) ≤ max 1 k := le_max_left _ _
  have m2 : k ≤ max 1 k := le_max_right _ _
  have a1 : r * k ≤ max 1 k := by
    by_contra h
    push Not at h
    rw [max_eq_right h.le] at h1
    have e : r⁻¹ = r * k := by
      rcases le_total r⁻¹ (max 1 k) with l | l
      · rw [max_eq_left l] at h2; linarith
      · rw [max_eq_right l] at h2; linarith
    have : 1 < r⁻¹ := by rw [e]; linarith
    have r1 : r < 1 := by nlinarith
    have : r * k < k := by nlinarith
    linarith
  have a2 : r⁻¹ ≤ max 1 k := by
    rw [max_eq_left a1] at h1
    rw [← h1, h2]; exact le_max_right _ _
  rw [max_eq_left a1] at h1
  refine ⟨h1, a1, ?_⟩
  have := mul_le_mul_of_nonneg_left a2 r0.le
  rwa [rr] at this

namespace Herm

local notation "mx" => Max.max (α := ℝ)

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
variable {H : Herm D V} {N : V → ℝ} {c : D → ℝ}

theorem sum_ne {a b : V} (ha : a ≠ 0) (ab : H.form a b = 0) : a + b ≠ 0 := fun k => by
  have : H.form a (a + b) = 0 := by rw [k, H.zero_right]
  rw [H.add_right, ab, add_zero] at this; exact H.q_ne ha this

variable (G : H.IsGauge N c)

include G

/-- For `a ⊥ b`, `κ = q(b)⁻¹ q(a)` and `r = N(b)/N(a)`, `c(1 + κ) = max(1, c(κ))`, and `r` lies
    between `1` and `1/c(κ)`. -/
theorem gauge_pair {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (ab : H.form a b = 0) :
    c (1 + (H.q b)⁻¹ * H.q a) = mx 1 (c ((H.q b)⁻¹ * H.q a)) ∧
      N b / N a * c ((H.q b)⁻¹ * H.q a) ≤ mx 1 (c ((H.q b)⁻¹ * H.q a)) ∧
      1 ≤ N b / N a * mx 1 (c ((H.q b)⁻¹ * H.q a)) := by
  have : Nontrivial V := ⟨a, 0, ha⟩
  have W := G.toIsWeight
  -- one expression, for any orthogonal pair
  have key : ∀ {a b : V}, a ≠ 0 → b ≠ 0 → H.form a b = 0 → N a * c (1 + (H.q b)⁻¹ * H.q a) =
      mx (mx (N a) (N a * c ((H.q b)⁻¹ * H.q a))) (N b * c ((H.q b)⁻¹ * H.q a)) := by
    intro a b ha hb ab
    set κ := (H.q b)⁻¹ * H.q a with hκ
    have o : H.form ((a + b) <• κ) (a - b <• κ) = 0 := by
      rw [H.smul_left, H.sub_right, H.add_left, H.symm0 ab, add_zero, H.smul_right, H.add_left, ab, zero_add]
      show star κ * (H.q a - H.q b * κ) = 0
      rw [hκ, mul_inv_cancel_left₀ (H.q_ne hb), sub_self, mul_zero]
    have e : a <• (1 + κ) = (a + b) <• κ + (a - b <• κ) := by
      rw [MulOpposite.op_add, add_smul, smul_add, MulOpposite.op_one, one_smul]; abel
    have n1 : N (a - b <• κ) = mx (N a) (N b * c κ) := by
      have : a - b <• κ = a + b <• (-κ) := by rw [MulOpposite.op_neg, neg_smul, sub_eq_add_neg]
      rw [this, G.max _ _ (by rw [H.smul_right, ab, zero_mul]), W.scale, W.scale_neg]
    rw [← W.scale, e, G.max _ _ o, W.scale, G.max _ _ ab, n1, max_mul_of_nonneg _ _ (W.scale_nonneg _)]
    apply le_antisymm
    · refine max_le (max_le ?_ (le_max_right _ _)) (max_le ?_ (le_max_right _ _))
      · exact le_max_of_le_left (le_max_right _ _)
      · exact le_max_of_le_left (le_max_left _ _)
    · refine max_le (max_le ?_ ?_) ?_
      · exact le_max_of_le_right (le_max_left _ _)
      · exact le_max_of_le_left (le_max_left _ _)
      · exact le_max_of_le_right (le_max_right _ _)
  have qa := H.q_ne ha
  have qb := H.q_ne hb
  have k0 : (H.q b)⁻¹ * H.q a ≠ 0 := mul_ne_zero (inv_ne_zero qb) qa
  have ka := key ha hb ab
  have kb := key hb ha (H.symm0 ab)
  have inv : (H.q a)⁻¹ * H.q b = ((H.q b)⁻¹ * H.q a)⁻¹ := by rw [mul_inv_rev, inv_inv]
  rw [inv] at kb
  set κ := (H.q b)⁻¹ * H.q a with hκ
  have na := W.pos ha
  have nb := W.pos hb
  have ck := W.scale_pos k0
  -- multiply the second one by `c(κ)`
  have s : c (1 + κ⁻¹) * c κ = c (1 + κ) := by
    rw [← W.scale_mul, add_mul, one_mul, inv_mul_cancel₀ k0, add_comm]
  rw [W.scale_inv k0] at kb
  refine max_pair ck (div_pos nb na) ?_ ?_
  · have : c (1 + κ) = N a * c (1 + κ) / N a := by field_simp
    rw [this, ka, ← max_div_div_right na.le, ← max_div_div_right na.le]
    congr 1
    · congr 1 <;> field_simp
    · ring
  · have : c (1 + κ) = N b * c (1 + κ⁻¹) * (c κ / N b) := by rw [← s]; field_simp
    rw [this, kb, max_mul_of_nonneg _ _ (by positivity), max_mul_of_nonneg _ _ (by positivity), max_comm (N b * _)]
    congr 1
    · congr 1 <;> field_simp
    · field_simp

/-- `c(q(u + w)) = max(c(q(u)), c(q(w)))` for `u ⊥ w` -/
theorem gauge_q {u w : V} (uw : H.form u w = 0) : c (H.q (u + w)) = mx (c (H.q u)) (c (H.q w)) := by
  by_cases hu : u = 0
  · subst hu
    have : Nontrivial V ∨ Subsingleton V := (subsingleton_or_nontrivial V).symm
    rcases this with h | h
    · have W := G.toIsWeight
      have z : H.q (0 : V) = 0 := H.zero_right _
      rw [zero_add, z, W.scale_zero, max_eq_right (W.scale_nonneg _)]
    · rw [Subsingleton.elim (0 + w) (0 : V), Subsingleton.elim w (0 : V), max_self]
  have : Nontrivial V := ⟨u, 0, hu⟩
  have W := G.toIsWeight
  by_cases hw : w = 0
  · subst hw
    have z : H.q (0 : V) = 0 := H.zero_right _
    rw [add_zero, z, W.scale_zero, max_eq_left (W.scale_nonneg _)]
  have h := (gauge_pair G hu hw uw).1
  have qw := H.q_ne hw
  have e : H.q (u + w) = H.q w * (1 + (H.q w)⁻¹ * H.q u) := by
    rw [mul_add, mul_one, mul_inv_cancel_left₀ qw, H.q_add uw, add_comm]
  rw [e, W.scale_mul, h, mul_max_of_nonneg _ _ (W.scale_nonneg _), mul_one, W.scale_mul, W.scale_inv qw,
    mul_inv_cancel_left₀ (W.scale_pos qw).ne', max_comm]

/-- The gauge of a projection on a ray -/
theorem gauge_proj {w : V} (hw : w ≠ 0) (v : V) : N w * c (H.co w v) ≤ N v := by
  have o := H.form_co hw v
  have e : v = w <• H.co w v + (v - w <• H.co w v) := by abel
  have : N v = mx (N (w <• H.co w v)) (N (v - w <• H.co w v)) := by
    rw [← G.max _ _ (by rw [H.smul_left, o, mul_zero]), ← e]
  rw [this, G.scale]; exact le_max_left _ _

variable {a₀ b₀ : V} (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) (o₀ : H.form a₀ b₀ = 0)

include ha₀ hb₀ o₀ in
/-- The involution preserves the scale. -/
theorem gauge_star (l : D) : c (star l) = c l := by
  have : Nontrivial V := ⟨a₀, 0, ha₀⟩
  have W := G.toIsWeight
  -- a number `ν` with `c(ν) c(ν*) = 1`
  have key : ∀ ν : D, ν ≠ 0 → c ν * c (star ν) = 1 → c ν ≤ 1 := by
    intro ν n0 h
    by_contra lt
    push Not at lt
    set κ := (H.q b₀)⁻¹ * H.q a₀ with hκ
    have ck : 0 < c κ := W.scale_pos (mul_ne_zero (inv_ne_zero (H.q_ne hb₀)) (H.q_ne ha₀))
    have na := W.pos ha₀
    have nb := W.pos hb₀
    -- scale `b₀` by powers of `ν`
    have pw : ∀ n : ℕ, c (ν ^ n) = c ν ^ n := by
      intro n; induction n with
      | zero => rw [pow_zero, pow_zero, W.scale_one]
      | succ n ih => rw [pow_succ, W.scale_mul, ih, pow_succ]
    have pws : ∀ n : ℕ, c (star (ν ^ n)) = c (star ν) ^ n := by
      intro n; induction n with
      | zero => rw [pow_zero, star_one, pow_zero, W.scale_one]
      | succ n ih => rw [pow_succ, StarMul.star_mul, W.scale_mul, ih, pow_succ, mul_comm]
    have bd : ∀ n : ℕ, N b₀ / N a₀ * c ν ^ n * c κ ≤ mx 1 (c κ) := by
      intro n
      have p0 : ν ^ n ≠ 0 := pow_ne_zero _ n0
      have h1 := (gauge_pair G ha₀ (smul_ne hb₀ p0) (by rw [H.smul_right, o₀, zero_mul])).2.1
      have h2 : c ((H.q (b₀ <• ν ^ n))⁻¹ * H.q a₀) = c κ := by
        have q0 := H.q_ne hb₀
        rw [H.q_smul, hκ, W.scale_mul, W.scale_mul, W.scale_inv (mul_ne_zero (mul_ne_zero (star_ne_zero.2 p0) q0) p0), W.scale_mul,
          W.scale_mul, W.scale_inv q0, pw, pws]
        have : c (star ν) ^ n * c ν ^ n = 1 := by rw [← mul_pow, mul_comm, h, one_pow]
        have cq := (W.scale_pos q0).ne'
        have e : c (star ν) ^ n * c (H.q b₀) * c ν ^ n = c (H.q b₀) := by
          rw [mul_comm (c (star ν) ^ n), mul_assoc, this, mul_one]
        rw [e]
      rw [h2, W.scale, pw] at h1
      calc N b₀ / N a₀ * c ν ^ n * c κ = N b₀ * c ν ^ n / N a₀ * c κ := by ring
        _ ≤ _ := h1
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (mx 1 (c κ) / (N b₀ / N a₀ * c κ)) lt
    rw [div_lt_iff₀ (by positivity)] at hn
    have := bd n
    linarith
  by_cases l0 : l = 0
  · rw [l0, star_zero]
  have s0 : star l ≠ 0 := star_ne_zero.2 l0
  have cl := W.scale_pos l0
  have cs := W.scale_pos s0
  -- apply it to `l (l*)⁻¹` and to its inverse
  have k1 := key (l * (star l)⁻¹) (mul_ne_zero l0 (inv_ne_zero s0)) (by
    rw [StarMul.star_mul, star_inv₀, star_star, W.scale_mul, W.scale_mul, W.scale_inv s0, W.scale_inv l0]; field_simp)
  have k2 := key (star l * l⁻¹) (mul_ne_zero s0 (inv_ne_zero l0)) (by
    rw [StarMul.star_mul, star_inv₀, star_star, W.scale_mul, W.scale_mul, W.scale_inv s0, W.scale_inv l0]; field_simp)
  rw [W.scale_mul, W.scale_inv s0, ← div_eq_mul_inv, div_le_one cs] at k1
  rw [W.scale_mul, W.scale_inv l0, ← div_eq_mul_inv, div_le_one cl] at k2
  exact le_antisymm k2 k1

/-- the inequality of the maximum up to a factor, from an orthogonal pair at which the values of the form and of the
    gauge are nearly the same -/
theorem gauge_add_near {a b : V} (ha : a ≠ 0) (hb : b ≠ 0) (ab : H.form a b = 0) {E : ℝ} (E1 : 1 ≤ E)
    (h1 : c ((H.q b)⁻¹ * H.q a) ≤ E) (h2 : 1 ≤ E * c ((H.q b)⁻¹ * H.q a)) (l m : D) :
    c (l + m) ≤ E ^ 2 * mx (c l) (c m) := by
  have : Nontrivial V := ⟨a, 0, ha⟩
  have W := G.toIsWeight
  have na := W.pos ha
  have nb := W.pos hb
  have qa := H.q_ne ha
  have qb := H.q_ne hb
  have st := gauge_star G ha hb ab
  have ck : 0 < c ((H.q b)⁻¹ * H.q a) := W.scale_pos (mul_ne_zero (inv_ne_zero qb) qa)
  obtain ⟨-, r1, r2⟩ := gauge_pair G ha hb ab
  set k := c ((H.q b)⁻¹ * H.q a) with hk
  have E0 : 0 < E := by linarith
  -- `N(b)/N(a)` is near to one too
  have rE : N b ≤ E * N a := by
    have : N b / N a * k ≤ E * k := r1.trans (max_le h2 (by nlinarith))
    have := le_of_mul_le_mul_right this ck
    rwa [div_le_iff₀ na] at this
  have rE' : N a ≤ E * N b := by
    have : 1 ≤ N b / N a * E := r2.trans (mul_le_mul_of_nonneg_left (max_le E1 h1) (by positivity))
    rw [div_mul_eq_mul_div, le_div_iff₀ na] at this; linarith
  by_cases lm : l = 0 ∧ m = 0
  · rw [lm.1, lm.2, add_zero, W.scale_zero, max_self, mul_zero]
  -- the vectors `w` and `v = a + b`
  set α := (H.q a)⁻¹ * star l with hα
  set β := (H.q b)⁻¹ * star m with hβ
  set x := c α with hx
  set y := c β with hy
  have o : H.form (a <• α) (b <• β) = 0 := by rw [H.smul_left, H.smul_right, ab, zero_mul, mul_zero]
  set w := a <• α + b <• β with hw
  have w0 : w ≠ 0 := fun h => lm (by
    have h1 : H.form a w = star l := by
      rw [hw, H.add_right, H.smul_right, H.smul_right, ab, zero_mul, add_zero, hα]
      exact mul_inv_cancel_left₀ qa _
    have h2 : H.form b w = star m := by
      rw [hw, H.add_right, H.smul_right, H.smul_right, H.symm0 ab, zero_mul, zero_add, hβ]
      exact mul_inv_cancel_left₀ qb _
    rw [h, H.zero_right] at h1 h2
    exact ⟨star_eq_zero.1 h1.symm, star_eq_zero.1 h2.symm⟩)
  have wv : H.form w (a + b) = l + m := by
    rw [hw, H.add_left, H.smul_left, H.smul_left, H.add_right, H.add_right, ab, H.symm0 ab, add_zero, zero_add]
    rw [hα, hβ, StarMul.star_mul, StarMul.star_mul, star_star, star_star, star_inv₀, star_inv₀, H.q_star, H.q_star]
    show l * (H.q a)⁻¹ * H.q a + m * (H.q b)⁻¹ * H.q b = _
    rw [inv_mul_cancel_right₀ qa, inv_mul_cancel_right₀ qb]
  have p := gauge_proj G w0 (a + b)
  unfold co at p
  rw [wv, W.scale_mul, W.scale_inv (H.q_ne w0), G.max _ _ ab] at p
  -- the values at `w`
  have cqa := W.scale_pos qa
  have cqb := W.scale_pos qb
  have xl : c (H.q a) * x = c l := by rw [hx, hα, W.scale_mul, W.scale_inv qa, st, mul_inv_cancel_left₀ cqa.ne']
  have ym : c (H.q b) * y = c m := by rw [hy, hβ, W.scale_mul, W.scale_inv qb, st, mul_inv_cancel_left₀ cqb.ne']
  have qw : c (H.q w) = mx (c l * x) (c m * y) := by
    have t1 : c (H.q (a <• α)) = c l * x := by
      rw [H.q_smul, W.scale_mul, W.scale_mul, st, ← xl]; show x * _ * x = _; ring
    have t2 : c (H.q (b <• β)) = c m * y := by
      rw [H.q_smul, W.scale_mul, W.scale_mul, st, ← ym]; show y * _ * y = _; ring
    rw [hw, gauge_q G o, t1, t2]
  have nw : N w = mx (N a * x) (N b * y) := by rw [hw, G.max _ _ o, W.scale, W.scale]
  have x0 : 0 ≤ x := W.scale_nonneg _
  have y0 : 0 ≤ y := W.scale_nonneg _
  have z0 : 0 < mx x y := by
    by_contra h
    push Not at h
    have hx0 : x = 0 := le_antisymm ((le_max_left _ _).trans h) x0
    have hy0 : y = 0 := le_antisymm ((le_max_right _ _).trans h) y0
    have : N w = 0 := by rw [nw, hx0, hy0, mul_zero, mul_zero, max_self]
    exact (W.pos w0).ne' this
  set M := mx (c l) (c m) with hM
  have M0 : 0 ≤ M := (W.scale_nonneg _).trans (le_max_left _ _)
  have cw := W.scale_pos (H.q_ne w0)
  -- the three estimates
  have e1 : mx (N a) (N b) ≤ E * N a := max_le (by nlinarith) rE
  have e2 : c (H.q w) ≤ M * mx x y := by
    rw [qw]
    exact max_le (mul_le_mul (le_max_left _ _) (le_max_left _ _) x0 M0) (mul_le_mul (le_max_right _ _) (le_max_right _ _) y0 M0)
  have e3 : N a * mx x y ≤ E * N w := by
    rw [nw, mul_max_of_nonneg _ _ na.le, mul_max_of_nonneg _ _ E0.le]
    refine max_le (le_max_of_le_left ?_) (le_max_of_le_right ?_)
    · have : 0 ≤ N a * x := by positivity
      nlinarith
    · have := mul_le_mul_of_nonneg_right rE' y0; linarith
  have p' : N w * c (l + m) ≤ E * N a * (M * mx x y) := by
    have h3 : N w * c (l + m) = N w * ((c (H.q w))⁻¹ * c (l + m)) * c (H.q w) := by field_simp
    rw [h3]
    exact mul_le_mul (p.trans e1) e2 cw.le (by positivity)
  have p2 : N w * c (l + m) ≤ N w * (E ^ 2 * M) := by
    calc N w * c (l + m) ≤ E * N a * (M * mx x y) := p'
      _ = E * M * (N a * mx x y) := by ring
      _ ≤ E * M * (E * N w) := mul_le_mul_of_nonneg_left e3 (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_left p2 (W.pos w0)

end Herm

end ChainLaw
