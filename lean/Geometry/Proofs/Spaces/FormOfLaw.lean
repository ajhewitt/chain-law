import Geometry.Proofs.Spaces.InfiniteHilbert

/-!
# Functions with the parallelogram law

Let `N` be a real function on a space over `K = ℝ`, `ℂ` or `ℍ` with a positive definite form, with
`N(v a) = |a|² N(v)`, the parallelogram law, and `|N(v)| ≤ B |v|²`.  Then `N` has a maximum on the unit sphere
of every subspace of finite dimension, at a vector `x` say, and `N(x + w) = N(x) + N(w)` for `w ⊥ x`.  So on
such a subspace a nonnegative `N` is a sum of functions `v ↦ |h(v, v_k)|²`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

universe u v

namespace ChainLaw

/-! ### On a real space with an inner product -/

section real

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] {N : X → ℝ} (par : ∀ u v, N (u + v) + N (u - v) = 2 * N u + 2 * N v)

include par

theorem par_zero : N 0 = 0 := by have := par 0 0; rw [add_zero, sub_zero] at this; linarith

theorem par_neg (v : X) : N (-v) = N v := by have := par 0 v; rw [zero_add, zero_sub, par_zero par] at this; linarith

theorem par_two (v : X) : N ((2 : ℝ) • v) = 4 * N v := by
  have := par v v
  rw [sub_self, par_zero par, add_zero, ← two_smul ℝ v] at this; linarith

/-- the mixed part `N(x + w) - N(x) - N(w)` doubles with `w` -/
theorem cross_two (x w : X) : N (x + (2 : ℝ) • w) - N x - N ((2 : ℝ) • w) = 2 * (N (x + w) - N x - N w) := by
  have h := par (x + w) w
  rw [add_sub_cancel_right, add_assoc, ← two_smul ℝ w] at h
  rw [par_two par]; linarith

theorem cross_neg (x w : X) : N (x + -w) - N x - N (-w) = -(N (x + w) - N x - N w) := by
  have h := par x w
  rw [par_neg par, ← sub_eq_add_neg]; linarith

theorem cross_pow (x w : X) (n : ℕ) : N (x + w) - N x - N w = 2 ^ n * (N (x + ((1 / 2 : ℝ) ^ n) • w) - N x - N (((1 / 2 : ℝ) ^ n) • w)) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul, one_mul]
  | succ n ih =>
    have := cross_two par x (((1 / 2 : ℝ) ^ (n + 1)) • w)
    have e : (2 : ℝ) • ((1 / 2 : ℝ) ^ (n + 1)) • w = ((1 / 2 : ℝ) ^ n) • w := by rw [smul_smul]; congr 1; rw [pow_succ]; ring
    rw [e] at this
    rw [ih, this, pow_succ]; ring

/-- the mixed part vanishes if it is at most quadratic -/
theorem cross_zero {x w : X} {C : ℝ} (h : ∀ t : ℝ, N (x + t • w) - N x - N (t • w) ≤ C * t ^ 2) : N (x + w) = N x + N w := by
  have le : ∀ {s : ℝ}, (s = 1 ∨ s = -1) → N (x + s • w) - N x - N (s • w) ≤ 0 := by
    intro s hs
    have key : ∀ n : ℕ, N (x + s • w) - N x - N (s • w) ≤ C * (1 / 2 : ℝ) ^ n := by
      intro n
      rw [cross_pow par x (s • w) n, smul_smul]
      have h1 := h ((1 / 2 : ℝ) ^ n * s)
      have s2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
      have p : (0 : ℝ) < 2 ^ n := by positivity
      have e : (2 : ℝ) ^ n * (C * ((1 / 2 : ℝ) ^ n * s) ^ 2) = C * (1 / 2 : ℝ) ^ n := by
        rw [mul_pow, s2, mul_one, one_div, inv_pow]; field_simp
      rw [← e]
      exact mul_le_mul_of_nonneg_left h1 p.le
    have lim : Filter.Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds (C * 0)) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul C
    rw [mul_zero] at lim
    exact ge_of_tendsto' lim key
  have h1 := le (.inl rfl)
  have h2 := le (.inr rfl)
  rw [one_smul] at h1
  rw [neg_one_smul, cross_neg par] at h2
  linarith

/-- a bounded function with the parallelogram law is continuous -/
theorem par_continuous {B : ℝ} (hB : ∀ v, |N v| ≤ B * ‖v‖ ^ 2) : Continuous N := by
  have B0 : 0 ≤ B ∨ ∀ v : X, ‖v‖ = 0 := by
    by_cases k : 0 ≤ B
    · exact .inl k
    · right; intro v
      by_contra n
      have := (abs_nonneg _).trans (hB v)
      have p : 0 < ‖v‖ ^ 2 := by positivity
      nlinarith [not_le.1 k]
  rcases B0 with B0 | B0
  swap
  · have : ∀ v w : X, v = w := fun v w => by rw [norm_eq_zero.1 (B0 v), norm_eq_zero.1 (B0 w)]
    exact continuous_iff_continuousAt.2 fun v => by
      have : N = fun _ => N v := funext fun w => by rw [this w v]
      rw [this]; exact continuousAt_const
  refine continuous_iff_continuousAt.2 fun v => Metric.continuousAt_iff.2 fun ε hε => ?_
  set C := B * ((‖v‖ + 1) ^ 2 + ‖v‖ ^ 2 + 1) with hC
  have C0 : 0 ≤ C := by positivity
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (C + B) * (1 / 2 : ℝ) ^ n < ε := by
    have lim : Filter.Tendsto (fun n : ℕ => (C + B) * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds ((C + B) * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
    rw [mul_zero] at lim
    exact ((tendsto_order.1 lim).2 ε hε).exists
  have p : (0 : ℝ) < (1 / 2) ^ n := by positivity
  refine ⟨(1 / 2) ^ n, p, fun {y} hy => ?_⟩
  rw [dist_eq_norm] at hy
  set w := y - v with hw
  have ey : y = v + w := by rw [hw]; abel
  -- the mixed part is small
  have two : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
  have ew : ((1 / 2 : ℝ) ^ n) • ((2 : ℝ) ^ n • w) = w := by rw [smul_smul, mul_comm, two, one_smul]
  have h1 := cross_pow par v ((2 : ℝ) ^ n • w) n
  rw [ew] at h1
  have n1 : ‖(2 : ℝ) ^ n • w‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← two]
    exact mul_le_mul_of_nonneg_left hy.le (by positivity)
  have b : |N (v + (2 : ℝ) ^ n • w) - N v - N ((2 : ℝ) ^ n • w)| ≤ C := by
    have a1 := hB (v + (2 : ℝ) ^ n • w); have a2 := hB v; have a3 := hB ((2 : ℝ) ^ n • w)
    have t1 : ‖v + (2 : ℝ) ^ n • w‖ ^ 2 ≤ (‖v‖ + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (by linarith)) 2
    have t3 : ‖(2 : ℝ) ^ n • w‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) n1
    have m1 := mul_le_mul_of_nonneg_left t1 B0
    have m3 := mul_le_mul_of_nonneg_left t3 B0
    rw [abs_le] at a1 a2 a3 ⊢
    rw [hC]
    constructor <;> nlinarith
  have c : |N (v + w) - N v - N w| ≤ C * (1 / 2) ^ n := by
    have : N (v + w) - N v - N w = (1 / 2) ^ n * (N (v + (2 : ℝ) ^ n • w) - N v - N ((2 : ℝ) ^ n • w)) := by
      rw [h1, ← mul_assoc, mul_comm ((1 / 2 : ℝ) ^ n), two, one_mul]
    rw [this, abs_mul, abs_of_pos p, mul_comm]
    exact mul_le_mul_of_nonneg_right b p.le
  have d : |N w| ≤ B * (1 / 2) ^ n := by
    refine (hB w).trans (mul_le_mul_of_nonneg_left ?_ B0)
    have w1 : ‖w‖ ≤ 1 := hy.le.trans (pow_le_one₀ (by norm_num) (by norm_num))
    calc ‖w‖ ^ 2 = ‖w‖ * ‖w‖ := pow_two _
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right w1 (norm_nonneg _)
      _ ≤ (1 / 2) ^ n := by rw [one_mul]; exact hy.le
  rw [Real.dist_eq, ey]
  have : N (v + w) - N v = (N (v + w) - N v - N w) + N w := by ring
  rw [this]
  refine (abs_add_le _ _).trans_lt (lt_of_le_of_lt (add_le_add c d) ?_)
  rw [← add_mul]; exact hn

end real

/-! ### On a space with a form over `K` -/

namespace Herm

open Scalars

variable {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
  {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {H : Herm D V} (S : HilData H K)

namespace HilData

/-- a subspace of finite dimension over the scalars is one over the real numbers -/
theorem exists_real [FiniteDimensional ℝ K] {Q : Submodule Dᵐᵒᵖ V} (fg : Q.FG) : ∃ R : Submodule ℝ (Hil S), FiniteDimensional ℝ R ∧ ∀ v : Hil S, v ∈ R ↔ S.out v ∈ Q := by
  refine Submodule.fg_induction (motive := fun Q _ => ∃ R : Submodule ℝ (Hil S), FiniteDimensional ℝ R ∧ ∀ v : Hil S, v ∈ R ↔ S.out v ∈ Q) (fun x => ?_) (fun P Q _ _ hP hQ => ?_) Q fg
  · refine ⟨LinearMap.range (S.rm.rt.flip (S.inj x)), inferInstance, fun v => ?_⟩
    constructor
    · rintro ⟨k, rfl⟩
      exact Submodule.mem_span_singleton.2 ⟨MulOpposite.op (S.ψ k), rfl⟩
    · intro h
      obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 h
      refine ⟨S.φ d.unop, ?_⟩
      show S.inj (x <• S.ψ (S.φ d.unop)) = v
      rw [S.ψ_eq rfl, MulOpposite.op_unop]; exact hd
  · obtain ⟨R₁, f₁, h₁⟩ := hP
    obtain ⟨R₂, f₂, h₂⟩ := hQ
    refine ⟨R₁ ⊔ R₂, inferInstance, fun v => ?_⟩
    rw [Submodule.mem_sup, Submodule.mem_sup]
    constructor
    · rintro ⟨a, ha, b, hb, e⟩; exact ⟨a, (h₁ a).1 ha, b, (h₂ b).1 hb, e⟩
    · rintro ⟨a, ha, b, hb, e⟩; exact ⟨a, (h₁ a).2 ha, b, (h₂ b).2 hb, e⟩

theorem ip_add_right (u v w : Hil S) : S.ip u (v + w) = S.ip u v + S.ip u w := hh_add_right _ _ _
theorem ip_sub_right (u v w : Hil S) : S.ip u (v - w) = S.ip u v - S.ip u w := hh_sub_right _ _ _
theorem ip_add_left (u v w : Hil S) : S.ip (u + v) w = S.ip u w + S.ip v w := hh_add_left _ _ _
theorem ip_sub_left (u v w : Hil S) : S.ip (u - v) w = S.ip u w - S.ip v w := hh_sub_left _ _ _
theorem ip_symm (u v : Hil S) : S.ip v u = star (S.ip u v) := hh_symm S.pos S.he _ _
theorem ip_self' (v : Hil S) : S.ip v v = algebraMap ℝ K (‖v‖ ^ 2) := by rw [S.ip_self, S.norm_sq]
theorem ip_rt (u v : Hil S) (k : K) : S.ip u (S.rm.rt k v) = S.ip u v * k := S.ip_smul_right u v k
theorem rt_ip (u v : Hil S) (k : K) : S.ip (S.rm.rt k u) v = star k * S.ip u v := S.ip_smul_left u v k
theorem ip_real (u v : Hil S) (r : ℝ) : S.ip u (r • v) = S.ip u v * algebraMap ℝ K r := S.ip_smul_right u v _
theorem ip_zero {u v : Hil S} : S.ip u v = 0 ↔ H.form (S.out u) (S.out v) = 0 := hh_zero S.he

theorem rt_real (r : ℝ) (v : Hil S) : S.rm.rt (algebraMap ℝ K r) v = r • v := rfl

theorem rt_mem {Q : Submodule Dᵐᵒᵖ V} {v : Hil S} (h : S.out v ∈ Q) (k : K) : S.out (S.rm.rt k v) ∈ Q := Q.smul_mem _ h

/-- **a nonnegative function with the parallelogram law is a sum of squares** on every subspace of finite dimension -/
theorem sum_of_squares [FiniteDimensional ℝ K] {N : Hil S → ℝ} (par : ∀ u v, N (u + v) + N (u - v) = 2 * N u + 2 * N v) {B : ℝ} (hB : ∀ v, |N v| ≤ B * ‖v‖ ^ 2)
    (sc : ∀ v k, N (S.rm.rt k v) = ‖k‖ ^ 2 * N v) : ∀ (n : ℕ) (Q : Submodule Dᵐᵒᵖ V) [FiniteDimensional Dᵐᵒᵖ Q], Module.finrank Dᵐᵒᵖ Q = n → (∀ v : Hil S, S.out v ∈ Q → 0 ≤ N v) →
    ∃ l : List (Hil S), (∀ v ∈ l, S.out v ∈ Q) ∧ ∀ y : Hil S, S.out y ∈ Q → N y = (l.map fun v => ‖S.ip y v‖ ^ 2).sum := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q _ hn pos
    by_cases Q0 : Q = ⊥
    · refine ⟨[], fun v hv => absurd hv List.not_mem_nil, fun y hy => ?_⟩
      have hy : S.out y ∈ (⊥ : Submodule Dᵐᵒᵖ V) := by rw [← Q0]; exact hy
      have z : S.out y = 0 := (Submodule.mem_bot (R := Dᵐᵒᵖ) (M := V)).1 hy
      have : y = 0 := z
      rw [this, par_zero par]; rfl
    obtain ⟨R, fR, hR⟩ := S.exists_real (Submodule.fg_iff_finiteDimensional Q |>.2 inferInstance)
    -- a unit vector where `N` is maximal
    obtain ⟨x, xQ, x1, mx⟩ : ∃ x : Hil S, S.out x ∈ Q ∧ ‖x‖ = 1 ∧ ∀ v : Hil S, S.out v ∈ Q → N v ≤ N x * ‖v‖ ^ 2 := by
      have cR : IsCompact (Metric.sphere (0 : R) 1) := isCompact_sphere _ _
      obtain ⟨u, hu, u0⟩ := (Submodule.ne_bot_iff Q).1 Q0
      have u0' : (S.inj u) ≠ 0 := u0
      have nu : 0 < ‖S.inj u‖ := norm_pos_iff.2 u0'
      have ne : (Metric.sphere (0 : R) 1).Nonempty := by
        refine ⟨⟨‖S.inj u‖⁻¹ • S.inj u, R.smul_mem _ ((hR _).2 hu)⟩, ?_⟩
        rw [mem_sphere_zero_iff_norm]
        show ‖‖S.inj u‖⁻¹ • S.inj u‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nu.ne']
      obtain ⟨x, hx, hm⟩ := cR.exists_isMaxOn ne ((par_continuous par hB).comp continuous_subtype_val).continuousOn
      refine ⟨x, (hR _).1 x.2, mem_sphere_zero_iff_norm.1 hx, fun v hv => ?_⟩
      by_cases v0 : v = 0
      · rw [v0, par_zero par, norm_zero]; simp
      have nv : 0 < ‖v‖ := norm_pos_iff.2 v0
      have h : N (‖v‖⁻¹ • v) ≤ N x := hm (show (⟨‖v‖⁻¹ • v, R.smul_mem _ ((hR _).2 hv)⟩ : R) ∈ Metric.sphere (0 : R) 1 by
        rw [mem_sphere_zero_iff_norm]
        show ‖‖v‖⁻¹ • v‖ = 1
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nv.ne'])
      rw [← S.rt_real, sc, norm_algebraMap', Real.norm_eq_abs, sq_abs, inv_pow, inv_mul_le_iff₀ (by positivity)] at h
      linarith
    have xx : S.ip x x = 1 := by rw [S.ip_self', x1, one_pow, map_one]
    -- orthogonal to `x` the function splits
    have split₁ : ∀ w : Hil S, S.out w ∈ Q → S.ip x w = 0 → N (x + w) = N x + N w := by
      intro w hw o
      refine cross_zero par (C := N x * ‖w‖ ^ 2) fun t => ?_
      have tw : S.out (t • w) ∈ Q := S.rt_mem hw (algebraMap ℝ K t)
      have h1 := mx (x + t • w) (Q.add_mem xQ tw)
      have h2 := pos (t • w) tw
      have e : ‖x + t • w‖ ^ 2 = 1 + t ^ 2 * ‖w‖ ^ 2 := by
        have i : inner ℝ x (t • w) = 0 := by rw [S.inner_def, S.ip_real, o, zero_mul]; have := re_smul (0 : ℝ) (0 : K); rwa [zero_smul, zero_mul] at this
        rw [norm_add_sq_real, i, x1, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
      rw [e] at h1; linarith
    have split : ∀ (k : K) (w : Hil S), S.out w ∈ Q → S.ip x w = 0 → N (S.rm.rt k x + w) = ‖k‖ ^ 2 * N x + N w := by
      intro k w hw o
      by_cases k0 : k = 0
      · rw [k0, map_zero, LinearMap.zero_apply, zero_add, norm_zero]; ring
      have e : S.rm.rt k x + w = S.rm.rt k (x + S.rm.rt k⁻¹ w) := by rw [map_add, ← S.rm.mul, inv_mul_cancel₀ k0, S.rm.one]
      have nk : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 k0
      rw [e, sc, split₁ _ (S.rt_mem hw _) (by rw [S.ip_rt, o, zero_mul]), sc, norm_inv]; field_simp
    -- the rest
    set Q₁ := Q ⊓ H.perp (Submodule.span Dᵐᵒᵖ {S.out x}) with hQ₁
    have mem₁ : ∀ {v : Hil S}, S.out v ∈ Q₁ ↔ S.out v ∈ Q ∧ S.ip x v = 0 := by
      intro v
      rw [S.ip_zero]
      refine ⟨fun h => ⟨h.1, h.2 _ (Submodule.mem_span_singleton_self _)⟩, fun h => ⟨h.1, fun u hu => ?_⟩⟩
      obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 hu
      refine H.symm0 ?_
      have : d • S.out x = S.out x <• d.unop := by rw [MulOpposite.op_unop]
      rw [this, H.smul_right, H.symm0 h.2, zero_mul]
    have lt : Q₁ < Q := lt_of_le_of_ne inf_le_left fun k => by
      have : S.out x ∈ Q₁ := by rw [k]; exact xQ
      have := (mem₁.1 this).2
      rw [xx] at this; exact one_ne_zero this
    have fin : FiniteDimensional Dᵐᵒᵖ Q₁ := Submodule.finiteDimensional_of_le lt.le
    obtain ⟨l, h1, h2⟩ := ih _ (by rw [← hn]; exact Submodule.finrank_lt_finrank_of_lt lt) Q₁ rfl fun v hv => pos v hv.1
    have Nx : 0 ≤ N x := pos x xQ
    refine ⟨√(N x) • x :: l, fun v hv => ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hv with rfl | h
      · exact S.rt_mem xQ (algebraMap ℝ K _)
      · exact (h1 v h).1
    set k := S.ip x y with hk
    set w := y - S.rm.rt k x with hw
    have wQ : S.out w ∈ Q := Q.sub_mem hy (S.rt_mem xQ k)
    have o : S.ip x w = 0 := by rw [hw, S.ip_sub_right, S.ip_rt, xx, one_mul, sub_self]
    have ey : y = S.rm.rt k x + w := by rw [hw]; abel
    have hN : N y = ‖k‖ ^ 2 * N x + N w := (congrArg N ey).trans (split k w wQ o)
    rw [hN, h2 w (mem₁.2 ⟨wQ, o⟩), List.map_cons, List.sum_cons]
    congr 1
    · rw [S.ip_real, norm_mul, norm_algebraMap', Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt Nx, S.ip_symm x y, Scalars.norm_star]
    · refine congrArg List.sum (List.map_congr_left fun v hv => ?_)
      rw [hw, S.ip_sub_left, S.rt_ip, (mem₁.1 (h1 v hv)).2, mul_zero, sub_zero]

end HilData

end Herm

end ChainLaw
