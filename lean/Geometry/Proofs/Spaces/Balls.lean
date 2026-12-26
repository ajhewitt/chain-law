import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Geometry.Premises

/-!
# Balls: states, effects and propositions

`Geometry.balls`.  For a real
normed space `X` whose norm is smooth and strictly convex, the unit ball is the state space of a model of Axioms
2, 4 and 7 whose lattice of propositions has height two.  This file: the states, the pure states, the effects
and the propositions.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

variable (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **a smooth norm**: at every unit vector `x` there is only one functional of norm one with the value one -/
def IsSmoothNorm : Prop := ∀ x : X, ‖x‖ = 1 → ∀ f g : X →L[ℝ] ℝ, ‖f‖ = 1 → ‖g‖ = 1 → f x = 1 → g x = 1 → f = g

/-- the unit vectors -/
abbrev UnitVec : Type u := {x : X // ‖x‖ = 1}

variable {X}

namespace NBall

/-- the opposite unit vector -/
def neg (x : UnitVec X) : UnitVec X := ⟨-x.1, by rw [norm_neg]; exact x.2⟩

theorem neg_neg' (x : UnitVec X) : neg (neg x) = x := Subtype.ext (_root_.neg_neg x.1)

theorem unit_ne {x : X} (h : ‖x‖ = 1) : x ≠ 0 := fun k => by rw [k, norm_zero] at h; exact zero_ne_one h

theorem ne_neg (x : UnitVec X) : x ≠ neg x := fun k => by
  have h : x.1 = -x.1 := congrArg Subtype.val k
  have h2 : (2 : ℝ) • x.1 = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.2 h
  exact unit_ne x.2 ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

variable (X) in
theorem exists_unit [Nontrivial X] : ∃ u : X, ‖u‖ = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  exact ⟨(‖v‖)⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]⟩

/-- **the functional `f_x`** -/
def nf (x : UnitVec X) : X →L[ℝ] ℝ := (exists_dual_vector ℝ x.1 (by rw [x.2]; exact one_ne_zero)).choose

theorem nf_norm (x : UnitVec X) : ‖nf x‖ = 1 := (exists_dual_vector ℝ x.1 (by rw [x.2]; exact one_ne_zero)).choose_spec.1
theorem nf_self (x : UnitVec X) : nf x x.1 = 1 := (exists_dual_vector ℝ x.1 (by rw [x.2]; exact one_ne_zero)).choose_spec.2.trans x.2

theorem nf_abs (x : UnitVec X) (y : X) : |nf x y| ≤ ‖y‖ := by
  have := (nf x).le_opNorm y
  rwa [nf_norm, one_mul, Real.norm_eq_abs] at this

theorem nf_neg (smooth : IsSmoothNorm X) (x : UnitVec X) : nf (neg x) = -nf x := by
  refine smooth (neg x).1 (neg x).2 _ _ (nf_norm _) (by rw [norm_neg, nf_norm]) (nf_self _) ?_
  show -(nf x (-x.1)) = 1
  rw [map_neg, nf_self, neg_neg]

/-- in a strictly convex space a functional of norm at most one is one only at one point of the ball -/
theorem unique_max [StrictConvexSpace ℝ X] {ψ : X →L[ℝ] ℝ} {m : ℝ} (m0 : 0 < m) (h : ∀ y : X, ‖y‖ ≤ 1 → ψ y ≤ m) {x y : X} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (ex : ψ x = m) (ey : ψ y = m) : x = y := by
  by_contra ne
  have lt := combo_mem_ball_of_ne (r := 1) (z := (0 : X)) (by simpa using hx) (by simpa using hy) ne (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (by norm_num)
  rw [mem_ball_zero_iff] at lt
  set z := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y with hz
  have vz : ψ z = m := by rw [hz, map_add, map_smul, map_smul, ex, ey]; simp only [smul_eq_mul]; ring
  have z0 : 0 < ‖z‖ := by
    rw [norm_pos_iff]; intro k; rw [k, map_zero] at vz; exact m0.ne vz
  have := h ((‖z‖)⁻¹ • z) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ z0.ne'])
  rw [map_smul, vz, smul_eq_mul] at this
  have h1 : 1 < (‖z‖)⁻¹ := (one_lt_inv₀ z0).2 lt
  nlinarith

/-! ### The states -/

variable (X) in
/-- **Axiom 2**: `W = ℝ × X` with the norm `max(|t|, ‖y‖)`, the cone `‖y‖ ≤ t` and the intensity `t` -/
def states : StateSpace (ℝ × X) where
  cone := {w | ‖w.2‖ ≤ w.1}
  e := ContinuousLinearMap.fst ℝ ℝ X
  add_mem {v w} hv hw := (norm_add_le _ _).trans (add_le_add hv hw)
  smul_mem {r v} hr hv := by
    show ‖r • v.2‖ ≤ r * v.1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr]; exact mul_le_mul_of_nonneg_left hv hr
  closed := isClosed_le (continuous_snd.norm) continuous_fst
  norm_le {a b} ha hb := by
    have ha : ‖a.2‖ ≤ a.1 := ha
    have hb : ‖b.2‖ ≤ b.1 := hb
    have a0 := (norm_nonneg _).trans ha
    have b0 := (norm_nonneg _).trans hb
    refine max_le ?_ ((norm_sub_le _ _).trans (add_le_add ha hb))
    show |a.1 - b.1| ≤ a.1 + b.1
    rw [abs_le]; constructor <;> linarith
  norm_lt {w r} h := by
    have h1 : |w.1| ≤ ‖w‖ := le_max_left _ _
    have h2 : ‖w.2‖ ≤ ‖w‖ := le_max_right _ _
    set m := ‖w‖ with hm
    have m0 : 0 ≤ m := norm_nonneg _
    obtain ⟨l1, l2⟩ := abs_le.1 h1
    by_cases k : m = 0
    · have : w = 0 := norm_eq_zero.1 k
      exact ⟨0, by show ‖(0 : X)‖ ≤ 0; rw [norm_zero], 0, by show ‖(0 : X)‖ ≤ 0; rw [norm_zero], by rw [this, sub_zero], by
        show (0 : ℝ) + 0 < r; rw [add_zero, ← k]; exact h⟩
    · have mp : 0 < m := lt_of_le_of_ne m0 (Ne.symm k)
      have pa : 0 ≤ (m + w.1) / 2 := by linarith
      have pb : 0 ≤ (m - w.1) / 2 := by linarith
      have key : ∀ s : ℝ, 0 ≤ s → ‖(s / m) • w.2‖ ≤ s := fun s hs => by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hs m0), div_mul_eq_mul_div, div_le_iff₀ mp]
        exact mul_le_mul_of_nonneg_left h2 hs
      refine ⟨((m + w.1) / 2, ((m + w.1) / 2 / m) • w.2), key _ pa, ((m - w.1) / 2, -(((m - w.1) / 2 / m) • w.2)), ?_, ?_, ?_⟩
      · show ‖-(((m - w.1) / 2 / m) • w.2)‖ ≤ _; rw [norm_neg]; exact key _ pb
      · refine Prod.ext ?_ ?_
        · show w.1 = (m + w.1) / 2 - (m - w.1) / 2; ring
        · show w.2 = ((m + w.1) / 2 / m) • w.2 - -(((m - w.1) / 2 / m) • w.2)
          rw [sub_neg_eq_add, ← add_smul]
          have : (m + w.1) / 2 / m + (m - w.1) / 2 / m = 1 := by field_simp; ring
          rw [this, one_smul]
      · show (m + w.1) / 2 + (m - w.1) / 2 < r; linarith

theorem mem_states {w : ℝ × X} : w ∈ (states X).states ↔ w.1 = 1 ∧ ‖w.2‖ ≤ 1 := by
  show ‖w.2‖ ≤ w.1 ∧ w.1 = 1 ↔ _
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h2 ▸ h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨by rw [h1]; exact h2, h1⟩

/-- **(a)** the pure states are the points `(1, x)` with `‖x‖ = 1` -/
theorem pure_iff [StrictConvexSpace ℝ X] [Nontrivial X] {w : ℝ × X} : w ∈ (states X).pure ↔ w.1 = 1 ∧ ‖w.2‖ = 1 := by
  constructor
  · rintro ⟨hw, ext⟩
    obtain ⟨h1, h2⟩ := mem_states.1 hw
    refine ⟨h1, ?_⟩
    by_contra k
    have lt : ‖w.2‖ < 1 := lt_of_le_of_ne h2 k
    obtain ⟨u, hu⟩ := exists_unit X
    have e0 : 0 < 1 - ‖w.2‖ := by linarith
    have mem : ∀ s : ℝ, |s| = 1 - ‖w.2‖ → ((1, w.2 + s • u) : ℝ × X) ∈ (states X).states := fun s hs => mem_states.2 ⟨rfl, by
      refine (norm_add_le _ _).trans ?_
      show ‖w.2‖ + ‖s • u‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, hs, hu]; linarith⟩
    have := ext (mem (1 - ‖w.2‖) (abs_of_pos e0)) (mem (-(1 - ‖w.2‖)) (by rw [abs_neg, abs_of_pos e0])) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      refine Prod.ext ?_ ?_
      · show (1 / 2 : ℝ) * 1 + 1 / 2 * 1 = w.1; rw [h1]; norm_num
      · show (1 / 2 : ℝ) • (w.2 + (1 - ‖w.2‖) • u) + (1 / 2 : ℝ) • (w.2 + (-(1 - ‖w.2‖)) • u) = w.2
        rw [neg_smul]; module⟩
    have h3 : w.2 + (1 - ‖w.2‖) • u = w.2 := congrArg Prod.snd this
    have h4 : (1 - ‖w.2‖) • u = 0 := by rwa [add_eq_left] at h3
    rcases smul_eq_zero.1 h4 with j | j
    · exact e0.ne' j
    · exact unit_ne hu j
  · rintro ⟨h1, h2⟩
    refine ⟨mem_states.2 ⟨h1, h2.le⟩, fun a ha b hb o => ?_⟩
    obtain ⟨a1, a2⟩ := mem_states.1 ha
    obtain ⟨b1, b2⟩ := mem_states.1 hb
    obtain ⟨s, t, s0, t0, st, e⟩ := o
    have o' : w.2 ∈ openSegment ℝ a.2 b.2 := ⟨s, t, s0, t0, st, congrArg Prod.snd e⟩
    have ex : w.2 ∈ (Metric.closedBall (0 : X) 1).extremePoints ℝ := by
      rw [StrictConvexSpace.extremePoints_closedBall_eq_sphere, mem_sphere_zero_iff_norm]; exact h2
    have := ex.2 (by simpa using a2) (by simpa using b2) o'
    exact Prod.ext (a1.trans h1.symm) this

/-- the pure state of a unit vector -/
def pt (x : UnitVec X) : ℝ × X := (1, x.1)

theorem pt_pure [StrictConvexSpace ℝ X] [Nontrivial X] (x : UnitVec X) : pt x ∈ (states X).pure := pure_iff.2 ⟨rfl, x.2⟩

theorem exists_pt [StrictConvexSpace ℝ X] [Nontrivial X] {α : ℝ × X} (h : α ∈ (states X).pure) : ∃ x : UnitVec X, α = pt x := by
  obtain ⟨h1, h2⟩ := pure_iff.1 h; exact ⟨⟨α.2, h2⟩, Prod.ext h1 rfl⟩

theorem pt_inj {x y : UnitVec X} (h : pt x = pt y) : x = y := Subtype.ext (congrArg Prod.snd h)

/-- linear maps that agree on the pure states are equal -/
theorem ext_pt [Nontrivial X] {N : Type*} [AddCommGroup N] [Module ℝ N] {f g : ℝ × X →ₗ[ℝ] N} (h : ∀ x : UnitVec X, f (pt x) = g (pt x)) : f = g := by
  obtain ⟨u, hu⟩ := exists_unit X
  have unit : f (1, 0) = g (1, 0) := by
    have e : ((1, 0) : ℝ × X) = (1 / 2 : ℝ) • pt ⟨u, hu⟩ + (1 / 2 : ℝ) • pt (neg ⟨u, hu⟩) := by
      refine Prod.ext ?_ ?_
      · show (1 : ℝ) = 1 / 2 * 1 + 1 / 2 * 1; norm_num
      · show (0 : X) = (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (-u); rw [smul_neg, add_neg_cancel]
    rw [e, map_add, map_smul, map_smul, map_add, map_smul, map_smul, h, h]
  refine LinearMap.ext fun w => ?_
  have e : w = w.1 • ((1, 0) : ℝ × X) + ((0, w.2) : ℝ × X) := by
    refine Prod.ext ?_ ?_
    · show w.1 = w.1 * 1 + 0; ring
    · show w.2 = w.1 • (0 : X) + w.2; rw [smul_zero, zero_add]
  have snd : f (0, w.2) = g (0, w.2) := by
    by_cases k : w.2 = 0
    · rw [k]; exact (map_zero f).trans (map_zero g).symm
    · have n := norm_pos_iff.2 k
      have hx : ‖(‖w.2‖)⁻¹ • w.2‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne']
      have e : ((0, w.2) : ℝ × X) = ‖w.2‖ • (pt ⟨_, hx⟩ - (1, 0)) := by
        refine Prod.ext ?_ ?_
        · show (0 : ℝ) = ‖w.2‖ * (1 - 1); ring
        · show w.2 = ‖w.2‖ • ((‖w.2‖)⁻¹ • w.2 - 0); rw [sub_zero, smul_smul, mul_inv_cancel₀ n.ne', one_smul]
      rw [e, map_smul, map_smul, map_sub, map_sub, h, unit]
  rw [e, map_add, map_add, map_smul, map_smul, unit, snd]

/-- **(a)** the pure states span the space -/
theorem span_pure [StrictConvexSpace ℝ X] [Nontrivial X] : Submodule.span ℝ (states X).pure = ⊤ := by
  have := ext_pt (X := X) (f := (Submodule.span ℝ (states X).pure).mkQ) (g := 0) fun x => by
    rw [LinearMap.zero_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]; exact Submodule.subset_span (pt_pure x)
  exact Submodule.eq_top_iff'.2 fun w => (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun this w)

/-! ### Effects and propositions -/

/-- **`a_x(t, y) = ½ (t + f_x(y))`** -/
def eff (x : UnitVec X) : ℝ × X →L[ℝ] ℝ := (1 / 2 : ℝ) • (ContinuousLinearMap.fst ℝ ℝ X + (nf x).comp (ContinuousLinearMap.snd ℝ ℝ X))

theorem eff_apply (x : UnitVec X) (w : ℝ × X) : eff x w = 1 / 2 * (w.1 + nf x w.2) := rfl

theorem eff_self (x : UnitVec X) : eff x (pt x) = 1 := by rw [eff_apply]; show 1 / 2 * (1 + nf x x.1) = 1; rw [nf_self]; norm_num

theorem eff_bounds (x : UnitVec X) {w : ℝ × X} (h : w ∈ (states X).cone) : 0 ≤ eff x w ∧ eff x w ≤ w.1 := by
  have h : ‖w.2‖ ≤ w.1 := h
  obtain ⟨h1, h2⟩ := abs_le.1 (nf_abs x w.2)
  rw [eff_apply]
  constructor <;> linarith

theorem eff_mem (x : UnitVec X) : eff x ∈ (states X).effects := fun _ h => eff_bounds x h

theorem eff_neg (smooth : IsSmoothNorm X) (x : UnitVec X) : eff (neg x) = (states X).e - eff x := by
  refine ContinuousLinearMap.ext fun w => ?_
  show 1 / 2 * (w.1 + nf (neg x) w.2) = w.1 - 1 / 2 * (w.1 + nf x w.2)
  rw [nf_neg smooth]; show 1 / 2 * (w.1 + -(nf x w.2)) = _; ring

/-- `a_x` is one only at its own pure state -/
theorem eff_one [StrictConvexSpace ℝ X] {x y : UnitVec X} (h : eff x (pt y) = 1) : y = x := by
  rw [eff_apply] at h
  have h : 1 / 2 * (1 + nf x y.1) = 1 := h
  refine Subtype.ext (unique_max one_pos (ψ := nf x) (fun z hz => (le_abs_self _).trans ((nf_abs x z).trans hz)) y.2.le x.2.le (by linarith) (nf_self x))

/-- the two parts of an effect -/
theorem effect_parts {f : ℝ × X →L[ℝ] ℝ} (h : f ∈ (states X).effects) (y : X) (hy : ‖y‖ ≤ 1) : |f (0, y)| ≤ f (1, 0) ∧ |f (0, y)| ≤ 1 - f (1, 0) := by
  have split : ∀ z : X, f (1, z) = f (1, 0) + f (0, z) := fun z => by
    rw [← map_add]; congr 1; exact Prod.ext (show (1 : ℝ) = 1 + 0 by rw [add_zero]) (show z = 0 + z by rw [zero_add])
  have neg : f (0, -y) = -f (0, y) := by
    rw [← map_neg]; congr 1; exact Prod.ext (show (0 : ℝ) = -0 by rw [neg_zero]) rfl
  obtain ⟨h1, h2⟩ := h (1, y) hy
  obtain ⟨h3, h4⟩ := h (1, -y) (by show ‖-y‖ ≤ 1; rw [norm_neg]; exact hy)
  have h2 : f (1, y) ≤ 1 := h2
  have h4 : f (1, -y) ≤ 1 := h4
  rw [split] at h1 h2 h3 h4
  rw [neg] at h3 h4
  rw [abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- an effect is determined by its two parts -/
theorem effect_ext {f g : ℝ × X →L[ℝ] ℝ} (h1 : f (1, 0) = g (1, 0)) (h2 : ∀ y, f (0, y) = g (0, y)) : f = g := by
  refine ContinuousLinearMap.ext fun w => ?_
  have e : w = w.1 • ((1, 0) : ℝ × X) + ((0, w.2) : ℝ × X) := by
    refine Prod.ext ?_ ?_
    · show w.1 = w.1 * 1 + 0; ring
    · show w.2 = w.1 • (0 : X) + w.2; rw [smul_zero, zero_add]
  rw [e, map_add, map_smul, map_add, map_smul, h1, h2]

/-- **a functional with a maximum `m > 0` on the unit ball that it takes at a unit vector `x` is `m f_x`** -/
theorem eq_nf (smooth : IsSmoothNorm X) {ψ : X →L[ℝ] ℝ} {m : ℝ} (m0 : 0 < m) (h : ∀ y : X, ‖y‖ ≤ 1 → |ψ y| ≤ m) (x : UnitVec X) (hx : ψ x.1 = m) : ψ = m • nf x := by
  have bound : ‖m⁻¹ • ψ‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
    by_cases k : y = 0
    · rw [k, map_zero, norm_zero, norm_zero, mul_zero]
    · have n := norm_pos_iff.2 k
      have := h ((‖y‖)⁻¹ • y) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
      rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm, inv_mul_le_iff₀ n] at this
      show ‖m⁻¹ * ψ y‖ ≤ 1 * ‖y‖
      rw [norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos m0, inv_mul_le_iff₀ m0, one_mul, mul_comm]
      linarith
  have one : (m⁻¹ • ψ) x.1 = 1 := by show m⁻¹ * ψ x.1 = 1; rw [hx, inv_mul_cancel₀ m0.ne']
  have nrm : ‖m⁻¹ • ψ‖ = 1 := by
    refine le_antisymm bound ?_
    have := (m⁻¹ • ψ).le_opNorm x.1
    rwa [one, norm_one, x.2, mul_one] at this
  rw [← smooth x.1 x.2 _ _ nrm (nf_norm x) one (nf_self x), smul_smul, mul_inv_cancel₀ m0.ne', one_smul]

/-- **(b)** the propositions are `0`, `e` and the `a_x` -/
theorem props_iff [StrictConvexSpace ℝ X] [Nontrivial X] (smooth : IsSmoothNorm X) {f : ℝ × X →L[ℝ] ℝ} :
    f ∈ (states X).props ↔ f = 0 ∨ f = (states X).e ∨ ∃ x : UnitVec X, f = eff x := by
  obtain ⟨u₀, hu₀⟩ := exists_unit X
  have e_mem : (states X).e ∈ (states X).effects := fun w hw => ⟨(norm_nonneg _).trans hw, le_rfl⟩
  constructor
  · rintro (h | ⟨⟨hf, ext⟩, α, hα, h1⟩)
    · exact .inl h
    · right
      obtain ⟨x, rfl⟩ := exists_pt hα
      set c := f (1, 0) with hc
      let ψ : X →L[ℝ] ℝ := f.comp (ContinuousLinearMap.inr ℝ ℝ X)
      have hψ : ∀ y, ψ y = f (0, y) := fun y => rfl
      have split : f (pt x) = c + ψ x.1 := by
        rw [hc, hψ, ← map_add]; congr 1; exact Prod.ext (show (1 : ℝ) = 1 + 0 by rw [add_zero]) (show x.1 = 0 + x.1 by rw [zero_add])
      rw [h1] at split
      have b := effect_parts hf
      have bx := b x.1 x.2.le
      have vx : ψ x.1 = 1 - c := by linarith
      have v0 : 0 ≤ 1 - c := (abs_nonneg _).trans bx.2
      rcases v0.eq_or_lt with k | k
      · -- `ψ = 0`
        left
        refine effect_ext (by show c = 1; linarith) fun y => ?_
        show f (0, y) = 0
        by_cases y0 : y = 0
        · rw [y0]; exact map_zero f
        · have n := norm_pos_iff.2 y0
          have := (b ((‖y‖)⁻¹ • y) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])).2
          rw [← hc, ← k] at this
          have h0 := abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
          have e : ((0, (‖y‖)⁻¹ • y) : ℝ × X) = (‖y‖)⁻¹ • ((0, y) : ℝ × X) := Prod.ext (show (0 : ℝ) = (‖y‖)⁻¹ * 0 by rw [mul_zero]) rfl
          rw [e, map_smul, smul_eq_mul] at h0
          exact (mul_eq_zero.1 h0).resolve_left (inv_ne_zero n.ne')
      · -- `ψ = (1 - c) f_x`, and `f` lies between `e` and `a_x`
        right
        have ψe : ψ = (1 - c) • nf x := eq_nf smooth k (fun y hy => (b y hy).2) x vx
        have c2 : 1 - c ≤ c := by have := bx.1; rw [← hψ, vx, abs_of_pos k] at this; exact this
        have comb : (2 * c - 1) • (states X).e + (2 - 2 * c) • eff x = f := by
          refine effect_ext ?_ fun y => ?_
          · show (2 * c - 1) * 1 + (2 - 2 * c) * (1 / 2 * (1 + nf x 0)) = c; rw [map_zero]; ring
          · show (2 * c - 1) * 0 + (2 - 2 * c) * (1 / 2 * (0 + nf x y)) = f (0, y)
            rw [← hψ, ψe]; show _ = (1 - c) * nf x y; ring
        refine ⟨x, ?_⟩
        rcases (show 0 ≤ 2 * c - 1 by linarith).eq_or_lt with j | j
        · rw [← comb, ← j, zero_smul, zero_add, show 2 - 2 * c = 1 by linarith, one_smul]
        · -- otherwise `f = e = a_x`
          have h2 := ext e_mem (eff_mem x) ⟨2 * c - 1, 2 - 2 * c, j, by linarith, by ring, comb⟩
          have e0 := congrArg (fun g : ℝ × X →L[ℝ] ℝ => g (0, x.1)) h2
          have e0 : (0 : ℝ) = ψ x.1 := e0
          rw [vx] at e0; exact absurd e0 k.ne
  · rintro (rfl | rfl | ⟨x, rfl⟩)
    · exact Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ⟨⟨e_mem, fun g hg h' hh o => ?_⟩, pt ⟨u₀, hu₀⟩, pt_pure _, rfl⟩
      obtain ⟨s, t, s0, t0, st, e⟩ := o
      have val : ∀ y : X, ‖y‖ ≤ 1 → g (1, y) = 1 := fun y hy => by
        have h1 := (hg (1, y) hy).2
        have h2 := (hh (1, y) hy).2
        have h3 := congrArg (fun k : ℝ × X →L[ℝ] ℝ => k (1, y)) e
        have h1 : g (1, y) ≤ 1 := h1
        have h2 : h' (1, y) ≤ 1 := h2
        have h3 : s * g (1, y) + t * h' (1, y) = 1 := h3
        nlinarith
      have := ext_pt (X := X) (f := (g : ℝ × X →ₗ[ℝ] ℝ)) (g := ((states X).e : ℝ × X →ₗ[ℝ] ℝ)) fun x => val x.1 x.2.le
      exact ContinuousLinearMap.ext fun w => LinearMap.congr_fun this w
    · refine Set.mem_insert_of_mem _ ⟨⟨eff_mem x, fun g hg h' hh o => ?_⟩, pt x, pt_pure _, eff_self x⟩
      obtain ⟨s, t, s0, t0, st, e⟩ := o
      have at1 : g (1, x.1) = 1 := by
        have h1 : g (1, x.1) ≤ 1 := (hg (1, x.1) x.2.le).2
        have h2 : h' (1, x.1) ≤ 1 := (hh (1, x.1) x.2.le).2
        have h3 : s * g (1, x.1) + t * h' (1, x.1) = eff x (pt x) := congrArg (fun k : ℝ × X →L[ℝ] ℝ => k (1, x.1)) e
        rw [eff_self] at h3
        nlinarith
      have at0 : g (1, -x.1) = 0 := by
        have nx : ‖-x.1‖ ≤ 1 := by rw [norm_neg]; exact x.2.le
        have h1 : 0 ≤ g (1, -x.1) := (hg (1, -x.1) nx).1
        have h2 : 0 ≤ h' (1, -x.1) := (hh (1, -x.1) nx).1
        have h3 : s * g (1, -x.1) + t * h' (1, -x.1) = eff x (1, -x.1) := congrArg (fun k : ℝ × X →L[ℝ] ℝ => k (1, -x.1)) e
        have h4 : eff x (1, -x.1) = 0 := by rw [eff_apply]; show 1 / 2 * (1 + nf x (-x.1)) = 0; rw [map_neg, nf_self]; norm_num
        rw [h4] at h3
        have p1 := mul_nonneg s0.le h1
        have p2 := mul_nonneg t0.le h2
        exact (mul_eq_zero.1 (le_antisymm (by linarith) p1)).resolve_left s0.ne'
      let ψ : X →L[ℝ] ℝ := g.comp (ContinuousLinearMap.inr ℝ ℝ X)
      have sp : ∀ y, g (1, y) = g (1, 0) + ψ y := fun y => by
        show _ = _ + g (0, y)
        rw [← map_add]; congr 1; exact Prod.ext (show (1 : ℝ) = 1 + 0 by rw [add_zero]) (show y = 0 + y by rw [zero_add])
      have h1 := sp x.1
      have h2 := sp (-x.1)
      rw [at1] at h1
      rw [at0, map_neg] at h2
      have c : g (1, 0) = 1 / 2 := by linarith
      have v : ψ x.1 = 1 / 2 := by linarith
      have ψe := eq_nf smooth (show (0 : ℝ) < 1 / 2 by norm_num) (fun y hy => by have := (effect_parts hg y hy).1; rwa [c] at this) x v
      refine effect_ext ?_ fun y => ?_
      · rw [c, eff_apply]; show 1 / 2 = 1 / 2 * (1 + nf x 0); rw [map_zero]; norm_num
      · show ψ y = 1 / 2 * (0 + nf x y); rw [ψe, zero_add]; rfl

end NBall

end ChainLaw
