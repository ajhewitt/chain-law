import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Shared.Grade.Midpoint

/-!
# Schoenberg's theorem

A real normed space with the inequality of Ptolemy is an inner product space.  The proof is the one by
an ellipse of greatest area in the unit disc of a plane (Day, Schoenberg): two of its points on the unit
circle have a third one between them, so the whole ellipse is the unit circle.
-/

set_option autoImplicit false

noncomputable section

open Complex Real

namespace ChainLaw

/-- the determinant of two vectors of the plane -/
def det2 (p q : ℂ) : ℝ := p.re * q.im - p.im * q.re

/-- a norm on the plane, at most the usual one, with Ptolemy's inequality for unit vectors -/
structure SubNorm (g : ℂ → ℝ) : Prop where
  add : ∀ z w, g (z + w) ≤ g z + g w
  smul : ∀ (r : ℝ) z, g (r * z) = |r| * g z
  le : ∀ z, g z ≤ ‖z‖
  day : ∀ u v, g u = 1 → g v = 1 → 4 ≤ g (u + v) ^ 2 + g (u - v) ^ 2

namespace SubNorm

variable {g : ℂ → ℝ} (h : SubNorm g)

include h

theorem neg (z : ℂ) : g (-z) = g z := by
  have := h.smul (-1) z
  rw [abs_neg, abs_one, one_mul] at this
  rw [← this]; push_cast; rw [neg_one_mul]

theorem nonneg (z : ℂ) : 0 ≤ g z := by
  have h1 := h.add z (-z)
  have h2 := h.smul 0 z
  rw [abs_zero, zero_mul] at h2
  push_cast at h2
  rw [add_neg_cancel, h.neg, ← zero_mul z, h2] at h1
  linarith

theorem cont : Continuous g := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun z w => ?_)
  rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm, abs_le]
  have h1 := h.add (z - w) w
  have h2 := h.add (w - z) z
  rw [sub_add_cancel] at h1 h2
  have h3 := h.le (z - w)
  have h4 := h.le (w - z)
  rw [norm_sub_rev] at h4
  constructor <;> linarith

/-- the angles at which the unit circle touches -/
def K (_ : SubNorm g) : Set ℝ := {θ | g (exp (θ * I)) = 1}

theorem le_one (θ : ℝ) : g (exp (θ * I)) ≤ 1 := (h.le _).trans (by rw [norm_exp_ofReal_mul_I])

theorem closed : IsClosed h.K := by
  have := h.cont
  exact isClosed_eq (by fun_prop) continuous_const

theorem shift {θ : ℝ} (hθ : θ ∈ h.K) : θ + π ∈ h.K := by
  show g (exp (((θ + π : ℝ) : ℂ) * I)) = 1
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, h.neg]; exact hθ

theorem shift' {θ : ℝ} (hθ : θ ∈ h.K) : θ - π ∈ h.K := by
  show g (exp (((θ - π : ℝ) : ℂ) * I)) = 1
  push_cast
  rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one, h.neg]; exact hθ

theorem shift_int {θ : ℝ} (hθ : θ ∈ h.K) (k : ℤ) : θ + k * π ∈ h.K := by
  induction k using Int.induction_on with
  | zero => simpa using hθ
  | succ n ih =>
    have := h.shift ih
    have e : θ + ((n : ℤ) : ℝ) * π + π = θ + ((n + 1 : ℤ) : ℝ) * π := by push_cast; ring
    rwa [e] at this
  | pred n ih =>
    have := h.shift' ih
    have e : θ + ((-n : ℤ) : ℝ) * π - π = θ + ((-n - 1 : ℤ) : ℝ) * π := by push_cast; ring
    rwa [e] at this

/-- **between two points of contact there is a third one** -/
theorem mid {α β : ℝ} (hα : α ∈ h.K) (hβ : β ∈ h.K) (lt : α < β) (lt' : β - α < π) :
    (α + β) / 2 ∈ h.K := by
  set γ := (α + β) / 2 with hγ
  set δ := (β - α) / 2 with hδ
  have eα : exp (α * I) = exp (γ * I) * (Real.cos δ - Real.sin δ * I) := by
    have : (α : ℂ) * I = γ * I + (-δ : ℝ) * I := by rw [hγ, hδ]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_mul_I ((-δ : ℝ) : ℂ)]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  have eβ : exp (β * I) = exp (γ * I) * (Real.cos δ + Real.sin δ * I) := by
    have : (β : ℂ) * I = γ * I + (δ : ℝ) * I := by rw [hγ, hδ]; push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_mul_I ((δ : ℝ) : ℂ)]
    push_cast; ring
  have s1 : g (exp (α * I) + exp (β * I)) = 2 * |Real.cos δ| * g (exp (γ * I)) := by
    have : exp (α * I) + exp (β * I) = ((2 * Real.cos δ : ℝ) : ℂ) * exp (γ * I) := by
      rw [eα, eβ]; push_cast; ring
    rw [this, h.smul, abs_mul, abs_two]
  have s2 : g (exp (α * I) - exp (β * I)) ≤ 2 * |Real.sin δ| := by
    have : exp (α * I) - exp (β * I) = ((-2 * Real.sin δ : ℝ) : ℂ) * (I * exp (γ * I)) := by
      rw [eα, eβ]; push_cast; ring
    rw [this, h.smul, abs_mul, abs_neg, abs_two]
    have := h.le (I * exp (γ * I))
    rw [norm_mul, norm_I, one_mul, norm_exp_ofReal_mul_I] at this
    exact mul_le_of_le_one_right (by positivity) this
  have d := h.day _ _ hα hβ
  have cpos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have g1 := h.le_one γ
  have g0 := h.nonneg (exp (γ * I))
  have n2 := h.nonneg (exp (α * I) - exp (β * I))
  have h1 : g (exp (α * I) - exp (β * I)) ^ 2 ≤ (2 * |Real.sin δ|) ^ 2 := pow_le_pow_left₀ n2 s2 2
  rw [s1, mul_pow, mul_pow, sq_abs] at d
  rw [mul_pow, sq_abs] at h1
  have cs := Real.sin_sq_add_cos_sq δ
  have c2 : 0 < Real.cos δ ^ 2 := by positivity
  have k : 1 ≤ g (exp (γ * I)) ^ 2 := by
    by_contra k
    push Not at k
    have := mul_lt_mul_of_pos_left k c2
    linarith
  show g (exp (γ * I)) = 1
  nlinarith

/-- **If two points of contact are not opposite, every point is a point of contact.** -/
theorem all {θ₁ θ₂ : ℝ} (h1 : θ₁ ∈ h.K) (h2 : θ₂ ∈ h.K) (lt : θ₁ < θ₂) (lt' : θ₂ - θ₁ < π) (θ : ℝ) :
    θ ∈ h.K := by
  by_contra hθ
  have pp := Real.pi_pos
  -- the nearest points of contact on both sides
  have ne1 : (h.K ∩ Set.Iic θ).Nonempty := by
    refine ⟨θ₁ + (⌊(θ - θ₁) / π⌋ : ℤ) * π, h.shift_int h1 _, ?_⟩
    have := Int.floor_le ((θ - θ₁) / π)
    rw [le_div_iff₀ pp] at this
    show _ ≤ θ; linarith
  have ne2 : (h.K ∩ Set.Ici θ).Nonempty := by
    refine ⟨θ₁ + (⌈(θ - θ₁) / π⌉ : ℤ) * π, h.shift_int h1 _, ?_⟩
    have := Int.le_ceil ((θ - θ₁) / π)
    rw [div_le_iff₀ pp] at this
    show θ ≤ _; linarith
  have bd1 : BddAbove (h.K ∩ Set.Iic θ) := ⟨θ, fun _ hx => hx.2⟩
  have bd2 : BddBelow (h.K ∩ Set.Ici θ) := ⟨θ, fun _ hx => hx.2⟩
  set α := sSup (h.K ∩ Set.Iic θ) with hα
  set β := sInf (h.K ∩ Set.Ici θ) with hβ
  have αm := (h.closed.inter isClosed_Iic).csSup_mem ne1 bd1
  have βm := (h.closed.inter isClosed_Ici).csInf_mem ne2 bd2
  rw [← hα] at αm
  rw [← hβ] at βm
  have αθ : α < θ := lt_of_le_of_ne αm.2 fun e => hθ (e ▸ αm.1)
  have θβ : θ < β := lt_of_le_of_ne βm.2 fun e => hθ (e ▸ βm.1)
  have gap : ∀ x ∈ h.K, x ≤ α ∨ β ≤ x := by
    intro x hx
    rcases le_total x θ with k | k
    · exact Or.inl (le_csSup bd1 ⟨hx, k⟩)
    · exact Or.inr (csInf_le bd2 ⟨hx, k⟩)
  have le : β ≤ α + π := (gap _ (h.shift αm.1)).resolve_left (by linarith)
  have lt2 : β - α < π := by
    by_contra k
    have e : β = α + π := by linarith
    -- then all points of contact differ by multiples of `π`
    have mul : ∀ x ∈ h.K, ∃ k : ℤ, x = α + k * π := by
      intro x hx
      have m := h.shift_int hx (-⌊(x - α) / π⌋)
      have f1 := Int.floor_le ((x - α) / π)
      have f2 := Int.lt_floor_add_one ((x - α) / π)
      rw [le_div_iff₀ pp] at f1
      rw [div_lt_iff₀ pp] at f2
      refine ⟨⌊(x - α) / π⌋, ?_⟩
      push_cast at m
      rcases gap _ m with g | g <;> linarith
    obtain ⟨a, ha⟩ := mul _ h1
    obtain ⟨b, hb⟩ := mul _ h2
    have e1 : θ₂ - θ₁ = ((b - a : ℤ) : ℝ) * π := by rw [ha, hb]; push_cast; ring
    have k1 : 0 < b - a := by
      by_contra k
      push Not at k
      have : ((b - a : ℤ) : ℝ) ≤ 0 := by exact_mod_cast k
      nlinarith
    have k2 : b - a < 1 := by
      by_contra k
      push Not at k
      have : (1 : ℝ) ≤ ((b - a : ℤ) : ℝ) := by exact_mod_cast k
      nlinarith
    omega
  have m := h.mid αm.1 βm.1 (by linarith) lt2
  rcases gap _ m with g | g <;> linarith

/-- **An ellipse of greatest area is the unit circle.** -/
theorem eq_norm (max : ∀ p q : ℂ, (∀ z : ℂ, g (z.re * p + z.im * q) ≤ ‖z‖) → det2 p q ≤ 1) (z : ℂ) :
    g z = ‖z‖ := by
  -- two points of contact that are not opposite
  have two : ∃ θ₁ ∈ h.K, ∃ θ₂ ∈ h.K, θ₁ < θ₂ ∧ θ₂ - θ₁ < π := by
    by_contra no
    push Not at no
    -- then all of them lie on one line
    have line : ∃ θ₀ : ℝ, ∀ θ ∈ h.K, Real.sin (θ - θ₀) = 0 := by
      by_cases ne : h.K.Nonempty
      · obtain ⟨θ₀, h0⟩ := ne
        refine ⟨θ₀, fun θ hθ => ?_⟩
        have pp := Real.pi_pos
        set k := ⌊(θ - θ₀) / π⌋ with hk
        have f1 := Int.floor_le ((θ - θ₀) / π)
        have f2 := Int.lt_floor_add_one ((θ - θ₀) / π)
        rw [← hk, le_div_iff₀ pp] at f1
        rw [← hk, div_lt_iff₀ pp] at f2
        have m := h.shift_int h0 k
        by_cases e : θ₀ + k * π = θ
        · have : θ - θ₀ = k * π := by linarith
          rw [this]; exact Real.sin_int_mul_pi k
        · have := no _ m _ hθ (lt_of_le_of_ne (by linarith) e)
          linarith
      · exact ⟨0, fun θ hθ => absurd ⟨θ, hθ⟩ ne⟩
    obtain ⟨θ₀, h0⟩ := line
    set a := exp (θ₀ * I) with ha
    have na : ‖a‖ = 1 := norm_exp_ofReal_mul_I _
    -- away from this line there is some room
    let S : Set ℂ := {z | ‖z‖ = 1 ∧ 1 / 4 ≤ z.im ^ 2}
    have Sc : IsCompact S := by
      refine (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset ?_ fun z hz => by
        rw [mem_sphere_zero_iff_norm]; exact hz.1
      exact (isClosed_eq continuous_norm continuous_const).inter
        (isClosed_le continuous_const (Complex.continuous_im.pow 2))
    have Sn : S.Nonempty := ⟨I, norm_I, by rw [I_im]; norm_num⟩
    have gc := h.cont
    obtain ⟨m, mS, hm⟩ := Sc.exists_isMaxOn Sn (f := fun z => g (a * z)) (by fun_prop)
    have lt : g (a * m) < 1 := by
      have le : g (a * m) ≤ 1 := by
        have := h.le (a * m); rwa [norm_mul, na, mS.1, mul_one] at this
      refine lt_of_le_of_ne le fun e => ?_
      -- `a m` would be a point of contact
      have em : a * m = exp (((θ₀ + arg m : ℝ) : ℂ) * I) := by
        have := norm_mul_exp_arg_mul_I m
        rw [mS.1, ofReal_one, one_mul] at this
        push_cast
        rw [add_mul, Complex.exp_add, this]
      have := h0 (θ₀ + arg m) (by show g _ = 1; rw [← em]; exact e)
      rw [add_sub_cancel_left, Complex.sin_arg, mS.1, div_one] at this
      have := mS.2
      rw [‹m.im = 0›] at this; norm_num at this
    set η := 1 - g (a * m) with hη
    have η0 : 0 < η := by linarith
    have η1 : η ≤ 1 := by have := h.nonneg (a * m); linarith
    set t := η / 8 with ht
    have t0 : 0 < t := by positivity
    have t1 : t ≤ 1 / 8 := by linarith
    -- the larger ellipse
    have big := max (((1 - t : ℝ) : ℂ) * a) (((1 + 2 * t : ℝ) : ℂ) * (I * a)) (by
      -- by homogeneity on the unit circle
      have unit : ∀ z : ℂ, ‖z‖ = 1 →
          g (z.re * (((1 - t : ℝ) : ℂ) * a) + z.im * (((1 + 2 * t : ℝ) : ℂ) * (I * a))) ≤ 1 := by
        intro z hz
        set w : ℂ := ⟨(1 - t) * z.re, (1 + 2 * t) * z.im⟩ with hw
        have e : z.re * (((1 - t : ℝ) : ℂ) * a) + z.im * (((1 + 2 * t : ℝ) : ℂ) * (I * a)) = a * w := by
          have : w = ((1 - t) * z.re : ℝ) + ((1 + 2 * t) * z.im : ℝ) * I := by
            apply Complex.ext <;> simp [hw]
          rw [this]; push_cast; ring
        rw [e]
        have zz : z.re ^ 2 + z.im ^ 2 = 1 := by
          have := Complex.sq_norm z
          rw [hz, normSq_apply] at this; linarith
        by_cases hy : 1 / 4 ≤ z.im ^ 2
        · have h1 := h.add (a * z) (a * (w - z))
          rw [← mul_add, add_sub_cancel] at h1
          have h2 : g (a * z) ≤ 1 - η := by
            have : g (a * z) ≤ g (a * m) := hm ⟨hz, hy⟩
            linarith
          have h3 : g (a * (w - z)) ≤ 2 * t := by
            refine (h.le _).trans ?_
            rw [norm_mul, na, one_mul]
            refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
            rw [Complex.sq_norm, normSq_apply, sub_re, sub_im]
            show ((1 - t) * z.re - z.re) * ((1 - t) * z.re - z.re) +
              ((1 + 2 * t) * z.im - z.im) * ((1 + 2 * t) * z.im - z.im) ≤ _
            nlinarith [sq_nonneg z.re, sq_nonneg t, mul_nonneg (sq_nonneg t) (sq_nonneg z.re)]
          linarith
        · push Not at hy
          refine (h.le _).trans ?_
          rw [norm_mul, na, one_mul]
          refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
          rw [Complex.sq_norm, normSq_apply]
          show (1 - t) * z.re * ((1 - t) * z.re) + (1 + 2 * t) * z.im * ((1 + 2 * t) * z.im) ≤ _
          have x2 : z.re ^ 2 = 1 - z.im ^ 2 := by linarith
          have e1 : (1 - t) * z.re * ((1 - t) * z.re) + (1 + 2 * t) * z.im * ((1 + 2 * t) * z.im) =
            (1 - t) ^ 2 * z.re ^ 2 + (1 + 2 * t) ^ 2 * z.im ^ 2 := by ring
          rw [e1, x2]
          have h1 : (6 * t + 3 * t ^ 2) * z.im ^ 2 ≤ (6 * t + 3 * t ^ 2) * (1 / 4) :=
            mul_le_mul_of_nonneg_left hy.le (by positivity)
          nlinarith
      intro z
      by_cases z0 : z = 0
      · rw [z0, zero_re, zero_im, ofReal_zero, zero_mul, zero_mul, add_zero, norm_zero]
        have := h.le 0; rwa [norm_zero] at this
      have nz : 0 < ‖z‖ := norm_pos_iff.2 z0
      have := unit (((‖z‖⁻¹ : ℝ) : ℂ) * z) (by
        rw [norm_mul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ nz.ne'])
      rw [re_ofReal_mul, im_ofReal_mul] at this
      have e : (((‖z‖⁻¹ * z.re : ℝ) : ℂ) * (((1 - t : ℝ) : ℂ) * a) +
          ((‖z‖⁻¹ * z.im : ℝ) : ℂ) * (((1 + 2 * t : ℝ) : ℂ) * (I * a))) = ((‖z‖⁻¹ : ℝ) : ℂ) *
          (z.re * (((1 - t : ℝ) : ℂ) * a) + z.im * (((1 + 2 * t : ℝ) : ℂ) * (I * a))) := by
        push_cast; ring
      rw [e, h.smul, abs_of_pos (inv_pos.2 nz), inv_mul_le_iff₀ nz, mul_one] at this
      exact this)
    have d : det2 (((1 - t : ℝ) : ℂ) * a) (((1 + 2 * t : ℝ) : ℂ) * (I * a)) = (1 - t) * (1 + 2 * t) := by
      have aa : a.re * a.re + a.im * a.im = 1 := by
        have := Complex.sq_norm a
        rw [na, normSq_apply] at this; linarith
      unfold det2
      simp only [re_ofReal_mul, im_ofReal_mul, I_mul_re, I_mul_im]
      linear_combination ((1 - t) * (1 + 2 * t)) * aa
    rw [d] at big
    nlinarith
  obtain ⟨θ₁, h1, θ₂, h2, lt, lt'⟩ := two
  have all := h.all h1 h2 lt lt' (arg z)
  have : g (exp (arg z * I)) = 1 := all
  conv_lhs => rw [← norm_mul_exp_arg_mul_I z]
  rw [h.smul, this, mul_one, abs_of_nonneg (norm_nonneg z)]

end SubNorm

/-- **Schoenberg's theorem.**  In a real normed space with the inequality of Ptolemy the parallelogram
    law holds. -/
theorem schoenberg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (pt : Ptolemy E) (x y : E) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have day : ∀ u v : E, ‖u‖ = 1 → ‖v‖ = 1 → 4 ≤ ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 := by
    intro u v hu hv
    have := pt u (-u) v (-v)
    simp only [dist_eq_norm, sub_neg_eq_add] at this
    have e1 : ‖u + u‖ = 2 := by rw [← two_smul ℝ u, norm_smul, hu]; norm_num
    have e2 : ‖v + v‖ = 2 := by rw [← two_smul ℝ v, norm_smul, hv]; norm_num
    have e3 : ‖-u + v‖ = ‖u - v‖ := by rw [← norm_neg]; congr 1; abel
    have e4 : ‖-u - v‖ = ‖u + v‖ := by rw [← norm_neg]; congr 1; abel
    rw [e1, e2, e3, e4] at this
    linarith
  -- dependent vectors
  by_cases dep : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y = 0
  · obtain ⟨a, b, ne, e⟩ := dep
    have one : ∀ (r : ℝ) (v : E), ‖v + r • v‖ ^ 2 + ‖v - r • v‖ ^ 2 = 2 * ‖v‖ ^ 2 + 2 * ‖r • v‖ ^ 2 := by
      intro r v
      have e1 : v + r • v = (1 + r) • v := by rw [add_smul, one_smul]
      have e2 : v - r • v = (1 - r) • v := by rw [sub_smul, one_smul]
      rw [e1, e2, norm_smul, norm_smul, norm_smul, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, sq_abs]
      ring
    rcases ne with h0 | h0
    · have ex : x = (-(a⁻¹ * b)) • y := by
        have : a⁻¹ • (a • x + b • y) = 0 := by rw [e, smul_zero]
        rw [smul_add, smul_smul, inv_mul_cancel₀ h0, one_smul, smul_smul] at this
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left this
      have := one (-(a⁻¹ * b)) y
      rw [← ex, add_comm y x, norm_sub_rev] at this
      linarith
    · have ey : y = (-(b⁻¹ * a)) • x := by
        have : b⁻¹ • (a • x + b • y) = 0 := by rw [e, smul_zero]
        rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ h0, one_smul] at this
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_right this
      have := one (-(b⁻¹ * a)) x
      rwa [← ey] at this
  push Not at dep
  -- the norm in coordinates
  let L : ℂ → E := fun z => z.re • x + z.im • y
  have Ladd : ∀ z w, L (z + w) = L z + L w := fun z w => by
    show (z + w).re • x + (z + w).im • y = _
    rw [add_re, add_im, add_smul, add_smul]; show _ = (z.re • x + z.im • y) + (w.re • x + w.im • y); abel
  have Lsmul : ∀ (r : ℝ) z, L (r * z) = r • L z := fun r z => by
    show ((r : ℂ) * z).re • x + ((r : ℂ) * z).im • y = r • (z.re • x + z.im • y)
    rw [re_ofReal_mul, im_ofReal_mul, smul_add, smul_smul, smul_smul]
  have Lc : Continuous L := by
    show Continuous fun z : ℂ => z.re • x + z.im • y
    fun_prop
  have L0 : ∀ z, z ≠ 0 → L z ≠ 0 := by
    intro z hz k
    refine dep z.re z.im ?_ k
    by_contra n
    push Not at n
    exact hz (Complex.ext n.1 n.2)
  -- it is bounded below
  obtain ⟨m, mS, hm⟩ := (isCompact_sphere (0 : ℂ) 1).exists_isMinOn ⟨1, by simp⟩
    (f := fun z => ‖L z‖) (by fun_prop)
  have m1 : ‖m‖ = 1 := mem_sphere_zero_iff_norm.1 mS
  set c := ‖L m‖ with hc
  have c0 : 0 < c := norm_pos_iff.2 (L0 m fun k => by rw [k, norm_zero] at m1; exact zero_ne_one m1)
  have below : ∀ z, c * ‖z‖ ≤ ‖L z‖ := by
    intro z
    by_cases z0 : z = 0
    · rw [z0, norm_zero, mul_zero]; exact norm_nonneg _
    have nz : 0 < ‖z‖ := norm_pos_iff.2 z0
    have : c ≤ ‖L (((‖z‖⁻¹ : ℝ) : ℂ) * z)‖ := hm (mem_sphere_zero_iff_norm.2 (by
      rw [norm_mul, norm_real, norm_inv, norm_norm, inv_mul_cancel₀ nz.ne']))
    rw [Lsmul, norm_smul, norm_inv, norm_norm] at this
    rwa [le_inv_mul_iff₀ nz, mul_comm] at this
  -- the ellipses in the unit disc form a compact set
  let C : Set (ℂ × ℂ) := {pq | ∀ z : ℂ, ‖L (z.re * pq.1 + z.im * pq.2)‖ ≤ ‖z‖}
  have Cc : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have : C = ⋂ z : ℂ, {pq : ℂ × ℂ | ‖L (z.re * pq.1 + z.im * pq.2)‖ ≤ ‖z‖} := by
        ext pq; simp [C]
      rw [this]
      exact isClosed_iInter fun z => isClosed_le (by fun_prop) continuous_const
    · refine (Metric.isBounded_iff_subset_closedBall (0 : ℂ × ℂ)).2 ⟨c⁻¹, fun pq h => ?_⟩
      rw [mem_closedBall_zero_iff, Prod.norm_def]
      have key : ∀ w, ‖L w‖ ≤ 1 → ‖w‖ ≤ c⁻¹ := fun w hw => by
        rw [← one_div, le_div_iff₀ c0]
        have := below w
        linarith [mul_comm c ‖w‖]
      refine max_le (key _ ?_) (key _ ?_)
      · have h1 := h 1
        rwa [one_re, one_im, ofReal_one, ofReal_zero, one_mul, zero_mul, add_zero, norm_one] at h1
      · have h1 := h I
        rwa [I_re, I_im, ofReal_one, ofReal_zero, one_mul, zero_mul, zero_add, norm_I] at h1
  have detc : Continuous fun pq : ℂ × ℂ => det2 pq.1 pq.2 := by unfold det2; fun_prop
  -- one of greatest area
  obtain ⟨⟨p₀, q₀⟩, h0, hmax⟩ := Cc.exists_isMaxOn ⟨(0, 0), fun z => by
    have : L ((z.re : ℂ) * 0 + z.im * 0) = 0 := by
      rw [mul_zero, mul_zero, add_zero]
      show (0 : ℂ).re • x + (0 : ℂ).im • y = 0
      rw [zero_re, zero_im, zero_smul, zero_smul, add_zero]
    show ‖L ((z.re : ℂ) * 0 + z.im * 0)‖ ≤ ‖z‖
    rw [this, norm_zero]; exact norm_nonneg z⟩ detc.continuousOn
  have hmax : ∀ p q : ℂ, (∀ z : ℂ, ‖L (z.re * p + z.im * q)‖ ≤ ‖z‖) → det2 p q ≤ det2 p₀ q₀ :=
    fun p q h => hmax (show (p, q) ∈ C from h)
  have h0 : ∀ z : ℂ, ‖L (z.re * p₀ + z.im * q₀)‖ ≤ ‖z‖ := h0
  have d0 : 0 < det2 p₀ q₀ := by
    set ε : ℝ := (‖x‖ + ‖y‖ + 1)⁻¹ with hε
    have ε0 : 0 < ε := by positivity
    have := hmax (ε : ℂ) (ε * I) fun z => by
      have e : (z.re : ℂ) * ε + z.im * (ε * I) = (ε : ℂ) * z := by
        conv_rhs => rw [← re_add_im z]
        ring
      rw [e, Lsmul, norm_smul, Real.norm_eq_abs, abs_of_pos ε0]
      have h1 : ‖L z‖ ≤ ‖z‖ * (‖x‖ + ‖y‖) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right (abs_re_le_norm z) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (abs_im_le_norm z) (norm_nonneg _))
      rw [hε, inv_mul_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg z]
    refine lt_of_lt_of_le ?_ this
    unfold det2
    rw [ofReal_re, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_mul, sub_zero]
    positivity
  let T : ℂ → ℂ := fun z => z.re * p₀ + z.im * q₀
  have Tadd : ∀ z w, T (z + w) = T z + T w := fun z w => by
    show ((z + w).re : ℂ) * p₀ + (z + w).im * q₀ = (z.re * p₀ + z.im * q₀) + (w.re * p₀ + w.im * q₀)
    rw [add_re, add_im]; push_cast; ring
  have Tsmul : ∀ (r : ℝ) z, T (r * z) = r * T z := fun r z => by
    show (((r : ℂ) * z).re : ℂ) * p₀ + ((r : ℂ) * z).im * q₀ = r * (z.re * p₀ + z.im * q₀)
    rw [re_ofReal_mul, im_ofReal_mul]; push_cast; ring
  have Tsub : ∀ z w, T (z - w) = T z - T w := fun z w => by
    have := Tadd (z - w) w
    rw [sub_add_cancel] at this; rw [this]; ring
  have Lsub : ∀ z w, L (z - w) = L z - L w := fun z w => by
    have := Ladd (z - w) w
    rw [sub_add_cancel] at this; rw [this]; abel
  have G : SubNorm fun z => ‖L (T z)‖ :=
    { add := fun z w => by rw [Tadd, Ladd]; exact norm_add_le _ _
      smul := fun r z => by rw [Tsmul, Lsmul, norm_smul, Real.norm_eq_abs]
      le := h0
      day := fun u v hu hv => by
        rw [Tadd, Ladd, Tsub, Lsub]; exact day _ _ hu hv }
  have eq := G.eq_norm fun p q h => by
    have := hmax (T p) (T q) fun z => by
      have e : (z.re : ℂ) * T p + z.im * T q = T (z.re * p + z.im * q) := by rw [Tadd, Tsmul, Tsmul]
      rw [e]; exact h z
    have e : det2 (T p) (T q) = det2 p q * det2 p₀ q₀ := by
      show det2 (p.re * p₀ + p.im * q₀) (q.re * p₀ + q.im * q₀) = _
      unfold det2
      simp only [add_re, add_im, re_ofReal_mul, im_ofReal_mul]; ring
    rw [e] at this
    exact (mul_le_iff_le_one_left d0).1 this
  -- `x` and `y` in the coordinates of the ellipse
  have sol : ∀ w : ℂ, ∃ z, T z = w := by
    intro w
    refine ⟨⟨(w.re * q₀.im - w.im * q₀.re) / det2 p₀ q₀, (w.im * p₀.re - w.re * p₀.im) / det2 p₀ q₀⟩, ?_⟩
    have dn := d0.ne'
    apply Complex.ext
    · show ((((w.re * q₀.im - w.im * q₀.re) / det2 p₀ q₀ : ℝ) : ℂ) * p₀ +
        (((w.im * p₀.re - w.re * p₀.im) / det2 p₀ q₀ : ℝ) : ℂ) * q₀).re = _
      rw [add_re, re_ofReal_mul, re_ofReal_mul]
      field_simp; unfold det2; ring
    · show ((((w.re * q₀.im - w.im * q₀.re) / det2 p₀ q₀ : ℝ) : ℂ) * p₀ +
        (((w.im * p₀.re - w.re * p₀.im) / det2 p₀ q₀ : ℝ) : ℂ) * q₀).im = _
      rw [add_im, im_ofReal_mul, im_ofReal_mul]
      field_simp; unfold det2; ring
  obtain ⟨a, ha⟩ := sol 1
  obtain ⟨b, hb⟩ := sol I
  have Lx : L (T a) = x := by
    rw [ha]; show (1 : ℂ).re • x + (1 : ℂ).im • y = x
    rw [one_re, one_im, one_smul, zero_smul, add_zero]
  have Ly : L (T b) = y := by
    rw [hb]; show I.re • x + I.im • y = y
    rw [I_re, I_im, one_smul, zero_smul, zero_add]
  have e1 : ‖x + y‖ = ‖a + b‖ := by rw [← eq, Tadd, Ladd, Lx, Ly]
  have e2 : ‖x - y‖ = ‖a - b‖ := by rw [← eq, Tsub, Lsub, Lx, Ly]
  have e3 : ‖x‖ = ‖a‖ := by rw [← eq, Lx]
  have e4 : ‖y‖ = ‖b‖ := by rw [← eq, Ly]
  rw [e1, e2, e3, e4]
  have := parallelogram_law_with_norm ℝ a b
  linarith

end ChainLaw
