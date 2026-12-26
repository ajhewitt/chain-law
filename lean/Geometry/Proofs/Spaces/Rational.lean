import Mathlib.Combinatorics.Pigeonhole
import Mathlib.NumberTheory.Ostrowski
import Geometry.Proofs.Spaces.Padic
import Geometry.Proofs.Spaces.Symmetry
import Shared.Space.Embedding

/-!
# Gauges over the rational numbers

`Geometry.rational_scales` and what follows from it: the scales are powers of `ℓ`-adic absolute values for the
odd primes at which the form has no zero, and in dimension at least five there are none.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

/-- the `ℓ`-adic absolute value on `ℚ` -/
noncomputable def lad (ℓ : ℕ) [Fact ℓ.Prime] (a : ℚ) : ℝ := ‖(a : ℚ_[ℓ])‖

section lad

variable (ℓ : ℕ) [Fact ℓ.Prime]

theorem lad_nonneg (a : ℚ) : 0 ≤ lad ℓ a := norm_nonneg _
theorem lad_zero_iff (a : ℚ) : lad ℓ a = 0 ↔ a = 0 := by unfold lad; rw [norm_eq_zero]; exact_mod_cast Iff.rfl
theorem lad_mul (a b : ℚ) : lad ℓ (a * b) = lad ℓ a * lad ℓ b := by unfold lad; rw [Rat.cast_mul, norm_mul]
theorem lad_add (a b : ℚ) : lad ℓ (a + b) ≤ max (lad ℓ a) (lad ℓ b) := by
  unfold lad; rw [Rat.cast_add]; exact Padic.nonarchimedean _ _
theorem lad_pos {a : ℚ} (h : a ≠ 0) : 0 < lad ℓ a := lt_of_le_of_ne (lad_nonneg ℓ a) fun k => h ((lad_zero_iff ℓ a).1 k.symm)
theorem lad_expo {a : ℚ} (h : a ≠ 0) : ∃ n : ℤ, lad ℓ a = (ℓ : ℝ) ^ n := exists_norm (by exact_mod_cast h)
theorem lad_prime : lad ℓ ℓ = (ℓ : ℝ)⁻¹ := by unfold lad; rw [Rat.cast_natCast]; exact Padic.norm_p
theorem prime_gt : (1 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).one_lt

end lad

namespace Herm

local notation "mx" => Max.max (α := ℝ)

variable {V : Type*} [AddCommGroup V] [Module ℚᵐᵒᵖ V] {H : Herm ℚ V} {N : V → ℝ} {c : ℚ → ℝ}

section three

variable (G : H.IsGauge N c) {e₁ e₂ e₃ : V} (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0) (h₃ : e₃ ≠ 0) (o₁₂ : H.form e₁ e₂ = 0)
  (o₁₃ : H.form e₁ e₃ = 0) (o₂₃ : H.form e₂ e₃ = 0)

include G h₁ h₂ h₃ o₁₂ o₁₃ o₂₃

/-- **`Geometry.rational_scales` (i)**: a scale that is not trivial is a power of an `ℓ`-adic absolute value. -/
theorem scale_padic (tr : ¬ IsTrivialScale c) : ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (σ : ℝ), 0 < σ ∧ ∀ a, c a = lad ℓ a ^ σ := by
  have A := gauge_nonarch G h₁ h₂ h₃ o₁₂ o₁₃ o₂₃
  let f : AbsoluteValue ℚ ℝ :=
    { toFun := c
      map_mul' := A.mul
      nonneg' := A.nonneg
      eq_zero' := A.zero_iff
      add_le' := fun a b => (A.add a b).trans (max_le (le_add_of_nonneg_right (A.nonneg b)) (le_add_of_nonneg_left (A.nonneg a))) }
  have nt : f.IsNontrivial := by
    unfold IsTrivialScale at tr
    push Not at tr
    exact tr
  have bd : ∀ n : ℕ, f n ≤ 1 := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, map_zero]; exact zero_le_one
    | succ n ih => rw [Nat.cast_succ]; exact (A.add _ _).trans (max_le ih A.one.le)
  obtain ⟨ℓ, ⟨hp, eq⟩, -⟩ := Rat.AbsoluteValue.equiv_padic_of_bounded nt bd
  obtain ⟨t, t0, ht⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.1 eq
  refine ⟨ℓ, hp, t⁻¹, inv_pos.2 t0, fun a => ?_⟩
  have h1 : c a ^ t = lad ℓ a := by
    have := congrFun ht a
    unfold lad
    rw [Padic.eq_padicNorm]
    exact this.trans (Rat.AbsoluteValue.padic_eq_padicNorm ℓ a)
  rw [← h1, ← Real.rpow_mul (A.nonneg a), mul_inv_cancel₀ t0.ne', Real.rpow_one]

/-- **`Geometry.rational_scales` (iii)**: the prime is odd. -/
theorem scale_odd {ℓ : ℕ} [Fact ℓ.Prime] {σ : ℝ} (s0 : 0 < σ) (hc : ∀ a, c a = lad ℓ a ^ σ) : ℓ ≠ 2 := by
  rintro rfl
  have : Nontrivial V := ⟨e₁, 0, h₁⟩
  have W := G.toIsWeight
  -- two orthogonal vectors at which the form has values of one size
  obtain ⟨a, b, ha, hb, ab, near⟩ := near_pair G h₁ h₂ h₃ o₁₂ o₁₃ o₂₃ (η := σ * Real.log 2) (by have := Real.log_pos one_lt_two; positivity)
  set κ := (H.q b)⁻¹ * H.q a with hκ
  have k0 : κ ≠ 0 := mul_ne_zero (inv_ne_zero (H.q_ne hb)) (H.q_ne ha)
  obtain ⟨n, hn⟩ := lad_expo 2 k0
  have n0 : n = 0 := by
    rw [hc, hn, Real.log_rpow (by positivity), Real.log_zpow] at near
    have l2 := Real.log_pos one_lt_two
    rw [show σ * ((n : ℝ) * Real.log ((2 : ℕ) : ℝ)) = n * (σ * Real.log 2) by push_cast; ring, abs_mul,
      abs_of_pos (show 0 < σ * Real.log 2 by positivity)] at near
    have : |(n : ℝ)| < 1 := by
      by_contra h
      push Not at h
      have := mul_le_mul_of_nonneg_right h (show 0 ≤ σ * Real.log 2 by positivity)
      linarith
    have : |n| < 1 := by exact_mod_cast this
    exact Int.abs_lt_one_iff.1 this
  have u : ‖(κ : ℚ_[2])‖ = 1 := by have := hn; rw [n0, zpow_zero] at this; exact this
  have h1 := (gauge_pair G ha hb ab).1
  rw [← hκ, hc, hc κ, show lad 2 κ = 1 from u, Real.one_rpow, max_self] at h1
  have h2 : lad 2 (1 + κ) < 1 := by
    unfold lad; rw [Rat.cast_add, Rat.cast_one]; exact two_units _ u
  have h3 := Real.rpow_lt_one (lad_nonneg 2 _) h2 s0
  linarith

end three

/-! ### Zeros in the `ℓ`-adic numbers -/

variable {ι : Type*} [Fintype ι] {b : ι → V} (B : H.OrthoBasis b)

include B

/-- the form in the coordinates of an orthogonal basis -/
theorem q_coords (v : V) : H.q v = ∑ i, H.q (b i) * (H.co (b i) v * H.co (b i) v) := by
  show H.form v v = _
  rw [B.form_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [star_trivial]; ring

/-- **`Geometry.rational_scales`**: the form has no nonzero zero over `ℚ_ℓ`. -/
theorem no_zero (G : H.IsGauge N c) {ℓ : ℕ} [Fact ℓ.Prime] {σ : ℝ} (s0 : 0 < σ) (hc : ∀ a, c a = lad ℓ a ^ σ)
    (x : ι → ℚ_[ℓ]) (hx : ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * (x i * x i) = 0) : x = 0 := by
  classical
  -- for rational coordinates the value is at least the size of every term
  have rat : ∀ (j : ι) (y : ι → ℚ), ‖((H.q (b j) : ℚ) : ℚ_[ℓ])‖ * (‖(y j : ℚ_[ℓ])‖ * ‖(y j : ℚ_[ℓ])‖) ≤
      ‖∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * ((y i : ℚ_[ℓ]) * (y i : ℚ_[ℓ]))‖ := by
    intro j y
    set v := ∑ i, b i <• y i with hv
    have co : ∀ i, H.co (b i) v = y i := fun i => B.co_sum y i
    set r := v - b j <• y j with hr
    have bv : H.form (b j) v = H.q (b j) * y j := by
      have := co j
      unfold Herm.co at this
      rw [← this, mul_inv_cancel_left₀ (H.q_ne (B.ne j))]
    have o : H.form (b j <• y j) r = 0 := by
      rw [H.smul_left, hr, H.sub_right, bv, H.smul_right]
      show star (y j) * (H.q (b j) * y j - H.q (b j) * y j) = 0
      rw [sub_self, mul_zero]
    have e : v = b j <• y j + r := by rw [hr]; abel
    have le : c (H.q (b j <• y j)) ≤ c (H.q v) := by
      have h := gauge_q G o
      rw [← e] at h
      rw [h]; exact le_max_left _ _
    rw [hc, hc, Real.rpow_le_rpow_iff (lad_nonneg _ _) (lad_nonneg _ _) s0] at le
    have q1 : H.q (b j <• y j) = H.q (b j) * (y j * y j) := by rw [H.q_smul, star_trivial]; ring
    have q2 : H.q v = ∑ i, H.q (b i) * (y i * y i) := by
      rw [q_coords B]; exact Finset.sum_congr rfl fun i _ => by rw [co]
    rw [q1, q2] at le
    unfold lad at le
    push_cast at le
    rw [norm_mul, norm_mul] at le
    exact le
  -- the inequality passes to the limit
  have all : ∀ j, ‖((H.q (b j) : ℚ) : ℚ_[ℓ])‖ * (‖x j‖ * ‖x j‖) ≤ ‖∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * (x i * x i)‖ := by
    intro j
    have dense : DenseRange fun y : ι → ℚ => fun i => (y i : ℚ_[ℓ]) :=
      DenseRange.piMap fun _ => Metric.denseRange_iff.2 fun q r hr => by
        obtain ⟨s, hs⟩ := Padic.rat_dense ℓ q hr
        exact ⟨s, by rw [dist_eq_norm]; exact hs⟩
    have closed : IsClosed {x : ι → ℚ_[ℓ] | ‖((H.q (b j) : ℚ) : ℚ_[ℓ])‖ * (‖x j‖ * ‖x j‖) ≤
        ‖∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * (x i * x i)‖} := by
      refine isClosed_le ?_ ?_
      · fun_prop
      · fun_prop
    exact dense.induction_on (p := fun x : ι → ℚ_[ℓ] => ‖((H.q (b j) : ℚ) : ℚ_[ℓ])‖ * (‖x j‖ * ‖x j‖) ≤
        ‖∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * (x i * x i)‖) x closed fun y => rat j y
  funext j
  have h1 := all j
  rw [hx, norm_zero] at h1
  have h2 : 0 < ‖((H.q (b j) : ℚ) : ℚ_[ℓ])‖ := norm_pos_iff.2 (by exact_mod_cast H.q_ne (B.ne j))
  have h3 : ‖x j‖ * ‖x j‖ ≤ 0 := by
    by_contra k; push Not at k
    have := mul_pos h2 k; linarith
  exact norm_eq_zero.1 (mul_self_eq_zero.1 (le_antisymm h3 (mul_self_nonneg _)))

/-- **`Geometry.rational_scales` (iv)**: for an odd prime at which the form has no zero, the powers of `|q|_ℓ`
    are gauges. -/
theorem padic_gauge {ℓ : ℕ} [Fact ℓ.Prime] (odd : ℓ ≠ 2)
    (nz : ∀ x : ι → ℚ_[ℓ], ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * (x i * x i) = 0 → x = 0) {τ : ℝ} (t0 : 0 < τ) :
    H.IsGauge (fun v => lad ℓ (H.q v) ^ τ) fun a => lad ℓ a ^ (2 * τ) := by
  have qz : ∀ v : V, H.q v = 0 ↔ v = 0 := fun v =>
    ⟨fun h => by by_contra hv; exact H.q_ne hv h, fun h => by rw [h]; exact H.zero_right _⟩
  -- the maximum law for the size of the form
  have key : ∀ {u w : V}, u ≠ 0 → w ≠ 0 → H.form u w = 0 → lad ℓ (H.q (u + w)) = mx (lad ℓ (H.q u)) (lad ℓ (H.q w)) := by
    intro u w hu hw uw
    rw [H.q_add uw]
    by_cases ne : lad ℓ (H.q u) = lad ℓ (H.q w)
    · refine le_antisymm (lad_add ℓ _ _) ?_
      rw [← ne, max_self]
      by_contra lt
      push Not at lt
      -- then `-q(w)/q(u)` is near to one
      have qu : ((H.q u : ℚ) : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast H.q_ne hu
      have qw : ((H.q w : ℚ) : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast H.q_ne hw
      obtain ⟨s, hs⟩ := exists_sqrt' odd (-((H.q w : ℚ) : ℚ_[ℓ]) / ((H.q u : ℚ) : ℚ_[ℓ])) (by
        have : (1 : ℚ_[ℓ]) - -((H.q w : ℚ) : ℚ_[ℓ]) / ((H.q u : ℚ) : ℚ_[ℓ]) =
            (((H.q u + H.q w : ℚ)) : ℚ_[ℓ]) / ((H.q u : ℚ) : ℚ_[ℓ]) := by push_cast; field_simp; ring
        rw [this, norm_div, div_lt_one (norm_pos_iff.2 qu)]; exact lt)
      have hs' : s * s * ((H.q u : ℚ) : ℚ_[ℓ]) = -((H.q w : ℚ) : ℚ_[ℓ]) := by rw [hs]; field_simp
      -- a zero of the form
      have cast : ∀ f : ι → ℚ, ((∑ i, f i : ℚ) : ℚ_[ℓ]) = ∑ i, (f i : ℚ_[ℓ]) := fun f => by push_cast; rfl
      have e1 : ((H.q u : ℚ) : ℚ_[ℓ]) = ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * ((H.co (b i) u : ℚ_[ℓ]) * (H.co (b i) u : ℚ_[ℓ])) := by
        conv_lhs => rw [q_coords B u, cast]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring
      have e2 : ((H.q w : ℚ) : ℚ_[ℓ]) = ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * ((H.co (b i) w : ℚ_[ℓ]) * (H.co (b i) w : ℚ_[ℓ])) := by
        conv_lhs => rw [q_coords B w, cast]
        exact Finset.sum_congr rfl fun i _ => by push_cast; ring
      have e3 : ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * ((H.co (b i) u : ℚ_[ℓ]) * (H.co (b i) w : ℚ_[ℓ])) = 0 := by
        have := congrArg (fun a : ℚ => (a : ℚ_[ℓ])) (B.form_eq u w)
        rw [uw] at this
        simp only [Rat.cast_zero] at this
        rw [cast] at this
        rw [this]
        exact Finset.sum_congr rfl fun i _ => by rw [star_trivial]; push_cast; ring
      have z := nz (fun i => s * H.co (b i) u + H.co (b i) w) (by
        have : ∀ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * ((s * H.co (b i) u + H.co (b i) w) * (s * H.co (b i) u + H.co (b i) w)) =
            s * s * (((H.q (b i) : ℚ) : ℚ_[ℓ]) * ((H.co (b i) u : ℚ_[ℓ]) * (H.co (b i) u : ℚ_[ℓ]))) +
              2 * s * (((H.q (b i) : ℚ) : ℚ_[ℓ]) * ((H.co (b i) u : ℚ_[ℓ]) * (H.co (b i) w : ℚ_[ℓ]))) +
              ((H.q (b i) : ℚ) : ℚ_[ℓ]) * ((H.co (b i) w : ℚ_[ℓ]) * (H.co (b i) w : ℚ_[ℓ])) := fun i => by ring
        rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum, ← e1, ← e2, e3, hs', mul_zero, add_zero, neg_add_cancel])
      -- its product with `u` is `s q(u)`, so `s = 0`
      have s0 : s = 0 := by
        have h1 : ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * ((H.co (b i) u : ℚ_[ℓ]) * (s * H.co (b i) u + H.co (b i) w)) = s * ((H.q u : ℚ) : ℚ_[ℓ]) := by
          have : ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * ((H.co (b i) u : ℚ_[ℓ]) * (s * H.co (b i) u + H.co (b i) w)) =
              s * ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * ((H.co (b i) u : ℚ_[ℓ]) * (H.co (b i) u : ℚ_[ℓ])) +
                ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * ((H.co (b i) u : ℚ_[ℓ]) * (H.co (b i) w : ℚ_[ℓ])) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ => by ring
          rw [this, ← e1, e3, add_zero]
        have h2 : ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * ((H.co (b i) u : ℚ_[ℓ]) * (s * H.co (b i) u + H.co (b i) w)) = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [show s * H.co (b i) u + H.co (b i) w = 0 from congrFun z i, mul_zero, mul_zero]
        rw [h2] at h1
        exact (mul_eq_zero.1 h1.symm).resolve_right qu
      rw [s0, zero_mul, zero_mul] at hs'
      exact qw (neg_eq_zero.1 hs'.symm)
    · unfold lad at ne ⊢
      rw [Rat.cast_add]; exact Padic.add_eq_max_of_ne ne
  refine ⟨⟨fun v => Real.rpow_nonneg (lad_nonneg _ _) _, fun v => ?_, fun a => Real.rpow_nonneg (lad_nonneg _ _) _, fun v a => ?_⟩,
    fun u w uw => ?_⟩
  · rw [Real.rpow_eq_zero (lad_nonneg _ _) t0.ne', lad_zero_iff, qz]
  · rw [H.q_smul, star_trivial, lad_mul, lad_mul, Real.mul_rpow (by exact mul_nonneg (lad_nonneg _ _) (lad_nonneg _ _)) (lad_nonneg _ _),
      Real.mul_rpow (lad_nonneg _ _) (lad_nonneg _ _), two_mul, Real.rpow_add_of_nonneg (lad_nonneg _ _) t0.le t0.le]
    ring
  · by_cases hu : u = 0
    · have : lad ℓ (H.q (0 : V)) ^ τ = 0 := by rw [(qz 0).2 rfl, (lad_zero_iff ℓ 0).2 rfl, Real.zero_rpow t0.ne']
      rw [hu, zero_add, this, max_eq_right (Real.rpow_nonneg (lad_nonneg _ _) _)]
    by_cases hw : w = 0
    · have : lad ℓ (H.q (0 : V)) ^ τ = 0 := by rw [(qz 0).2 rfl, (lad_zero_iff ℓ 0).2 rfl, Real.zero_rpow t0.ne']
      rw [hw, add_zero, this, max_eq_left (Real.rpow_nonneg (lad_nonneg _ _) _)]
    rw [key hu hw uw]
    rcases le_total (lad ℓ (H.q u)) (lad ℓ (H.q w)) with l | l
    · rw [max_eq_right l, max_eq_right (Real.rpow_le_rpow (lad_nonneg _ _) l t0.le)]
    · rw [max_eq_left l, max_eq_left (Real.rpow_le_rpow (lad_nonneg _ _) l t0.le)]

/-- **Three orthogonal vectors at which the valuations of the form have one parity give a zero.** -/
theorem parity_zero {ℓ : ℕ} [Fact ℓ.Prime] (odd : ℓ ≠ 2) {j : Fin 3 → ι} (inj : Function.Injective j) {m : Fin 3 → ℤ} {k : ℤ}
    (h : ∀ i, lad ℓ (H.q (b (j i))) = (ℓ : ℝ) ^ (2 * m i + k)) :
    ∃ x : ι → ℚ_[ℓ], x ≠ 0 ∧ ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * (x i * x i) = 0 := by
  classical
  obtain ⟨x, x0, hx⟩ := exists_zero_parity odd (a := fun i => ((H.q (b (j i)) : ℚ) : ℚ_[ℓ])) h
  let y : ι → ℚ_[ℓ] := fun i => if h : ∃ k, j k = i then x h.choose else 0
  have yj : ∀ k, y (j k) = x k := fun k => by
    have ex : ∃ k', j k' = j k := ⟨k, rfl⟩
    show (if h : ∃ k', j k' = j k then x h.choose else 0) = _
    rw [dif_pos ex, inj ex.choose_spec]
  refine ⟨y, fun h => x0 (funext fun k => by rw [← yj, h]; rfl), ?_⟩
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map ⟨j, inj⟩)), Finset.sum_map]
  · rw [← hx]; exact Finset.sum_congr rfl fun k _ => by
      show _ * (y (j k) * y (j k)) = _; rw [yj]; rfl
  · intro i _ hi
    have : y i = 0 := dif_neg fun ⟨k, hk⟩ => hi (Finset.mem_map.2 ⟨k, Finset.mem_univ k, hk⟩)
    rw [this, mul_zero, mul_zero]

omit B in
/-- among five integers three have the same parity -/
theorem exists_same_parity (n : Fin 5 → ℤ) : ∃ (j : Fin 3 → Fin 5) (_ : Function.Injective j) (m : Fin 3 → ℤ) (k : ℤ),
    ∀ i, n (j i) = 2 * m i + k := by
  classical
  let f : Fin 5 → Fin 2 := fun i => if n i % 2 = 0 then 0 else 1
  obtain ⟨y, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (s := Finset.univ) (t := Finset.univ) (f := f) (n := 2)
    (fun _ _ => Finset.mem_univ _) (by simp)
  obtain ⟨-, h3⟩ := hy
  obtain ⟨t, ht, ct⟩ := Finset.exists_subset_card_eq (Nat.succ_le_iff.2 h3)
  let e := t.equivFinOfCardEq ct
  have mem : ∀ i, f (e.symm i).1 = y := fun i => (Finset.mem_filter.1 (ht (e.symm i).2)).2
  refine ⟨fun i => (e.symm i).1, fun i j h => e.symm.injective (Subtype.ext h), fun i => n (e.symm i).1 / 2,
    if y = 0 then 0 else 1, fun i => ?_⟩
  have := mem i
  show n (e.symm i).1 = 2 * (n (e.symm i).1 / 2) + _
  by_cases p : n (e.symm i).1 % 2 = 0
  · have y0 : y = 0 := by rw [← this]; exact if_pos p
    rw [if_pos y0]; omega
  · have y1 : y = 1 := by rw [← this]; exact if_neg p
    rw [if_neg (by rw [y1]; decide)]; omega

end Herm

end ChainLaw
