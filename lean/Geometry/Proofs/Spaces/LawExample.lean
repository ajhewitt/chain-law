import Geometry.Proofs.Spaces.Ratio
import Geometry.Proofs.Spaces.TypesExample

/-!
# A law of the whole other than the sum and the maximum

`Geometry.another_law`: on `ℚ³` with `q(v) = v₁² + v₂² + 3v₃²`, the map `p' = h ∘ p`, where `p` is the Born
weight and `h(r) = r |r|₃²`.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

namespace Herm

local notation "mx" => Max.max (α := ℝ)

/-! ### The map `h` -/

/-- `|r|₃`, as a rational number -/
def abs3 (r : ℚ) : ℚ := padicNorm 3 r

theorem abs3_lad (r : ℚ) : ((abs3 r : ℚ) : ℝ) = lad 3 r := by
  unfold abs3 lad; rw [Padic.eq_padicNorm]

/-- **`h(r) = r |r|₃²`** -/
def hThree (r : ℚ) : ℚ := r * abs3 r ^ 2

theorem abs3_nonneg (r : ℚ) : 0 ≤ abs3 r := padicNorm.nonneg r
theorem abs3_mul (r s : ℚ) : abs3 (r * s) = abs3 r * abs3 s := padicNorm.mul r s
theorem abs3_ne {r : ℚ} (h : r ≠ 0) : abs3 r ≠ 0 := padicNorm.nonzero h
theorem abs3_one : abs3 1 = 1 := padicNorm.one

theorem hThree_mul (r s : ℚ) : hThree (r * s) = hThree r * hThree s := by unfold hThree; rw [abs3_mul]; ring
theorem hThree_zero : hThree 0 = 0 := by unfold hThree; rw [zero_mul]
theorem hThree_one : hThree 1 = 1 := by unfold hThree; rw [abs3_one]; norm_num
theorem hThree_zero_iff {r : ℚ} : hThree r = 0 ↔ r = 0 := by
  constructor
  · intro h
    by_contra k
    exact mul_ne_zero k (pow_ne_zero 2 (abs3_ne k)) h
  · rintro rfl; exact hThree_zero

/-- `| |r|₃ |₃ = |r|₃⁻¹` -/
theorem abs3_abs3 {r : ℚ} (h : r ≠ 0) : abs3 (abs3 r) = (abs3 r)⁻¹ := by
  have e : ((abs3 r : ℚ) : ℝ) = (3 : ℝ) ^ (-padicValRat 3 r) := by
    unfold abs3; rw [padicNorm.eq_zpow_of_nonzero h]; push_cast; rfl
  have e' : abs3 r = (3 : ℚ) ^ (-padicValRat 3 r) := Rat.cast_injective (α := ℝ) (by push_cast; exact e)
  have t : ∀ n : ℤ, abs3 ((3 : ℚ) ^ n) = ((3 : ℚ) ^ n)⁻¹ := fun n => by
    have : lad 3 ((3 : ℚ) ^ n) = ((3 : ℝ) ^ n)⁻¹ := by
      unfold lad
      rw [Rat.cast_zpow, norm_zpow]
      have := norm_three
      push_cast at this ⊢
      rw [this, inv_zpow]
    rw [← abs3_lad] at this
    exact Rat.cast_injective (α := ℝ) (by push_cast; exact this)
  rw [e', t]

/-- `h(h(r)) = r` -/
theorem hThree_hh (r : ℚ) : hThree (hThree r) = r := by
  by_cases h : r = 0
  · rw [h, hThree_zero, hThree_zero]
  have k := abs3_ne h
  unfold hThree
  rw [abs3_mul, pow_two (abs3 r), abs3_mul, abs3_abs3 h]
  field_simp

/-- `h(3ᵏ m) = 3⁻ᵏ m` for `m` prime to `3` -/
theorem hThree_three (k : ℤ) {m : ℚ} (hm : abs3 m = 1) : hThree (3 ^ k * m) = 3 ^ (-k) * m := by
  have t : abs3 ((3 : ℚ) ^ k) = 3 ^ (-k) := by
    have : lad 3 ((3 : ℚ) ^ k) = (3 : ℝ) ^ (-k) := by
      unfold lad
      rw [Rat.cast_zpow, norm_zpow]
      have := norm_three
      push_cast at this ⊢
      rw [this, inv_zpow, zpow_neg]
    rw [← abs3_lad] at this
    exact Rat.cast_injective (α := ℝ) (by push_cast; exact this)
  unfold hThree
  rw [abs3_mul, hm, t, mul_one, zpow_neg]
  have : (3 : ℚ) ^ k ≠ 0 := zpow_ne_zero _ (by norm_num)
  field_simp

theorem hThree_nonneg {r : ℚ} (h : 0 ≤ r) : 0 ≤ hThree r := mul_nonneg h (sq_nonneg _)

theorem hThree_le {r : ℚ} (h : 0 ≤ r) (k : abs3 r ≤ 1) : hThree r ≤ r := by
  unfold hThree
  have : abs3 r ^ 2 ≤ 1 := pow_le_one₀ (abs3_nonneg r) k
  nlinarith

/-! ### The Born weight, in rational numbers -/

theorem Q113_pos {v : Fin 3 → ℚ} (hv : v ≠ 0) : 0 < Q113.q v := by
  refine lt_of_le_of_ne ?_ (Q113.q_ne hv).symm
  rw [Q113_q]
  have := mul_self_nonneg (v 0); have := mul_self_nonneg (v 1); have := mul_self_nonneg (v 2)
  linarith

theorem Q113_nonneg (v : Fin 3 → ℚ) : 0 ≤ Q113.q v := by
  rw [Q113_q]
  have := mul_self_nonneg (v 0); have := mul_self_nonneg (v 1); have := mul_self_nonneg (v 2)
  linarith

abbrev L3 := Submodule ℚᵐᵒᵖ (Fin 3 → ℚ)

/-- **the Born weight** `p(⟨v⟩, P) = q(v_P)/q(v)` -/
noncomputable def bornQ (x : Point L3) (P : L3) : ℚ := Q113.ratio x P

theorem bornQ_eq {v : Fin 3 → ℚ} (hv : v ≠ 0) {P : L3} {u : Fin 3 → ℚ} (h : Q113.IsProj P v u) :
    bornQ (line ℚ v hv) P = Q113.q u / Q113.q v := ratio_val hv h

/-- **`p' = h ∘ p`** -/
noncomputable def lawQ (x : Point L3) (P : L3) : ℚ := hThree (bornQ x P)

theorem bornQ_transition : Q113.ortho.IsTransition fun x P => ((bornQ x P : ℚ) : ℝ) :=
  ratio_transition (Rat.castHom ℝ) fun v hv => show (0 : ℝ) < ((Q113.q v : ℚ) : ℝ) by exact_mod_cast Q113_pos hv

/-- `|p(x, P)|₃ ≤ 1`, since `|q|₃` is a gauge -/
theorem abs3_born (x : Point L3) (P : L3) : abs3 (bornQ x P) ≤ 1 := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu⟩ := exists_isProj (H := Q113) P v
  have G := Q113_gauge one_pos
  have h := G.max u (v - u) (hu.2 u hu.1)
  rw [add_sub_cancel] at h
  simp only [Real.rpow_one] at h
  have : ((abs3 (bornQ (line ℚ v hv) P) : ℚ) : ℝ) ≤ 1 := by
    have q0 := lad_pos 3 (Q113.q_ne hv)
    have e : bornQ (line ℚ v hv) P * Q113.q v = Q113.q u := by
      rw [bornQ_eq hv hu, div_mul_cancel₀ _ (Q113.q_ne hv)]
    rw [abs3_lad]
    have := (le_max_left _ _).trans h.ge
    rw [← e, lad_mul] at this
    by_contra k
    push Not at k
    nlinarith
  exact_mod_cast this

theorem bornQ_nonneg (x : Point L3) (P : L3) : 0 ≤ bornQ x P := by exact_mod_cast bornQ_transition.nonneg x P
theorem bornQ_le_one (x : Point L3) (P : L3) : bornQ x P ≤ 1 := by exact_mod_cast bornQ_transition.le_one x P

theorem lawQ_le (x : Point L3) (P : L3) : lawQ x P ≤ bornQ x P := hThree_le (bornQ_nonneg x P) (abs3_born x P)

/-- **(i)**: `p' ≤ p`, the values are in `[0, 1]`, and (T1) and (T3) hold.  So `p'` is a strict grade. -/
theorem lawQ_grade : Q113.ortho.IsGrade fun x P => ((lawQ x P : ℚ) : ℝ) where
  nonneg x P := by exact_mod_cast hThree_nonneg (bornQ_nonneg x P)
  le_one x P := by exact_mod_cast (lawQ_le x P).trans (bornQ_le_one x P)
  zero_iff x P := by
    rw [← bornQ_transition.zero_iff]
    unfold lawQ
    rw [Rat.cast_eq_zero, Rat.cast_eq_zero, hThree_zero_iff]
  chain x P Q hQ hx y hy := by
    have h := bornQ_transition.chain x P Q hQ hx y hy
    have h' : bornQ x Q = bornQ x P * bornQ y Q := by exact_mod_cast h
    show ((lawQ x Q : ℚ) : ℝ) = (lawQ x P : ℚ) * (lawQ y Q : ℚ)
    unfold lawQ
    rw [h', hThree_mul, Rat.cast_mul]

theorem lawQ_one_iff (x : Point L3) (P : L3) : lawQ x P = 1 ↔ x.1 ≤ P := by
  rw [← bornQ_transition.one_iff]
  constructor
  · intro h
    have := lawQ_le x P
    rw [h] at this
    exact_mod_cast le_antisymm (bornQ_le_one x P) this
  · intro h
    have h : bornQ x P = 1 := by exact_mod_cast h
    unfold lawQ; rw [h, hThree_one]

/-! ### The law of the whole -/

/-- **`F(a, b) = h(h(a) + h(b))`** -/
def lawF (a b : ℚ) : ℚ := hThree (hThree a + hThree b)

/-- the Born weight is additive -/
theorem bornQ_sup (x : Point L3) {P Q : L3} (h : P ≤ Q113.ortho.perp Q) : bornQ x (P ⊔ Q) = bornQ x P + bornQ x Q :=
  ratio_sup x h

/-- **(ii)**: `p'` has the law of the whole `F` -/
theorem lawQ_sup (x : Point L3) {P Q : L3} (h : P ≤ Q113.ortho.perp Q) : lawQ x (P ⊔ Q) = lawF (lawQ x P) (lawQ x Q) := by
  unfold lawQ lawF; rw [hThree_hh, hThree_hh, bornQ_sup x h]

/-- **(ii)**: `F` is symmetric, associative and homogeneous, with `F(a, 0) = a` -/
theorem lawF_props : (∀ a b, lawF a b = lawF b a) ∧ (∀ a b c, lawF (lawF a b) c = lawF a (lawF b c)) ∧ (∀ a, lawF a 0 = a) ∧
    ∀ r a b, lawF (r * a) (r * b) = r * lawF a b := by
  refine ⟨fun a b => ?_, fun a b c => ?_, fun a => ?_, fun r a b => ?_⟩
  · unfold lawF; rw [add_comm]
  · unfold lawF; rw [hThree_hh, hThree_hh, add_assoc]
  · unfold lawF; rw [hThree_zero, add_zero, hThree_hh]
  · unfold lawF; rw [hThree_mul, hThree_mul, ← mul_add, hThree_mul, hThree_hh]

/-! ### Values -/

theorem hThree_unit {n m : ℕ} (hn : ¬ 3 ∣ n) (hm : ¬ 3 ∣ m) : hThree ((n : ℚ) / m) = (n : ℚ) / m := by
  have a1 : ∀ {n : ℕ}, ¬ 3 ∣ n → abs3 (n : ℚ) = 1 := fun {n} hn => (padicNorm.nat_eq_one_iff (p := 3) n).2 hn
  have : abs3 ((n : ℚ) / m) = 1 := by
    unfold abs3 at a1 ⊢
    rw [padicNorm.div, a1 hn, a1 hm, div_one]
  unfold hThree; rw [this]; ring

/-- `h(3 n / m) = n / (3 m)` for `n`, `m` prime to `3` -/
theorem hThree_unit_three {n m : ℕ} (hn : ¬ 3 ∣ n) (hm : ¬ 3 ∣ m) : hThree (3 * ((n : ℚ) / m)) = (n : ℚ) / m / 3 := by
  have h3 : hThree 3 = 1 / 3 := by
    have := hThree_three 1 abs3_one
    rw [mul_one, mul_one, zpow_one, zpow_neg, zpow_one] at this
    rw [this]; norm_num
  rw [hThree_mul, hThree_unit hn hm, h3]; ring

theorem v1_ne : (![1, 0, 0] : Fin 3 → ℚ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
theorem v2_ne : (![0, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun k => one_ne_zero (congrFun k 1)
theorem v111_ne : (![1, 1, 1] : Fin 3 → ℚ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
theorem v110_ne : (![1, 1, 0] : Fin 3 → ℚ) ≠ 0 := fun k => one_ne_zero (congrFun k 0)

/-- the Born weight between two lines -/
theorem bornQ_line {v w : Fin 3 → ℚ} (hv : v ≠ 0) (hw : w ≠ 0) :
    bornQ (line ℚ v hv) (line ℚ w hw).1 = (Q113.form w v) ^ 2 / (Q113.q v * Q113.q w) := ratio_line hv hw

/-- **(iii)**: for `x = ⟨(1, 1, 1)⟩` the values are `1/5, 1/5, 1/15` at the coordinate lines, `2/5` at the lines
    1 and 2 together, and `4/5` at the lines 1 and 3 together. -/
theorem law_values : let x := line ℚ _ v111_ne
    lawQ x (line ℚ _ v1_ne).1 = 1 / 5 ∧ lawQ x (line ℚ _ v2_ne).1 = 1 / 5 ∧ lawQ x (line ℚ _ v3_ne).1 = 1 / 15 ∧
    lawQ x ((line ℚ _ v1_ne).1 ⊔ (line ℚ _ v2_ne).1) = 2 / 5 ∧
    lawQ x ((line ℚ _ v1_ne).1 ⊔ (line ℚ _ v3_ne).1) = 4 / 5 := by
  intro x
  have b1 : bornQ x (line ℚ _ v1_ne).1 = 1 / 5 := by rw [bornQ_line, Q113_form, Q113_q, Q113_q]; simp; norm_num
  have b2 : bornQ x (line ℚ _ v2_ne).1 = 1 / 5 := by rw [bornQ_line, Q113_form, Q113_q, Q113_q]; simp; norm_num
  have b3 : bornQ x (line ℚ _ v3_ne).1 = 3 / 5 := by rw [bornQ_line, Q113_form, Q113_q, Q113_q]; simp; norm_num
  have o12 := line_orth (H := Q113) v1_ne v2_ne (by rw [Q113_form]; simp)
  have o13 := line_orth (H := Q113) v1_ne v3_ne (by rw [Q113_form]; simp)
  have u15 := hThree_unit (n := 1) (m := 5) (by norm_num) (by norm_num)
  have u25 := hThree_unit (n := 2) (m := 5) (by norm_num) (by norm_num)
  have u45 := hThree_unit (n := 4) (m := 5) (by norm_num) (by norm_num)
  have u35 := hThree_unit_three (n := 1) (m := 5) (by norm_num) (by norm_num)
  push_cast at u15 u25 u45 u35
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold lawQ
  · rw [b1, u15]
  · rw [b2, u15]
  · rw [b3, show (3 / 5 : ℚ) = 3 * (1 / 5) by norm_num, u35]; norm_num
  · rw [bornQ_sup x o12, b1, b2, show (1 / 5 + 1 / 5 : ℚ) = 2 / 5 by norm_num, u25]
  · rw [bornQ_sup x o13, b1, b3, show (1 / 5 + 3 / 5 : ℚ) = 4 / 5 by norm_num, u45]

/-- **(iii)**: `F(1/5, 1/5) = 2/5` and `F(1/5, 1/15) = 4/5`, so `F` is not monotone, not a power sum and not
    the maximum on the values that occur. -/
theorem lawF_values : lawF (1 / 5) (1 / 5) = 2 / 5 ∧ lawF (1 / 5) (1 / 15) = 4 / 5 := by
  obtain ⟨h1, h2, h3, h12, h13⟩ := law_values
  have o12 := line_orth (H := Q113) v1_ne v2_ne (by rw [Q113_form]; simp)
  have o13 := line_orth (H := Q113) v1_ne v3_ne (by rw [Q113_form]; simp)
  constructor
  · rw [lawQ_sup _ o12, h1, h2] at h12; exact h12
  · rw [lawQ_sup _ o13, h1, h3] at h13; exact h13

theorem lawF_not_power : (¬ ∃ s : ℝ, 0 < s ∧ ((lawF (1 / 5) (1 / 5) : ℚ) : ℝ) ^ s = ((1 / 5 : ℚ) : ℝ) ^ s + ((1 / 5 : ℚ) : ℝ) ^ s ∧
      ((lawF (1 / 5) (1 / 15) : ℚ) : ℝ) ^ s = ((1 / 5 : ℚ) : ℝ) ^ s + ((1 / 15 : ℚ) : ℝ) ^ s) ∧
    lawF (1 / 5) (1 / 5) ≠ max (1 / 5) (1 / 5) := by
  rw [lawF_values.1, lawF_values.2]
  refine ⟨?_, by norm_num⟩
  rintro ⟨s, s0, h1, h2⟩
  push_cast at h1 h2
  -- `2^s = 2`
  have e : (2 / 5 : ℝ) ^ s = 2 ^ s * (1 / 5) ^ s := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have p5 : 0 < (1 / 5 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
  rw [e] at h1
  have t : (2 : ℝ) ^ s = 2 := by
    have : ((2 : ℝ) ^ s - 2) * (1 / 5) ^ s = 0 := by linear_combination h1
    rcases mul_eq_zero.1 this with k | k
    · linarith
    · exact absurd k p5.ne'
  have s1 : s = 1 := by
    have h : (2 : ℝ) ^ s = 2 ^ (1 : ℝ) := by rw [t, Real.rpow_one]
    exact (Real.rpow_right_inj (by norm_num) (by norm_num)).1 h
  rw [s1] at h2
  norm_num at h2

/-- **(iv)**: no power of `p'` is a transition probability -/
theorem law_not_transition : ¬ ∃ s : ℝ, 0 < s ∧ Q113.ortho.IsTransition fun x P => ((lawQ x P : ℚ) : ℝ) ^ s := by
  rintro ⟨s, s0, T⟩
  -- the exponent is one
  have o12 := line_orth (H := Q113) v1_ne v2_ne (by rw [Q113_form]; simp)
  have b1 : bornQ (line ℚ _ v110_ne) (line ℚ _ v1_ne).1 = 1 / 2 := by
    rw [bornQ_line, Q113_form, Q113_q, Q113_q]; simp; norm_num
  have u12 := hThree_unit (n := 1) (m := 2) (by norm_num) (by norm_num)
  push_cast at u12
  have sum : ∀ x P, bornQ x P + bornQ x (Q113.ortho.perp P) = 1 := fun x P => by exact_mod_cast bornQ_transition.add x P
  have h1 := T.add (line ℚ _ v110_ne) (line ℚ _ v1_ne).1
  have b1' : bornQ (line ℚ _ v110_ne) (Q113.ortho.perp (line ℚ _ v1_ne).1) = 1 / 2 := by
    have := sum (line ℚ _ v110_ne) (line ℚ _ v1_ne).1; rw [b1] at this; linarith
  simp only [lawQ, b1, b1', u12] at h1
  push_cast at h1
  have t : (1 / 2 : ℝ) ^ s = (1 / 2) ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
  have s1 : s = 1 := (Real.rpow_right_inj (by norm_num) (by norm_num)).1 t
  -- and then the sum fails
  have h2 := T.add (line ℚ _ v111_ne) (line ℚ _ v3_ne).1
  have b3 : bornQ (line ℚ _ v111_ne) (line ℚ _ v3_ne).1 = 3 / 5 := by
    rw [bornQ_line, Q113_form, Q113_q, Q113_q]; simp; norm_num
  have b3' : bornQ (line ℚ _ v111_ne) (Q113.ortho.perp (line ℚ _ v3_ne).1) = 2 / 5 := by
    have := sum (line ℚ _ v111_ne) (line ℚ _ v3_ne).1; rw [b3] at this; linarith
  have u25 := hThree_unit (n := 2) (m := 5) (by norm_num) (by norm_num)
  have u35 := hThree_unit_three (n := 1) (m := 5) (by norm_num) (by norm_num)
  push_cast at u25 u35
  simp only [lawQ, b3, b3', u25] at h2
  rw [show (3 / 5 : ℚ) = 3 * (1 / 5) by norm_num, u35, s1, Real.rpow_one, Real.rpow_one] at h2
  norm_num at h2

/-- **(iv)**: `p'` is not a transition possibility -/
theorem law_not_possibility : ¬ Q113.ortho.IsPossibility fun x P => ((lawQ x P : ℚ) : ℝ) := by
  intro T
  have h2 := T.max (line ℚ _ v111_ne) (line ℚ _ v3_ne).1
  have sum : ∀ x P, bornQ x P + bornQ x (Q113.ortho.perp P) = 1 := fun x P => by exact_mod_cast bornQ_transition.add x P
  have b3 : bornQ (line ℚ _ v111_ne) (line ℚ _ v3_ne).1 = 3 / 5 := by
    rw [bornQ_line, Q113_form, Q113_q, Q113_q]; simp; norm_num
  have b3' : bornQ (line ℚ _ v111_ne) (Q113.ortho.perp (line ℚ _ v3_ne).1) = 2 / 5 := by
    have := sum (line ℚ _ v111_ne) (line ℚ _ v3_ne).1; rw [b3] at this; linarith
  have u25 := hThree_unit (n := 2) (m := 5) (by norm_num) (by norm_num)
  have u35 := hThree_unit_three (n := 1) (m := 5) (by norm_num) (by norm_num)
  push_cast at u25 u35
  simp only [lawQ, b3, b3', u25] at h2
  rw [show (3 / 5 : ℚ) = 3 * (1 / 5) by norm_num, u35] at h2
  norm_num at h2

/-- **(v)**: a weight of `p'` is `q(v) |q(v)|₃²`, with the scale `c(a) = a² |a|₃⁴` -/
theorem law_weight : Q113.IsWeight (fun v => (Q113.q v : ℝ) * lad 3 (Q113.q v) ^ 2) (fun a => (a : ℝ) ^ 2 * lad 3 a ^ 4) ∧
    Q113.Reads (fun v => (Q113.q v : ℝ) * lad 3 (Q113.q v) ^ 2) fun x P => ((lawQ x P : ℚ) : ℝ) := by
  have e : ∀ r : ℚ, (r : ℝ) * lad 3 r ^ 2 = ((hThree r : ℚ) : ℝ) := fun r => by
    unfold hThree; push_cast; rw [abs3_lad]
  refine ⟨⟨fun v => mul_nonneg (by exact_mod_cast Q113_nonneg v) (sq_nonneg _), fun v => ?_, fun a => ?_, fun v a => ?_⟩, ?_⟩
  · show (Q113.q v : ℝ) * lad 3 (Q113.q v) ^ 2 = 0 ↔ _
    rw [e, Rat.cast_eq_zero, hThree_zero_iff]
    exact ⟨Q113.aniso v, fun h => by rw [h]; exact Q113.zero_right 0⟩
  · have := lad_nonneg 3 a; positivity
  · show (Q113.q (v <• a) : ℝ) * lad 3 (Q113.q (v <• a)) ^ 2 = _
    rw [Q113.q_smul, star_trivial, lad_mul, lad_mul]; push_cast; ring
  · intro v hv P u hu
    show ((lawQ (line ℚ v hv) P : ℚ) : ℝ) = (Q113.q u : ℝ) * lad 3 (Q113.q u) ^ 2 / ((Q113.q v : ℝ) * lad 3 (Q113.q v) ^ 2)
    rw [e, e]
    have q0 := Q113.q_ne hv
    have h : lawQ (line ℚ v hv) P * hThree (Q113.q v) = hThree (Q113.q u) := by
      unfold lawQ; rw [← hThree_mul, bornQ_eq hv hu, div_mul_cancel₀ _ q0]
    rw [eq_div_iff (by exact_mod_cast hThree_zero_iff.not.2 q0)]
    exact_mod_cast h

/-- **(v)**: `p' = p Π²`, where `Π` is the transition possibility of the gauge `|q|₃` -/
theorem law_product {p : Point L3 → L3 → ℝ} (h : Q113.Reads (fun v => lad 3 (Q113.q v)) p) (x : Point L3) (P : L3) :
    ((lawQ x P : ℚ) : ℝ) = bornQ x P * p x P ^ 2 := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu⟩ := exists_isProj (H := Q113) P v
  have q0 := Q113.q_ne hv
  have e : lad 3 (bornQ (line ℚ v hv) P) = p (line ℚ v hv) P := by
    rw [h v hv P u hu, eq_div_iff (lad_pos 3 q0).ne', ← lad_mul, bornQ_eq hv hu, div_mul_cancel₀ _ q0]
  unfold lawQ hThree
  push_cast; rw [abs3_lad, e]

end Herm

end ChainLaw
