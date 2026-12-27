import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Geometry.Proofs.States.Algebra
import Geometry.Proofs.States.Bodies

/-!
# A pillow: without the symmetry the purity can fail

The cone consists of the `(a, t)` with three numbers `a i ≥ 0` and `|t|³ ≤ a 0 * a 1 * a 2`, and the weight is `a 0 + a 1 + a 2`.
The convex body is a triangle that is thickened to a pillow.  Its pure states are the corners and the points of the two curved
sides, and all of them have tests.  But the no to a corner takes the point in the middle of a side to a mixture of the two
other corners.
-/

set_option autoImplicit false

noncomputable section

open scoped Topology

namespace ChainLaw.Pillow

abbrev V : Type := (Fin 3 → ℝ) × ℝ

/-- the cone -/
def C : Set V := {v | (∀ i, 0 ≤ v.1 i) ∧ |v.2| ^ 3 ≤ v.1 0 * v.1 1 * v.1 2}

/-! ### The inequality of the means for three numbers -/

theorem mean {x y z s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hs : 0 ≤ s) (h : s ^ 3 ≤ x * y * z) : 3 * s ≤ x + y + z := by
  by_contra k
  have k' := pow_lt_pow_left₀ (not_le.1 k) (by positivity) (show 3 ≠ 0 by norm_num)
  nlinarith [mul_nonneg hx (sq_nonneg (y - z)), mul_nonneg hy (sq_nonneg (z - x)), mul_nonneg hz (sq_nonneg (x - y)),
    mul_nonneg hx (sq_nonneg (x - y)), mul_nonneg hx (sq_nonneg (x - z)), mul_nonneg hy (sq_nonneg (y - x)),
    mul_nonneg hy (sq_nonneg (y - z)), mul_nonneg hz (sq_nonneg (z - x)), mul_nonneg hz (sq_nonneg (z - y))]

theorem mean_eq {x y z s : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : s ^ 3 ≤ x * y * z) (e : x + y + z = 3 * s) :
    x = s ∧ y = s ∧ z = s := by
  have id' : (x + y + z) ^ 3 - 27 * (x * y * z) = (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) / 2 +
      3 * (x * (y - z) ^ 2 + y * (z - x) ^ 2 + z * (x - y) ^ 2) := by ring
  have h1 : (x + y + z) ^ 3 ≤ 27 * (x * y * z) := by rw [e]; nlinarith
  have p1 := mul_nonneg hx (sq_nonneg (y - z))
  have p2 := mul_nonneg hy (sq_nonneg (z - x))
  have p3 := mul_nonneg hz (sq_nonneg (x - y))
  rcases (add_nonneg (add_nonneg hx hy) hz).eq_or_lt with k | k
  · refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have q : (x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2 ≤ 0 := by
      by_contra k'
      have := mul_pos k (not_le.1 k')
      linarith
    have a : x - y = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)])
    have b : y - z = 0 := pow_eq_zero_iff (two_ne_zero) |>.1 (by nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)])
    refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- the cube root of a product is superadditive -/
theorem super {a b c x y z p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (h1 : p ^ 3 ≤ a * b * c) (h2 : q ^ 3 ≤ x * y * z) : (p + q) ^ 3 ≤ (a + x) * (b + y) * (c + z) := by
  have abc : 0 ≤ a * b * c := by positivity
  have xyz : 0 ≤ x * y * z := by positivity
  have m1 := mean (x := a * b * z) (y := a * y * c) (z := x * b * c) (s := p ^ 2 * q) (by positivity) (by positivity) (by positivity)
    (by positivity) (by
      have := mul_le_mul (mul_le_mul h1 h1 (by positivity) abc) h2 (by positivity) (by positivity)
      calc (p ^ 2 * q) ^ 3 = p ^ 3 * p ^ 3 * q ^ 3 := by ring
        _ ≤ a * b * c * (a * b * c) * (x * y * z) := this
        _ = _ := by ring)
  have m2 := mean (x := a * y * z) (y := x * b * z) (z := x * y * c) (s := p * q ^ 2) (by positivity) (by positivity) (by positivity)
    (by positivity) (by
      have := mul_le_mul h1 (mul_le_mul h2 h2 (by positivity) xyz) (by positivity) abc
      calc (p * q ^ 2) ^ 3 = p ^ 3 * (q ^ 3 * q ^ 3) := by ring
        _ ≤ a * b * c * (x * y * z * (x * y * z)) := this
        _ = _ := by ring)
  nlinarith

/-! ### The cone and its weight -/

/-- the weight -/
def u : V →ₗ[ℝ] ℝ where
  toFun v := v.1 0 + v.1 1 + v.1 2
  map_add' v w := by simp only [Prod.fst_add, Pi.add_apply]; ring
  map_smul' r v := by simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem u_apply (v : V) : u v = v.1 0 + v.1 1 + v.1 2 := rfl

theorem eq_of {v w : V} (h0 : v.1 0 = w.1 0) (h1 : v.1 1 = w.1 1) (h2 : v.1 2 = w.1 2) (h3 : v.2 = w.2) : v = w :=
  Prod.ext (funext fun i => by fin_cases i <;> assumption) h3

theorem mem {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : |t| ^ 3 ≤ a * b * c) : ((![a, b, c], t) : V) ∈ C :=
  ⟨fun i => by fin_cases i <;> assumption, h⟩

/-- a corner -/
def corner (i : Fin 3) : V := (fun j => if j = i then 1 else 0, 0)

theorem corner_mem (i : Fin 3) : corner i ∈ C := by
  refine ⟨fun j => ?_, ?_⟩
  · show 0 ≤ if j = i then (1 : ℝ) else 0
    split_ifs <;> norm_num
  · fin_cases i <;> simp [corner]

theorem corner_u (i : Fin 3) : u (corner i) = 1 := by fin_cases i <;> simp [u_apply, corner]

/-- a linear form, by its values -/
theorem form (g : V →ₗ[ℝ] ℝ) (v : V) :
    g v = v.1 0 * g (corner 0) + v.1 1 * g (corner 1) + v.1 2 * g (corner 2) + v.2 * g (0, 1) := by
  have : v = v.1 0 • corner 0 + v.1 1 • corner 1 + v.1 2 • corner 2 + v.2 • ((0, 1) : V) :=
    eq_of (by simp [corner]) (by simp [corner]) (by simp [corner]) (by simp [corner])
  conv_lhs => rw [this]
  simp only [map_add, map_smul, smul_eq_mul]

/-- **the pillow, as a cone with a weight** -/
def body : WeightedCone V where
  cone := C
  closed := by
    have h0 : IsClosed {v : V | ∀ i, 0 ≤ v.1 i} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le continuous_const ((continuous_apply i).comp continuous_fst)
    exact h0.inter (isClosed_le ((continuous_abs.comp continuous_snd).pow 3) (by fun_prop))
  zero_mem := ⟨fun i => le_rfl, by simp⟩
  add_mem v hv w hw := by
    refine ⟨fun i => add_nonneg (hv.1 i) (hw.1 i), ?_⟩
    have h1 := super (hv.1 0) (hv.1 1) (hv.1 2) (hw.1 0) (hw.1 1) (hw.1 2) (abs_nonneg _) (abs_nonneg _) hv.2 hw.2
    exact (pow_le_pow_left₀ (abs_nonneg _) (abs_add_le v.2 w.2) 3).trans h1
  smul_mem r hr v hv := by
    refine ⟨fun i => mul_nonneg hr (hv.1 i), ?_⟩
    show |r * v.2| ^ 3 ≤ r * v.1 0 * (r * v.1 1) * (r * v.1 2)
    rw [abs_mul, abs_of_nonneg hr, mul_pow]
    calc r ^ 3 * |v.2| ^ 3 ≤ r ^ 3 * (v.1 0 * v.1 1 * v.1 2) := mul_le_mul_of_nonneg_left hv.2 (by positivity)
      _ = _ := by ring
  span := by
    refine top_le_iff.1 fun v _ => ?_
    have c : ∀ i, corner i ∈ Submodule.span ℝ C := fun i => Submodule.subset_span (corner_mem i)
    have m : ((![1, 1, 1], 1) : V) ∈ Submodule.span ℝ C := Submodule.subset_span (mem zero_le_one zero_le_one zero_le_one (by norm_num))
    have e : v = (v.1 0 - v.2) • corner 0 + (v.1 1 - v.2) • corner 1 + (v.1 2 - v.2) • corner 2 + v.2 • ((![1, 1, 1], 1) : V) :=
      eq_of (by simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, corner, smul_eq_mul]; simp)
        (by simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, corner, smul_eq_mul]; simp)
        (by simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, corner, smul_eq_mul]; simp) (by simp [corner])
    rw [e]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (c 0)) (Submodule.smul_mem _ _ (c 1)))
      (Submodule.smul_mem _ _ (c 2))) (Submodule.smul_mem _ _ m)
  u := u
  pos v hv h0 := by
    have p0 := hv.1 0; have p1 := hv.1 1; have p2 := hv.1 2
    refine lt_of_le_of_ne (by rw [u_apply]; linarith) fun k => h0 ?_
    rw [u_apply] at k
    have z0 : v.1 0 = 0 := by linarith
    have z1 : v.1 1 = 0 := by linarith
    have z2 : v.1 2 = 0 := by linarith
    have := hv.2
    rw [z0, zero_mul, zero_mul] at this
    have z3 : v.2 = 0 := abs_eq_zero.1 (pow_eq_zero_iff (three_ne_zero) |>.1 (le_antisymm this (by positivity)))
    exact eq_of z0 z1 z2 z3

/-! ### Tests in terms of vectors -/

/-- a test for the state `x`, and what its no leaves -/
structure IsTest (x : V) (f : V →ₗ[ℝ] ℝ) (N : V →ₗ[ℝ] V) : Prop where
  effect : ∀ v ∈ C, 0 ≤ f v ∧ f v ≤ u v
  sure : f x = 1
  least : ∀ g : V →ₗ[ℝ] ℝ, (∀ v ∈ C, 0 ≤ g v ∧ g v ≤ u v) → g x = 1 → ∀ v ∈ C, f v ≤ g v
  maps : ∀ v ∈ C, N v ∈ C
  weight : ∀ v ∈ C, u (N v) = u v - f v
  alone : ∀ v ∈ C, u v = 1 → f v = 0 → N v = v

/-- a number that is at most every positive number is not positive -/
theorem nonpos_of {G H : ℝ} (h : ∀ d : ℝ, 0 < d → G ≤ d * H) : G ≤ 0 := by
  by_contra k
  have k := not_le.1 k
  have h1 := h 1 one_pos
  have hH : 0 < H := by linarith
  have := h (G / (2 * H)) (by positivity)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  nlinarith

/-- the coordinate of a corner, as a form -/
def coord (i : Fin 3) : V →ₗ[ℝ] ℝ where
  toFun v := v.1 i
  map_add' v w := rfl
  map_smul' r v := rfl

/-- what the no to a corner leaves -/
def cut (i : Fin 3) : V →ₗ[ℝ] V where
  toFun v := (Function.update v.1 i 0, 0)
  map_add' v w := by
    refine Prod.ext (funext fun j => ?_) (by simp)
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  map_smul' r v := by
    refine Prod.ext (funext fun j => ?_) (by simp)
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]

theorem corner_test (i : Fin 3) : IsTest (corner i) (coord i) (cut i) where
  effect v hv := by
    have p0 := hv.1 0; have p1 := hv.1 1; have p2 := hv.1 2
    refine ⟨hv.1 i, ?_⟩
    rw [u_apply]
    fin_cases i <;> simp [coord] <;> linarith
  sure := by simp [coord, corner]
  least g hg h1 v hv := by
    -- the form does not see the coordinate `t`
    have key : ∀ d : ℝ, 0 < d → |g (0, 1)| ≤ d * (2 + |g (corner 0)| + |g (corner 1)| + |g (corner 2)|) := by
      intro d hd
      let w : ℝ → V := fun s => (fun j => if j = i then 1 else d ^ 3, s * d ^ 2)
      have hw : ∀ s : ℝ, |s| = 1 → w s ∈ C := fun s hs => by
        refine ⟨fun j => ?_, ?_⟩
        · show 0 ≤ if j = i then (1 : ℝ) else d ^ 3
          split_ifs <;> positivity
        · show |s * d ^ 2| ^ 3 ≤ _
          rw [abs_mul, hs, one_mul, abs_of_nonneg (by positivity)]
          fin_cases i <;> simp [w] <;> nlinarith [pow_pos hd 6]
      have bound : ∀ s : ℝ, |s| = 1 → s * g (0, 1) ≤ d * (2 + |g (corner 0)| + |g (corner 1)| + |g (corner 2)|) := fun s hs => by
        have h2 := (hg _ (hw s hs)).2
        rw [form g, u_apply] at h2
        have a0 := neg_abs_le (g (corner 0)); have a1 := neg_abs_le (g (corner 1)); have a2 := neg_abs_le (g (corner 2))
        have d3 : 0 < d ^ 3 := by positivity
        have n0 := abs_nonneg (g (corner 0)); have n1 := abs_nonneg (g (corner 1)); have n2 := abs_nonneg (g (corner 2))
        have b0 := mul_le_mul_of_nonneg_left a0 d3.le; have b1 := mul_le_mul_of_nonneg_left a1 d3.le; have b2 := mul_le_mul_of_nonneg_left a2 d3.le
        have m0 := mul_nonneg d3.le n0; have m1 := mul_nonneg d3.le n1; have m2 := mul_nonneg d3.le n2
        have : d ^ 2 * (s * g (0, 1)) ≤ d ^ 2 * (d * (2 + |g (corner 0)| + |g (corner 1)| + |g (corner 2)|)) := by
          fin_cases i <;> simp [w] at h1 h2 <;> rw [h1] at h2 <;> nlinarith
        exact le_of_mul_le_mul_left this (by positivity)
      rcases le_total 0 (g (0, 1)) with k | k
      · rw [abs_of_nonneg k]; have := bound 1 (by simp); linarith
      · rw [abs_of_nonpos k]; have := bound (-1) (by simp); linarith
    have g3 : g (0, 1) = 0 := abs_eq_zero.1 (le_antisymm (nonpos_of key) (abs_nonneg _))
    have c0 := (hg _ (corner_mem 0)).1; have c1 := (hg _ (corner_mem 1)).1; have c2 := (hg _ (corner_mem 2)).1
    have m0 := mul_nonneg (hv.1 0) c0; have m1 := mul_nonneg (hv.1 1) c1; have m2 := mul_nonneg (hv.1 2) c2
    rw [form g v, g3]
    fin_cases i <;> simp [coord] at h1 ⊢ <;> rw [h1] <;> linarith
  maps v hv := by
    refine ⟨fun j => ?_, ?_⟩
    · show 0 ≤ Function.update v.1 i 0 j
      by_cases h : j = i
      · subst h; simp
      · rw [Function.update_of_ne h]; exact hv.1 j
    · fin_cases i <;> simp [cut]
  weight v hv := by fin_cases i <;> simp [cut, u_apply, coord] <;> ring
  alone v hv _ h := by
    have h' : v.1 i = 0 := h
    have z : v.2 = 0 := by
      have := hv.2
      have p : v.1 0 * v.1 1 * v.1 2 = 0 := by fin_cases i <;> simp_all
      rw [p] at this
      exact abs_eq_zero.1 (pow_eq_zero_iff (three_ne_zero) |>.1 (le_antisymm this (by positivity)))
    refine Prod.ext (funext fun j => ?_) z.symm
    show Function.update v.1 i 0 j = v.1 j
    by_cases k : j = i
    · subst k; rw [Function.update_self, h']
    · rw [Function.update_of_ne k]

/-! ### The points of the curved sides -/

/-- if `A d + B (3 d² + d³) ≥ 0` for all small `d`, then `A = 0` -/
theorem flat {A B : ℝ} (h : ∀ d : ℝ, -1 < d → 0 ≤ A * d + B * (3 * d ^ 2 + d ^ 3)) : A = 0 := by
  have hd : HasDerivAt (fun d : ℝ => A * d + B * (3 * d ^ 2 + d ^ 3)) A 0 := by
    have h1 : HasDerivAt (fun d : ℝ => A * d + B * (3 * d ^ 2 + d ^ 3))
        (A * 1 + B * (3 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) + (3 : ℕ) * (0 : ℝ) ^ (3 - 1))) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul A).add ((((hasDerivAt_pow 2 (0 : ℝ)).const_mul 3).add (hasDerivAt_pow 3 (0 : ℝ))).const_mul B)
    convert h1 using 1
    norm_num
  refine IsLocalMin.hasDerivAt_eq_zero ?_ hd
  filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with d hd
  simpa using h d hd

variable {a b c t : ℝ}

/-- the number `k` for which the test vanishes at one state only -/
theorem exists_k (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ∃ k, 0 < k ∧ k < a ∧ k < b ∧ k < c ∧ (a - k) * (b - k) * (c - k) = k ^ 3 := by
  let f : ℝ → ℝ := fun k => (a - k) * (b - k) * (c - k) - k ^ 3
  have cf : ContinuousOn f (Set.Icc 0 (min a (min b c))) := by fun_prop
  have m0 : 0 < min a (min b c) := lt_min ha (lt_min hb hc)
  have f0 : 0 < f 0 := by
    have := mul_pos (mul_pos ha hb) hc
    show 0 < (a - 0) * (b - 0) * (c - 0) - 0 ^ 3
    rw [sub_zero, sub_zero, sub_zero]; norm_num; exact this
  have f1 : f (min a (min b c)) < 0 := by
    have z : (a - min a (min b c)) * (b - min a (min b c)) * (c - min a (min b c)) = 0 := by
      rcases min_choice a (min b c) with h | h
      · rw [h]; ring
      · rcases min_choice b c with h' | h'
        · rw [h, h']; ring
        · rw [h, h']; ring
    show _ - _ < 0
    rw [z]
    have := pow_pos m0 3
    linarith
  obtain ⟨k, ⟨k0, k1⟩, hk⟩ := intermediate_value_Ioo' m0.le cf ⟨f1, f0⟩
  have h1 := lt_min_iff.1 k1
  have h2 := lt_min_iff.1 h1.2
  exact ⟨k, k0, h1.1, h2.1, h2.2, sub_eq_zero.1 hk⟩

/-- the form that vanishes at `(a, b, c, t)` -/
def side (a b c t : ℝ) : V →ₗ[ℝ] ℝ where
  toFun v := v.1 0 / a + v.1 1 / b + v.1 2 / c - 3 * v.2 / t
  map_add' v w := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' r v := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem side_apply (v : V) : side a b c t v = v.1 0 / a + v.1 1 / b + v.1 2 / c - 3 * v.2 / t := rfl

theorem cube_div (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : |t| ^ 3 = a * b * c) {v : V} (hv : v ∈ C) :
    (|v.2| / |t|) ^ 3 ≤ v.1 0 / a * (v.1 1 / b) * (v.1 2 / c) := by
  have e : v.1 0 / a * (v.1 1 / b) * (v.1 2 / c) = v.1 0 * v.1 1 * v.1 2 / (a * b * c) := by field_simp
  rw [div_pow, ht, e]
  exact div_le_div_of_nonneg_right hv.2 (by positivity)

theorem side_nonneg (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : |t| ^ 3 = a * b * c) {v : V} (hv : v ∈ C) : 0 ≤ side a b c t v := by
  have h := mean (div_nonneg (hv.1 0) ha.le) (div_nonneg (hv.1 1) hb.le) (div_nonneg (hv.1 2) hc.le) (by positivity) (cube_div ha hb hc ht hv)
  have h2 : v.2 / t ≤ |v.2| / |t| := by rw [← abs_div]; exact le_abs_self _
  rw [side_apply, mul_div_assoc]
  linarith

/-- **the test for a point of a curved side** -/
theorem side_test (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (sum : a + b + c = 1) (ht : |t| ^ 3 = a * b * c) :
    ∃ f N, IsTest ((![a, b, c], t) : V) f N := by
  obtain ⟨k, k0, ka, kb, kc, hk⟩ := exists_k ha hb hc
  have a' : 0 < a - k := sub_pos.2 ka
  have b' : 0 < b - k := sub_pos.2 kb
  have c' : 0 < c - k := sub_pos.2 kc
  have abc : 0 < a * b * c := by positivity
  have t0 : t ≠ 0 := fun h => by
    have : (0 : ℝ) = a * b * c := by rw [← ht, h]; simp
    linarith
  have t1 : 0 < |t| := abs_pos.2 t0
  -- the opposite state
  let S := a / (a - k) + b / (b - k) + c / (c - k)
  have S0 : 0 < S := by positivity
  let κ := S⁻¹
  have κ0 : 0 < κ := inv_pos.2 S0
  let y : V := (![κ * a / (a - k), κ * b / (b - k), κ * c / (c - k)], -(κ * t / k))
  have hy : y ∈ C := by
    refine mem (by positivity) (by positivity) (by positivity) (le_of_eq ?_)
    rw [abs_neg, abs_div, abs_mul, abs_of_pos κ0, abs_of_pos k0, div_pow, mul_pow, ht, ← hk]
    field_simp
  have uy : u y = 1 := by
    show κ * a / (a - k) + κ * b / (b - k) + κ * c / (c - k) = 1
    have : κ * a / (a - k) + κ * b / (b - k) + κ * c / (c - k) = κ * S := by simp only [S]; ring
    rw [this]; exact inv_mul_cancel₀ S0.ne'
  let n := side a b c t
  have ny : k * n y = 1 := by
    have h1 : κ * a / (a - k) + κ * b / (b - k) + κ * c / (c - k) = 1 := uy
    have e : k * n y = κ * a / (a - k) + κ * b / (b - k) + κ * c / (c - k) := by
      show k * (κ * a / (a - k) / a + κ * b / (b - k) / b + κ * c / (c - k) / c - 3 * -(κ * t / k) / t) = _
      field_simp
      ring
    rw [e, h1]
  -- the values of the test, in terms of three numbers that are not negative
  have val : ∀ v : V, u v - k * n v = (a - k) / a * v.1 0 + (b - k) / b * v.1 1 + (c - k) / c * v.1 2 + 3 * (k * (v.2 / t)) := fun v => by
    show v.1 0 + v.1 1 + v.1 2 - k * (v.1 0 / a + v.1 1 / b + v.1 2 / c - 3 * v.2 / t) = _
    field_simp
    ring
  have cube : ∀ v ∈ C, (k * (|v.2| / |t|)) ^ 3 ≤ (a - k) / a * v.1 0 * ((b - k) / b * v.1 1) * ((c - k) / c * v.1 2) := fun v hv => by
    have h1 := mul_le_mul_of_nonneg_left (cube_div ha hb hc ht hv) (pow_nonneg k0.le 3)
    have e : (a - k) / a * v.1 0 * ((b - k) / b * v.1 1) * ((c - k) / c * v.1 2) = k ^ 3 * (v.1 0 / a * (v.1 1 / b) * (v.1 2 / c)) := by
      rw [← hk]; field_simp
    rw [mul_pow, e]; exact h1
  have pos : ∀ v ∈ C, 0 ≤ (a - k) / a * v.1 0 ∧ 0 ≤ (b - k) / b * v.1 1 ∧ 0 ≤ (c - k) / c * v.1 2 := fun v hv =>
    ⟨mul_nonneg (by positivity) (hv.1 0), mul_nonneg (by positivity) (hv.1 1), mul_nonneg (by positivity) (hv.1 2)⟩
  have low : ∀ v : V, -(k * (|v.2| / |t|)) ≤ k * (v.2 / t) := fun v => by
    have := mul_le_mul_of_nonneg_left (neg_abs_le (v.2 / t)) k0.le
    rw [abs_div] at this; linarith
  refine ⟨u - k • n, (k • n).smulRight y, ⟨fun v hv => ⟨?_, ?_⟩, ?_, fun g hg h1 v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv h1 h0 => ?_⟩⟩
  · show 0 ≤ u v - k * n v
    obtain ⟨p1, p2, p3⟩ := pos v hv
    have := mean p1 p2 p3 (by positivity) (cube v hv)
    rw [val]; linarith [low v]
  · show u v - k * n v ≤ u v
    have := mul_nonneg k0.le (side_nonneg ha hb hc ht hv)
    linarith
  · show a + b + c - k * (a / a + b / b + c / c - 3 * t / t) = 1
    rw [sum]; field_simp; ring
  · -- what a sure test leaves out is a multiple of `n`
    let h : V →ₗ[ℝ] ℝ := u - g
    have hh : ∀ v ∈ C, 0 ≤ h v := fun v hv => sub_nonneg.2 (hg v hv).2
    have hx : h ((![a, b, c], t) : V) = 0 := by
      show a + b + c - g _ = 0
      rw [h1, sum, sub_self]
    have expand := form h
    have tt : ∀ d : ℝ, -1 < d → |t * (1 + d)| ^ 3 = a * b * c * (1 + d) ^ 3 := fun d hd => by
      rw [abs_mul, mul_pow, ht, abs_of_pos (by linarith : 0 < 1 + d)]
    rw [expand] at hx
    change a * h (corner 0) + b * h (corner 1) + c * h (corner 2) + t * h (0, 1) = 0 at hx
    have e0 : 3 * a * h (corner 0) + t * h (0, 1) = 0 := flat (B := a * h (corner 0)) fun d hd => by
      have := hh ((![a * (1 + d) ^ 3, b, c], t * (1 + d)) : V) (mem (by have : 0 < 1 + d := by linarith
                                                                        positivity) hb.le hc.le (by rw [tt d hd]; exact le_of_eq (by ring)))
      rw [expand] at this
      change 0 ≤ a * (1 + d) ^ 3 * h (corner 0) + b * h (corner 1) + c * h (corner 2) + t * (1 + d) * h (0, 1) at this
      nlinarith
    have e1 : 3 * b * h (corner 1) + t * h (0, 1) = 0 := flat (B := b * h (corner 1)) fun d hd => by
      have := hh ((![a, b * (1 + d) ^ 3, c], t * (1 + d)) : V) (mem ha.le (by have : 0 < 1 + d := by linarith
                                                                              positivity) hc.le (by rw [tt d hd]; exact le_of_eq (by ring)))
      rw [expand] at this
      change 0 ≤ a * h (corner 0) + b * (1 + d) ^ 3 * h (corner 1) + c * h (corner 2) + t * (1 + d) * h (0, 1) at this
      nlinarith
    have e2 : 3 * c * h (corner 2) + t * h (0, 1) = 0 := flat (B := c * h (corner 2)) fun d hd => by
      have := hh ((![a, b, c * (1 + d) ^ 3], t * (1 + d)) : V) (mem ha.le hb.le (by have : 0 < 1 + d := by linarith
                                                                                    positivity) (by rw [tt d hd]; exact le_of_eq (by ring)))
      rw [expand] at this
      change 0 ≤ a * h (corner 0) + b * h (corner 1) + c * (1 + d) ^ 3 * h (corner 2) + t * (1 + d) * h (0, 1) at this
      nlinarith
    let l := -(t * h (0, 1) / 3)
    have hn : ∀ v : V, h v = l * n v := fun v => by
      have h0 : h (corner 0) = l / a := by rw [eq_div_iff ha.ne']; simp only [l]; linarith
      have h1 : h (corner 1) = l / b := by rw [eq_div_iff hb.ne']; simp only [l]; linarith
      have h2 : h (corner 2) = l / c := by rw [eq_div_iff hc.ne']; simp only [l]; linarith
      have h3 : h (0, 1) = -(3 * l / t) := by simp only [l]; field_simp
      rw [expand, h0, h1, h2, h3]
      show _ = l * (v.1 0 / a + v.1 1 / b + v.1 2 / c - 3 * v.2 / t)
      ring
    have ly : h y ≤ 1 := by
      have := (hg y hy).1
      show u y - g y ≤ 1
      linarith
    rw [hn] at ly
    have lk : l ≤ k := by
      have ny0 : 0 < n y := by
        by_contra q
        have := mul_nonneg k0.le (neg_nonneg.2 (not_lt.1 q))
        linarith
      have : l * n y ≤ k * n y := by rw [ny]; exact ly
      exact le_of_mul_le_mul_right this ny0
    have := mul_le_mul_of_nonneg_right lk (side_nonneg ha hb hc ht hv)
    have e : h v = l * n v := hn v
    change u v - g v = l * n v at e
    show u v - k * n v ≤ g v
    have : l * n v ≤ k * n v := this
    linarith
  · show (k * n v) • y ∈ C
    exact body.smul_mem _ (mul_nonneg k0.le (side_nonneg ha hb hc ht hv)) y hy
  · show u ((k * n v) • y) = u v - (u v - k * n v)
    rw [map_smul, uy, smul_eq_mul]; ring
  · -- the test vanishes at `y` only
    change u v - k * n v = 0 at h0
    have kn : k * n v = 1 := by linarith
    show (k * n v) • y = v
    rw [kn, one_smul]
    obtain ⟨p1, p2, p3⟩ := pos v hv
    have m := mean p1 p2 p3 (by positivity) (cube v hv)
    rw [val] at h0
    have lo := low v
    have eq : (a - k) / a * v.1 0 + (b - k) / b * v.1 1 + (c - k) / c * v.1 2 = 3 * (k * (|v.2| / |t|)) := by linarith
    obtain ⟨q1, q2, q3⟩ := mean_eq p1 p2 p3 (cube v hv) eq
    set s := k * (|v.2| / |t|) with hs
    have v0 : v.1 0 = s * a / (a - k) := by rw [eq_div_iff a'.ne', ← q1]; field_simp
    have v1 : v.1 1 = s * b / (b - k) := by rw [eq_div_iff b'.ne', ← q2]; field_simp
    have v2 : v.1 2 = s * c / (c - k) := by rw [eq_div_iff c'.ne', ← q3]; field_simp
    have v3 : v.2 = -(s * t / k) := by
      have : k * (v.2 / t) = -s := by linarith
      field_simp at this ⊢
      linarith
    have sκ : s = κ := by
      rw [u_apply, v0, v1, v2] at h1
      have : s * S = 1 := by rw [← h1]; simp only [S]; ring
      exact eq_inv_of_mul_eq_one_left this
    rw [sκ] at v0 v1 v2 v3
    exact eq_of v0.symm v1.symm v2.symm v3.symm

/-! ### The pure states -/

/-- the pillow -/
def K : Set V := {x | x ∈ C ∧ u x = 1}

theorem cube_root {P : ℝ} (hP : 0 ≤ P) : ∃ s, 0 ≤ s ∧ s ^ 3 = P :=
  ⟨P ^ ((3 : ℕ) : ℝ)⁻¹, Real.rpow_nonneg hP _, Real.rpow_inv_natCast_pow hP three_ne_zero⟩

/-- a pure state is a corner, or a point of a curved side -/
theorem pure_cases {x : V} (hx : x ∈ K.extremePoints ℝ) : (∃ i, x = corner i) ∨
    ∃ a b c t : ℝ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = 1 ∧ |t| ^ 3 = a * b * c ∧ x = (![a, b, c], t) := by
  obtain ⟨hC, hu⟩ := hx.1
  have ext := (mem_extremePoints_iff_left.1 hx).2
  have x0 := hC.1 0
  have x1 := hC.1 1
  have x2 := hC.1 2
  rw [u_apply] at hu
  -- the number `t` is as large as it can be
  have full : |x.2| ^ 3 = x.1 0 * x.1 1 * x.1 2 := by
    by_contra ne
    have lt := lt_of_le_of_ne hC.2 ne
    obtain ⟨s, s0, hs⟩ := cube_root (mul_nonneg (mul_nonneg x0 x1) x2)
    have ls : |x.2| < s := lt_of_pow_lt_pow_left₀ 3 s0 (by rw [hs]; exact lt)
    have sp : 0 < s := lt_of_le_of_lt (abs_nonneg _) ls
    have h1 := abs_lt.1 ls
    have p : ((x.1, s) : V) ∈ K := ⟨⟨hC.1, by show |s| ^ 3 ≤ _; rw [abs_of_pos sp]; exact hs.le⟩, hu⟩
    have m : ((x.1, -s) : V) ∈ K := ⟨⟨hC.1, by show |-s| ^ 3 ≤ _; rw [abs_neg, abs_of_pos sp]; exact hs.le⟩, hu⟩
    have e := ext _ p _ m ⟨(s + x.2) / (2 * s), (s - x.2) / (2 * s), div_pos (by linarith) (by linarith), div_pos (by linarith) (by linarith),
      by field_simp; ring, Prod.ext (funext fun i => by
        show (s + x.2) / (2 * s) * x.1 i + (s - x.2) / (2 * s) * x.1 i = x.1 i
        field_simp; ring) (by
        show (s + x.2) / (2 * s) * s + (s - x.2) / (2 * s) * -s = x.2
        field_simp; ring)⟩
    have e2 : s = x.2 := congrArg Prod.snd e
    rw [← e2, abs_of_pos sp] at ls
    exact lt_irrefl _ ls
  by_cases z : x.2 = 0
  · left
    obtain ⟨j, hj⟩ : ∃ j, 0 < x.1 j := by
      by_contra k
      push Not at k
      have k0 := k 0; have k1 := k 1; have k2 := k 2
      linarith
    refine ⟨j, ?_⟩
    have le1 : x.1 j ≤ 1 := by fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj ⊢ <;> linarith
    rcases le1.eq_or_lt with o | o
    · fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at o ⊢ <;>
        exact eq_of (by simp [corner]; linarith) (by simp [corner]; linarith) (by simp [corner]; linarith) (by simpa [corner] using z)
    · -- a mixture of the corner with something else
      have d : 0 < 1 - x.1 j := by linarith
      let w : V := (fun i => if i = j then 0 else x.1 i / (1 - x.1 j), 0)
      have hw : w ∈ K := by
        refine ⟨⟨fun i => ?_, ?_⟩, ?_⟩
        · show 0 ≤ if i = j then 0 else x.1 i / (1 - x.1 j)
          split_ifs
          · exact le_rfl
          · exact div_nonneg (hC.1 i) d.le
        · show |(0 : ℝ)| ^ 3 ≤ _
          fin_cases j <;> simp [w]
        · rw [u_apply]
          fin_cases j <;> simp only [w, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at d ⊢ <;> simp <;> field_simp <;> linarith
      have hc : corner j ∈ K := ⟨corner_mem j, corner_u j⟩
      refine (ext _ hc _ hw ⟨x.1 j, 1 - x.1 j, hj, d, by ring, Prod.ext (funext fun i => ?_) ?_⟩).symm
      · show x.1 j * (if i = j then 1 else 0) + (1 - x.1 j) * (if i = j then 0 else x.1 i / (1 - x.1 j)) = x.1 i
        split_ifs with h
        · rw [h]; ring
        · field_simp; ring
      · show x.1 j * 0 + (1 - x.1 j) * 0 = x.2
        rw [z]; ring
  · right
    have p : 0 < x.1 0 * x.1 1 * x.1 2 := by rw [← full]; exact pow_pos (abs_pos.2 z) 3
    have n0 : x.1 0 ≠ 0 := fun h => by rw [h] at p; simp at p
    have n1 : x.1 1 ≠ 0 := fun h => by rw [h] at p; simp at p
    have n2 : x.1 2 ≠ 0 := fun h => by rw [h] at p; simp at p
    exact ⟨x.1 0, x.1 1, x.1 2, x.2, lt_of_le_of_ne x0 n0.symm, lt_of_le_of_ne x1 n1.symm, lt_of_le_of_ne x2 n2.symm, hu, full,
      eq_of rfl rfl rfl rfl⟩

theorem exists_test {x : V} (hx : x ∈ K.extremePoints ℝ) : ∃ f N, IsTest x f N := by
  rcases pure_cases hx with ⟨i, rfl⟩ | ⟨a, b, c, t, ha, hb, hc, sum, ht, rfl⟩
  · exact ⟨_, _, corner_test i⟩
  · exact side_test ha hb hc sum ht

theorem corner_pure (i : Fin 3) : corner i ∈ K.extremePoints ℝ := by
  refine mem_extremePoints_iff_left.2 ⟨⟨corner_mem i, corner_u i⟩, fun p hp q hq ⟨r, s, hr, hs, hrs, e⟩ => ?_⟩
  have co : ∀ j, r * p.1 j + s * q.1 j = if j = i then 1 else 0 := fun j => congrFun (congrArg Prod.fst e) j
  have z : ∀ j, j ≠ i → p.1 j = 0 := fun j hj => by
    have h := co j
    rw [if_neg hj] at h
    have h1 := mul_nonneg hr.le (hp.1.1 j)
    have h2 := mul_nonneg hs.le (hq.1.1 j)
    have : r * p.1 j = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hr.ne'
  have pu := hp.2
  rw [u_apply] at pu
  have p2 : p.2 = 0 := by
    have h := hp.1.2
    have : p.1 0 * p.1 1 * p.1 2 = 0 := by
      fin_cases i
      · rw [z 1 (by decide)]; ring
      · rw [z 0 (by decide)]; ring
      · rw [z 0 (by decide)]; ring
    rw [this] at h
    exact abs_eq_zero.1 (pow_eq_zero_iff three_ne_zero |>.1 (le_antisymm h (by positivity)))
  fin_cases i
  · have a := z 1 (by decide); have b := z 2 (by decide)
    exact eq_of (by simp [corner]; linarith) (by simp [corner, a]) (by simp [corner, b]) (by simp [corner, p2])
  · have a := z 0 (by decide); have b := z 2 (by decide)
    exact eq_of (by simp [corner, a]) (by simp [corner]; linarith) (by simp [corner, b]) (by simp [corner, p2])
  · have a := z 0 (by decide); have b := z 1 (by decide)
    exact eq_of (by simp [corner, a]) (by simp [corner, b]) (by simp [corner]; linarith) (by simp [corner, p2])

/-- the middle of a curved side -/
def pole : V := (![1 / 3, 1 / 3, 1 / 3], 1 / 3)

theorem pole_abs : |(1 / 3 : ℝ)| ^ 3 = 1 / 3 * (1 / 3) * (1 / 3) := by rw [abs_of_pos (by norm_num)]; norm_num

theorem pole_pure : pole ∈ K.extremePoints ℝ := by
  have third : (0 : ℝ) < 1 / 3 := by norm_num
  refine mem_extremePoints_iff_left.2 ⟨⟨mem third.le third.le third.le pole_abs.le, by show (1 / 3 : ℝ) + 1 / 3 + 1 / 3 = 1; norm_num⟩,
    fun p hp q hq ⟨r, s, hr, hs, hrs, e⟩ => ?_⟩
  have h1 := side_nonneg third third third pole_abs hp.1
  have h2 := side_nonneg third third third pole_abs hq.1
  have h0 : side (1 / 3) (1 / 3) (1 / 3) (1 / 3) pole = 0 := by
    show (1 / 3 : ℝ) / (1 / 3) + 1 / 3 / (1 / 3) + 1 / 3 / (1 / 3) - 3 * (1 / 3) / (1 / 3) = 0
    norm_num
  rw [← e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h0
  have n0 : side (1 / 3) (1 / 3) (1 / 3) (1 / 3) p = 0 := by
    have a := mul_nonneg hr.le h1
    have b := mul_nonneg hs.le h2
    exact (mul_eq_zero.1 (show r * _ = 0 by linarith)).resolve_left hr.ne'
  have pu := hp.2
  rw [u_apply] at pu
  rw [side_apply] at n0
  have p3 : p.2 = 1 / 3 := by field_simp at n0; linarith
  have cube := hp.1.2
  rw [p3, abs_of_pos third] at cube
  obtain ⟨a, b, c⟩ := mean_eq (hp.1.1 0) (hp.1.1 1) (hp.1.1 2) cube (by rw [pu]; norm_num)
  exact eq_of a b c p3

/-! ### The tests of the pillow, and a no that leaves a mixture -/

open StateSpace

open Classical in
theorem exists_tests : Nonempty body.states.Tests := by
  have pure : ∀ x ∈ body.states.pure, body.vec x ∈ K.extremePoints ℝ := fun x hx => body.mem_pure.1 hx
  choose! f N I using fun (x : V) (hx : x ∈ K.extremePoints ℝ) => exists_test hx
  exact ⟨
    { test := fun x => LinearMap.toContinuousLinearMap (f (body.vec x) ∘ₗ body.vec.toLinearMap)
      no := fun x => body.vec.symm.toLinearMap ∘ₗ N (body.vec x) ∘ₗ body.vec.toLinearMap
      effect := fun x hx w hw => (I _ (pure x hx)).effect _ hw
      sure := fun x hx => (I _ (pure x hx)).sure
      least := fun x hx g hg h1 w hw => (I _ (pure x hx)).least (g.toLinearMap ∘ₗ body.vec.symm.toLinearMap)
        (fun v hv => hg (body.vec.symm v) (by show body.vec (body.vec.symm v) ∈ C; rwa [LinearEquiv.apply_symm_apply]))
        (by show g (body.vec.symm (body.vec x)) = 1; rwa [LinearEquiv.symm_apply_apply]) _ hw
      maps := fun x hx w hw => by
        show body.vec (body.vec.symm _) ∈ C
        rw [LinearEquiv.apply_symm_apply]; exact (I _ (pure x hx)).maps _ hw
      weight := fun x hx w hw => by
        show u (body.vec (body.vec.symm _)) = _
        rw [LinearEquiv.apply_symm_apply]; exact (I _ (pure x hx)).weight _ hw
      alone := fun x hx y hy h => body.vec.injective (by
        show body.vec (body.vec.symm _) = _
        rw [LinearEquiv.apply_symm_apply]; exact (I _ (pure x hx)).alone _ hy.1 hy.2 h) }⟩

/-- what the no to the corner leaves of the pole is the mean of the two other corners -/
theorem no_pole (T : body.states.Tests) :
    body.vec (T.no (body.vec.symm (corner 0)) (body.vec.symm pole)) = (![0, 1 / 3, 1 / 3], 0) := by
  have hx : body.vec.symm (corner 0) ∈ body.states.pure := body.mem_pure.2 (by rw [LinearEquiv.apply_symm_apply]; exact corner_pure 0)
  have hy : body.vec.symm pole ∈ body.states.cone := by
    show body.vec (body.vec.symm pole) ∈ C
    rw [LinearEquiv.apply_symm_apply]; exact pole_pure.1.1
  set x := body.vec.symm (corner 0) with xdef
  set y := body.vec.symm pole with ydef
  have vx : body.vec x = corner 0 := LinearEquiv.apply_symm_apply _ _
  have vy : body.vec y = pole := LinearEquiv.apply_symm_apply _ _
  -- the coordinates one and two are not changed
  have co : ∀ i : Fin 3, i ≠ 0 → (body.vec (T.no x y)).1 i = 1 / 3 := fun i hi => by
    have h := LinearMap.congr_fun (T.forms hx (b := coord i ∘ₗ body.vec.toLinearMap) (fun v hv => hv.1 i)
      (by show (body.vec x).1 i = 0; rw [vx]; simp [corner, hi])) y
    change (body.vec (T.no x y)).1 i = (body.vec y).1 i at h
    rw [h, vy]; fin_cases i <;> simp [pole] at hi ⊢
  have mem' := T.maps x hx y hy
  -- the test for the corner is its coordinate
  have t1 : T.test x y ≤ 1 / 3 := by
    have h := T.least x hx (LinearMap.toContinuousLinearMap (coord 0 ∘ₗ body.vec.toLinearMap)) (fun v hv => (corner_test 0).effect _ hv)
      (by show coord 0 (body.vec x) = 1; rw [vx]; exact (corner_test 0).sure) y hy
    refine h.trans (le_of_eq ?_)
    show (body.vec y).1 0 = 1 / 3
    rw [vy]; simp [pole]
  have t2 : 1 / 3 ≤ T.test x y := by
    have h := (corner_test 0).least ((T.test x).toLinearMap ∘ₗ body.vec.symm.toLinearMap)
      (fun v hv => T.effect x hx (body.vec.symm v) (by show body.vec (body.vec.symm v) ∈ C; rwa [LinearEquiv.apply_symm_apply]))
      (T.sure x hx) pole pole_pure.1.1
    refine le_trans (le_of_eq ?_) h
    show 1 / 3 = pole.1 0
    simp [pole]
  have w := T.weight x hx y hy
  rw [WeightedCone.e_apply, WeightedCone.e_apply, le_antisymm t1 t2, vy] at w
  change u (body.vec (T.no x y)) = u pole - 1 / 3 at w
  rw [show u pole = 1 from pole_pure.1.2, u_apply, co 1 (by decide), co 2 (by decide)] at w
  have z0 : (body.vec (T.no x y)).1 0 = 0 := by linarith
  have z3 : (body.vec (T.no x y)).2 = 0 := by
    have h : |(body.vec (T.no x y)).2| ^ 3 ≤ _ := mem'.2
    rw [z0, zero_mul, zero_mul] at h
    exact abs_eq_zero.1 (pow_eq_zero_iff three_ne_zero |>.1 (le_antisymm h (by positivity)))
  exact eq_of (by rw [z0]; simp) (by rw [co 1 (by decide)]; simp) (by rw [co 2 (by decide)]; simp) z3

/-- **Without the symmetry the purity can fail.** -/
theorem not_pure (T : body.states.Tests) : ¬ T.Symmetric ∧ ∃ x ∈ body.states.pure, ∃ y ∈ body.states.pure, x ≠ y ∧
    ¬ ∃ r : ℝ, ∃ z ∈ body.states.pure, T.no x y = r • z := by
  have hx : body.vec.symm (corner 0) ∈ body.states.pure := body.mem_pure.2 (by rw [LinearEquiv.apply_symm_apply]; exact corner_pure 0)
  have hy : body.vec.symm pole ∈ body.states.pure := body.mem_pure.2 (by rw [LinearEquiv.apply_symm_apply]; exact pole_pure)
  have ne : body.vec.symm (corner 0) ≠ body.vec.symm pole := fun h => by
    have := congrArg Prod.snd (body.vec.symm.injective h)
    simp [corner, pole] at this
  have no : ¬ ∃ r : ℝ, ∃ z ∈ body.states.pure, T.no (body.vec.symm (corner 0)) (body.vec.symm pole) = r • z := by
    rintro ⟨r, z, hz, e⟩
    have h := no_pole T
    rw [e, map_smul] at h
    have hz' := body.mem_pure.1 hz
    set v := body.vec z with hv
    have h1 : r * v.1 1 = 1 / 3 := by have := congrFun (congrArg Prod.fst h) 1; simpa using this
    have h2 : r * v.1 2 = 1 / 3 := by have := congrFun (congrArg Prod.fst h) 2; simpa using this
    have h0 : r * v.1 0 = 0 := by have := congrFun (congrArg Prod.fst h) 0; simpa using this
    have r0 : r ≠ 0 := fun k => by rw [k, zero_mul] at h1; norm_num at h1
    have v0 : v.1 0 = 0 := (mul_eq_zero.1 h0).resolve_left r0
    -- a pure state with a vanishing coordinate is a corner
    rcases pure_cases hz' with ⟨i, hi⟩ | ⟨a, b, c, t, ha, -, -, -, -, hi⟩
    · rw [hi] at h1 h2
      fin_cases i <;> simp [corner] at h1 h2
    · rw [hi] at v0
      exact ha.ne' (by simpa using v0)
  refine ⟨fun hS => no ?_, _, hx, _, hy, ne, no⟩
  obtain ⟨r, -, z, hz, e⟩ := StateSpace.Tests.purity hS hx hy ne
  exact ⟨r, z, hz, e⟩

end ChainLaw.Pillow
