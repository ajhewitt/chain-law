import Answers.Proofs.HilbertSpace

/-!
# There are no other probabilities

Let numbers be greater for what has the greater Born probability, and let the numbers of an answer and of its no add up.  Then they
are the Born probabilities.  In every state there are answers with a probability in any given interval.  So a sequence can be taken
apart into about `N` parts of about the same probability, and the number of parts is what the order can tell.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.World.Rep

variable {A : Type*} {W : World A} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : H} {Qh : A → H →L[ℂ] H} (r : Rep W e Qh)
include r

/-- **In every state every interval of probabilities is met.** -/
theorem exists_between (x b : W.State) (xb : ⟪r.vec x, r.vec b⟫_ℂ = 0) {α β : ℝ} (α0 : 0 ≤ α) (β1 : β ≤ 1) (h : α < β) :
    ∃ y : W.State, α < x.prob [r.ans y] ∧ x.prob [r.ans y] < β := by
  set t := (α + β) / 2 with ht
  have t0 : 0 < t := by linarith
  have t1 : t < 1 := by linarith
  let F : H → ℝ := fun v => ‖⟪r.vec x, v⟫_ℂ‖ ^ 2 / ‖v‖ ^ 2
  set v₀ := ((√t : ℝ) : ℂ) • r.vec x + ((√(1 - t) : ℝ) : ℂ) • r.vec b with hv
  have bx : ⟪r.vec b, r.vec x⟫_ℂ = 0 := by rw [← inner_conj_symm, xb, map_zero]
  have n1 : ⟪r.vec x, v₀⟫_ℂ = ((√t : ℝ) : ℂ) := by
    rw [hv, inner_add_right, inner_smul_right, inner_smul_right, r.vec_self, xb, mul_one, mul_zero, add_zero]
  have n2 : ‖v₀‖ ^ 2 = 1 := by
    have : ⟪v₀, v₀⟫_ℂ = 1 := by
      rw [hv]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, r.vec_self, xb, bx, Complex.conj_ofReal]
      have : ((√t : ℝ) : ℂ) * ((√t : ℝ) : ℂ) + ((√(1 - t) : ℝ) : ℂ) * ((√(1 - t) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt t0.le, Real.mul_self_sqrt (by linarith), ← Complex.ofReal_add]
        simp
      simpa using this
    rw [inner_self_eq_norm_sq_to_K] at this
    have h2 := congrArg norm this
    rwa [norm_pow, RCLike.norm_ofReal, abs_norm, norm_one] at h2
  have F0 : F v₀ = t := by
    show ‖⟪r.vec x, v₀⟫_ℂ‖ ^ 2 / ‖v₀‖ ^ 2 = t
    rw [n1, n2, div_one, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt t0.le]
  have cont : ContinuousAt F v₀ := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    rw [n2]; exact one_ne_zero
  have nh : F ⁻¹' Set.Ioo α β ∈ nhds v₀ := cont.preimage_mem_nhds (by
    rw [F0]; exact Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨v, h1, y, -, z, rfl⟩ := mem_closure_iff_nhds.1 (r.dense_plane xb ((√t : ℝ) : ℂ) ((√(1 - t) : ℝ) : ℂ)) _ nh
  have z0 : z ≠ 0 := by
    rintro rfl
    have : α < F ((0 : ℂ) • r.vec y) := h1.1
    simp only [F, zero_smul, inner_zero_right, norm_zero] at this
    norm_num at this; linarith
  have e1 : F (z • r.vec y) = x.prob [r.ans y] := by
    have := norm_pos_iff.2 z0
    show ‖⟪r.vec x, z • r.vec y⟫_ℂ‖ ^ 2 / ‖z • r.vec y‖ ^ 2 = _
    rw [r.prob_ans, inner_smul_right, norm_mul, norm_smul, r.norm_vec, mul_one, norm_inner_symm (r.vec y)]
    field_simp
  refine ⟨y, ?_⟩
  rw [← e1]; exact h1

/-- the same after a sequence -/
theorem exists_answer (hr : 3 ≤ Module.rank ℂ H) {w : List A} (hw : 0 < W.P w) {α β : ℝ} (α0 : 0 ≤ α) (β1 : β ≤ 1) (h : α < β) :
    ∃ Q, α * W.P w < W.P (w ++ [Q]) ∧ W.P (w ++ [Q]) < β * W.P w := by
  let x : W.State := ⟨fun v => W.P (w ++ v) / W.P w, w, hw, fun _ => rfl⟩
  -- a state that excludes `x`
  obtain ⟨b, xb⟩ : ∃ b : W.State, ⟪r.vec x, r.vec b⟫_ℂ = 0 := by
    obtain ⟨a, c, d, ac, ad, cd⟩ := r.three hr
    obtain ⟨y, xy⟩ : ∃ y : W.State, y ≠ x := by
      by_cases k : a = x
      · exact ⟨c, fun j => by rw [k, j] at ac; exact one_ne_zero ((r.one.self x).symm.trans ac)⟩
      · exact ⟨a, k⟩
    refine ⟨r.one.table.lv x y, ?_⟩
    have := r.one.table.lv_perp xy
    change (r.one.table.lv x y).prob [r.ans x] = 0 at this
    rw [r.prob_ans, sq_eq_zero_iff, norm_eq_zero] at this
    exact this
  obtain ⟨y, h1, h2⟩ := r.exists_between x b xb α0 β1 h
  have e1 : x.prob [r.ans y] = W.P (w ++ [r.ans y]) / W.P w := rfl
  rw [e1, lt_div_iff₀ hw] at h1
  rw [e1, div_lt_iff₀ hw] at h2
  exact ⟨r.ans y, h1, h2⟩

variable {P : List A → ℝ} (nonneg : ∀ w, 0 ≤ P w) (nil : P [] = 1) (split : ∀ w Q, P (w ++ [Q]) + P (w ++ [W.no Q]) = P w)
  (mono : ∀ w v, W.P v ≤ W.P w → P v ≤ P w) (hr : 3 ≤ Module.rank ℂ H)

include nonneg split mono hr in
/-- `k` parts that are not less probable than `u` fit into `w` -/
theorem parts_le (u : List A) (k : ℕ) {w : List A} (hw : 0 < W.P w) (h : k * W.P u < W.P w) : k * P u ≤ P w := by
  induction k generalizing w with
  | zero => rw [Nat.cast_zero, zero_mul]; exact nonneg w
  | succ k ih =>
    push_cast at h ⊢
    have u0 := W.nonneg u
    obtain ⟨Q, h1, h2⟩ := r.exists_answer hr hw (α := W.P u / W.P w) (β := 1 - k * W.P u / W.P w) (by positivity)
      (by have : 0 ≤ k * W.P u / W.P w := by positivity
          linarith) (by
        rw [lt_sub_iff_add_lt, ← add_div, div_lt_one hw]; linarith)
    rw [div_mul_cancel₀ _ hw.ne'] at h1
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hw.ne'] at h2
    have s := W.split w Q
    have k0 : (0 : ℝ) ≤ k * W.P u := by positivity
    have := ih (w := w ++ [W.no Q]) (by linarith) (by linarith)
    have := mono _ _ h1.le
    have := split w Q
    linarith

include nonneg split mono hr in
/-- `w` can be taken apart into `k` parts that are not more probable than `u` -/
theorem le_parts (u : List A) (k : ℕ) {w : List A} (hw : 0 < W.P w) (h : W.P w < k * W.P u) : P w ≤ k * P u := by
  induction k generalizing w with
  | zero => rw [Nat.cast_zero, zero_mul] at h; linarith
  | succ k ih =>
    push_cast at h ⊢
    have pu := nonneg u
    have pk : 0 ≤ k * P u := by positivity
    by_cases b : W.P w ≤ W.P u
    · have := mono _ _ b; linarith
    push Not at b
    have u0 := W.nonneg u
    obtain ⟨Q, h1, h2⟩ := r.exists_answer hr hw (α := max 0 (1 - k * W.P u / W.P w)) (β := W.P u / W.P w) (le_max_left _ _)
      ((div_le_one hw).2 b.le) (max_lt (by
        have : 0 < W.P u := by
          by_contra n
          have : W.P u = 0 := le_antisymm (not_lt.1 n) u0
          rw [this] at h; linarith
        positivity) (by
          rw [sub_lt_iff_lt_add, ← add_div, one_lt_div hw]; linarith))
    rw [div_mul_cancel₀ _ hw.ne'] at h2
    have h3 : W.P w - k * W.P u < W.P (w ++ [Q]) := by
      refine lt_of_le_of_lt ?_ h1
      have := mul_le_mul_of_nonneg_right (le_max_right 0 (1 - k * W.P u / W.P w)) hw.le
      rwa [sub_mul, one_mul, div_mul_cancel₀ _ hw.ne'] at this
    have s := W.split w Q
    have := ih (w := w ++ [W.no Q]) (by linarith) (by linarith)
    have := mono _ _ h2.le
    have := split w Q
    linarith

include nonneg nil split mono hr in
/-- **There are no other probabilities.** -/
theorem probabilities_unique (w : List A) : P w = W.P w := by
  have one : W.P [] = 1 := W.nil
  -- a sequence with a probability between `1/(N+1)` and `1/N`
  have small : ∀ N : ℕ, 0 < N → ∃ u, 1 < (N + 1) * W.P u ∧ N * W.P u < 1 ∧ 1 ≤ (N + 1) * P u ∧ N * P u ≤ 1 := by
    intro N hN
    have n0 : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨Q, h1, h2⟩ := r.exists_answer hr (w := []) (by rw [one]; exact one_pos) (α := 1 / (N + 1)) (β := 1 / N) (by positivity)
      ((div_le_one n0).2 (by exact_mod_cast hN)) (one_div_lt_one_div_of_lt n0 (by linarith))
    rw [one, mul_one, div_lt_iff₀ (by positivity)] at h1
    rw [one, mul_one, lt_div_iff₀ n0] at h2
    refine ⟨[] ++ [Q], by linarith, by linarith, ?_, ?_⟩
    · have := r.le_parts nonneg split mono hr ([] ++ [Q]) (N + 1) (w := []) (by rw [one]; exact one_pos) (by
        rw [one]; push_cast; linarith)
      rw [nil] at this; push_cast at this; exact this
    · have := r.parts_le nonneg split mono hr ([] ++ [Q]) N (w := []) (by rw [one]; exact one_pos) (by rw [one]; linarith)
      rw [nil] at this; exact this
  rcases (W.nonneg w).eq_or_lt with h | hw
  · -- the impossible has the number zero
    rw [← h]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (nonneg w)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    have N0 : (0 : ℝ) < N := lt_trans (by positivity) hN
    obtain ⟨u, -, -, -, h4⟩ := small N (by exact_mod_cast N0)
    have := mono u w (by rw [← h]; exact W.nonneg u)
    rw [div_lt_iff₀ hε] at hN
    rw [zero_add]
    by_contra k
    push Not at k
    have : (N : ℝ) * ε < N * P u := mul_lt_mul_of_pos_left (by linarith) N0
    nlinarith
  set b := W.P w with hb
  have b1 : b ≤ 1 := W.le_one w
  have key : ∀ N : ℕ, 0 < N → b * N - 1 ≤ P w * (N + 1) ∧ P w * N ≤ b * (N + 1) + 1 := by
    intro N hN
    have n0 : (0 : ℝ) < N := by exact_mod_cast hN
    obtain ⟨u, h1, h2, h3, h4⟩ := small N hN
    have u0 : 0 < W.P u := by by_contra k; push Not at k; nlinarith
    constructor
    · -- the parts that fit
      have f1 := Nat.floor_le (show 0 ≤ b * N by positivity)
      have f2 := Nat.lt_floor_add_one (b * N)
      set m := ⌊b * (N : ℝ)⌋₊
      have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have lt : m * W.P u < b := by
        rcases m0.eq_or_lt with k | k
        · rw [← k, zero_mul]; exact hw
        · have : (m : ℝ) * W.P u * N < b * N := by nlinarith
          exact lt_of_mul_lt_mul_right this n0.le
      have := r.parts_le nonneg split mono hr u m hw lt
      have : (m : ℝ) ≤ m * ((N + 1) * P u) := le_mul_of_one_le_right m0 h3
      nlinarith
    · -- the parts that suffice
      have f1 := Nat.floor_le (show 0 ≤ b * ((N : ℝ) + 1) by positivity)
      have f2 := Nat.lt_floor_add_one (b * ((N : ℝ) + 1))
      set m := ⌊b * ((N : ℝ) + 1)⌋₊
      have lt : b < ((m + 1 : ℕ) : ℝ) * W.P u := by
        push_cast
        have p1 : (0 : ℝ) < N + 1 := by linarith
        have : b * (N + 1) < (m + 1) * W.P u * (N + 1) := by nlinarith
        exact lt_of_mul_lt_mul_right this p1.le
      have h5 := r.le_parts nonneg split mono hr u (m + 1) hw lt
      push_cast at h5
      have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
  have p0 := nonneg w
  refine le_antisymm ?_ ?_
  · by_contra k
    push Not at k
    obtain ⟨N, hN⟩ := exists_nat_gt ((b + 1) / (P w - b))
    have d : 0 < P w - b := by linarith
    have N0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    rw [div_lt_iff₀ d] at hN
    have := (key N (by exact_mod_cast N0)).2
    nlinarith
  · by_contra k
    push Not at k
    obtain ⟨N, hN⟩ := exists_nat_gt ((1 + P w) / (b - P w))
    have d : 0 < b - P w := by linarith
    have N0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
    rw [div_lt_iff₀ d] at hN
    have := (key N (by exact_mod_cast N0)).1
    nlinarith

end ChainLaw.World.Rep
