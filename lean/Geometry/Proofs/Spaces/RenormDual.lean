import Geometry.Proofs.Spaces.RenormC0

/-!
# The dual norm of `η` on the null sequences

Every continuous functional `f` on `c₀` has `‖f‖ = ∑ |f_k|` with `f_k = f(e_k)`, and the dual norm of `η` is
`(‖f‖₁² + ∑ 4⁻ᵏ f_k²)^(1/2)`, as `Geometry.smooth_norm` states.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology

open scoped InnerProductSpace

namespace ChainLaw

namespace C0

/-- the values of a functional at the truncations -/
theorem f_trunc (f : Seq0 →L[ℝ] ℝ) (x : Seq0) (n : ℕ) : f (trunc x n) = ∑ k ∈ Finset.range n, x k * f (e k) := by
  unfold trunc; rw [map_sum]; exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]

theorem f_tends (f : Seq0 →L[ℝ] ℝ) (x : Seq0) : Tendsto (fun n => ∑ k ∈ Finset.range n, x k * f (e k)) atTop (𝓝 (f x)) := by
  have := (f.continuous.tendsto x).comp (trunc_tends x)
  refine this.congr fun n => ?_
  exact f_trunc f x n

/-- the partial sums of `|f_k|` are at most `‖f‖` -/
theorem partial_le (f : Seq0 →L[ℝ] ℝ) (n : ℕ) : ∑ k ∈ Finset.range n, |f (e k)| ≤ ‖f‖ := by
  -- the signs of the initial values
  let x : Seq0 := ∑ k ∈ Finset.range n, (SignType.sign (f (e k)) : ℝ) • e k
  have xa : ∀ i, x i = if i < n then (SignType.sign (f (e i)) : ℝ) else 0 := by
    intro i
    have : x i = ∑ k ∈ Finset.range n, (SignType.sign (f (e k)) : ℝ) * (if i = k then 1 else 0) := by
      show (∑ k ∈ Finset.range n, (SignType.sign (f (e k)) : ℝ) • e k : Seq0) i = _
      clear * -
      induction n with
      | zero => rfl
      | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl
    rw [this]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_range]
  have x1 : ‖x‖ ≤ 1 := norm_le zero_le_one fun i => by
    rw [xa]
    split_ifs
    · rcases lt_trichotomy (f (e i)) 0 with h | h | h
      · rw [sign_neg h]; simp
      · rw [h, sign_zero]; simp
      · rw [sign_pos h]; simp
    · simp
  have fx : f x = ∑ k ∈ Finset.range n, |f (e k)| := by
    show f (∑ k ∈ Finset.range n, (SignType.sign (f (e k)) : ℝ) • e k) = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    rcases lt_trichotomy (f (e k)) 0 with h | h | h
    · rw [sign_neg h, abs_of_neg h]; simp
    · rw [h]; simp
    · rw [sign_pos h, abs_of_pos h]; simp
  rw [← fx]
  calc f x ≤ ‖f x‖ := le_abs_self _
    _ ≤ ‖f‖ * ‖x‖ := f.le_opNorm x
    _ ≤ ‖f‖ := mul_le_of_le_one_right f.opNorm_nonneg x1

/-- **the norm of a functional on `c₀` is `∑ |f_k|`** -/
theorem hasSum_norm (f : Seq0 →L[ℝ] ℝ) : HasSum (fun k => |f (e k)|) ‖f‖ := by
  have sm : Summable fun k => |f (e k)| := summable_of_sum_range_le (fun _ => abs_nonneg _) (partial_le f)
  have le : ∑' k, |f (e k)| ≤ ‖f‖ := sm.tsum_le_of_sum_range_le (partial_le f)
  have ge : ‖f‖ ≤ ∑' k, |f (e k)| := by
    refine f.opNorm_le_bound (tsum_nonneg fun _ => abs_nonneg _) fun x => ?_
    refine le_of_tendsto (f_tends f x).norm (Eventually.of_forall fun n => ?_)
    calc ‖∑ k ∈ Finset.range n, x k * f (e k)‖ ≤ ∑ k ∈ Finset.range n, ‖x k * f (e k)‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.range n, |f (e k)| * ‖x‖ := Finset.sum_le_sum fun k _ => by
          rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_left (apply_le x k) (norm_nonneg _)
      _ = (∑ k ∈ Finset.range n, |f (e k)|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (sm.sum_le_tsum _ fun _ _ => abs_nonneg _) (norm_nonneg _)
  have := sm.hasSum
  rwa [le_antisymm le ge] at this

/-- `‖f ∘ j‖² = ∑ 4⁻ᵏ f_k²` -/
theorem hasSum_comp (f : Seq0 →L[ℝ] ℝ) : HasSum (fun k => (1 / 4 : ℝ) ^ (k + 1) * f (e k) ^ 2) (‖f.comp j‖ ^ 2) := by
  -- the vector of the functional `f ∘ j`
  let v : L2 := (InnerProductSpace.toDual ℝ L2).symm (f.comp j)
  have nv : ‖v‖ = ‖f.comp j‖ := (InnerProductSpace.toDual ℝ L2).symm.norm_map _
  have val : ∀ z, ⟪v, z⟫_ℝ = f (j z) := fun z => by
    have := (InnerProductSpace.toDual ℝ L2).apply_symm_apply (f.comp j)
    have := congrArg (fun g : L2 →L[ℝ] ℝ => g z) this
    exact this
  have vk : ∀ k, v k = w k * f (e k) := fun k => by
    have h := val (lp.single 2 k (w k)⁻¹)
    rw [j_single, lp.inner_single_right] at h
    have h : (w k)⁻¹ * v k = f (e k) := h
    rw [← h, mul_inv_cancel_left₀ (w_pos k).ne']
  have := l2_norm v
  rw [nv] at this
  refine this.congr_fun fun k => ?_ |> id
  rw [vk, mul_pow, w_sq]

/-- **the dual norm of `η`** on `c₀`: the least `C ≥ 0` with `|f(x)| ≤ C η(x)` for all `x` is
    `(‖f‖₁² + ∑ 4⁻ᵏ f_k²)^(1/2)` -/
theorem dual_eta (f : Seq0 →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C) :
    (∀ x, |f x| ≤ C * Renorm.eta j x) ↔ √((∑' k, |f (e k)|) ^ 2 + ∑' k, (1 / 4 : ℝ) ^ (k + 1) * f (e k) ^ 2) ≤ C := by
  rw [Renorm.dual_eta j f hC, (hasSum_norm f).tsum_eq, (hasSum_comp f).tsum_eq]

end C0

end ChainLaw
