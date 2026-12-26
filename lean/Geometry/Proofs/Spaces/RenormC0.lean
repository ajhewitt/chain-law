import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Geometry.Proofs.Spaces.BallModel
import Geometry.Proofs.Spaces.RenormSpace

/-!
# The renormed space of null sequences, and a model without (H)

`Geometry.smooth_norm` for `c₀` itself: with `‖j⁻¹ z‖² = ∑ 4ᵏ z_k²` and `‖T x‖² = ∑ 4⁻ᵏ x_k²` (`k ≥ 1`) the norm
`|||·|||` is equivalent to the supremum norm, smooth and strictly convex, the dual norm of `η` is
`(‖f‖₁² + ∑ 4⁻ᵏ f_k²)^(1/2)`, and the unit ball is not weakly compact.  So the ball of this space is a model of
Axioms 2, 4 and 7 in which (H) fails.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology

open scoped ENNReal InnerProductSpace

namespace ChainLaw

namespace C0

/-- the null sequences with the supremum norm -/
abbrev Seq0 : Type := ZeroAtInftyContinuousMap ℕ ℝ

/-- the square summable sequences -/
abbrev L2 : Type := lp (fun _ : ℕ => ℝ) 2

/-- a null sequence -/
def mk (x : ℕ → ℝ) (h : Tendsto x atTop (𝓝 0)) : Seq0 := ⟨⟨x, continuous_of_discreteTopology⟩, by rw [cocompact_eq_cofinite, Nat.cofinite_eq_atTop]; exact h⟩

theorem mk_apply (x : ℕ → ℝ) (h : Tendsto x atTop (𝓝 0)) (k : ℕ) : mk x h k = x k := rfl

theorem tends (x : Seq0) : Tendsto x atTop (𝓝 0) := by
  have := x.zero_at_infty'
  rwa [cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at this

theorem apply_le (x : Seq0) (k : ℕ) : |x k| ≤ ‖x‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; exact x.toBCF.norm_coe_le_norm k

theorem norm_le {x : Seq0} {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, |x k| ≤ C) : ‖x‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]; exact (BoundedContinuousFunction.norm_le hC).2 h

/-- the weights `2⁻ᵏ`, `k ≥ 1` -/
def w (k : ℕ) : ℝ := (1 / 2) ^ (k + 1)

theorem w_pos (k : ℕ) : 0 < w k := by unfold w; positivity
theorem w_le (k : ℕ) : w k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
theorem w_sq (k : ℕ) : w k ^ 2 = (1 / 4) ^ (k + 1) := by unfold w; rw [← pow_mul, mul_comm, pow_mul]; norm_num
theorem w_tends : Tendsto w atTop (𝓝 0) := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)

theorem hasSum_w : HasSum (fun k => w k ^ 2) (1 / 3) := by
  have h := (hasSum_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num)).mul_left (1 / 4)
  have e : (1 / 4 : ℝ) * (1 - 1 / 4)⁻¹ = 1 / 3 := by norm_num
  rw [e] at h
  refine h.congr_fun fun k => ?_ |> id
  rw [w_sq, pow_succ]; ring

/-- the coordinates of a square summable sequence -/
theorem l2_apply (z : L2) (k : ℕ) : |z k| ≤ ‖z‖ := lp.norm_apply_le_norm two_ne_zero z k

theorem l2_norm (z : L2) : HasSum (fun k => z k ^ 2) (‖z‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by norm_num) z
  have e : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  rw [e, Real.rpow_natCast] at h
  refine h.congr_fun fun k => ?_ |> id
  rw [Real.rpow_natCast, Real.norm_eq_abs, sq_abs]

/-- **`j z = (2⁻ᵏ z_k)`** -/
def j : L2 →L[ℝ] Seq0 :=
  LinearMap.mkContinuous
    { toFun := fun z => mk (fun k => w k * z k) (by
        refine squeeze_zero_norm (a := fun k => w k * ‖z‖) (fun k => ?_) (by have := w_tends.mul_const ‖z‖; rwa [zero_mul] at this)
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (w_pos k)]
        exact mul_le_mul_of_nonneg_left (l2_apply z k) (w_pos k).le)
      map_add' := fun z z' => by ext k; show w k * (z k + z' k) = w k * z k + w k * z' k; ring
      map_smul' := fun r z => by ext k; show w k * (r * z k) = r * (w k * z k); ring }
    1 fun z => by
      rw [one_mul]
      refine norm_le (norm_nonneg _) fun k => ?_
      show |w k * z k| ≤ _
      rw [abs_mul, abs_of_pos (w_pos k)]
      calc w k * |z k| ≤ 1 * ‖z‖ := mul_le_mul (w_le k) (l2_apply z k) (abs_nonneg _) zero_le_one
        _ = ‖z‖ := one_mul _

theorem j_apply (z : L2) (k : ℕ) : j z k = w k * z k := rfl

theorem T_mem (x : Seq0) : Memℓp (fun k => w k * x k) 2 := by
  refine memℓp_gen ?_
  have e : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  rw [e]
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hasSum_w.summable.mul_right (‖x‖ ^ 2))
  rw [Real.rpow_natCast, norm_mul, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (w_pos k)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (apply_le x k) 2) (sq_nonneg _)

/-- **`T x = (2⁻ᵏ x_k)`** -/
def T : Seq0 →L[ℝ] L2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun k => w k * x k, T_mem x⟩
      map_add' := fun x x' => by ext k; show w k * (x k + x' k) = w k * x k + w k * x' k; ring
      map_smul' := fun r x => by ext k; show w k * (r * x k) = r * (w k * x k); ring }
    1 fun x => by
      rw [one_mul]
      have h := l2_norm (⟨fun k => w k * x k, T_mem x⟩ : L2)
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      have := hasSum_le (fun k => ?_) h (hasSum_w.mul_right (‖x‖ ^ 2))
      · refine this.trans ?_
        have := sq_nonneg ‖x‖; linarith
      · show (w k * x k) ^ 2 ≤ w k ^ 2 * ‖x‖ ^ 2
        rw [mul_pow, ← sq_abs (x k)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (apply_le x k) 2) (sq_nonneg _)

theorem T_apply (x : Seq0) (k : ℕ) : T x k = w k * x k := rfl

theorem T_norm (x : Seq0) : HasSum (fun k => (1 / 4 : ℝ) ^ (k + 1) * x k ^ 2) (‖T x‖ ^ 2) := by
  refine (l2_norm (T x)).congr_fun fun k => ?_ |> id
  rw [T_apply, mul_pow, w_sq]

theorem T_inj : Function.Injective T := by
  intro x y h
  ext k
  have := congrArg (fun z : L2 => z k) h
  have : w k * x k = w k * y k := this
  exact mul_left_cancel₀ (w_pos k).ne' this

/-! ### Finite sequences -/

/-- the unit sequences -/
def e (k : ℕ) : Seq0 := mk (fun i => if i = k then 1 else 0) (tendsto_const_nhds.congr' (by
  filter_upwards [eventually_gt_atTop k] with i hi; rw [if_neg hi.ne']))

theorem e_apply (k i : ℕ) : e k i = if i = k then 1 else 0 := rfl

/-- the terms with numbers below `n` -/
def trunc (x : Seq0) (n : ℕ) : Seq0 := ∑ k ∈ Finset.range n, x k • e k

theorem trunc_apply (x : Seq0) (n i : ℕ) : trunc x n i = if i < n then x i else 0 := by
  have : trunc x n i = ∑ k ∈ Finset.range n, x k * (if i = k then 1 else 0) := by
    unfold trunc
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl
  rw [this]
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_range]

theorem trunc_tends (x : Seq0) : Tendsto (trunc x) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 (tends x)) (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (norm_le (C := ε / 2) (by positivity) fun k => ?_) (by linarith)
  show |trunc x n k - x k| ≤ ε / 2
  rw [trunc_apply]
  split_ifs with h
  · rw [sub_self, abs_zero]; positivity
  · have := hN k (hn.trans (not_lt.1 h))
    rw [Real.dist_eq, sub_zero] at this
    rw [zero_sub, abs_neg]; exact this.le

theorem j_single (k : ℕ) : j (lp.single 2 k (w k)⁻¹) = e k := by
  ext i
  rw [j_apply, e_apply]
  by_cases h : i = k
  · subst h; rw [lp.single_apply_self, if_pos rfl, mul_inv_cancel₀ (w_pos _).ne']
  · rw [lp.single_apply_ne _ _ _ h, if_neg h, mul_zero]

theorem j_dense : DenseRange j := by
  intro x
  refine mem_closure_of_tendsto (trunc_tends x) (Eventually.of_forall fun n => ?_)
  refine ⟨∑ k ∈ Finset.range n, x k • lp.single 2 k (w k)⁻¹, ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, j_single]

/-! ### The space -/

/-- **`c₀` with the norm `|||·|||`** -/
abbrev X : Type := Renorm.Ren j T

instance : StrictConvexSpace ℝ X := Renorm.strictConvex j T T_inj

theorem X_smooth : IsSmoothNorm X := Renorm.smooth j T j_dense

instance : CompleteSpace X := Renorm.complete j T

/-- a coordinate as a continuous functional on the space -/
def coord (k : ℕ) : X →L[ℝ] ℝ :=
  LinearMap.mkContinuous { toFun := fun x => ((Renorm.up j T).symm x : Seq0) k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } (1 + ‖j‖) fun x =>
    (apply_le _ k).trans (Renorm.le_nrm j T _)

theorem X_dim : 1 < Module.rank ℝ X := by
  have ind : LinearIndependent ℝ ![Renorm.up j T (e 0), Renorm.up j T (e 1)] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h0 := congrArg (coord 0) h
    have h1 := congrArg (coord 1) h
    rw [map_add, map_smul, map_smul, map_zero] at h0 h1
    have c : ∀ k i, coord k (Renorm.up j T (e i)) = if k = i then 1 else 0 := fun k i => rfl
    rw [c, c] at h0 h1
    norm_num at h0 h1
    exact ⟨h0, h1⟩
  have := ind.cardinal_le_rank
  rw [Cardinal.mk_fin] at this
  exact lt_of_lt_of_le (by exact_mod_cast one_lt_two) this

/-- the sequences `(1, …, 1, 0, 0, …)` -/
def s (n : ℕ) : Seq0 := ∑ k ∈ Finset.range n, e k

theorem s_apply (n i : ℕ) : s n i = if i < n then 1 else 0 := by
  have : s n i = ∑ k ∈ Finset.range n, (if i = k then 1 else 0) := by
    unfold s
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]; rfl
  rw [this, Finset.sum_ite_eq]
  simp only [Finset.mem_range]

/-- **the unit ball is not weakly compact** -/
theorem not_compact : ¬ IsCompact (toWeakSpace ℝ X '' Metric.closedBall 0 1) := by
  intro h
  set C := 1 + ‖T‖ with hC
  have C0 : 0 < C := by have := norm_nonneg T; positivity
  let u : ℕ → X := fun n => C⁻¹ • Renorm.up j T (s n)
  have hu : ∀ n, u n ∈ Metric.closedBall (0 : X) 1 := fun n => by
    rw [mem_closedBall_zero_iff]
    show ‖C⁻¹ • Renorm.up j T (s n)‖ ≤ 1
    rw [norm_smul, Renorm.norm_up, norm_inv, Real.norm_eq_abs, abs_of_pos C0, inv_mul_le_iff₀ C0, mul_one]
    refine (Renorm.nrm_le j T _).trans ?_
    have : ‖s n‖ ≤ 1 := norm_le zero_le_one fun k => by rw [s_apply]; split_ifs <;> simp
    exact mul_le_of_le_one_right C0.le this
  obtain ⟨_, ⟨x, -, rfl⟩, cl⟩ := h.exists_mapClusterPt (f := atTop) (u := fun n => toWeakSpace ℝ X (u n)) (by
    rw [Filter.map_le_iff_le_comap, Filter.comap_principal]
    exact le_principal_iff.2 (Eventually.of_forall fun n => ⟨u n, hu n, rfl⟩))
  -- every coordinate of the cluster point is `1/C`
  have val : ∀ k, coord k x = C⁻¹ := by
    intro k
    have cont : Continuous fun y : WeakSpace ℝ X => coord k ((toWeakSpace ℝ X).symm y) := WeakBilin.eval_continuous _ (coord k)
    have cl' := cl.continuousAt_comp cont.continuousAt
    have lim : Tendsto ((fun y : WeakSpace ℝ X => coord k ((toWeakSpace ℝ X).symm y)) ∘ fun n => toWeakSpace ℝ X (u n)) atTop (𝓝 C⁻¹) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop k] with n hn
      show C⁻¹ = coord k (C⁻¹ • Renorm.up j T (s n))
      rw [map_smul]
      show C⁻¹ = C⁻¹ * s n k
      rw [s_apply, if_pos hn, mul_one]
    have : NeBot (𝓝 (coord k x) ⊓ 𝓝 C⁻¹) := cl'.neBot.mono (inf_le_inf_left _ lim)
    exact eq_of_nhds_neBot this
  have z := tends ((Renorm.up j T).symm x)
  have e : (⇑((Renorm.up j T).symm x : Seq0) : ℕ → ℝ) = fun _ => C⁻¹ := funext fun k => val k
  rw [e] at z
  exact (inv_pos.2 C0).ne' (tendsto_nhds_unique tendsto_const_nhds z)

/-- **Axioms 2, 4 and 7 do not imply (H)**: on the ball of this space the axioms hold, the pure states span the
    space, and (H) fails. -/
theorem model_without_H : ∃ A : Postulate (NBall.states X) (NBall.lat X), Submodule.span ℝ (NBall.states X).pure = ⊤ ∧ ¬ A.H := by
  have : Nontrivial X := NBall.nontrivial_of_dim X_dim
  exact ⟨NBall.model X_dim X_smooth, NBall.span_pure, fun h => not_compact ((NBall.H_iff X_dim X_smooth).1 h)⟩

end C0

end ChainLaw
