import Geometry.Proofs.Spaces.InfiniteFaces
import Shared.Space.Dimension

/-!
# The scalars of a model are complete

Let the propositions of a model be the orthoclosed subspaces of a Hermitian space of dimension at least three,
over a division ring `D` that is dense in `K = ℝ`, `ℂ` or `ℍ`.  Then `D = K`.  In a plane `T` with the
orthogonal vectors `e₁`, `e₂` let the atoms `⟨e₁ + e₂ d_i⟩` have `d_i → k`.  Their pure states converge to a
state `û`.  Among the effects that vanish outside `T` the value at `û - (α₁ + α₂)/2` has its maximum at an
extreme point, that is, at a proposition `c ≤ T`, and it is at least `1/2`, because it tends to `1/2` at the
atoms.  So `c` is an atom of `T` that is certain in `û`.  This atom is `⟨e₁ + e₂ k⟩`, and `k` belongs to `D`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

universe u v w

namespace ChainLaw

namespace Postulate

open StateSpace Herm Herm.Closed Scalars

section lattice

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O)

include A in
/-- below a plane there are `0`, atoms and the plane -/
theorem below_plane {T : L} (hT : IsHeightTwo T) {c : L} (hc : c ≤ T) : c = ⊥ ∨ (∃ y : Point L, y.1 = c) ∨ c = T := by
  by_cases c0 : c = ⊥
  · exact .inl c0
  obtain ⟨α, hα, h1⟩ := A.exists_one c0
  obtain ⟨y, rfl⟩ := A.exists_st hα
  have yc : y.1 ≤ c := (A.p_one y c).1 h1
  obtain ⟨y', e1, e2⟩ := A.plane_split hT (yc.trans hc)
  have cov : y.1 ⋖ T := by
    rw [e2]
    refine A.covering fun k => y'.2.1 (le_bot_iff.1 ((le_inf k ?_).trans (O.disj y.1).le))
    rw [e1]; exact inf_le_right
  rcases cov.eq_or_eq yc hc with k | k
  · exact .inr (.inl ⟨y, k.symm⟩)
  · exact .inr (.inr k)

end lattice

variable {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Herm D V}
  {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}

theorem nn_smul {φ : D →+* K} (pos : H.Positive φ) {e : V} (he : e ≠ 0) (v : V) (d : D) : nn H φ e (v <• d) = ‖φ d‖ ^ 2 * nn H φ e v := by
  refine Scalars.real_inj (K := K) ?_
  rw [← nn_eq pos he, hh_smul_right, hh_smul_left pos he, nn_eq pos he, ← Algebra.commutes, mul_assoc, star_mul_self', ← map_mul, mul_comm]

/-- an elementary estimate -/
theorem quot_close {a b B x m γ s s' R c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B) (hx : 0 ≤ x) (m0 : 0 < m) (g0 : 0 ≤ γ) (s1 : 1 ≤ s) (s1' : 1 ≤ s') (sR : s ≤ R) (sR' : s' ≤ R)
    (B2 : B ^ 2 ≤ m * γ) (a2 : a ^ 2 ≤ m * s) (b2 : b ^ 2 ≤ m * s') (ab : |a - b| ≤ B * x) (ss : |s - s'| ≤ c * x) :
    |a ^ 2 / (m * s) - b ^ 2 / (m * s')| ≤ (2 * √(γ * R) + c) * x := by
  have s0 : 0 < s := by linarith
  have s0' : 0 < s' := by linarith
  have R0 : 0 ≤ R := by linarith
  have h1 : B * (a + b) ≤ 2 * m * √(γ * R) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have e : (2 * m * √(γ * R)) ^ 2 = 4 * m ^ 2 * (γ * R) := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [e, mul_pow]
    have q : (a + b) ^ 2 ≤ 4 * (m * R) := by
      have h1 : a ^ 2 ≤ m * R := a2.trans (mul_le_mul_of_nonneg_left sR m0.le)
      have h2 : b ^ 2 ≤ m * R := b2.trans (mul_le_mul_of_nonneg_left sR' m0.le)
      nlinarith [sq_nonneg (a - b)]
    calc B ^ 2 * (a + b) ^ 2 ≤ (m * γ) * (4 * (m * R)) := mul_le_mul B2 q (by positivity) (by positivity)
      _ = 4 * m ^ 2 * (γ * R) := by ring
  have e : a ^ 2 / (m * s) - b ^ 2 / (m * s') = (a - b) * (a + b) / (m * s) + b ^ 2 / (m * s') * ((s' - s) / s) := by field_simp; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have t1 : |(a - b) * (a + b) / (m * s)| ≤ 2 * √(γ * R) * x := by
    rw [abs_div, abs_mul, abs_of_nonneg (add_nonneg ha hb), abs_of_pos (mul_pos m0 s0), div_le_iff₀ (mul_pos m0 s0)]
    have h2 : |a - b| * (a + b) ≤ B * x * (a + b) := mul_le_mul_of_nonneg_right ab (add_nonneg ha hb)
    have h3 : B * x * (a + b) ≤ 2 * m * √(γ * R) * x := by
      have := mul_le_mul_of_nonneg_right h1 hx; linarith
    have h4 : 2 * m * √(γ * R) * x ≤ 2 * √(γ * R) * x * (m * s) := by
      have p : 0 ≤ 2 * √(γ * R) * x * m := by positivity
      nlinarith
    linarith
  have t2 : |b ^ 2 / (m * s') * ((s' - s) / s)| ≤ c * x := by
    have q1 : |b ^ 2 / (m * s')| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]; exact (div_le_one (mul_pos m0 s0')).2 b2
    have q2 : |(s' - s) / s| ≤ c * x := by
      rw [abs_div, abs_of_pos s0, abs_sub_comm]
      exact (div_le_self (abs_nonneg _) s1).trans ss
    rw [abs_mul]
    calc _ ≤ 1 * |(s' - s) / s| := mul_le_mul_of_nonneg_right q1 (abs_nonneg _)
      _ ≤ c * x := by rw [one_mul]; exact q2
  linarith

/-- **the scalars of a model are complete** -/
theorem surjective_of_model [CompleteSpace W] (A : Postulate M (Herm.Closed.ortho H)) {φ : D →+* K} (F : H.FitsAll A.p φ) (dim : 3 ≤ Module.rank Dᵐᵒᵖ V) : Function.Surjective φ := by
  classical
  intro k
  have pos := F.pos
  have dim' : ((3 : ℕ) : Cardinal) ≤ Module.rank Dᵐᵒᵖ V := by exact_mod_cast dim
  -- three orthogonal vectors
  obtain ⟨e₁, h1, -⟩ := H.exists_orth_of_rank (n := 0) ∅ (by simp) (le_trans (by exact_mod_cast (by norm_num : 0 + 1 ≤ 3)) dim')
  obtain ⟨e₂, h2, o2⟩ := H.exists_orth_of_rank (n := 1) {e₁} (by simp) (le_trans (by exact_mod_cast (by norm_num : 1 + 1 ≤ 3)) dim')
  obtain ⟨e₃, h3, o3⟩ := H.exists_orth_of_rank (n := 2) {e₁, e₂} Finset.card_le_two dim'
  have o12 : H.form e₁ e₂ = 0 := o2 _ (by simp)
  have o13 : H.form e₁ e₃ = 0 := o3 _ (by simp)
  have o23 : H.form e₂ e₃ = 0 := o3 _ (by simp)
  have orth : ∀ {x y : V} (hx : x ≠ 0) (hy : y ≠ 0), H.form x y = 0 → (cline H y hy).1 ≤ (Closed.ortho H).perp (cline H x hx).1 := by
    intro x y hx hy h
    refine (cline_le hy).2 fun z hz => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    refine H.symm0 ?_
    have : c • x = x <• c.unop := by rw [MulOpposite.op_unop]
    rw [this, H.smul_right, H.symm0 h, zero_mul]
  -- the plane
  set E1 := cline H e₁ h1
  set E2 := cline H e₂ h2
  set T := E1.1 ⊔ E2.1 with hTdef
  have o21 : E2.1 ≤ (Closed.ortho H).perp E1.1 := orth h1 h2 o12
  have o12' : E1.1 ≤ (Closed.ortho H).perp E2.1 := orth h2 h1 (H.symm0 o12)
  have hT : IsHeightTwo T := ⟨E1.1, E1.2, A.covering fun k => E2.2.1 (le_bot_iff.1 ((le_inf k o21).trans ((Closed.ortho H).disj E1.1).le))⟩
  have T1 : T ≠ ⊤ := by
    intro k
    have h : T ≤ (Closed.ortho H).perp (cline H e₃ h3).1 := sup_le (orth h3 h1 (H.symm0 o13)) (orth h3 h2 (H.symm0 o23))
    rw [k] at h
    exact (cline H e₃ h3).2.1 (le_bot_iff.1 ((le_inf le_rfl (le_top.trans h)).trans ((Closed.ortho H).disj _).le))
  have e1T : e₁ ∈ T.1 := (cline_le h1).1 le_sup_left
  have e2T : e₂ ∈ T.1 := (cline_le h2).1 le_sup_right
  have effT : ∀ w, A.eff T w = A.eff E1.1 w + A.eff E2.1 w := fun w => by rw [hTdef, A.eff_sup o12']; rfl
  -- the numbers
  have h11 : hh H φ e₁ e₁ e₁ = 1 := by unfold hh; rw [show H.form e₁ e₁ = H.q e₁ from rfl, inv_mul_cancel₀ (H.q_ne h1), map_one]
  have h12 : hh H φ e₁ e₁ e₂ = 0 := (hh_zero h1).2 o12
  have n1 : nn H φ e₁ e₁ = 1 := Scalars.real_inj (K := K) (by rw [← nn_eq pos h1, h11, map_one])
  set γ := nn H φ e₁ e₂ with hγ
  have γ0 : 0 < γ := nn_pos pos h1 h2
  let y : D → V := fun d => e₁ + e₂ <• d
  have hy1 : ∀ d, hh H φ e₁ e₁ (y d) = 1 := fun d => by show hh H φ e₁ e₁ (e₁ + e₂ <• d) = 1; rw [hh_add_right, hh_smul_right, h11, h12, zero_mul, add_zero]
  have y0 : ∀ d, y d ≠ 0 := fun d k => by
    have := hy1 d
    rw [k] at this
    have z : hh H φ e₁ e₁ (0 : V) = 0 := (hh_zero h1).2 (H.zero_right _)
    rw [z] at this; exact zero_ne_one this
  have ny : ∀ d, nn H φ e₁ (y d) = 1 + γ * ‖φ d‖ ^ 2 := fun d => by
    show nn H φ e₁ (e₁ + e₂ <• d) = _
    rw [nn_add pos h1 (by rw [H.smul_right, o12, zero_mul]), n1, nn_smul pos h1, mul_comm]
  have hvy : ∀ v d, hh H φ e₁ v (y d) = hh H φ e₁ v e₁ + hh H φ e₁ v e₂ * φ d := fun v d => by
    show hh H φ e₁ v (e₁ + e₂ <• d) = _; rw [hh_add_right, hh_smul_right]
  have val : ∀ {v : V} (hv : v ≠ 0) (d : D), A.p (cline H (y d) (y0 d)) (cline H v hv).1 = ‖hh H φ e₁ v e₁ + hh H φ e₁ v e₂ * φ d‖ ^ 2 / (nn H φ e₁ v * (1 + γ * ‖φ d‖ ^ 2)) := by
    intro v hv d; rw [F.value h1 (y0 d) hv, hvy, ny]
  have sym : ∀ {v w : V} (hv : v ≠ 0) (hw : w ≠ 0), A.p (cline H v hv) (cline H w hw).1 = A.p (cline H w hw) (cline H v hv).1 := by
    intro v w hv hw; rw [F.value h1 hv hw, F.value h1 hw hv, hh_symm pos h1 v w, Scalars.norm_star, mul_comm]
  have bd : ∀ {v w : V} (hv : v ≠ 0) (hw : w ≠ 0), ‖hh H φ e₁ v w‖ ^ 2 ≤ nn H φ e₁ v * nn H φ e₁ w := by
    intro v w hv hw
    have := (A.p_bounds (cline H w hw) (cline H v hv).1).2
    rw [F.value h1 hw hv] at this
    exact (div_le_one (mul_pos (nn_pos pos h1 hv) (nn_pos pos h1 hw))).1 this
  have yT : ∀ d, (cline H (y d) (y0 d)).1 ≤ T := fun d => (cline_le (y0 d)).2 (T.1.add_mem e1T (T.1.smul_mem _ e2T))
  -- a sequence of scalars that converges to `k`
  obtain ⟨x, hx, lim⟩ := mem_closure_iff_seq_limit.1 (F.dense k)
  choose d hd using hx
  have lim : Filter.Tendsto (fun i => φ (d i)) Filter.atTop (nhds k) := by
    have : (fun i => φ (d i)) = x := funext hd
    rw [this]; exact lim
  obtain ⟨R, hR⟩ := (lim.norm).bddAbove_range
  have hR : ∀ i, ‖φ (d i)‖ ≤ R := fun i => hR ⟨i, rfl⟩
  have R0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  let α : ℕ → W := fun i => A.st (cline H (y (d i)) (y0 (d i)))
  set C := 2 * √(γ * (1 + γ * R ^ 2)) + γ * (2 * R) with hC
  have C0 : 0 ≤ C := by positivity
  have close : ∀ i j, ‖α i - α j‖ ≤ 2 * (C * ‖φ (d i) - φ (d j)‖) := by
    intro i j
    refine A.norm_le_of_props T1 (by rw [map_sub, A.π_of_le T (yT _), A.π_of_le T (yT _)]) (by rw [map_sub, pure_e (A.st_pure _), pure_e (A.st_pure _), sub_self]) fun c hc => ?_
    rcases A.below_plane hT hc with rfl | ⟨z, rfl⟩ | rfl
    · rw [A.eff_bot]; show |(0 : ℝ)| ≤ _; rw [abs_zero]; positivity
    · obtain ⟨v, hv, rfl⟩ := exists_cline z
      rw [map_sub]
      show |A.p (cline H (y (d i)) (y0 (d i))) (cline H v hv).1 - A.p (cline H (y (d j)) (y0 (d j))) (cline H v hv).1| ≤ _
      have m0 := nn_pos pos h1 hv
      have hs : ∀ i, 1 + γ * ‖φ (d i)‖ ^ 2 ≤ 1 + γ * R ^ 2 := fun i => by
        have := pow_le_pow_left₀ (norm_nonneg _) (hR i) 2
        have := mul_le_mul_of_nonneg_left this γ0.le
        linarith
      rw [val hv, val hv]
      have ge : ∀ i, 1 ≤ 1 + γ * ‖φ (d i)‖ ^ 2 := fun i => by
        have : 0 ≤ γ * ‖φ (d i)‖ ^ 2 := by positivity
        linarith
      refine quot_close (norm_nonneg _) (norm_nonneg _) (norm_nonneg (hh H φ e₁ v e₂)) (norm_nonneg _) m0 γ0.le (ge i) (ge j) (hs i) (hs j) (bd hv h2) ?_ ?_ ?_ ?_
      · have := bd hv (y0 (d i)); rwa [hvy, ny] at this
      · have := bd hv (y0 (d j)); rwa [hvy, ny] at this
      · refine (abs_norm_sub_norm_le _ _).trans (le_of_eq ?_)
        rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul]
      · have e : 1 + γ * ‖φ (d i)‖ ^ 2 - (1 + γ * ‖φ (d j)‖ ^ 2) = γ * ((‖φ (d i)‖ - ‖φ (d j)‖) * (‖φ (d i)‖ + ‖φ (d j)‖)) := by ring
        rw [e, abs_mul, abs_mul, abs_of_pos γ0, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        have q1 := abs_norm_sub_norm_le (φ (d i)) (φ (d j))
        have q2 : ‖φ (d i)‖ + ‖φ (d j)‖ ≤ 2 * R := by linarith [hR i, hR j]
        have := mul_le_mul q1 q2 (by positivity) (norm_nonneg _)
        have := mul_le_mul_of_nonneg_left this γ0.le
        linarith
    · have t : ∀ i, A.eff T (α i) = 1 := fun i => (A.p_one _ T).2 (yT _)
      rw [map_sub, t, t, sub_self, abs_zero]; positivity
  -- the pure states converge
  obtain ⟨w, hw⟩ : ∃ w, Filter.Tendsto α Filter.atTop (nhds w) := by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 lim.cauchySeq (ε / (2 * C + 1)) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    rw [dist_eq_norm] at h ⊢
    refine (close n N).trans_lt ?_
    have : 2 * (C * ‖φ (d n) - φ (d N)‖) ≤ (2 * C + 1) * ‖φ (d n) - φ (d N)‖ := by nlinarith [norm_nonneg (φ (d n) - φ (d N))]
    refine this.trans_lt ?_
    have := mul_lt_mul_of_pos_left h (show 0 < 2 * C + 1 by positivity)
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  have ev : ∀ f : W →L[ℝ] ℝ, Filter.Tendsto (fun i => f (α i)) Filter.atTop (nhds (f w)) := fun f => (f.continuous.tendsto w).comp hw
  have wc : w ∈ M.cone := M.closed.mem_of_tendsto hw (Filter.Eventually.of_forall fun i => pure_cone (A.st_pure _))
  have wT : A.eff T w = 1 := tendsto_nhds_unique (ev _) (tendsto_const_nhds.congr fun i => ((A.p_one _ T).2 (yT _)).symm)
  -- the atoms of the plane have trace one
  have tr : ∀ z : Point H.Closed, z.1 ≤ T → A.eff z.1 (A.st E1) + A.eff z.1 (A.st E2) = 1 := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := exists_cline z
    have s1 : A.eff (cline H v hv).1 (A.st E1) = A.eff E1.1 (A.st (cline H v hv)) := sym h1 hv
    have s2 : A.eff (cline H v hv).1 (A.st E2) = A.eff E2.1 (A.st (cline H v hv)) := sym h2 hv
    rw [s1, s2, ← effT]; exact (A.p_one _ T).2 hz
  -- the proposition with the largest value
  obtain ⟨c, hc, mx⟩ := A.exists_prop_max T1 (w - (1 / 2 : ℝ) • (A.st E1 + A.st E2))
  have ω : ∀ f : W →L[ℝ] ℝ, f (w - (1 / 2 : ℝ) • (A.st E1 + A.st E2)) = f w - 1 / 2 * (f (A.st E1) + f (A.st E2)) := fun f => by rw [map_sub, map_smul, map_add, smul_eq_mul]
  have low : 1 / 2 ≤ A.eff c (w - (1 / 2 : ℝ) • (A.st E1 + A.st E2)) := by
    have t : Filter.Tendsto (fun i => 1 / 2 - ‖w - α i‖) Filter.atTop (nhds (1 / 2 - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have := (tendsto_const_nhds (x := w)).sub hw
      rw [sub_self] at this
      simpa using this.norm
    rw [sub_zero] at t
    refine le_of_tendsto' t fun i => ?_
    refine le_trans ?_ (mx (A.eff (cline H (y (d i)) (y0 (d i))).1) (A.eff_effect _) fun x hx => (A.p_zero x _).2 (hx.trans ((Closed.ortho H).anti (yT _))))
    rw [ω, tr _ (yT _)]
    have a1 : A.eff (cline H (y (d i)) (y0 (d i))).1 (α i) = 1 := A.st_one _
    have a2 : |A.eff (cline H (y (d i)) (y0 (d i))).1 (w - α i)| ≤ ‖w - α i‖ := by
      refine ((A.eff _).le_opNorm _).trans ?_
      exact mul_le_of_le_one_left (norm_nonneg _) (effect_norm (A.eff_effect _))
    rw [map_sub, a1] at a2
    have := (abs_le.1 a2).1
    linarith
  rw [ω] at low
  -- it is an atom
  rcases A.below_plane hT hc with rfl | ⟨z, rfl⟩ | rfl
  · rw [A.eff_bot] at low
    have low : (1 / 2 : ℝ) ≤ 0 - 1 / 2 * (0 + 0) := low
    norm_num at low
  swap
  · rw [wT, show A.eff T (A.st E1) = 1 from (A.p_one _ T).2 le_sup_left, show A.eff T (A.st E2) = 1 from (A.p_one _ T).2 le_sup_right] at low
    norm_num at low
  rw [tr z hc] at low
  -- its partner is impossible at the limit
  obtain ⟨z', e1, e2⟩ := A.plane_split hT hc
  have zz : z.1 ≤ (Closed.ortho H).perp z'.1 := by
    have := (Closed.ortho H).anti (show z'.1 ≤ (Closed.ortho H).perp z.1 by rw [e1]; exact inf_le_right); rwa [(Closed.ortho H).invol] at this
  have z0 : A.eff z'.1 w = 0 := by
    have h : A.eff T w = A.eff z.1 w + A.eff z'.1 w := by
      conv_lhs => rw [e2, A.eff_sup zz]
      rfl
    have := (A.eff_effect z'.1 w wc).1
    rw [wT] at h; linarith
  have zT : z'.1 ≤ T := by rw [e1]; exact inf_le_left
  obtain ⟨v, hv, rfl⟩ := exists_cline z'
  have m0 := nn_pos pos h1 hv
  have eq : hh H φ e₁ v e₁ + hh H φ e₁ v e₂ * k = 0 := by
    have t1 := ev (A.eff (cline H v hv).1)
    have t2 : Filter.Tendsto (fun i => ‖hh H φ e₁ v e₁ + hh H φ e₁ v e₂ * φ (d i)‖ ^ 2 / (nn H φ e₁ v * (1 + γ * ‖φ (d i)‖ ^ 2))) Filter.atTop
        (nhds (‖hh H φ e₁ v e₁ + hh H φ e₁ v e₂ * k‖ ^ 2 / (nn H φ e₁ v * (1 + γ * ‖k‖ ^ 2)))) := by
      refine ((tendsto_const_nhds.add (tendsto_const_nhds.mul lim)).norm.pow 2).div (tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul (lim.norm.pow 2)))) ?_
      have : 0 ≤ γ * ‖k‖ ^ 2 := by positivity
      exact (mul_pos m0 (by linarith)).ne'
    have := tendsto_nhds_unique (t1.congr fun i => val hv (d i)) t2
    rw [z0] at this
    have p : 0 < nn H φ e₁ v * (1 + γ * ‖k‖ ^ 2) := by
      have : 0 ≤ γ * ‖k‖ ^ 2 := by positivity
      exact mul_pos m0 (by linarith)
    have := (div_eq_zero_iff.1 this.symm).resolve_right p.ne'
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have g2 : hh H φ e₁ v e₂ ≠ 0 := by
    intro g
    rw [g, zero_mul, add_zero] at eq
    have a1 := orth hv h1 ((hh_zero h1).1 eq)
    have a2 := orth hv h2 ((hh_zero h1).1 g)
    exact (cline H v hv).2.1 (le_bot_iff.1 ((le_inf le_rfl (zT.trans (sup_le a1 a2))).trans ((Closed.ortho H).disj _).le))
  refine ⟨-(((H.q e₁)⁻¹ * H.form v e₂)⁻¹ * ((H.q e₁)⁻¹ * H.form v e₁)), ?_⟩
  rw [map_neg, map_mul, map_inv₀]
  show -((hh H φ e₁ v e₂)⁻¹ * hh H φ e₁ v e₁) = k
  have : hh H φ e₁ v e₁ = -(hh H φ e₁ v e₂ * k) := eq_neg_of_add_eq_zero_left eq
  rw [this, mul_neg, neg_neg, inv_mul_cancel_left₀ g2]

end Postulate

end ChainLaw
