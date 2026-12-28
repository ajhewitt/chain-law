import Geometry.Proofs.States.Cone

/-!
# What a no leaves of a pure state is pure: the proof

Three states that exclude one another cannot all move in the same direction (`three`): what one of them loses is room enough for
one of the others, and not for both.  So the states of a frame are connected in pairs only (`split`, `pair_bound`), and what the
no to `x` leaves of another pure state is a positive multiple of a pure state (`purity`).
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.StateCone

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {S : StateCone W}

theorem norm_pure {x : W} (hx : x ∈ S.pure) : ‖x‖ = 1 := by
  have := S.self hx
  rw [real_inner_self_eq_norm_sq] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero).1 this

theorem zero_of_sq {v : W} (h : ⟪v, v⟫_ℝ ≤ 0) : v = 0 := inner_self_eq_zero.1 (le_antisymm h real_inner_self_nonneg)

theorem one_mem {x : W} (hx : x ∈ S.pure) : S.one ∈ S.C := by
  obtain ⟨t, ht, h1, -⟩ := frame_of hx
  have := sum_mem ht (c := fun _ => 1) (fun _ _ => zero_le_one) ⟨x, S.pure_mem hx⟩
  simpa [h1] using this

/-! ### Pure states close to a pure state -/

theorem small [FiniteDimensional ℝ W] {x : W} (hx : x ∈ S.pure) {f : W} (hf : S.T x f = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ g ∈ S.C, ⟪x, g⟫_ℝ ≤ η * ‖g‖ → |⟪f, g⟫_ℝ| ≤ ε * ‖g‖ := by
  have : ProperSpace W := FiniteDimensional.proper_real W
  have hcont : Continuous fun g : W => |⟪f, g⟫_ℝ| := (continuous_const.inner continuous_id).abs
  have hD : IsCompact (Metric.sphere (0 : W) 1 ∩ (S.C ∩ {g | ε ≤ |⟪f, g⟫_ℝ|})) :=
    (isCompact_sphere _ _).inter_right (S.closed.inter (isClosed_le continuous_const hcont))
  obtain ⟨η, hη, h⟩ : ∃ η > 0, ∀ g ∈ S.C, ‖g‖ = 1 → ⟪x, g⟫_ℝ ≤ η → |⟪f, g⟫_ℝ| < ε := by
    rcases (Metric.sphere (0 : W) 1 ∩ (S.C ∩ {g | ε ≤ |⟪f, g⟫_ℝ|})).eq_empty_or_nonempty with he | he
    · refine ⟨1, one_pos, fun g hg hn _ => lt_of_not_ge fun hc => ?_⟩
      exact Set.eq_empty_iff_forall_notMem.1 he g ⟨by simpa using hn, hg, hc⟩
    · obtain ⟨g₀, ⟨-, hg₀, hc₀⟩, hmin⟩ := hD.exists_isMinOn he
        (continuous_const.inner continuous_id : Continuous fun g : W => ⟪x, g⟫_ℝ).continuousOn
      have hpos : 0 < ⟪x, g₀⟫_ℝ := by
        refine lt_of_le_of_ne (S.nonneg (S.pure_mem hx) hg₀) fun h0 => ?_
        have h1 : ⟪f, g₀⟫_ℝ = 0 := by rw [← S.T_fix hx hg₀ h0.symm, ← S.T_symm hx, hf, inner_zero_left]
        simp only [Set.mem_ofPred_eq, h1, abs_zero] at hc₀
        linarith
      refine ⟨⟪x, g₀⟫_ℝ / 2, by linarith, fun g hg hn hle => lt_of_not_ge fun hc => ?_⟩
      have := hmin (show g ∈ _ from ⟨by simpa using hn, hg, hc⟩)
      simp only [Set.mem_ofPred_eq] at this
      linarith
  refine ⟨η, hη, fun g hg hle => ?_⟩
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  have hn : 0 < ‖g‖ := norm_pos_iff.2 hg0
  have h1 := h (‖g‖⁻¹ • g) (S.smul_mem (inv_nonneg.2 hn.le) hg) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    (by rw [real_inner_smul_right, inv_mul_le_iff₀ hn]; linarith)
  rw [real_inner_smul_right, abs_mul, abs_inv, abs_norm, inv_mul_lt_iff₀ hn] at h1
  linarith

theorem tangent [FiniteDimensional ℝ W] {x : W} (hx : x ∈ S.pure) {f : W} (hf : S.T x f = 0) (hxf : ⟪x, f⟫_ℝ = 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ → ∃ s ∈ S.pure, ‖s - x - δ • f‖ ≤ ε * δ := by
  obtain ⟨η, hη, hsm⟩ := small hx hf (show 0 < ε / 4 by linarith)
  set F := ‖f‖ with hF
  have hF0 : 0 ≤ F := norm_nonneg f
  refine ⟨min (η / (2 * F + 1)) (ε / (8 * (F ^ 2 + 1))), lt_min (by positivity) (by positivity), fun δ hδ hlt => ?_⟩
  have hd1 : 2 * δ * F ≤ η := by
    have := (lt_div_iff₀ (by positivity)).1 (hlt.trans_le (min_le_left _ _))
    nlinarith
  have hd2 : 8 * δ * F ^ 2 ≤ ε := by
    have := (lt_div_iff₀ (by positivity)).1 (hlt.trans_le (min_le_right _ _))
    nlinarith
  obtain ⟨s, hs, a, r, hr, w, hw, e, hsr, hsw, hrw, hmax⟩ := top hx (x + δ • f)
  refine ⟨s, hs, ?_⟩
  have hff : ⟪f, f⟫_ℝ = F ^ 2 := real_inner_self_eq_norm_sq f
  have hss := S.self hs
  have hxx := S.self hx
  have hvx : ⟪x + δ • f, x⟫_ℝ = 1 := by rw [inner_add_left, real_inner_smul_left, real_inner_comm, hxx, real_inner_comm, hxf]; ring
  have ha1 : 1 ≤ a := by have := hmax x (S.pure_mem hx); rwa [hvx, S.one_pure hx, mul_one] at this
  have hvs : ⟪x + δ • f, s⟫_ℝ = a := by
    rw [e, inner_sub_left, inner_add_left, real_inner_smul_left, hss, real_inner_comm, hsr, real_inner_comm, hsw]; ring
  have hvv : ⟪x + δ • f, x + δ • f⟫_ℝ = 1 + δ ^ 2 * F ^ 2 := by
    rw [inner_add_right, hvx, real_inner_smul_right, inner_add_left, hxf, real_inner_smul_left, hff]; ring
  have hvsn : ‖x + δ • f - s‖ ^ 2 = 2 + δ ^ 2 * F ^ 2 - 2 * a := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, hvv, hvs, real_inner_comm, hvs, hss]; ring
  have h1 : ‖x + δ • f - s‖ ≤ δ * F := le_of_not_gt fun h => by nlinarith [mul_nonneg hδ.le hF0]
  have hdf : ‖δ • f‖ = δ * F := by rw [norm_smul, Real.norm_of_nonneg hδ.le]
  have hxs : ‖x - s‖ ≤ 2 * δ * F := by
    have : x - s = (x + δ • f - s) - δ • f := by abel
    rw [this]
    exact (norm_sub_le _ _).trans (by rw [hdf]; linarith)
  have hle : ∀ g ∈ S.C, ⟪s, g⟫_ℝ = 0 → |⟪f, g⟫_ℝ| ≤ ε / 4 * ‖g‖ := fun g hg h0 => hsm g hg (by
    have : ⟪x, g⟫_ℝ = ⟪x - s, g⟫_ℝ := by rw [inner_sub_left, h0, sub_zero]
    rw [this]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hxs.trans hd1) (norm_nonneg g)))
  have hw1 : ‖w‖ ≤ δ * ε / 4 := by
    have e1 : ⟪x, w⟫_ℝ + δ * ⟪f, w⟫_ℝ = -‖w‖ ^ 2 := by
      rw [← real_inner_smul_left, ← inner_add_left, e, inner_sub_left, inner_add_left, real_inner_smul_left, hsw, hrw,
        real_inner_self_eq_norm_sq]; ring
    have e2 := S.nonneg (S.pure_mem hx) hw
    have e3 := (abs_le.1 (hle w hw hsw)).1
    refine le_of_not_gt fun h => ?_
    nlinarith [norm_nonneg w, mul_le_mul_of_nonneg_left e3 hδ.le, mul_pos hδ hε]
  have hr1 : ‖r‖ ≤ 2 * δ ^ 2 * F ^ 2 + δ * ε / 4 := by
    have e1 : ⟪x, r⟫_ℝ + δ * ⟪f, r⟫_ℝ = ‖r‖ ^ 2 := by
      rw [← real_inner_smul_left, ← inner_add_left, e, inner_sub_left, inner_add_left, real_inner_smul_left, hsr,
        real_inner_comm r w, hrw, real_inner_self_eq_norm_sq]; ring
    have e2 := mono hs hr hsr (S.pure_mem hx)
    rw [S.one_pure hx, real_inner_comm] at e2
    have e4 : ‖x - s‖ ^ 2 = 2 - 2 * ⟪s, x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right, hxx, hss, real_inner_comm s x]; ring
    have e5 : 1 - ⟪s, x⟫_ℝ ≤ 2 * δ ^ 2 * F ^ 2 := by nlinarith [norm_nonneg (x - s), mul_nonneg hδ.le hF0]
    have e3 := (abs_le.1 (hle r hr hsr)).2
    refine le_of_not_gt fun h => ?_
    nlinarith [norm_nonneg r, mul_le_mul_of_nonneg_left e3 hδ.le, mul_le_mul_of_nonneg_left e5 (norm_nonneg r),
      mul_pos hδ hε, sq_nonneg (δ * F)]
  have hfin : s - x - δ • f = -((a - 1) • s + r - w) := by
    have : x + δ • f - s = (a - 1) • s + r - w := by rw [e, sub_smul, one_smul]; abel
    rw [← this]; abel
  rw [hfin, norm_neg]
  have h2 : ‖(a - 1) • s + r - w‖ ≤ (a - 1) + ‖r‖ + ‖w‖ := by
    refine (norm_sub_le _ _).trans (add_le_add_left ((norm_add_le _ _).trans ?_) _)
    rw [norm_smul, norm_pure hs, mul_one, Real.norm_of_nonneg (by linarith)]
  nlinarith [sq_nonneg ‖x + δ • f - s‖, mul_le_mul_of_nonneg_left hd2 hδ.le, mul_pos hδ hε]

/-! ### Three pure states -/

theorem three_aux {x y z p a b c : W} (hxy : ⟪x, y⟫_ℝ = 0) (hxz : ⟪x, z⟫_ℝ = 0) (hx : ⟪x, x⟫_ℝ = 1) (hy : ⟪y, y⟫_ℝ = 1)
    (hz : ⟪z, z⟫_ℝ = 1) (h1 : ⟪x + p + a, x + p + a⟫_ℝ = 1) (h2 : ⟪y - p + b, y - p + b⟫_ℝ = 1)
    (h3 : ⟪z - p + c, z - p + c⟫_ℝ = 1) (g1 : ⟪x + p + a, y⟫_ℝ + ⟪x + p + a, z⟫_ℝ ≤ 1 - ⟪x + p + a, x⟫_ℝ)
    (g2 : ⟪x, y - p + b⟫_ℝ ≤ 1 - ⟪y, y - p + b⟫_ℝ) (g3 : ⟪x, z - p + c⟫_ℝ ≤ 1 - ⟪z, z - p + c⟫_ℝ)
    (k1 : 0 ≤ ⟪x + p + a, y - p + b⟫_ℝ) (k2 : 0 ≤ ⟪x + p + a, z - p + c⟫_ℝ) :
    ⟪p, p⟫_ℝ / 2 ≤ -⟪p, a⟫_ℝ + (⟪a, a⟫_ℝ + ⟪b, b⟫_ℝ + ⟪c, c⟫_ℝ) / 2 + ⟪a, b⟫_ℝ + ⟪a, c⟫_ℝ := by
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right] at *
  linarith [real_inner_comm x p, real_inner_comm x a, real_inner_comm y p, real_inner_comm y b, real_inner_comm z p,
    real_inner_comm z c, real_inner_comm p a, real_inner_comm p b, real_inner_comm p c]

/-- **Three states that exclude one another cannot all move in the same direction.** -/
theorem three [FiniteDimensional ℝ W] {x y z : W} (hx : x ∈ S.pure) (hy : y ∈ S.pure) (hz : z ∈ S.pure)
    (hxy : ⟪x, y⟫_ℝ = 0) (hxz : ⟪x, z⟫_ℝ = 0) (hyz : ⟪y, z⟫_ℝ = 0) {f : W} (h1 : S.T x f = 0) (h2 : S.T y f = 0)
    (h3 : S.T z f = 0) : f = 0 := by
  by_contra hne
  have hF : 0 < ‖f‖ := norm_pos_iff.2 hne
  have hyx : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm, hxy]
  have hzx : ⟪z, x⟫_ℝ = 0 := by rw [real_inner_comm, hxz]
  have fx : ⟪x, f⟫_ℝ = 0 := by rw [← T_pure hy hx hyx, S.T_symm hy, h2, inner_zero_right]
  have fy : ⟪y, -f⟫_ℝ = 0 := by rw [← T_pure hx hy hxy, S.T_symm hx, map_neg, h1, neg_zero, inner_zero_right]
  have fz : ⟪z, -f⟫_ℝ = 0 := by rw [← T_pure hx hz hxz, S.T_symm hx, map_neg, h1, neg_zero, inner_zero_right]
  have hε : 0 < ‖f‖ / 100 := by positivity
  obtain ⟨d1, hd1, H1⟩ := tangent hx h1 fx hε
  obtain ⟨d2, hd2, H2⟩ := tangent hy (f := -f) (by rw [map_neg, h2, neg_zero]) fy hε
  obtain ⟨d3, hd3, H3⟩ := tangent hz (f := -f) (by rw [map_neg, h3, neg_zero]) fz hε
  obtain ⟨δ, hδ, hlt⟩ := exists_between (lt_min hd1 (lt_min hd2 hd3))
  obtain ⟨s1, hs1, n1⟩ := H1 δ hδ (hlt.trans_le (min_le_left _ _))
  obtain ⟨s2, hs2, n2⟩ := H2 δ hδ (hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨s3, hs3, n3⟩ := H3 δ hδ (hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  set a := s1 - x - δ • f with ha
  set b := s2 - y - δ • -f with hb
  set c := s3 - z - δ • -f with hc
  have e1 : s1 = x + δ • f + a := by rw [ha]; abel
  have e2 : s2 = y - δ • f + b := by rw [hb, smul_neg]; abel
  have e3 : s3 = z - δ • f + c := by rw [hc, smul_neg]; abel
  have hrest : S.one - z - y - x ∈ S.C := by
    have := S.T_mem hx (S.T_mem hy (S.T_mem hz (one_mem hx)))
    rwa [S.T_one hz, map_sub, S.T_one hy, T_pure hy hz hyz, map_sub, map_sub, S.T_one hx, T_pure hx hy hxy, T_pure hx hz hxz,
      show S.one - x - y - z = S.one - z - y - x by abel] at this
  have g1 : ⟪s1, y⟫_ℝ + ⟪s1, z⟫_ℝ ≤ 1 - ⟪s1, x⟫_ℝ := by
    have := S.nonneg (S.pure_mem hs1) hrest
    rw [inner_sub_right, inner_sub_right, inner_sub_right, real_inner_comm, S.one_pure hs1] at this
    linarith
  have g2 : ⟪x, s2⟫_ℝ ≤ 1 - ⟪y, s2⟫_ℝ := by
    have := mono hy (S.pure_mem hx) hyx (S.pure_mem hs2)
    rwa [norm_pure hx, one_mul, S.one_pure hs2] at this
  have g3 : ⟪x, s3⟫_ℝ ≤ 1 - ⟪z, s3⟫_ℝ := by
    have := mono hz (S.pure_mem hx) hzx (S.pure_mem hs3)
    rwa [norm_pure hx, one_mul, S.one_pure hs3] at this
  have key := three_aux (p := δ • f) (a := a) (b := b) (c := c) hxy hxz (S.self hx) (S.self hy) (S.self hz)
    (e1 ▸ S.self hs1) (e2 ▸ S.self hs2) (e3 ▸ S.self hs3) (e1 ▸ g1) (e2 ▸ g2) (e3 ▸ g3)
    (by rw [← e1, ← e2]; exact S.nonneg (S.pure_mem hs1) (S.pure_mem hs2))
    (by rw [← e1, ← e3]; exact S.nonneg (S.pure_mem hs1) (S.pure_mem hs3))
  have hp : ‖δ • f‖ = δ * ‖f‖ := by rw [norm_smul, Real.norm_of_nonneg hδ.le]
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp] at key
  have k1 := (abs_le.1 (abs_real_inner_le_norm (δ • f) a)).1
  rw [hp] at k1
  have k2 := real_inner_le_norm a b
  have k3 := real_inner_le_norm a c
  set e := ‖f‖ / 100 * δ with he
  have he0 : 0 < e := by positivity
  have hq : δ * ‖f‖ = 100 * e := by rw [he]; ring
  rw [hq] at key k1
  have q1 : ‖a‖ ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (norm_nonneg a) n1 2
  have q2 : ‖b‖ ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (norm_nonneg b) n2 2
  have q3 : ‖c‖ ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ (norm_nonneg c) n3 2
  have q4 : ‖a‖ * ‖b‖ ≤ e * e := mul_le_mul n1 n2 (norm_nonneg b) he0.le
  have q5 : ‖a‖ * ‖c‖ ≤ e * e := mul_le_mul n1 n3 (norm_nonneg c) he0.le
  have q6 : 100 * e * ‖a‖ ≤ 100 * e * e := mul_le_mul_of_nonneg_left n1 (by positivity)
  nlinarith

/-! ### What the no to `x` takes away -/

/-- a vector that the noes to all other members of a frame leave as it is -/
theorem fixed {t : Finset W} (ht : S.Excl t) (h1 : ∑ x ∈ t, x = S.one) {x : W} (hx : x ∈ t) {r : W}
    (hr : ∀ k ∈ t, k ≠ x → S.T k r = r) : r = ⟪x, r⟫_ℝ • x := by
  have hxp := ht.1 x hx
  -- for vectors of the cone
  have pos : ∀ g ∈ S.C, (∀ k ∈ t, k ≠ x → ⟪k, g⟫_ℝ = 0) → g = ⟪x, g⟫_ℝ • x := fun g hg h0 => by
    have e1 : ⟪S.one, g⟫_ℝ = ⟪x, g⟫_ℝ := by
      rw [← h1, _root_.sum_inner]
      exact Finset.sum_eq_single_of_mem x hx fun k hk hne => h0 k hk hne
    have e2 : ‖g‖ ≤ ⟪x, g⟫_ℝ := e1 ▸ norm_le hg
    have e3 : ⟪g - ⟪x, g⟫_ℝ • x, g - ⟪x, g⟫_ℝ • x⟫_ℝ = ‖g‖ ^ 2 - ⟪x, g⟫_ℝ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_left, S.self hxp, real_inner_comm x g, real_inner_self_eq_norm_sq]; ring
    have e4 : ⟪g - ⟪x, g⟫_ℝ • x, g - ⟪x, g⟫_ℝ • x⟫_ℝ ≤ 0 := by rw [e3]; nlinarith [norm_nonneg g]
    exact sub_eq_zero.1 (zero_of_sq e4)
  -- `r` is a difference of two orthogonal vectors of the cone
  obtain ⟨p, hp, w, hw, e, hpw⟩ : ∃ p ∈ S.C, ∃ w ∈ S.C, r = p - w ∧ ⟪p, w⟫_ℝ = 0 := by
    obtain ⟨u, c, hu, ho, -, e⟩ := S.spec r
    have hE : S.Excl u := ⟨hu, ho⟩
    refine ⟨∑ y ∈ u, max (c y) 0 • y, sum_mem hE (fun _ _ => le_max_right _ _) ⟨x, S.pure_mem hxp⟩,
      ∑ y ∈ u, max (-c y) 0 • y, sum_mem hE (fun _ _ => le_max_right _ _) ⟨x, S.pure_mem hxp⟩, ?_, ?_⟩
    · rw [← Finset.sum_sub_distrib, e]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← sub_smul]
      congr 1
      rcases le_total 0 (c y) with h | h
      · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [inner_sums hE]
      refine Finset.sum_eq_zero fun y _ => ?_
      rcases le_total 0 (c y) with h | h
      · rw [max_eq_right (show -c y ≤ 0 by linarith), mul_zero]
      · rw [max_eq_right h, zero_mul]
  have stay : ∀ {k g g' : W}, k ∈ S.pure → g ∈ S.C → g' ∈ S.C → ⟪g, g'⟫_ℝ = 0 → S.T k (g - g') = g - g' → S.T k g = g := by
    intro k g g' hk hg hg' h0 h
    have a1 : ⟪g, S.T k g⟫_ℝ - ⟪g, S.T k g'⟫_ℝ = ⟪g, g⟫_ℝ := by rw [← inner_sub_right, ← map_sub, h, inner_sub_right, h0, sub_zero]
    have a2 := S.nonneg hg (S.T_mem hk hg')
    have a3 : ⟪g - S.T k g, g - S.T k g⟫_ℝ ≤ 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, T_sq hk]; linarith [real_inner_comm g (S.T k g)]
    exact (sub_eq_zero.1 (zero_of_sq a3)).symm
  have hp1 : p = ⟪x, p⟫_ℝ • x := pos p hp fun k hk hne => by
    rw [← stay (ht.1 k hk) hp hw hpw (e ▸ hr k hk hne), T_orth (ht.1 k hk)]
  have hw1 : w = ⟪x, w⟫_ℝ • x := pos w hw fun k hk hne => by
    rw [← stay (ht.1 k hk) hw hp (by rw [real_inner_comm, hpw]) (by rw [← neg_sub p w, ← e, map_neg, hr k hk hne]),
      T_orth (ht.1 k hk)]
  rw [e, inner_sub_right, sub_smul, ← hp1, ← hw1]

variable [FiniteDimensional ℝ W]

/-- two noes besides the one to `x` take nothing away together that the no to `x` takes away -/
theorem pair_zero {x j k : W} (hx : x ∈ S.pure) (hj : j ∈ S.pure) (hk : k ∈ S.pure) (hxj : ⟪x, j⟫_ℝ = 0) (hxk : ⟪x, k⟫_ℝ = 0)
    (hjk : ⟪j, k⟫_ℝ = 0) {w : W} (hw : S.T x w = 0) : S.T k (w - S.T j w) = w - S.T j w := by
  have h := three hx hj hk hxj hxk hjk (f := (w - S.T j w) - S.T k (w - S.T j w))
    (by rw [map_sub, comm hx hk hxk, map_sub, comm hx hj hxj, hw]; simp)
    (by rw [map_sub, comm hj hk hjk, map_sub, T_idem hj]; simp)
    (by rw [map_sub, T_idem hk, sub_self])
  exact (sub_eq_zero.1 h).symm

open Classical in
/-- the parts of a vector that the no to `x` takes away -/
theorem split {t : Finset W} (ht : S.Excl t) (h1 : ∑ x ∈ t, x = S.one) {x : W} (hx : x ∈ t) {w : W} (hw : S.T x w = 0) :
    w = ⟪x, w⟫_ℝ • x + ∑ j ∈ t.erase x, (w - S.T j w) := by
  have hxp := ht.1 x hx
  set r := w - ∑ j ∈ t.erase x, (w - S.T j w) with hr
  have hfix : r = ⟪x, r⟫_ℝ • x := fixed ht h1 hx fun k hk hne => by
    have hkm : k ∈ t.erase x := Finset.mem_erase.2 ⟨hne, hk⟩
    rw [hr, map_sub, map_sum, ← Finset.add_sum_erase _ _ hkm, ← Finset.add_sum_erase _ (fun j => w - S.T j w) hkm, map_sub,
      T_idem (ht.1 k hk), sub_self, zero_add]
    rw [Finset.sum_congr rfl fun j hj => ?_]
    · abel
    · have hj' := Finset.mem_of_mem_erase hj
      have hjt := (Finset.mem_erase.1 hj').2
      exact pair_zero hxp (ht.1 j hjt) (ht.1 k hk) (ht.2 x hx j hjt (Finset.mem_erase.1 hj').1.symm) (ht.2 x hx k hk hne.symm)
        (ht.2 j hjt k hk (Finset.ne_of_mem_erase hj)) hw
  have hin : ⟪x, r⟫_ℝ = ⟪x, w⟫_ℝ := by
    rw [hr, inner_sub_right, _root_.inner_sum, Finset.sum_eq_zero, sub_zero]
    intro j hj
    have hjt := (Finset.mem_erase.1 hj).2
    rw [inner_sub_right, ← S.T_symm (ht.1 j hjt), T_pure (ht.1 j hjt) hxp (ht.2 j hjt x hx (Finset.mem_erase.1 hj).1), sub_self]
  rw [← hin, ← hfix, hr, sub_add_cancel]

/-- the part between `x` and `j` of a vector of the cone -/
theorem pair_bound {t : Finset W} (ht : S.Excl t) (h1 : ∑ x ∈ t, x = S.one) {x j : W} (hx : x ∈ t) (hj : j ∈ t) (hne : j ≠ x)
    {y : W} (hy : y ∈ S.C) :
    ‖(y - S.T x y) - S.T j (y - S.T x y)‖ ^ 2 ≤ 2 * ⟪x, y⟫_ℝ * ⟪j, y⟫_ℝ := by
  classical
  have hxp := ht.1 x hx
  have hjp := ht.1 j hj
  have hxj := ht.2 x hx j hj hne.symm
  have hjx := ht.2 j hj x hx hne
  -- the noes to all others change neither this part nor the weights of `x` and `j`
  have key : ∀ u : Finset W, u ⊆ t → x ∉ u → j ∉ u → ∃ v ∈ S.C, ⟪x, v⟫_ℝ = ⟪x, y⟫_ℝ ∧ ⟪j, v⟫_ℝ = ⟪j, y⟫_ℝ ∧
      (∀ k ∈ u, ⟪k, v⟫_ℝ = 0) ∧ (v - S.T x v) - S.T j (v - S.T x v) = (y - S.T x y) - S.T j (y - S.T x y) := by
    intro u
    induction u using Finset.induction_on with
    | empty => exact fun _ _ _ => ⟨y, hy, rfl, rfl, by simp, rfl⟩
    | insert k u hku ih =>
      intro hut hxu hju
      obtain ⟨v, hv, e1, e2, e3, e4⟩ := ih ((Finset.subset_insert k u).trans hut) (fun h => hxu (Finset.mem_insert_of_mem h))
        (fun h => hju (Finset.mem_insert_of_mem h))
      have hkt : k ∈ t := hut (Finset.mem_insert_self k u)
      have hkp := ht.1 k hkt
      have hkx : k ≠ x := fun h => hxu (h ▸ Finset.mem_insert_self k u)
      have hkj : k ≠ j := fun h => hju (h ▸ Finset.mem_insert_self k u)
      refine ⟨S.T k v, S.T_mem hkp hv, ?_, ?_, ?_, ?_⟩
      · rw [← S.T_symm hkp, T_pure hkp hxp (ht.2 k hkt x hx hkx), e1]
      · rw [← S.T_symm hkp, T_pure hkp hjp (ht.2 k hkt j hj hkj), e2]
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | hi'
        · exact T_orth hkp v
        · have hit := hut hi
          rw [← S.T_symm hkp, T_pure hkp (ht.1 i hit) (ht.2 k hkt i hit fun h => hku (h ▸ hi')), e3 i hi']
      · rw [← e4]
        have hw0 : S.T x (v - S.T x v) = 0 := by rw [map_sub, T_idem hxp, sub_self]
        have h := pair_zero hxp hjp hkp hxj (ht.2 x hx k hkt hkx.symm) (ht.2 j hj k hkt hkj.symm) hw0
        rw [map_sub, map_sub, ← comm hxp hkp (ht.2 x hx k hkt hkx.symm), ← comm hjp hkp (ht.2 j hj k hkt hkj.symm), map_sub,
          ← comm hxp hkp (ht.2 x hx k hkt hkx.symm)] at h
        rw [← h, map_sub]
  obtain ⟨v, hv, e1, e2, e3, e4⟩ := key ((t.erase x).erase j) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    (fun h => Finset.notMem_erase x t (Finset.mem_of_mem_erase h)) (Finset.notMem_erase j _)
  have hw0 : S.T x (v - S.T x v) = 0 := by rw [map_sub, T_idem hxp, sub_self]
  have hsum : ⟪S.one, v⟫_ℝ = ⟪x, y⟫_ℝ + ⟪j, y⟫_ℝ := by
    rw [← h1, _root_.sum_inner, ← Finset.add_sum_erase t _ hx, ← Finset.add_sum_erase (t.erase x) _ (Finset.mem_erase.2 ⟨hne, hj⟩),
      e1, e2, Finset.sum_eq_zero e3, add_zero]
  have hnv : ‖v‖ ≤ ⟪x, y⟫_ℝ + ⟪j, y⟫_ℝ := hsum ▸ norm_le hv
  set n := (v - S.T x v) - S.T j (v - S.T x v) with hn
  have hxw : ⟪x, v - S.T x v⟫_ℝ = ⟪x, y⟫_ℝ := by rw [inner_sub_right, T_orth hxp, sub_zero, e1]
  have hq : v - S.T x v = ⟪x, y⟫_ℝ • x + n := by
    have h := split ht h1 hx hw0
    rw [hxw, Finset.sum_eq_single_of_mem j (Finset.mem_erase.2 ⟨hne, hj⟩)] at h
    · exact h
    · intro k hk hkj
      obtain ⟨hkx, hkt⟩ := Finset.mem_erase.1 hk
      have hkv : S.T k v = v := S.T_fix (ht.1 k hkt) hv (e3 k (Finset.mem_erase.2 ⟨hkj, Finset.mem_erase.2 ⟨hkx, hkt⟩⟩))
      rw [map_sub, ← comm hxp (ht.1 k hkt) (ht.2 x hx k hkt hkx.symm), hkv, sub_self]
  have hxn : ⟪x, n⟫_ℝ = 0 := by
    have := hxw
    rw [hq, inner_add_right, real_inner_smul_right, S.self hxp] at this
    linarith
  have hnx : ⟪n, x⟫_ℝ = 0 := by rw [real_inner_comm, hxn]
  have a1 : ‖v - S.T x v‖ ^ 2 = ⟪x, y⟫_ℝ ^ 2 + ‖n‖ ^ 2 := by
    rw [hq, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, S.self hxp, hxn, hnx, real_inner_self_eq_norm_sq]; ring
  have a2 : ‖v‖ ^ 2 = ‖S.T x v‖ ^ 2 + ‖v - S.T x v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_sub_right, T_sq hxp, real_inner_comm v (S.T x v)]; ring
  have a3 : ⟪j, y⟫_ℝ ≤ ‖S.T x v‖ := by
    have : ⟪j, S.T x v⟫_ℝ = ⟪j, y⟫_ℝ := by rw [← S.T_symm hxp, T_pure hxp hjp hxj, e2]
    rw [← this]
    simpa [norm_pure hjp] using real_inner_le_norm j (S.T x v)
  have a4 := S.nonneg (S.pure_mem hjp) hy
  have a5 := S.nonneg (S.pure_mem hxp) hy
  rw [← e4]
  nlinarith [norm_nonneg v, norm_nonneg (S.T x v)]

/-! ### The result -/

omit [FiniteDimensional ℝ W] in
theorem take_sq {j : W} (hj : j ∈ S.pure) (w : W) : ⟪w - S.T j w, w⟫_ℝ = ‖w - S.T j w‖ ^ 2 := by
  have h : ⟪w - S.T j w, S.T j w⟫_ℝ = 0 := by rw [inner_sub_left, T_sq hj, sub_self]
  rw [← real_inner_self_eq_norm_sq, inner_sub_right (w - S.T j w), h, sub_zero]

/-- **What the no to `x` leaves of another pure state is pure.** -/
theorem purity {x y : W} (hx : x ∈ S.pure) (hy : y ∈ S.pure) (hne : x ≠ y) :
    ⟪x, y⟫_ℝ < 1 ∧ ∃ z ∈ S.pure, S.T x y = (1 - ⟪x, y⟫_ℝ) • z := by
  classical
  obtain ⟨t, ht, h1, hxt⟩ := frame_of hx
  set p := ⟪x, y⟫_ℝ with hp
  have hp0 : 0 ≤ p := S.nonneg (S.pure_mem hx) (S.pure_mem hy)
  have hp1 : p < 1 := by
    have h : 0 < ⟪x - y, x - y⟫_ℝ := real_inner_self_pos.2 (sub_ne_zero.2 hne)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, S.self hx, S.self hy, real_inner_comm x y] at h
    linarith
  refine ⟨hp1, ?_⟩
  set w := y - S.T x y with hw
  have hw0 : S.T x w = 0 := by rw [hw, map_sub, T_idem hx, sub_self]
  have hxw : ⟪x, w⟫_ℝ = p := by rw [hw, inner_sub_right, T_orth hx, sub_zero]
  have hsum : ∑ j ∈ t.erase x, ⟪j, y⟫_ℝ = 1 - p := by
    have : ⟪S.one, y⟫_ℝ = 1 := S.one_pure hy
    rw [← h1, _root_.sum_inner, ← Finset.add_sum_erase t _ hxt] at this
    linarith
  have hwsq : ‖w‖ ^ 2 ≤ p ^ 2 + 2 * p * (1 - p) := by
    have e : ⟪w, w⟫_ℝ = p * p + ∑ j ∈ t.erase x, ‖w - S.T j w‖ ^ 2 := by
      have e0 : ⟪w, w⟫_ℝ = ⟪⟪x, w⟫_ℝ • x + ∑ j ∈ t.erase x, (w - S.T j w), w⟫_ℝ := by rw [← split ht h1 hxt hw0]
      rw [e0, inner_add_left, real_inner_smul_left, _root_.sum_inner, hxw]
      exact congrArg _ (Finset.sum_congr rfl fun j hj => take_sq (ht.1 j (Finset.mem_erase.1 hj).2) w)
    have h3 : ∑ j ∈ t.erase x, ‖w - S.T j w‖ ^ 2 ≤ ∑ j ∈ t.erase x, 2 * p * ⟪j, y⟫_ℝ := Finset.sum_le_sum fun j hj =>
      pair_bound ht h1 hxt (Finset.mem_erase.1 hj).2 (Finset.mem_erase.1 hj).1 (S.pure_mem hy)
    rw [← Finset.mul_sum, hsum] at h3
    rw [← real_inner_self_eq_norm_sq, e]
    linarith [sq p]
  have hsq : ‖S.T x y‖ ^ 2 = 1 - ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, hw, inner_sub_left, inner_sub_right, inner_sub_right, T_sq hx,
      real_inner_comm y (S.T x y), S.self hy]; ring
  have hwt : ⟪S.one, S.T x y⟫_ℝ = 1 - p := by rw [one_T hx, S.one_pure hy]
  have hle : ‖S.T x y‖ ≤ 1 - p := hwt ▸ norm_le (S.T_mem hx (S.pure_mem hy))
  have heq : ‖S.T x y‖ ^ 2 = (1 - p) ^ 2 := le_antisymm (pow_le_pow_left₀ (norm_nonneg _) hle 2) (by nlinarith)
  have hq : 0 < 1 - p := by linarith
  have hz : (1 - p)⁻¹ • S.T x y ∈ S.C := S.smul_mem (inv_nonneg.2 hq.le) (S.T_mem hx (S.pure_mem hy))
  obtain ⟨u, hu, -, hzu⟩ := mem_frame hz
    (by rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, heq]; field_simp)
    (by rw [real_inner_smul_right, hwt, inv_mul_cancel₀ hq.ne'])
  exact ⟨_, hu.1 _ hzu, by rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul]⟩

end ChainLaw.StateCone
