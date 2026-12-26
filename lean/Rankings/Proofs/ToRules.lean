import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Rankings.Proofs.Weight
import Shared.Space.ClosedRays

/-!
# From the space to the rules

`Rankings.hilbert_space`, from the space to the rules: if the states are the
rays of a `C`-space as in `Excl.IsSpace`, the Born ranking satisfies (R1)–(R6).
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped RightActions

namespace ChainLaw.Excl

open Herm

variable {X : Type u} {E : Excl X} {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} {C : Subfield K} {H₀ : AddSubgroup V} {φ : X → V}

namespace IsSpace

variable (M : E.IsSpace H C H₀ φ)

include M

omit [Scalars K] in
theorem co_mem {u v : V} (hu : u ∈ H₀) (hv : v ∈ H₀) : H.co u v ∈ C :=
  mul_mem (inv_mem (M.form_mem u hu u hu)) (M.form_mem u hu v hv)

omit [Scalars K] in
theorem rest_mem {u v : V} (hu : u ∈ H₀) (hv : v ∈ H₀) : H.rest u v ∈ H₀ :=
  sub_mem hv (M.smul_mem u hu _ (M.co_mem hu hv))

/-- the Born weight as a weight of rays -/
theorem bw_eq (x y : X) : bw H φ x y = H.pr (line K (φ x) (M.mem x).2) (line K (φ y) (M.mem y).2) := by
  rw [pr_line]; rfl

theorem bw_self (x : X) : bw H φ x x = 1 := by rw [M.bw_eq]; exact pr_self M.inner _
theorem bw_comm (x y : X) : bw H φ x y = bw H φ y x := by rw [M.bw_eq, M.bw_eq, pr_comm]
theorem bw_le_one (x y : X) : bw H φ x y ≤ 1 := by rw [M.bw_eq]; exact pr_le_one M.inner _ _

omit [Scalars K] in
theorem ray_ne {x y : X} (xy : x ≠ y) : line K (φ x) (M.mem x).2 ≠ line K (φ y) (M.mem y).2 := fun e => by
  obtain ⟨c, -, h⟩ := line_eq (M.mem x).2 (M.mem y).2 e
  exact xy (M.inj x y c h)

theorem bw_lt_one {x y : X} (xy : x ≠ y) : bw H φ x y < 1 := by
  rw [M.bw_eq]; exact pr_lt_one M.inner (M.ray_ne xy)

theorem bw_pos {x y : X} (h : ¬ E.perp x y) : 0 < bw H φ x y := by
  rw [M.bw_eq]; apply pr_pos M.inner
  rw [H.perp_line, ← M.perp]; exact h

theorem val_pos {x y : X} (U : E.Seq x y) : 0 < U.val (bw H φ) := by
  induction U with
  | nil => exact one_pos
  | cons x ne h S ih => exact mul_pos ih (M.bw_pos h)

omit [Scalars K] M in
theorem val_app' {x y z : X} (U : E.Seq x y) (W : E.Seq y z) :
    (U.app W).val (bw H φ) = U.val (bw H φ) * W.val (bw H φ) := (Seq.val_app _ _ _).trans (mul_comm _ _)

theorem val_le_one {x y : X} (U : E.Seq x y) : U.val (bw H φ) ≤ 1 := by
  induction U with
  | nil => exact le_rfl
  | cons x ne h S ih => exact mul_le_one₀ ih (M.bw_pos h).le (M.bw_le_one _ _)

theorem val_lt_one {x y : X} (U : E.Seq x y) (h : U.length ≠ 0) : U.val (bw H φ) < 1 := by
  cases U with
  | nil => exact absurd rfl h
  | cons _ ne k S =>
    show S.val _ * bw H φ _ _ < 1
    have h1 := M.val_le_one S
    have h2 := M.bw_lt_one ne
    have h3 := M.bw_pos k
    nlinarith

omit [Scalars K] in
/-- **what the exclusion of a state leaves is the ray of the projection** -/
theorem leaves_vec {x z w : X} (xz : x ≠ z) (h : E.Leaves x z w) : ∃ c : K, c ≠ 0 ∧ H.rest (φ z) (φ x) = φ w <• c := by
  obtain ⟨h1, h2, h3⟩ := h
  have hz := M.mem z
  have hx := M.mem x
  have r0 : H.rest (φ z) (φ x) ≠ 0 := H.rest_ne hz.2 hx.2 (M.ray_ne (Ne.symm xz))
  obtain ⟨w', c, -, hc⟩ := M.ray _ (M.rest_mem hz.1 hx.1) r0
  have c0 : c ≠ 0 := fun k => r0 (by rw [hc, k, smul_zero'])
  refine ⟨c, c0, ?_⟩
  have zr := H.form_rest hz.2 (φ x)
  rw [hc, H.smul_right] at zr
  have zw' : H.form (φ z) (φ w') = 0 := (mul_eq_zero.1 zr).resolve_right c0
  suffices w = w' by rw [this]; exact hc
  by_contra ne
  have hw := M.mem w
  have hw' := M.mem w'
  have t0 : H.rest (φ w') (φ w) ≠ 0 := H.rest_ne hw'.2 hw.2 (M.ray_ne (Ne.symm ne))
  obtain ⟨s, d, -, hd⟩ := M.ray _ (M.rest_mem hw'.1 hw.1) t0
  have d0 : d ≠ 0 := fun k => t0 (by rw [hd, k, smul_zero'])
  have cancel : ∀ {u : V}, H.form u (H.rest (φ w') (φ w)) = 0 → H.form u (φ s) = 0 := fun {u} h => by
    rw [hd, H.smul_right] at h; exact (mul_eq_zero.1 h).resolve_right d0
  have ws : H.form (φ w') (φ s) = 0 := cancel (H.form_rest hw'.2 _)
  have zs : H.form (φ z) (φ s) = 0 := cancel (by
    unfold Herm.rest
    rw [H.sub_right, H.smul_right, zw', H.symm0 ((M.perp w z).1 h1), zero_mul, sub_zero])
  have xs : H.form (φ s) (φ x) = 0 := by
    have : φ x = H.rest (φ z) (φ x) + φ z <• H.co (φ z) (φ x) := by unfold Herm.rest; rw [sub_add_cancel]
    rw [this, H.add_right, hc, H.smul_right, H.smul_right, H.symm0 ws, H.symm0 zs, zero_mul, zero_mul, add_zero]
  have := (M.perp w s).1 ((h3 s ((M.perp s z).2 (H.symm0 zs))).2 ((M.perp x s).2 (H.symm0 xs)))
  apply t0; apply H.aniso
  have e1 : H.form (H.rest (φ w') (φ w)) (H.rest (φ w') (φ w)) = H.form (φ w) (H.rest (φ w') (φ w)) -
      H.form (φ w' <• H.co (φ w') (φ w)) (H.rest (φ w') (φ w)) := H.sub_left _ _ _
  rw [e1, H.smul_left, H.form_rest hw'.2, mul_zero, sub_zero, hd, H.smul_right, this, zero_mul]

omit [Scalars K] in
/-- implied states are implied between the rays -/
theorem implied {x z y : X} (h : E.Implied x z y) :
    H.excl.Implied (line K (φ x) (M.mem x).2) (line K (φ z) (M.mem z).2) (line K (φ y) (M.mem y).2) := by
  rcases h with rfl | ⟨zx, w, h1, h2⟩
  · exact Or.inl rfl
  · obtain ⟨c, c0, e⟩ := M.leaves_vec (Ne.symm zx) h1
    rw [implied_iff, eq_comm, ← sub_eq_zero, ← form_rest', e, H.smul_right, (M.perp y w).1 h2, zero_mul]

/-- **the chain law** -/
theorem bw_chain {x z y : X} (h : E.Implied x z y) : bw H φ z y * bw H φ x z = bw H φ x y := by
  rw [M.bw_eq, M.bw_eq, M.bw_eq]; exact pr_chain (M.implied h)

theorem val_eqv {x y : X} {U W : E.Seq x y} (h : Seq.Eqv U W) : U.val (bw H φ) = W.val (bw H φ) :=
  h.val _ M.bw_self fun _ _ _ i => M.bw_chain i

/-- a state near to another one, or far from it, in a given direction -/
theorem exists_state {x b : X} (xb : E.perp x b) {c : K} (hc : c ∈ C) :
    ∃ y, ¬ E.perp x y ∧ (c ≠ 0 → x ≠ y) ∧
      bw H φ x y = H.len (φ x) ^ 2 / (H.len (φ x) ^ 2 + (H.len (φ b) * ‖c‖) ^ 2) := by
  have hx := M.mem x
  have hb := M.mem b
  have o := (M.perp x b).1 xb
  have h1 : φ x + φ b <• c ∈ H₀ := add_mem hx.1 (M.smul_mem _ hb.1 c hc)
  have f1 : H.form (φ x) (φ x + φ b <• c) = rk (H.len (φ x) ^ 2) := by
    rw [H.add_right, H.smul_right, o, zero_mul, add_zero]; exact q_eq M.inner _
  have p1 := len_pos M.inner hx.2
  have p0 : (rk (H.len (φ x) ^ 2) : K) ≠ 0 := rk_ne (by positivity)
  have n : φ x + φ b <• c ≠ 0 := fun k => by rw [k, H.zero_right] at f1; exact p0 f1.symm
  obtain ⟨y, d, -, e⟩ := M.ray _ h1 n
  have d0 : d ≠ 0 := fun k => n (by rw [e, k, smul_zero'])
  have e2 : bw H φ x y = H.wt (φ x) (φ x + φ b <• c) := by
    have := wt_smul (H := H) (u := φ x) (v := φ y) one_ne_zero d0
    rw [smul_one', ← e] at this; exact this.symm
  refine ⟨y, fun k => ?_, fun c0 k => ?_, ?_⟩
  · rw [M.perp] at k
    rw [e, H.smul_right, k, zero_mul] at f1; exact p0 f1.symm
  · subst k
    have : H.form (φ b) (φ x + φ b <• c) = H.q (φ b) * c := by
      rw [H.add_right, H.symm0 o, zero_add, H.smul_right]; rfl
    rw [e, H.smul_right, H.symm0 o, zero_mul] at this
    exact mul_ne_zero (H.q_ne hb.2) c0 this.symm
  · rw [e2]
    unfold wt
    have q2 : H.q (φ x + φ b <• c) = rk (H.len (φ x) ^ 2 + (H.len (φ b) * ‖c‖) ^ 2) := by
      rw [H.q_add (by rw [H.smul_right, o, zero_mul]), q_eq M.inner, q_eq M.inner, len_smul M.inner]
      exact (map_add (algebraMap ℝ K) _ _).symm
    rw [f1, q_eq M.inner, q2, rk_norm, rk_norm, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    field_simp

omit [Scalars K] in
/-- the states of a line lie in the span of two orthogonal ones -/
theorem line_span {a b y : X} (ab : E.perp a b) (hy : y ∈ E.Line a b) : Sp (K := K) (φ a) (φ b) (φ y) := by
  have ha := M.mem a
  have hb := M.mem b
  have hy' := M.mem y
  have o := (M.perp a b).1 ab
  set t := H.rest (φ b) (H.rest (φ a) (φ y)) with ht
  have h1 := M.rest_mem ha.1 hy'.1
  have h2 : t ∈ H₀ := M.rest_mem hb.1 h1
  have e1 : φ y = φ a <• H.co (φ a) (φ y) + φ b <• H.co (φ b) (H.rest (φ a) (φ y)) + t := by
    rw [ht]; unfold Herm.rest; abel
  by_cases t0 : t = 0
  · exact ⟨_, _, by rw [t0, add_zero] at e1; exact e1⟩
  exfalso
  obtain ⟨s, c, -, hc⟩ := M.ray _ h2 t0
  have c0 : c ≠ 0 := fun k => t0 (by rw [hc, k, smul_zero'])
  have bt : H.form (φ b) t = 0 := H.form_rest hb.2 _
  have at' : H.form (φ a) t = 0 := by
    rw [ht]; unfold Herm.rest
    rw [H.sub_right, H.smul_right, o, zero_mul, sub_zero]
    exact H.form_rest ha.2 _
  have cancel : ∀ {u : V}, H.form u t = 0 → H.form u (φ s) = 0 := fun {u} h => by
    rw [hc, H.smul_right] at h; exact (mul_eq_zero.1 h).resolve_right c0
  have ys := hy s ((M.perp s a).2 (H.symm0 (cancel at'))) ((M.perp s b).2 (H.symm0 (cancel bt)))
  have yt : H.form (φ y) t = 0 := by rw [hc, H.smul_right, H.symm0 ((M.perp s y).1 ys), zero_mul]
  apply t0; apply H.aniso
  have := H.symm0 yt
  rw [e1, H.add_right, H.add_right, H.smul_right, H.smul_right, H.symm0 at', H.symm0 bt, zero_mul, zero_mul,
    add_zero, zero_add] at this
  exact this

/-- **the two alternatives on a line add up to one** -/
theorem bw_sum {a b y y' : X} (ab : E.perp a b) (hy : y ∈ E.Line a b) (hy' : y' ∈ E.Line a b) (yy : E.perp y y') :
    bw H φ a y + bw H φ a y' = 1 := by
  have ha := M.mem a
  have hb := M.mem b
  have sy := M.line_span ab hy
  have sy' := M.line_span ab hy'
  have o := (M.perp a b).1 ab
  have oy := (M.perp y y').1 yy
  have y0 := (M.mem y).2
  have y0' := (M.mem y').2
  -- `φ a` is in the span of `φ y` and `φ y'`
  set r := H.rest (φ y') (H.rest (φ y) (φ a)) with hr
  have sr : Sp (K := K) (φ a) (φ b) r := ((Sp.left (φ a) (φ b)).sub sy _).sub sy' _
  have r1 : H.form (φ y') r = 0 := H.form_rest y0' _
  have r2 : H.form (φ y) r = 0 := by
    rw [hr]; unfold Herm.rest; rw [H.sub_right, H.smul_right, oy, zero_mul, sub_zero]; exact H.form_rest y0 _
  have r0 : r = 0 := by
    obtain ⟨k, hk⟩ := Sp.unique hb.2 ha.2 o y0 sy sr sy' r2 oy y0'
    have := r1
    rw [hk, H.smul_right] at this
    rw [hk, (mul_eq_zero.1 this).resolve_left (H.q_ne y0'), smul_zero']
  have c2 : H.co (φ y') (H.rest (φ y) (φ a)) = H.co (φ y') (φ a) := by
    unfold co; rw [form_rest_of (H.symm0 oy)]
  have e1 : φ a = φ y <• H.co (φ y) (φ a) + φ y' <• H.co (φ y') (φ a) := by
    have h3 : φ a - φ y <• H.co (φ y) (φ a) - φ y' <• H.co (φ y') (φ a) = 0 := by
      have := r0; rw [hr] at this; unfold Herm.rest at this; rw [show H.co (φ y') (φ a - φ y <• H.co (φ y) (φ a)) =
        H.co (φ y') (φ a) from c2] at this; exact this
    rw [sub_sub, sub_eq_zero] at h3; exact h3
  -- the squares of the parts
  have part : ∀ v, v ≠ 0 → H.form (φ a) (v <• H.co v (φ a)) = rk (‖H.form (φ a) v‖ ^ 2 / H.len v ^ 2) := by
    intro v v0
    rw [H.smul_right]; unfold co
    have : (H.q v)⁻¹ = rk (H.len v ^ 2)⁻¹ := by rw [q_eq M.inner]; exact (map_inv₀ (algebraMap ℝ K) _).symm
    rw [this, H.symm (φ a) v, ← mul_assoc, ← rk_comm, mul_assoc, mul_star_self, ← rk_mul, div_eq_inv_mul]
  have e2 : (rk (H.len (φ a) ^ 2) : K) = rk (‖H.form (φ a) (φ y)‖ ^ 2 / H.len (φ y) ^ 2 +
      ‖H.form (φ a) (φ y')‖ ^ 2 / H.len (φ y') ^ 2) := by
    refine (q_eq M.inner (φ a)).symm.trans ((congrArg (H.form (φ a)) e1).trans ?_)
    rw [H.add_right, part _ y0, part _ y0']; exact (map_add (algebraMap ℝ K) _ _).symm
  have e3 := rk_inj e2
  have w1 : ∀ z, bw H φ a z = ‖H.form (φ a) (φ z)‖ ^ 2 / H.len (φ z) ^ 2 / H.len (φ a) ^ 2 := by
    intro z
    show H.wt _ _ = _
    unfold wt
    rw [q_eq M.inner, q_eq M.inner, rk_norm, rk_norm, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    rw [div_div, mul_comm]
  rw [w1, w1, ← add_div, ← e3]
  exact div_self (by have := len_pos M.inner ha.2; positivity)

end IsSpace

/-- **`Rankings.hilbert_space`, from the space to the rules** -/
theorem rules_of_space (rich : E.Rich) (M : E.IsSpace H C H₀ φ) {a : X} {R : E.Ranking a} (B : R.IsBornBy H φ) :
    R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6 := by
  have vp := fun {x y : X} (U : E.Seq x y) => M.val_pos U
  -- a state that excludes a given one
  have ex : ∀ x, ∃ b, E.perp x b := by
    intro x
    obtain ⟨b, c, _, _, bc, -⟩ := rich.four
    by_cases k : x = b
    · exact ⟨c, by rw [k]; exact bc⟩
    · obtain ⟨w, h1, -, -⟩ := rich.leaves (Ne.symm k)
      exact ⟨w, E.symm h1⟩
  have step : ∀ {x y : X} (h : ¬ E.perp x y), (Seq.step h).val (bw H φ) = bw H φ x y := fun h =>
    Seq.val_step _ _ M.bw_self
  refine ⟨fun U W => ?_, fun P S xy xz zy i => ?_, fun P h ne => ?_, fun {x} U W g => ?_, ⟨fun U W S => ?_, fun S U W => ?_⟩,
    fun L d W => ?_, ?_⟩
  · rw [B, B]; exact le_total _ _
  · have := M.val_eqv (Seq.Eqv.ins P S xy xz zy i)
    exact ⟨(B _ _).2 this.ge, (B _ _).2 this.le⟩
  · have : (P.app (Seq.step h)).val (bw H φ) < P.val (bw H φ) := by
      rw [IsSpace.val_app', step h]; exact mul_lt_of_lt_one_right (vp _) (M.bw_lt_one ne)
    exact ⟨(B _ _).2 this.le, fun k => absurd ((B _ _).1 k) (not_le.2 this)⟩
  · -- a short detour
    have lt : W.2.val (bw H φ) < U.val (bw H φ) := by
      by_contra k; push Not at k; exact g.2 ((B _ _).2 k)
    obtain ⟨b, xb⟩ := ex x
    set q := W.2.val (bw H φ) / U.val (bw H φ) with hq
    have q0 : 0 < q := div_pos (vp _) (vp _)
    have q1 : q < 1 := (div_lt_one (vp _)).2 lt
    have lx := len_pos M.inner (M.mem x).2
    have lb := len_pos M.inner (M.mem b).2
    have sq0 : 0 < √q := Real.sqrt_pos.2 q0
    have sq1 : √q < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using q1
    -- a small number of `C`
    set δ := H.len (φ x) * √(1 / √q - 1) / H.len (φ b) with hδ
    have i0 : 0 < 1 / √q - 1 := by rw [sub_pos, lt_div_iff₀ sq0]; linarith
    have δ0 : 0 < δ := by have := Real.sqrt_pos.2 i0; positivity
    obtain ⟨c, hc, h1⟩ := M.dense_C (rk (δ / 2)) (δ / 4) (by positivity)
    have n1 : ‖(rk (δ / 2) : K)‖ = δ / 2 := by rw [rk_norm, abs_of_pos (by positivity)]
    have c0 : c ≠ 0 := fun k => by rw [k, sub_zero, n1] at h1; linarith
    have c1 : ‖c‖ < δ := by
      have := norm_le_norm_add_norm_sub' c (rk (δ / 2))
      rw [n1, norm_sub_rev] at this; linarith
    obtain ⟨y, hy, ne, e⟩ := M.exists_state xb hc
    have big : √q ≤ bw H φ x y := by
      have h2 : (H.len (φ b) * ‖c‖) ^ 2 ≤ H.len (φ x) ^ 2 * (1 / √q - 1) := by
        have h3 : H.len (φ b) * ‖c‖ ≤ H.len (φ x) * √(1 / √q - 1) := by
          rw [hδ, lt_div_iff₀ lb] at c1; linarith [mul_comm (H.len (φ b)) ‖c‖]
        have := pow_le_pow_left₀ (by positivity) h3 2
        rwa [mul_pow (H.len (φ x)), Real.sq_sqrt i0.le] at this
      rw [e, le_div_iff₀ (by positivity)]
      have h4 : √q * (H.len (φ x) ^ 2 + H.len (φ x) ^ 2 * (1 / √q - 1)) = H.len (φ x) ^ 2 := by field_simp; ring
      have := mul_le_mul_of_nonneg_left h2 sq0.le
      nlinarith
    refine ⟨Seq.back hy, ?_, (B _ _).2 ?_⟩
    · unfold Seq.back; rw [Seq.length_app, Seq.length_step hy (ne c0)]; omega
    · show W.2.val _ ≤ (U.app (Seq.back hy)).val _
      unfold Seq.back
      rw [IsSpace.val_app', IsSpace.val_app', step, step, M.bw_comm y x]
      have h5 : q ≤ bw H φ x y * bw H φ x y := by
        have := mul_le_mul big big sq0.le (sq0.le.trans big)
        rwa [Real.mul_self_sqrt q0.le] at this
      rw [hq, div_le_iff₀ (vp _), mul_comm] at h5; exact h5
  · rw [B, B]
    show _ ↔ (W.app S).val _ ≤ (U.app S).val _
    rw [IsSpace.val_app', IsSpace.val_app']
    exact (mul_le_mul_iff_left₀ (vp S)).symm
  · rw [B, B]
    show _ ↔ (S.app W.2).val _ ≤ (S.app U.2).val _
    rw [IsSpace.val_app', IsSpace.val_app']
    exact (mul_le_mul_iff_right₀ (vp S)).symm
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (vp W.2) (M.val_lt_one L d)
    refine ⟨n, (B _ _).2 ?_⟩
    have : (L.pow n).val (bw H φ) = L.val (bw H φ) ^ n := by
      clear hn
      induction n with
      | zero => rfl
      | succ n ih => show (L.app (L.pow n)).val _ = _; rw [IsSpace.val_app', ih, pow_succ, mul_comm]
    show (L.pow n).val _ ≤ _
    rw [this]; exact hn.le
  · -- alternatives
    obtain ⟨b, ab⟩ := ex a
    have la := len_pos M.inner (M.mem a).2
    have lb := len_pos M.inner (M.mem b).2
    obtain ⟨n, hn⟩ := exists_nat_gt (H.len (φ a) / H.len (φ b))
    have hc : (n : K) ∈ C := natCast_mem C n
    obtain ⟨u, hu, -, e⟩ := M.exists_state ab hc
    have half : bw H φ a u ≤ 1 / 2 := by
      have nn : ‖(n : K)‖ = n := by
        have : (n : K) = rk (n : ℝ) := (map_natCast (algebraMap ℝ K) n).symm
        rw [this, rk_norm, abs_of_nonneg (Nat.cast_nonneg n)]
      rw [div_lt_iff₀ lb] at hn
      rw [e, nn, div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ la.le (show H.len (φ a) ≤ H.len (φ b) * n by linarith) 2
      linarith
    have u0 := M.bw_pos hu
    refine ⟨b, Seq.back hu, fun k => E.irrefl a (by rw [k] at ab; exact ab), fun y y' hy hy' yy _ h h' => ?_⟩
    have s := M.bw_sum ab hy hy' yy
    have key : ∀ {y} (h : ¬ E.perp a y), 1 / 2 ≤ bw H φ a y → R.ge (Seq.back h).fr (Seq.back hu).fr := by
      intro y h l
      refine (B _ _).2 ?_
      show (Seq.back hu).val _ ≤ (Seq.back h).val _
      unfold Seq.back
      rw [IsSpace.val_app', IsSpace.val_app', step, step, step, step, M.bw_comm u, M.bw_comm y]
      have := half.trans l
      exact mul_le_mul this this u0.le (u0.le.trans this)
    rcases le_total (1 / 2) (bw H φ a y) with l | l
    · exact Or.inl (key h l)
    · exact Or.inr (key h' (by linarith))

end ChainLaw.Excl
