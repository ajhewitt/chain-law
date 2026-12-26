import Rankings.Proofs.RuleFive
import Rankings.Proofs.ToRules

/-!
# Rules (R1), (R2) and (R3) are needed

The rankings of `Rankings.needed_R1`, `Rankings.needed_R2` and `Rankings.needed_R3`, on the rays of
`ℂ⁴`.
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped RightActions

namespace ChainLaw.Excl

open Herm

/-! ### The Born weight as numbers for the steps -/

namespace IsSpace

variable {X : Type u} {E : Excl X} {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} {C : Subfield K} {H₀ : AddSubgroup V} {φ : X → V}
  (M : E.IsSpace H C H₀ φ)

include M

/-- states of a line near to `x` -/
theorem exists_near' {x b : X} (xb : E.perp x b) {μ : ℝ} (m : 0 < μ) (hμ : μ < 1) :
    ∃ y, y ≠ x ∧ ¬ E.perp x y ∧ μ < bw H φ x y := by
  have lx := len_pos M.inner (M.mem x).2
  have lb := len_pos M.inner (M.mem b).2
  -- a small number of `C`
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ μ * (H.len (φ x) ^ 2 + (H.len (φ b) * δ) ^ 2) < H.len (φ x) ^ 2 := by
    have m1 : 0 < 1 - μ := by linarith
    set A := H.len (φ x) ^ 2 * (1 - μ) / μ with hA
    have A0 : 0 < A := by positivity
    refine ⟨√(A / 2) / H.len (φ b), by positivity, ?_⟩
    rw [mul_div_cancel₀ _ lb.ne', Real.sq_sqrt (by positivity)]
    have e : μ * A = H.len (φ x) ^ 2 * (1 - μ) := by rw [hA]; field_simp
    have : 0 < H.len (φ x) ^ 2 * (1 - μ) := by positivity
    nlinarith
  obtain ⟨c, hc, l⟩ := M.dense_C (rk (δ / 2)) (δ / 2) (by linarith)
  have n1 : ‖(rk (δ / 2) : K)‖ = δ / 2 := by rw [rk_norm, abs_of_pos (by linarith)]
  have c1 : ‖c‖ < δ := by
    have := norm_le_norm_add_norm_sub' c (rk (δ / 2))
    rw [n1, norm_sub_rev] at this; linarith
  have c0 : c ≠ 0 := by
    rintro rfl; rw [sub_zero, n1] at l; exact lt_irrefl _ l
  obtain ⟨y, h1, h2, h3⟩ := M.exists_state xb hc
  refine ⟨y, (h2 c0).symm, h1, ?_⟩
  rw [h3, lt_div_iff₀ (by positivity)]
  refine lt_of_le_of_lt ?_ hδ
  have := norm_nonneg c
  gcongr

theorem exists_near {x b : X} (xb : E.perp x b) {μ : ℝ} (hμ : μ < 1) : ∃ y, y ≠ x ∧ ¬ E.perp x y ∧ μ < bw H φ x y := by
  obtain ⟨y, h1, h2, h3⟩ := M.exists_near' xb (μ := max μ (1 / 2)) (lt_max_of_lt_right (by norm_num)) (max_lt hμ (by norm_num))
  exact ⟨y, h1, h2, (le_max_left _ _).trans_lt h3⟩

/-- **the Born weights are numbers for the steps** -/
theorem wts (rich : E.Rich) : Wts E (bw H φ) where
  self := M.bw_self
  comm := M.bw_comm
  pos := M.bw_pos
  lt h _ := M.bw_lt_one h
  near x μ hμ := by obtain ⟨b, xb⟩ := rich.other x; exact M.exists_near xb hμ

theorem chain : Chain E (bw H φ) := fun h => M.bw_chain h

/-- states of small weight -/
theorem exists_far {x b : X} (xb : E.perp x b) {ε : ℝ} (hε : 0 < ε) : ∃ y, ¬ E.perp x y ∧ bw H φ x y ≤ ε := by
  have lx := len_pos M.inner (M.mem x).2
  have lb := len_pos M.inner (M.mem b).2
  set δ := H.len (φ x) * √(1 / ε) / H.len (φ b) with hδ
  have δ0 : 0 < δ := by positivity
  obtain ⟨c, hc, l⟩ := M.dense_C (rk (2 * δ)) δ δ0
  have n1 : ‖(rk (2 * δ) : K)‖ = 2 * δ := by rw [rk_norm, abs_of_pos (by linarith)]
  have c1 : δ < ‖c‖ := by
    have := norm_le_norm_add_norm_sub' (rk (2 * δ)) c
    rw [n1] at this; linarith
  obtain ⟨y, h1, h2, h3⟩ := M.exists_state xb hc
  refine ⟨y, h1, ?_⟩
  rw [h3, div_le_iff₀ (by positivity)]
  have h4 : H.len (φ x) ^ 2 * (1 / ε) ≤ (H.len (φ b) * ‖c‖) ^ 2 := by
    have e : H.len (φ b) * δ = H.len (φ x) * √(1 / ε) := by rw [hδ]; field_simp
    have : (H.len (φ b) * δ) ^ 2 = H.len (φ x) ^ 2 * (1 / ε) := by
      rw [e, mul_pow, Real.sq_sqrt (by positivity)]
    rw [← this]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left c1.le lb.le) 2
  have h5 := mul_le_mul_of_nonneg_left h4 hε.le
  have h6 : ε * (H.len (φ x) ^ 2 * (1 / ε)) = H.len (φ x) ^ 2 := by field_simp
  have : 0 ≤ ε * H.len (φ x) ^ 2 := by positivity
  linarith

/-- a state of weight at most one half -/
theorem exists_half {x b : X} (xb : E.perp x b) : ∃ y, ¬ E.perp x y ∧ bw H φ x y ≤ 1 / 2 := M.exists_far xb (by norm_num)

/-- of two alternatives one has at least the weight one half -/
theorem half_le {a b y y' : X} (ab : E.perp a b) (hy : y ∈ E.Line a b) (hy' : y' ∈ E.Line a b) (yy : E.perp y y') :
    1 / 2 ≤ bw H φ a y ∨ 1 / 2 ≤ bw H φ a y' := by
  have := M.bw_sum ab hy hy' yy
  by_contra k; push Not at k; linarith [k.1, k.2]

theorem half (rich : E.Rich) (a : X) : Half E (bw H φ) a := by
  obtain ⟨b, ab⟩ := rich.other a
  obtain ⟨u, au, hu⟩ := M.exists_half ab
  exact ⟨b, u, fun k => E.irrefl a (by rw [k] at ab; exact ab), au, fun y y' hy hy' yy _ _ _ =>
    (M.half_le ab hy hy' yy).imp hu.trans hu.trans⟩

end IsSpace

/-! ### `ℂ⁴` -/

/-- `ℂ⁴` with the standard form -/
abbrev C4 : Herm ℂ (Fin 4 → ℂ) := std ℂ (Fin 4)

theorem C4_rich : C4.excl.Rich := stdF_rich (F := ℂ) (K := ℂ) (RingHom.id ℂ) (fun _ => rfl) 0

/-- the rays of `ℂ⁴` as states of the space `ℂ⁴` -/
theorem C4_space : C4.excl.IsSpace C4 (RingHom.id ℂ).fieldRange (imF (RingHom.id ℂ) (Fin 4)) (fun x => mapv (RingHom.id ℂ) (rep x)) :=
  stdF_isSpace (F := ℂ) (K := ℂ) (ι := Fin 4) (RingHom.id ℂ) (fun _ => rfl) Function.surjective_id.denseRange

theorem C4_bw : bw C4 (fun x => mapv (RingHom.id ℂ) (rep x)) = C4.pr := rfl

theorem C4_wts : Wts C4.excl C4.pr := C4_space.wts C4_rich
theorem C4_chain : Chain C4.excl C4.pr := C4_space.chain
theorem C4_half (a : Point (Submodule ℂᵐᵒᵖ (Fin 4 → ℂ))) : Half C4.excl C4.pr a := C4_space.half C4_rich a

/-! ### (R1): products of `3p² - 2p³` -/

/-- `3p² - 2p³` -/
def cub (p : ℝ) : ℝ := 3 * p ^ 2 - 2 * p ^ 3

theorem cub_half {p : ℝ} (h : 1 / 2 ≤ p) (h1 : p ≤ 1) : 1 / 2 ≤ cub p := by
  have : cub p - 1 / 2 = (2 * p - 1) * (1 + 2 * (p * (1 - p))) / 2 := by unfold cub; ring
  have h2 : 0 ≤ (2 * p - 1) * (1 + 2 * (p * (1 - p))) / 2 := by
    have : 0 ≤ p * (1 - p) := mul_nonneg (by linarith) (by linarith)
    have : 0 ≤ 2 * p - 1 := by linarith
    positivity
  linarith

theorem cub_half' {p : ℝ} (h0 : 0 ≤ p) (h : p ≤ 1 / 2) : cub p ≤ 1 / 2 := by
  have : 1 / 2 - cub p = (1 - 2 * p) * (1 + 2 * (p * (1 - p))) / 2 := by unfold cub; ring
  have h2 : 0 ≤ (1 - 2 * p) * (1 + 2 * (p * (1 - p))) / 2 := by
    have : 0 ≤ p * (1 - p) := mul_nonneg h0 (by linarith)
    have : 0 ≤ 1 - 2 * p := by linarith
    positivity
  linarith

/-- the numbers `3p² - 2p³` in a space -/
theorem cub_wts {X : Type*} {E : Excl X} {c : X → X → ℝ} (W : Wts E c) : Wts E fun x y => cub (c x y) where
  self x := by rw [W.self]; unfold cub; norm_num
  comm x y := by rw [W.comm]
  pos {x y} h := by
    have h1 := W.pos h
    have h2 : c x y ≤ 1 := by
      by_cases k : x = y
      · rw [k, W.self]
      · exact (W.lt k h).le
    have : cub (c x y) = c x y ^ 2 * (3 - 2 * c x y) := by unfold cub; ring
    rw [this]; exact mul_pos (by positivity) (by linarith)
  lt {x y} ne h := by
    have h1 := W.pos h
    have h2 := W.lt ne h
    have : 1 - cub (c x y) = (1 - c x y) ^ 2 * (1 + 2 * c x y) := by unfold cub; ring
    have : 0 < (1 - c x y) ^ 2 * (1 + 2 * c x y) := mul_pos (pow_pos (by linarith) 2) (by linarith)
    linarith
  near x μ hμ := by
    set δ := min 1 ((1 - μ) / 3) with hδ
    have δ0 : 0 < δ := lt_min one_pos (by linarith)
    have δ1 : δ ≤ 1 := min_le_left _ _
    have δ2 : δ ≤ (1 - μ) / 3 := min_le_right _ _
    obtain ⟨y, ne, xy, l⟩ := W.near x (1 - δ) (by linarith)
    refine ⟨y, ne, xy, ?_⟩
    have h1 := W.lt ne.symm xy
    have e : 1 - cub (c x y) = (1 - c x y) ^ 2 * (1 + 2 * c x y) := by unfold cub; ring
    have h2 : (1 - c x y) ^ 2 * (1 + 2 * c x y) ≤ (1 - c x y) ^ 2 * 3 := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    have h3 : (1 - c x y) ^ 2 < δ ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
    have h4 : δ ^ 2 ≤ δ := by nlinarith
    show μ < cub (c x y)
    linarith

/-- **(R1) is needed.** -/
theorem needed_R1 : (Ranking.byProd (fun x y => cub (C4.pr x y)) : C4.excl.Ranking (e1 ℂ)).Total ∧
    let R : C4.excl.Ranking (e1 ℂ) := Ranking.byProd fun x y => cub (C4.pr x y)
    ¬ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6 := by
  have W := cub_wts C4_wts
  refine ⟨Ranking.byVal_total _, fun h => ?_, W.r2, W.r3, W.r4, W.r5, W.r6 ?_⟩
  · -- `z = ⟨e₁ + e₂⟩` is implied between `⟨e₁⟩` and `y = ⟨e₁ + e₂ + (1 + i) e₃⟩`
    set v : Fin 4 → ℂ := ![1, 0, 0, 0] with hv
    set z : Fin 4 → ℂ := ![1, 1, 0, 0] with hz
    set y : Fin 4 → ℂ := ![1, 1, 1 + Complex.I, 0] with hy
    have z0 : z ≠ 0 := fun k => one_ne_zero (congrFun k 0)
    have y0 : y ≠ 0 := fun k => one_ne_zero (congrFun k 0)
    have f : ∀ u w : Fin 4 → ℂ, C4.form u w = ∑ i, star (u i) * w i := fun _ _ => rfl
    have a1 : C4.form v z = 1 := by rw [f, Fin.sum_univ_four]; simp [hv, hz]
    have a2 : C4.form z y = 2 := by rw [f, Fin.sum_univ_four]; simp [hz, hy]; norm_num
    have a3 : C4.form v y = 1 := by rw [f, Fin.sum_univ_four]; simp [hv, hy]
    have a4 : C4.q v = 1 := by show C4.form v v = 1; rw [f, Fin.sum_univ_four]; simp [hv]
    have a5 : C4.q z = 2 := by show C4.form z z = 2; rw [f, Fin.sum_univ_four]; simp [hz]; norm_num
    have a6 : C4.q y = 4 := by
      show C4.form y y = 4; rw [f, Fin.sum_univ_four]
      apply Complex.ext <;> simp [hy] <;> norm_num
    have b1 : C4.form z v = 1 := by rw [C4.symm v z, a1, star_one]
    have b2 : C4.form y z = 2 := by rw [C4.symm z y, a2]; simp
    have b3 : C4.form y v = 1 := by rw [C4.symm v y, a3, star_one]
    have p1 : C4.pr (e1 ℂ) (line ℂ z z0) = 1 / 2 := by
      rw [e1, pr_line]; unfold wt; rw [a1, a4, a5]; norm_num
    have p2 : C4.pr (line ℂ z z0) (line ℂ y y0) = 1 / 2 := by
      rw [pr_line]; unfold wt; rw [a2, a5, a6]; norm_num
    have p3 : C4.pr (e1 ℂ) (line ℂ y y0) = 1 / 4 := by
      rw [e1, pr_line]; unfold wt; rw [a3, a4, a6]; norm_num
    have k1 : ¬ C4.excl.perp (e1 ℂ) (line ℂ y y0) := fun k => by
      rw [e1, C4.perp_line, a3] at k; exact one_ne_zero k
    have k2 : ¬ C4.excl.perp (e1 ℂ) (line ℂ z z0) := fun k => by
      rw [e1, C4.perp_line, a1] at k; exact one_ne_zero k
    have k3 : ¬ C4.excl.perp (line ℂ z z0) (line ℂ y y0) := fun k => by
      rw [C4.perp_line, a2] at k; exact two_ne_zero k
    have i : C4.excl.Implied (e1 ℂ) (line ℂ z z0) (line ℂ y y0) := by
      rw [e1, implied_iff, b2, a5, b1, b3]; norm_num
    have := (h (.nil _) (.nil _) k1 k2 k3 i).1
    change (_ : ℝ) ≤ _ at this
    rw [Seq.nil_app, Seq.nil_app, Seq.app_nil, Seq.app_nil] at this
    change Seq.val _ _ ≤ Seq.val _ _ at this
    rw [Wts.val_app, W.val_step, W.val_step, W.val_step, p1, p2, p3] at this
    unfold cub at this; norm_num at this
  · obtain ⟨b, ab⟩ := C4_rich.other (e1 ℂ)
    obtain ⟨u, au, hu⟩ := C4_space.exists_half ab
    refine ⟨b, u, fun k => C4.excl.irrefl (e1 ℂ) (by rw [k] at ab; exact ab), au, fun y y' hy hy' yy _ _ _ => ?_⟩
    have h0 := cub_half' (C4_wts.pos au).le hu
    exact (C4_space.half_le ab hy hy' yy).imp (fun h => h0.trans (cub_half h (C4_space.bw_le_one _ _)))
      fun h => h0.trans (cub_half h (C4_space.bw_le_one _ _))

/-! ### (R2): all sequences tie -/

/-- all sequences tie -/
def Ranking.all {X : Type*} {E : Excl X} (a : X) : E.Ranking a := ⟨fun _ _ => True, fun _ => trivial, fun _ _ => trivial⟩

/-- **(R2) is needed.** -/
theorem needed_R2 : (Ranking.all (E := C4.excl) (e1 ℂ)).Total ∧
    let R : C4.excl.Ranking (e1 ℂ) := Ranking.all _
    R.R1 ∧ ¬ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6 := by
  obtain ⟨y, ne, xy, -⟩ := C4_wts.near (e1 ℂ) 0 one_pos
  refine ⟨fun _ _ => Or.inl trivial, fun _ _ _ _ _ _ => ⟨trivial, trivial⟩, fun h => ?_, fun _ _ g => absurd trivial g.2,
    ⟨fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩, fun _ _ _ => ⟨0, trivial⟩, ⟨y, .nil _, ne, fun _ _ _ _ _ _ _ _ => Or.inl trivial⟩⟩
  exact (h (.nil _) xy ne.symm).2 trivial

/-! ### (R3): the weight, and then the end -/

/-- **(R3) is needed**: the ranking by `π(U)`, and then by the end of `U`, for any order of the states, which
    is given by a one to one map `o` into a linear order -/
theorem needed_R3 {L : Type*} [LinearOrder L] (o : Point (Submodule ℂᵐᵒᵖ (Fin 4 → ℂ)) → L) (oi : Function.Injective o) :
    (Ranking.byVal fun U => toLex (C4.pi U.2, o U.1) : C4.excl.Ranking (e1 ℂ)).Total ∧
    let R : C4.excl.Ranking (e1 ℂ) := Ranking.byVal fun U => toLex (C4.pi U.2, o U.1)
    R.R1 ∧ R.R2 ∧ ¬ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6 := by
  have W := C4_wts
  -- the ranking on sequences with the same end
  have same : ∀ {x} (U S : C4.excl.Seq (e1 ℂ) x), toLex (C4.pi S, o x) ≤ toLex (C4.pi U, o x) ↔ C4.pi S ≤ C4.pi U := by
    intro x U S
    rw [Prod.Lex.toLex_le_toLex]
    constructor
    · rintro (h | h)
      · exact h.le
      · exact h.1.le
    · intro h
      rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, le_rfl⟩
  have less : ∀ {U S : C4.excl.From (e1 ℂ)}, C4.pi S.2 < C4.pi U.2 → toLex (C4.pi S.2, o S.1) < toLex (C4.pi U.2, o U.1) :=
    fun h => (Prod.Lex.toLex_lt_toLex).2 (Or.inl h)
  have papp : ∀ {x y z} (U : C4.excl.Seq x y) (S : C4.excl.Seq y z), C4.pi (U.app S) = C4.pi U * C4.pi S := fun U S =>
    Wts.val_app _ _ _ U S
  refine ⟨Ranking.byVal_total _, fun P S xy xz zy i => ?_, fun P h ne => ?_, fun h => ?_, ⟨fun {x y} U V S => ?_, fun S U V => ?_⟩,
    fun L n V => ?_, ?_⟩
  · have := W.r1 C4_chain P S xy xz zy i
    exact ⟨(same _ _).2 this.1, (same _ _).2 this.2⟩
  · rw [Ranking.byVal_gt]
    refine less ?_
    show C4.pi (P.app (Seq.step h)) < C4.pi P
    rw [papp]
    refine mul_lt_of_lt_one_right (W.val_pos P) ?_
    show (Seq.step h).val _ < 1
    rw [W.val_step]; exact W.lt ne h
  · -- two states with the weight one half
    set v : Fin 4 → ℂ := ![1, 0, 0, 0] with hv
    set z : Fin 4 → ℂ := ![1, 1, 0, 0] with hz
    set y : Fin 4 → ℂ := ![1, -1, 0, 0] with hy
    have z0 : z ≠ 0 := fun k => one_ne_zero (congrFun k 0)
    have y0 : y ≠ 0 := fun k => one_ne_zero (congrFun k 0)
    have f : ∀ u w : Fin 4 → ℂ, C4.form u w = ∑ i, star (u i) * w i := fun _ _ => rfl
    have a1 : C4.form v z = 1 := by rw [f, Fin.sum_univ_four]; simp [hv, hz]
    have a2 : C4.form z y = 0 := by rw [f, Fin.sum_univ_four]; simp [hz, hy]
    have a3 : C4.form v y = 1 := by rw [f, Fin.sum_univ_four]; simp [hv, hy]
    have a4 : C4.q v = 1 := by show C4.form v v = 1; rw [f, Fin.sum_univ_four]; simp [hv]
    have a5 : C4.q z = 2 := by show C4.form z z = 2; rw [f, Fin.sum_univ_four]; simp [hz]; norm_num
    have a6 : C4.q y = 2 := by show C4.form y y = 2; rw [f, Fin.sum_univ_four]; simp [hy]; norm_num
    have p1 : C4.pr (e1 ℂ) (line ℂ z z0) = 1 / 2 := by
      rw [e1, pr_line]; unfold wt; rw [a1, a4, a5]; norm_num
    have p2 : C4.pr (e1 ℂ) (line ℂ y y0) = 1 / 2 := by
      rw [e1, pr_line]; unfold wt; rw [a3, a4, a6]; norm_num
    have k1 : ¬ C4.excl.perp (e1 ℂ) (line ℂ y y0) := fun k => by
      rw [e1, C4.perp_line, a3] at k; exact one_ne_zero k
    have k2 : ¬ C4.excl.perp (e1 ℂ) (line ℂ z z0) := fun k => by
      rw [e1, C4.perp_line, a1] at k; exact one_ne_zero k
    have ne : line ℂ z z0 ≠ line ℂ y y0 := fun k => C4.excl.irrefl (line ℂ z z0) (by
      nth_rw 2 [k]; exact (C4.perp_line z0 y0).2 a2)
    have key : ∀ {x x' : Point (Submodule ℂᵐᵒᵖ (Fin 4 → ℂ))} (k : ¬ C4.excl.perp (e1 ℂ) x) (k' : ¬ C4.excl.perp (e1 ℂ) x'),
        C4.pr (e1 ℂ) x = 1 / 2 → C4.pr (e1 ℂ) x' = 1 / 2 → o x' < o x → False := by
      intro x x' k k' q q' l
      have s1 : C4.pi (Seq.step k) = 1 / 2 := by show Seq.val _ _ = _; rw [W.val_step, q]
      have s2 : C4.pi (Seq.step k') = 1 / 2 := by show Seq.val _ _ = _; rw [W.val_step, q']
      obtain ⟨L, n, h1⟩ := h (Seq.step k) (Seq.step k').fr (Ranking.byVal_gt.2 ((Prod.Lex.toLex_lt_toLex).2
        (Or.inr ⟨by show C4.pi (Seq.step k') = C4.pi (Seq.step k); rw [s1, s2], l⟩)))
      have h2 : C4.pi ((Seq.step k).app L) < C4.pi (Seq.step k') := by
        rw [papp, s1, s2]; exact mul_lt_of_lt_one_right (by norm_num) (W.val_lt L n)
      exact absurd h1 (not_le.2 (less (U := (Seq.step k').fr) (S := ((Seq.step k).app L).fr) h2))
    rcases lt_or_gt_of_ne (fun k => ne (oi k)) with l | l
    · exact key k1 k2 p2 p1 l
    · exact key k2 k1 p1 p2 l
  · have := W.r4.1 U V S
    exact (same U V).trans (this.trans (same (U.app S) (V.app S)).symm)
  · -- a return in front
    show toLex (C4.pi V.2, o V.1) ≤ toLex (C4.pi U.2, o U.1) ↔ toLex (C4.pi (S.app V.2), o V.1) ≤ toLex (C4.pi (S.app U.2), o U.1)
    have p : 0 < C4.pi S := W.val_pos S
    rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_le_toLex, papp, papp]
    show C4.pi V.2 < C4.pi U.2 ∨ C4.pi V.2 = C4.pi U.2 ∧ o V.1 ≤ o U.1 ↔
      C4.pi S * C4.pi V.2 < C4.pi S * C4.pi U.2 ∨ C4.pi S * C4.pi V.2 = C4.pi S * C4.pi U.2 ∧ o V.1 ≤ o U.1
    rw [mul_lt_mul_iff_right₀ p, mul_right_inj' p.ne']
  · obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (W.val_pos V.2) (W.val_lt L n)
    refine ⟨k, (less (U := V) (S := (L.pow k).fr) ?_).le⟩
    show (L.pow k).val _ < V.2.val _
    rw [Wts.val_pow]; exact hk
  · obtain ⟨b, T, ba, h⟩ := W.r6 (C4_half (e1 ℂ))
    exact ⟨b, T, ba, fun y y' hy hy' yy ya ay ay' => (h y y' hy hy' yy ya ay ay').imp (same _ _).2 (same _ _).2⟩

end ChainLaw.Excl
