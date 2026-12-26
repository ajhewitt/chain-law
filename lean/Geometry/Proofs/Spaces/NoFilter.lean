import Geometry.Proofs.Spaces.Average

/-!
# The average violates the chain law, and has no linear filter

The numbers of `Geometry.average_no_filter`.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

namespace Herm

namespace NoFilter

theorem q_eq (v : Fin 3 → Q2) : R2.q v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := threeSquares_q v
theorem f_eq (u v : Fin 3 → Q2) : R2.form u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := threeSquares_form u v

theorem mk_ne {a b : ℚ} (h : a ≠ 0) : Q2.mk a b ≠ 0 := fun k => by
  rw [← Q2.mk_zero, Q2.ext_iff] at k; exact h k.1

/-- the coordinate with number `0` is not zero -/
theorem ne0 {a b : ℚ} (h : a ≠ 0) (y z : Q2) : (![Q2.mk a b, y, z] : Fin 3 → Q2) ≠ 0 := fun k => mk_ne h (congrFun k 0)

/-- a value of the ratio, checked by multiplication -/
theorem ratio_is {v w : Fin 3 → Q2} (hv : v ≠ 0) (hw : w ≠ 0) {r : Q2}
    (h : (w 0 * v 0 + w 1 * v 1 + w 2 * v 2) ^ 2 = r * ((v 0 * v 0 + v 1 * v 1 + v 2 * v 2) * (w 0 * w 0 + w 1 * w 1 + w 2 * w 2))) :
    R2.ratio (line Q2 v hv) (line Q2 w hw).1 = r := by
  rw [ratio_line, div_eq_iff (mul_ne_zero (R2.q_ne hv) (R2.q_ne hw)), f_eq, q_eq, q_eq]; exact h

/-! ### The chain law fails -/

def e₁ : Fin 3 → Q2 := ![Q2.mk 1 0, Q2.mk 0 0, Q2.mk 0 0]
def e₂ : Fin 3 → Q2 := ![Q2.mk 0 0, Q2.mk 1 0, Q2.mk 0 0]
theorem e₁_ne : e₁ ≠ 0 := ne0 one_ne_zero _ _
theorem e₂_ne : e₂ ≠ 0 := fun k => mk_ne (a := 1) (b := 0) one_ne_zero (congrFun k 1)

/-- `v = (1, 1 + √2, 1)` and its projection `(1, 1 + √2, 0)` -/
def v : Fin 3 → Q2 := ![Q2.mk 1 0, Q2.mk 1 1, Q2.mk 1 0]
def v' : Fin 3 → Q2 := ![Q2.mk 1 0, Q2.mk 1 1, Q2.mk 0 0]
theorem v_ne : v ≠ 0 := ne0 one_ne_zero _ _
theorem v'_ne : v' ≠ 0 := ne0 one_ne_zero _ _

/-- `Q = ⟨e₁⟩` and `P = ⟨e₁⟩ ⊕ ⟨e₂⟩` -/
def Q : M3 := (line Q2 e₁ e₁_ne).1
def P : M3 := (line Q2 e₁ e₁_ne).1 ⊔ (line Q2 e₂ e₂_ne).1

theorem o12 : (line Q2 e₁ e₁_ne).1 ≤ R2.ortho.perp (line Q2 e₂ e₂_ne).1 := line_orth (H := R2) e₁_ne e₂_ne (by
  rw [f_eq]; simp only [e₁, e₂, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, ← Q2.mk_zero, Q2.ext_iff]; norm_num)

/-- `v'` is the projection of `v` on `P` -/
theorem foot : (line Q2 v' v'_ne).1 = R2.ortho.foot (line Q2 v v_ne).1 P := by
  have h : R2.IsProj P v v' := by
    constructor
    · have : v' = e₁ + e₂ <• Q2.mk 1 1 := by
        funext i; fin_cases i
        · show Q2.mk 1 0 = Q2.mk 1 0 + Q2.mk 0 0 * Q2.mk 1 1; simp only [Q2.mk_mul, Q2.mk_add, Q2.ext_iff]; norm_num
        · show Q2.mk 1 1 = Q2.mk 0 0 + Q2.mk 1 0 * Q2.mk 1 1; simp only [Q2.mk_mul, Q2.mk_add, Q2.ext_iff]; norm_num
        · show Q2.mk 0 0 = Q2.mk 0 0 + Q2.mk 0 0 * Q2.mk 1 1; simp only [Q2.mk_mul, Q2.mk_add, Q2.ext_iff]; norm_num
      rw [this]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self _) (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    · intro u hu
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 ha
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hb
      have a0 : (v - v') 0 = 0 := sub_self _
      have a1 : (v - v') 1 = 0 := sub_self _
      have b2 : (s • e₁ + t • e₂) 2 = 0 := by
        show Q2.mk 0 0 * s.unop + Q2.mk 0 0 * t.unop = 0
        rw [Q2.mk_zero, zero_mul, zero_mul, add_zero]
      rw [f_eq, a0, a1, b2, mul_zero, mul_zero, zero_mul, add_zero, add_zero]
  exact (R2.foot_line v_ne v'_ne h).symm

/-- **The chain law fails for the average**: `p(x, Q) = 5/17`, and `p(x, P) p(x_P, Q) = 6/17`. -/
theorem avg_not_chain : pAvg (line Q2 v v_ne) Q = 5 / 17 ∧ pAvg (line Q2 v v_ne) P * pAvg (line Q2 v' v'_ne) Q = 6 / 17 ∧
    ¬ R2.ortho.Chain pAvg := by
  have r1 : R2.ratio (line Q2 v v_ne) (line Q2 e₁ e₁_ne).1 = Q2.mk (5 / 17) (-2 / 17) := ratio_is _ _ (by
    simp only [e₁, v, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, pow_two, Q2.ext_iff]; norm_num)
  have r2 : R2.ratio (line Q2 v v_ne) (line Q2 e₂ e₂_ne).1 = Q2.mk (7 / 17) (4 / 17) := ratio_is _ _ (by
    simp only [e₂, v, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, pow_two, Q2.ext_iff]; norm_num)
  have r3 : R2.ratio (line Q2 v' v'_ne) (line Q2 e₁ e₁_ne).1 = Q2.mk (1 / 2) (-1 / 4) := ratio_is _ _ (by
    simp only [e₁, v', Matrix.cons_val, Q2.mk_mul, Q2.mk_add, pow_two, Q2.ext_iff]; norm_num)
  have v1 : pAvg (line Q2 v v_ne) Q = 5 / 17 := by
    unfold Q; rw [pAvg_eq, r1]; show ((5 / 17 : ℚ) : ℝ) = _; norm_num
  have v2 : pAvg (line Q2 v v_ne) P = 12 / 17 := by
    unfold P; rw [pAvg_eq, ratio_sup _ o12, r1, r2, Q2.mk_add]; show ((5 / 17 + 7 / 17 : ℚ) : ℝ) = _; norm_num
  have v3 : pAvg (line Q2 v' v'_ne) Q = 1 / 2 := by
    unfold Q; rw [pAvg_eq, r3]; show ((1 / 2 : ℚ) : ℝ) = _; norm_num
  refine ⟨v1, by rw [v2, v3]; norm_num, fun h => ?_⟩
  have h := h _ P Q le_sup_left (by rw [← pAvg_T1.zero_iff, v2]; norm_num) _ foot
  rw [v1, v2, v3] at h
  norm_num at h

/-! ### No linear filter -/

/-- `n = (1, √2, 1)`, and `A = ⟨n⟩^⊥` -/
def n : Fin 3 → Q2 := ![Q2.mk 1 0, Q2.mk 0 1, Q2.mk 1 0]
theorem n_ne : n ≠ 0 := ne0 one_ne_zero _ _
noncomputable def A : M3 := R2.ortho.perp (line Q2 n n_ne).1

/-- `f₁ = (1, 1, 0)`, `f₂ = (1, -1, 0)` -/
def f₁ : Fin 3 → Q2 := ![Q2.mk 1 0, Q2.mk 1 0, Q2.mk 0 0]
def f₂ : Fin 3 → Q2 := ![Q2.mk 1 0, Q2.mk (-1) 0, Q2.mk 0 0]
theorem f₁_ne : f₁ ≠ 0 := ne0 one_ne_zero _ _
theorem f₂_ne : f₂ ≠ 0 := ne0 one_ne_zero _ _

/-- **two orthogonal bases of one plane give the same sum of states** -/
theorem same_sum : pAvg (line Q2 e₁ e₁_ne) + pAvg (line Q2 e₂ e₂_ne) = pAvg (line Q2 f₁ f₁_ne) + pAvg (line Q2 f₂ f₂_ne) := by
  have key : ∀ R : M3, R2.ratio (line Q2 e₁ e₁_ne) R + R2.ratio (line Q2 e₂ e₂_ne) R =
      R2.ratio (line Q2 f₁ f₁_ne) R + R2.ratio (line Q2 f₂ f₂_ne) R := by
    intro R
    obtain ⟨u, hu⟩ := exists_isProj (H := R2) R e₁
    obtain ⟨w, hw⟩ := exists_isProj (H := R2) R e₂
    have s1 : f₁ = e₁ + e₂ := by
      funext i; fin_cases i
      · show Q2.mk 1 0 = Q2.mk 1 0 + Q2.mk 0 0; simp only [Q2.mk_add, Q2.ext_iff]; norm_num
      · show Q2.mk 1 0 = Q2.mk 0 0 + Q2.mk 1 0; simp only [Q2.mk_add, Q2.ext_iff]; norm_num
      · show Q2.mk 0 0 = Q2.mk 0 0 + Q2.mk 0 0; simp only [Q2.mk_add, Q2.ext_iff]; norm_num
    have s2 : f₂ = e₁ - e₂ := by
      funext i; rw [sub_eq_add_neg]; fin_cases i
      · show Q2.mk 1 0 = Q2.mk 1 0 + -Q2.mk 0 0; simp only [Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num
      · show Q2.mk (-1) 0 = Q2.mk 0 0 + -Q2.mk 1 0; simp only [Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num
      · show Q2.mk 0 0 = Q2.mk 0 0 + -Q2.mk 0 0; simp only [Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num
    have p1 : R2.IsProj R f₁ (u + w) := ⟨R.add_mem hu.1 hw.1, by
      rw [s1, show e₁ + e₂ - (u + w) = (e₁ - u) + (e₂ - w) by abel]; exact (R2.perp R).add_mem hu.2 hw.2⟩
    have p2 : R2.IsProj R f₂ (u - w) := ⟨R.sub_mem hu.1 hw.1, by
      rw [s2, show e₁ - e₂ - (u - w) = (e₁ - u) - (e₂ - w) by abel]; exact (R2.perp R).sub_mem hu.2 hw.2⟩
    have q1 : R2.q e₁ = Q2.mk 1 0 := by rw [q_eq]; simp only [e₁, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, Q2.ext_iff]; norm_num
    have q2 : R2.q e₂ = Q2.mk 1 0 := by rw [q_eq]; simp only [e₂, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, Q2.ext_iff]; norm_num
    have q3 : R2.q f₁ = 2 := by
      rw [q_eq, show (2 : Q2) = Q2.mk 1 0 + Q2.mk 1 0 by rw [Q2.mk_one]; norm_num]
      simp only [f₁, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, Q2.ext_iff]; norm_num
    have q4 : R2.q f₂ = 2 := by
      rw [q_eq, show (2 : Q2) = Q2.mk 1 0 + Q2.mk 1 0 by rw [Q2.mk_one]; norm_num]
      simp only [f₂, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, Q2.ext_iff]; norm_num
    have two : (2 : Q2) ≠ 0 := by rw [← q3]; exact R2.q_ne f₁_ne
    rw [ratio_val e₁_ne hu, ratio_val e₂_ne hw, ratio_val f₁_ne p1, ratio_val f₂_ne p2, q1, q2, q3, q4, Q2.mk_one, div_one, div_one,
      ← add_div, eq_div_iff two, q_eq, q_eq, q_eq, q_eq]
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  funext R
  have := congrArg Q2.sp (key R); have h' := congrArg Q2.sm (key R)
  rw [map_add, map_add] at this h'
  show pAvg _ R + pAvg _ R = pAvg _ R + pAvg _ R
  unfold pAvg pPlus pMinus; linarith

/-- the state after `A`: a point `y` of `A` with `p(x, y) = p(x, A)` is the projection of `x` -/
theorem only_foot {x : Fin 3 → Q2} (hx : x ≠ 0) {B : M3} {u : Fin 3 → Q2} (h : R2.IsProj B x u) (hu : u ≠ 0) {y : Point M3} (yB : y.1 ≤ B)
    (e : pAvg (line Q2 x hx) y.1 = pAvg (line Q2 x hx) B) : y = line Q2 u hu := by
  obtain ⟨w, hw, rfl⟩ := exists_line y
  have wB := (line_le hw).1 yB
  -- `x` is orthogonal to the part of `B` orthogonal to `w`
  have dim : B = (line Q2 w hw).1 ⊔ (B ⊓ R2.ortho.perp (line Q2 w hw).1) := by
    refine le_antisymm (fun z hz => ?_) (sup_le yB inf_le_left)
    have hp := R2.isProj_line hw z
    rw [show z = w <• R2.co w z + (z - w <• R2.co w z) by abel]
    exact Submodule.add_mem_sup hp.1 ⟨B.sub_mem hz (B.smul_mem _ wB), hp.2⟩
  have s := pAvg_sup (line Q2 x hx) (line Q2 w hw).1 (B ⊓ R2.ortho.perp (line Q2 w hw).1) (by
    have := R2.ortho.anti (inf_le_right : B ⊓ R2.ortho.perp (line Q2 w hw).1 ≤ _); rwa [R2.ortho.invol] at this)
  rw [← dim, ← e] at s
  have z := (pAvg_T1.zero_iff _ _).1 (left_eq_add.1 s)
  have z := (line_le hx).1 z
  -- so `u` is a multiple of `w`
  have m : u - w <• R2.co w u ∈ B ⊓ R2.ortho.perp (line Q2 w hw).1 := ⟨B.sub_mem h.1 (B.smul_mem _ wB), (R2.isProj_line hw u).2⟩
  have z1 : R2.form (u - w <• R2.co w u) x = 0 := z _ m
  have z2 : R2.form (u - w <• R2.co w u) (x - u) = 0 := h.2 _ m.1
  have z3 : R2.form (u - w <• R2.co w u) u = 0 := by rw [R2.sub_right, z1, zero_sub, neg_eq_zero] at z2; exact z2
  have z4 : R2.form (u - w <• R2.co w u) (w <• R2.co w u) = 0 := by
    rw [R2.smul_right, R2.symm0 (R2.form_co hw u), zero_mul]
  have z5 : u - w <• R2.co w u = 0 := R2.aniso _ (by rw [R2.sub_right, z3, z4, sub_zero])
  have z6 : u = w <• R2.co w u := sub_eq_zero.1 z5
  have c0 : R2.co w u ≠ 0 := fun k => hu (by rw [z6, k, smul_zero'])
  have := line_smul hw c0
  rw [← this]
  exact Subtype.ext (by show Submodule.span _ _ = Submodule.span _ _; rw [← z6])

/-- the projection on `A` -/
theorem proj_A {x u : Fin 3 → Q2} {c : Q2} (h1 : u = x - n <• c) (h2 : R2.form n u = 0) : R2.IsProj A x u := by
  have := (R2.isProj_line n_ne x).perp
  rw [R2.co_of n_ne (a := c) (by rw [← h1]; exact h2), ← h1] at this
  exact this

/-- **No linear map is a filter for `A`**: a filter takes the state `p(x, ·)` to a multiple of a state `p(y, ·)`
    with `y ≤ A` and `p(x, y) = p(x, A)`, the multiple being `p(x, A)`.  On the two equal sums of `same_sum`
    this gives `11/16` and `155/272` at `⟨e₁⟩`. -/
theorem no_filter : ¬ ∃ θ : (M3 → ℝ) →ₗ[ℝ] (M3 → ℝ), ∀ x : Point M3, ¬ x.1 ≤ R2.ortho.perp A →
    ∃ y : Point M3, y.1 ≤ A ∧ pAvg x y.1 = pAvg x A ∧ θ (pAvg x) = pAvg x A • pAvg y := by
  rintro ⟨θ, h⟩
  -- the value at `⟨e₁⟩` of the image of one state
  have key : ∀ {x u : Fin 3 → Q2} (hx : x ≠ 0) (hu : u ≠ 0) {c r s : Q2}, u = x - n <• c → R2.form n u = 0 →
      R2.ratio (line Q2 x hx) (line Q2 n n_ne).1 = r → R2.ratio (line Q2 u hu) (line Q2 e₁ e₁_ne).1 = s → r.rat ≠ 1 →
      θ (pAvg (line Q2 x hx)) (line Q2 e₁ e₁_ne).1 = (1 - (r.rat : ℝ)) * (s.rat : ℝ) := by
    intro x u hx hu c r s h1 h2 hr hs r1
    have pA : pAvg (line Q2 x hx) A = 1 - (r.rat : ℝ) := by
      have := pAvg_add (line Q2 x hx) (line Q2 n n_ne).1
      rw [pAvg_eq _ (line Q2 n n_ne).1, hr] at this
      show pAvg _ (R2.ortho.perp _) = _; linarith
    obtain ⟨y, yA, e, t⟩ := h (line Q2 x hx) (by
      rw [← pAvg_T1.zero_iff, pA]
      intro k; exact r1 (by have : (r.rat : ℝ) = 1 := by linarith
                            exact_mod_cast this))
    rw [t, only_foot hx (proj_A h1 h2) hu yA e, pA]
    show (1 - (r.rat : ℝ)) * pAvg _ _ = _
    rw [pAvg_eq, hs]
  -- the four vectors
  have a1 := key e₁_ne (u := ![Q2.mk (3 / 4) 0, Q2.mk 0 (-1 / 4), Q2.mk (-1 / 4) 0]) (ne0 (by norm_num) _ _) (c := Q2.mk (1 / 4) 0) (r := Q2.mk (1 / 4) 0)
    (s := Q2.mk (3 / 4) 0) (by
      funext i; rw [sub_eq_add_neg]; fin_cases i
      · show Q2.mk _ _ = Q2.mk 1 0 + -(Q2.mk 1 0 * Q2.mk _ _); simp only [Q2.mk_mul, Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num
      · show Q2.mk _ _ = Q2.mk 0 0 + -(Q2.mk 0 1 * Q2.mk _ _); simp only [Q2.mk_mul, Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num
      · show Q2.mk _ _ = Q2.mk 0 0 + -(Q2.mk 1 0 * Q2.mk _ _); simp only [Q2.mk_mul, Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num)
    (by rw [f_eq]; simp only [n, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, ← Q2.mk_zero, Q2.ext_iff]; norm_num)
    (ratio_is _ _ (by simp only [n, e₁, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, pow_two, Q2.ext_iff]; norm_num))
    (ratio_is _ _ (by simp only [e₁, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, pow_two, Q2.ext_iff]; norm_num))
    (by show (1 / 4 : ℚ) ≠ 1; norm_num)
  have a2 := key e₂_ne (u := ![Q2.mk 0 (-1 / 4), Q2.mk (1 / 2) 0, Q2.mk 0 (-1 / 4)]) (fun k => mk_ne (a := 1 / 2) (b := 0) (by norm_num) (congrFun k 1))
    (c := Q2.mk 0 (1 / 4)) (r := Q2.mk (1 / 2) 0) (s := Q2.mk (1 / 4) 0) (by
      funext i; rw [sub_eq_add_neg]; fin_cases i
      · show Q2.mk _ _ = Q2.mk 0 0 + -(Q2.mk 1 0 * Q2.mk _ _); simp only [Q2.mk_mul, Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num
      · show Q2.mk _ _ = Q2.mk 1 0 + -(Q2.mk 0 1 * Q2.mk _ _); simp only [Q2.mk_mul, Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num
      · show Q2.mk _ _ = Q2.mk 0 0 + -(Q2.mk 1 0 * Q2.mk _ _); simp only [Q2.mk_mul, Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num)
    (by rw [f_eq]; simp only [n, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, ← Q2.mk_zero, Q2.ext_iff]; norm_num)
    (ratio_is _ _ (by simp only [n, e₂, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, pow_two, Q2.ext_iff]; norm_num))
    (ratio_is _ _ (by simp only [e₁, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, pow_two, Q2.ext_iff]; norm_num))
    (by show (1 / 2 : ℚ) ≠ 1; norm_num)
  have a3 := key f₁_ne (u := ![Q2.mk (3 / 4) (-1 / 4), Q2.mk (1 / 2) (-1 / 4), Q2.mk (-1 / 4) (-1 / 4)]) (ne0 (by norm_num) _ _)
    (c := Q2.mk (1 / 4) (1 / 4)) (r := Q2.mk (3 / 8) (1 / 4)) (s := Q2.mk (31 / 68) (-2 / 17)) (by
      funext i; rw [sub_eq_add_neg]; fin_cases i
      · show Q2.mk _ _ = Q2.mk 1 0 + -(Q2.mk 1 0 * Q2.mk _ _); simp only [Q2.mk_mul, Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num
      · show Q2.mk _ _ = Q2.mk 1 0 + -(Q2.mk 0 1 * Q2.mk _ _); simp only [Q2.mk_mul, Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num
      · show Q2.mk _ _ = Q2.mk 0 0 + -(Q2.mk 1 0 * Q2.mk _ _); simp only [Q2.mk_mul, Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num)
    (by rw [f_eq]; simp only [n, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, ← Q2.mk_zero, Q2.ext_iff]; norm_num)
    (ratio_is _ _ (by simp only [n, f₁, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, pow_two, Q2.ext_iff]; norm_num))
    (ratio_is _ _ (by simp only [e₁, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, pow_two, Q2.ext_iff]; norm_num))
    (by show (3 / 8 : ℚ) ≠ 1; norm_num)
  have a4 := key f₂_ne (u := ![Q2.mk (3 / 4) (1 / 4), Q2.mk (-1 / 2) (-1 / 4), Q2.mk (-1 / 4) (1 / 4)]) (ne0 (by norm_num) _ _)
    (c := Q2.mk (1 / 4) (-1 / 4)) (r := Q2.mk (3 / 8) (-1 / 4)) (s := Q2.mk (31 / 68) (2 / 17)) (by
      funext i; rw [sub_eq_add_neg]; fin_cases i
      · show Q2.mk _ _ = Q2.mk 1 0 + -(Q2.mk 1 0 * Q2.mk _ _); simp only [Q2.mk_mul, Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num
      · show Q2.mk _ _ = Q2.mk (-1) 0 + -(Q2.mk 0 1 * Q2.mk _ _); simp only [Q2.mk_mul, Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num
      · show Q2.mk _ _ = Q2.mk 0 0 + -(Q2.mk 1 0 * Q2.mk _ _); simp only [Q2.mk_mul, Q2.mk_neg, Q2.mk_add, Q2.ext_iff]; norm_num)
    (by rw [f_eq]; simp only [n, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, ← Q2.mk_zero, Q2.ext_iff]; norm_num)
    (ratio_is _ _ (by simp only [n, f₂, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, pow_two, Q2.ext_iff]; norm_num))
    (ratio_is _ _ (by simp only [e₁, Matrix.cons_val, Q2.mk_mul, Q2.mk_add, pow_two, Q2.ext_iff]; norm_num))
    (by show (3 / 8 : ℚ) ≠ 1; norm_num)
  have s := congrFun (congrArg θ same_sum) (line Q2 e₁ e₁_ne).1
  rw [map_add, map_add] at s
  have s : θ (pAvg (line Q2 e₁ e₁_ne)) (line Q2 e₁ e₁_ne).1 + θ (pAvg (line Q2 e₂ e₂_ne)) (line Q2 e₁ e₁_ne).1 =
    θ (pAvg (line Q2 f₁ f₁_ne)) (line Q2 e₁ e₁_ne).1 + θ (pAvg (line Q2 f₂ f₂_ne)) (line Q2 e₁ e₁_ne).1 := s
  rw [a1, a2, a3, a4] at s
  have s : (1 - ((1 / 4 : ℚ) : ℝ)) * ((3 / 4 : ℚ) : ℝ) + (1 - ((1 / 2 : ℚ) : ℝ)) * ((1 / 4 : ℚ) : ℝ) =
    (1 - ((3 / 8 : ℚ) : ℝ)) * ((31 / 68 : ℚ) : ℝ) + (1 - ((3 / 8 : ℚ) : ℝ)) * ((31 / 68 : ℚ) : ℝ) := s
  norm_num at s

end NoFilter

end Herm

end ChainLaw
