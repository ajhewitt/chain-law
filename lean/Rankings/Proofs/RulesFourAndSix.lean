import Rankings.Proofs.RuleFive
import Shared.Space.RootTwo

/-!
# Rules (R4) and (R6) are needed

The rankings of `Rankings.needed_R4` and `Rankings.needed_R6`, on the
rays of `ℚ(√2)⁴`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Excl

open Herm

/-- **`ℚ(√2)⁴` with the standard form** -/
def Q4 : Herm Q2 (Fin 4 → Q2) := stdF Q2.sp (fun _ => rfl) (Fin 4)

theorem Q4_rich : Q4.excl.Rich := stdF_rich Q2.sp (fun _ => rfl) 0

theorem Q4_pos (σ : Q2 →+* ℝ) : ∀ v, v ≠ 0 → 0 < σ (Q4.q v) := by
  intro v v0
  have e : σ (Q4.q v) = ∑ i, σ (v i) ^ 2 := by
    show σ (∑ i, star (v i) * v i) = _
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [star_trivial, map_mul, pow_two]
  rw [e]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) fun k => v0 ?_
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (σ (v i))).1 k.symm i (Finset.mem_univ i)
  exact σ.injective (((pow_eq_zero_iff two_ne_zero).1 this).trans (map_zero σ).symm)

/-- **states near to a given one for both embeddings** -/
theorem Q4_near (x : Point (Submodule Q2ᵐᵒᵖ (Fin 4 → Q2))) {μ : ℝ} (hμ : μ < 1) : ∃ y, y ≠ x ∧ ¬ Q4.excl.perp x y ∧
    μ < Q2.sp (Q4.prF x y) ∧ μ < Q2.sm (Q4.prF x y) := by
  obtain ⟨b, xb⟩ := Q4_rich.other x
  have hx := (rep_spec x).1
  have hb := (rep_spec b).1
  -- a bound for one embedding
  have one : ∀ {A B : ℝ}, 0 < A → 0 < B → ∃ N : ℕ, ∀ n ≥ N, μ < A / (A + (1 / ((n : ℝ) + 1)) ^ 2 * B) := by
    intro A B hA hB
    obtain ⟨N, hN⟩ := exists_nat_gt (B / (A * (1 - μ)))
    refine ⟨N, fun n hn => ?_⟩
    have m : 0 < 1 - μ := by linarith
    have n0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h0 : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : B / (A * (1 - μ)) < (n : ℝ) + 1 := hN.trans (by linarith)
    rw [div_lt_iff₀ (by positivity)] at h1
    have h2 : (1 / ((n : ℝ) + 1)) ^ 2 * B < A * (1 - μ) := by
      have h3 : (1 / ((n : ℝ) + 1)) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
        have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one n0]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
        have p : 0 < 1 / ((n : ℝ) + 1) := by positivity
        nlinarith
      refine (mul_le_mul_of_nonneg_right h3 hB.le).trans_lt ?_
      rw [one_div, inv_mul_lt_iff₀ n0]; exact h1
    have p : 0 < (1 / ((n : ℝ) + 1)) ^ 2 * B := by positivity
    rw [lt_div_iff₀ (by positivity)]
    by_cases k : μ ≤ 0
    · exact (mul_nonpos_of_nonpos_of_nonneg k (by positivity)).trans_lt hA
    · push Not at k
      have : μ * ((1 / ((n : ℝ) + 1)) ^ 2 * B) < 1 * (A * (1 - μ)) := by gcongr
      linarith
  obtain ⟨N, hN⟩ := one (Q4_pos Q2.sp _ hx) (Q4_pos Q2.sp _ hb)
  obtain ⟨N', hN'⟩ := one (Q4_pos Q2.sm _ hx) (Q4_pos Q2.sm _ hb)
  set n := max N N'
  have s0 : (1 / ((n : Q2) + 1)) ≠ 0 := by
    have : (n : Q2) + 1 ≠ 0 := fun k => by
      have := congrArg Q2.sp k
      rw [map_add, map_natCast, map_one, map_zero] at this
      have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      linarith
    exact one_div_ne_zero this
  obtain ⟨y, -, -, -, -, ne, xy, -, e⟩ := exists_alternatives (H := Q4) xb s0
  have key : ∀ σ : Q2 →+* ℝ, σ (Q4.prF x y) = σ (Q4.q (rep x)) / (σ (Q4.q (rep x)) + (1 / ((n : ℝ) + 1)) ^ 2 * σ (Q4.q (rep b))) := by
    intro σ
    rw [e, map_div₀, map_add, map_mul, map_pow, map_div₀, map_add, map_natCast, map_one]
  exact ⟨y, ne, xy, by rw [key]; exact hN n (le_max_left _ _), by rw [key]; exact hN' n (le_max_right _ _)⟩

theorem Q4_wp : Wts Q4.excl fun x y => Q2.sp (Q4.prF x y) :=
  wts_of Q2.sp (Q4_pos _) fun x μ hμ => by obtain ⟨y, h1, h2, h3, -⟩ := Q4_near x hμ; exact ⟨y, h1, h2, h3⟩

theorem Q4_wm : Wts Q4.excl fun x y => Q2.sm (Q4.prF x y) :=
  wts_of Q2.sm (Q4_pos _) fun x μ hμ => by obtain ⟨y, h1, h2, -, h3⟩ := Q4_near x hμ; exact ⟨y, h1, h2, h3⟩

theorem sp_pi {x y : Point (Submodule Q2ᵐᵒᵖ (Fin 4 → Q2))} (U : Q4.excl.Seq x y) :
    Q2.sp (Q4.piF U) = U.val fun x y => Q2.sp (Q4.prF x y) := Seq.val_map (Q2.sp : Q2 →* ℝ) _ U
theorem sm_pi {x y : Point (Submodule Q2ᵐᵒᵖ (Fin 4 → Q2))} (U : Q4.excl.Seq x y) :
    Q2.sm (Q4.piF U) = U.val fun x y => Q2.sm (Q4.prF x y) := Seq.val_map (Q2.sm : Q2 →* ℝ) _ U

/-- the value `σ₊(p) σ₋(p)` of a step -/
theorem Q4_wt : Wts Q4.excl fun x y => Q2.sp (Q4.prF x y) * Q2.sm (Q4.prF x y) := Q4_wp.mul Q4_wm fun x _ hμ => Q4_near x hμ

/-! ### The fourth row -/

/-- the sum of the two weights of a sequence -/
def sumOf {a : Point (Submodule Q2ᵐᵒᵖ (Fin 4 → Q2))} (U : Q4.excl.From a) : ℝ := Q2.sp (Q4.piF U.2) + Q2.sm (Q4.piF U.2)

/-- `s = √2` or `s = -√2`: the weight of the step from `⟨e₁⟩` to `⟨e₁ + e₂ r⟩` -/
theorem Q4_weight (σ : Q2 →+* ℝ) (r : Q2) (n : (![1, r, 0, 0] : Fin 4 → Q2) ≠ 0) :
    σ (Q4.prF (e1 Q2) (line Q2 _ n)) = 1 / (1 + σ r ^ 2) := by
  have f : ∀ u w : Fin 4 → Q2, Q4.form u w = ∑ i, star (u i) * w i := fun _ _ => rfl
  have a1 : Q4.form ![1, 0, 0, 0] ![1, r, 0, 0] = 1 := by rw [f, Fin.sum_univ_four]; simp
  have a2 : Q4.q ![1, 0, 0, 0] = 1 := by show Q4.form _ _ = 1; rw [f, Fin.sum_univ_four]; simp
  have a3 : Q4.q ![1, r, 0, 0] = 1 + r ^ 2 := by
    show Q4.form _ _ = _; rw [f, Fin.sum_univ_four]; simp [star_trivial, pow_two]
  rw [e1, prF_line, a1, a2, a3, one_mul, one_pow, map_div₀, map_one, map_add, map_one, map_pow]

theorem Q4_vec (r : Q2) : (![1, r, 0, 0] : Fin 4 → Q2) ≠ 0 := fun k => one_ne_zero (congrFun k 0)

theorem Q4_possible (r : Q2) : ¬ Q4.excl.perp (e1 Q2) (line Q2 _ (Q4_vec r)) := by
  rw [e1, Q4.perp_line]
  have f : ∀ u w : Fin 4 → Q2, Q4.form u w = ∑ i, star (u i) * w i := fun _ _ => rfl
  rw [f, Fin.sum_univ_four]; simp

/-- **(R4) is needed.** -/
theorem needed_R4 : (Ranking.byVal sumOf : Q4.excl.Ranking (e1 Q2)).Total ∧
    let R : Q4.excl.Ranking (e1 Q2) := Ranking.byVal sumOf
    R.R1 ∧ R.R2 ∧ R.R3 ∧ ¬ R.R4 ∧ R.R5 ∧ R.R6 := by
  have P := Q4_wp
  have M := Q4_wm
  have ps := fun {x y : Point (Submodule Q2ᵐᵒᵖ (Fin 4 → Q2))} (U : Q4.excl.Seq x y) => P.val_pos U
  have ms := fun {x y : Point (Submodule Q2ᵐᵒᵖ (Fin 4 → Q2))} (U : Q4.excl.Seq x y) => M.val_pos U
  have val : ∀ U : Q4.excl.From (e1 Q2), sumOf U = U.2.val (fun x y => Q2.sp (Q4.prF x y)) + U.2.val fun x y => Q2.sm (Q4.prF x y) := by
    intro U; unfold sumOf; rw [sp_pi, sm_pi]
  have chp : Chain Q4.excl fun x y => Q2.sp (Q4.prF x y) := chain_of Q2.sp
  have chm : Chain Q4.excl fun x y => Q2.sm (Q4.prF x y) := chain_of Q2.sm
  -- the powers of a detour
  have small : ∀ (L : Q4.excl.Seq (e1 Q2) (e1 Q2)), L.length ≠ 0 → ∀ ε : ℝ, 0 < ε → ∃ n, sumOf (L.pow n).fr < ε := by
    intro L n ε hε
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (half_pos hε) (P.val_lt L n)
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hε) (M.val_lt L n)
    refine ⟨max k m, ?_⟩
    rw [val, Wts.val_pow, Wts.val_pow]
    have h1 := pow_le_pow_of_le_one (ps L).le (P.val_le L) (le_max_left k m)
    have h2 := pow_le_pow_of_le_one (ms L).le (M.val_le L) (le_max_right k m)
    linarith
  refine ⟨Ranking.byVal_total _, fun P' S xy xz zy i => ?_, fun P' h ne => ?_, fun {x} U V g => ?_, fun h => ?_, fun L n V => ?_, ?_⟩
  · have h1 := P.r1 chp P' S xy xz zy i
    have h2 := M.r1 chm P' S xy xz zy i
    exact ⟨by show sumOf _ ≤ sumOf _; rw [val, val]; exact add_le_add h1.1 h2.1,
      by show sumOf _ ≤ sumOf _; rw [val, val]; exact add_le_add h1.2 h2.2⟩
  · rw [Ranking.byVal_gt, val, val]
    exact add_lt_add (Ranking.byVal_gt.1 (P.r2 P' h ne)) (Ranking.byVal_gt.1 (M.r2 P' h ne))
  · have g := Ranking.byVal_gt.1 g
    have u0 : 0 < sumOf U.fr := by rw [val]; exact add_pos (ps _) (ms _)
    set μ := sumOf V / sumOf U.fr with hμ
    have m1 : μ < 1 := (div_lt_one u0).2 g
    obtain ⟨y, ne, xy, l1, l2⟩ := Q4_near x (μ := 1 - (1 - μ) / 2) (by linarith)
    refine ⟨Seq.back xy, Wts.back_length xy ne, ?_⟩
    show sumOf V ≤ sumOf (U.app (Seq.back xy)).fr
    have m0 : 0 ≤ μ := div_nonneg (by rw [val]; exact (add_pos (ps _) (ms _)).le) u0.le
    have sq : ∀ {c : ℝ}, 1 - (1 - μ) / 2 < c → μ ≤ c ^ 2 := by
      intro c hc
      have := mul_self_lt_mul_self (by linarith : 0 ≤ 1 - (1 - μ) / 2) hc
      nlinarith [sq_nonneg (1 - μ)]
    have e : sumOf V = μ * sumOf U.fr := by rw [hμ]; field_simp
    rw [e, val, val]
    show μ * (U.val _ + U.val _) ≤ (U.app _).val _ + (U.app _).val _
    rw [Wts.val_app, Wts.val_app, P.val_back, M.val_back, mul_add, mul_comm (U.val _), mul_comm (U.val _)]
    exact add_le_add (mul_le_mul_of_nonneg_right (sq l1) (ps U).le) (mul_le_mul_of_nonneg_right (sq l2) (ms U).le)
  · -- the three detours
    let U := Seq.back (Q4_possible (1 + Q2.w))
    let V := Seq.back (Q4_possible 1)
    let W := Seq.back (Q4_possible (1 - Q2.w))
    have s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have wp : Q2.sp Q2.w = √2 := by unfold Q2.w; rw [Q2.sp_mk]; norm_num
    have wm : Q2.sm Q2.w = -√2 := by unfold Q2.w; rw [Q2.sm_mk]; norm_num
    have vb : ∀ (σ : Q2 →+* ℝ) (T : Wts Q4.excl fun x y => σ (Q4.prF x y)) (r : Q2),
        (Seq.back (Q4_possible r)).val (fun x y => σ (Q4.prF x y)) = (1 / (1 + σ r ^ 2)) ^ 2 := by
      intro σ T r; rw [T.val_back, Q4_weight]
    have r1 : (1 : ℝ) / (1 + (1 + √2) ^ 2) = (2 - √2) / 4 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]; nlinarith
    have r2 : (1 : ℝ) / (1 + (1 - √2) ^ 2) = (2 + √2) / 4 := by
      rw [div_eq_div_iff (by positivity) (by norm_num)]; nlinarith
    have p1 : Q2.sp (1 + Q2.w) = 1 + √2 := by rw [map_add, map_one, wp]
    have p2 : Q2.sm (1 + Q2.w) = 1 - √2 := by rw [map_add, map_one, wm]; ring
    have p3 : Q2.sp (1 - Q2.w) = 1 - √2 := by rw [map_sub, map_one, wp]
    have p4 : Q2.sm (1 - Q2.w) = 1 + √2 := by rw [map_sub, map_one, wm]; ring
    have eU : sumOf U.fr = 3 / 4 := by
      rw [val]; show U.val _ + U.val _ = _
      rw [vb _ P, vb _ M, p1, p2, r1, r2]; nlinarith
    have eV : sumOf V.fr = 1 / 2 := by
      rw [val]; show V.val _ + V.val _ = _
      rw [vb _ P, vb _ M, map_one, map_one]; norm_num
    have eUW : sumOf (U.app W).fr = 1 / 32 := by
      rw [val]; show (U.app W).val _ + (U.app W).val _ = _
      rw [Wts.val_app, Wts.val_app, vb _ P, vb _ M, vb _ P, vb _ M, p1, p2, p3, p4, r1, r2]
      have : (2 - √2) / 4 * ((2 + √2) / 4) = 1 / 8 := by nlinarith
      have e1 : ((2 - √2) / 4) ^ 2 * ((2 + √2) / 4) ^ 2 = 1 / 64 := by rw [← mul_pow, this]; norm_num
      rw [mul_comm (((2 + √2) / 4) ^ 2), e1]; norm_num
    have eVW : sumOf (V.app W).fr = 3 / 16 := by
      rw [val]; show (V.app W).val _ + (V.app W).val _ = _
      rw [Wts.val_app, Wts.val_app, vb _ P, vb _ M, vb _ P, vb _ M, p3, p4, r1, r2, map_one, map_one]; nlinarith
    have h1 : sumOf V.fr ≤ sumOf U.fr := by rw [eU, eV]; norm_num
    have h2 := (h.1 U V W).1 h1
    change sumOf (V.app W).fr ≤ sumOf (U.app W).fr at h2
    rw [eUW, eVW] at h2; norm_num at h2
  · obtain ⟨k, hk⟩ := small L n (sumOf V) (by rw [val]; exact add_pos (ps _) (ms _))
    exact ⟨k, hk.le⟩
  · -- one of two alternatives has a weight of at least one half
    obtain ⟨b, ab⟩ := Q4_rich.other (e1 Q2)
    obtain ⟨y, ne, xy, -⟩ := Q4_near (e1 Q2) one_pos
    obtain ⟨n, hn⟩ := small (Seq.back xy) (Wts.back_length xy ne) (1 / 4) (by norm_num)
    refine ⟨b, (Seq.back xy).pow n, fun k => Q4.excl.irrefl (e1 Q2) (by rw [k] at ab; exact ab), fun z z' hz hz' zz _ h h' => ?_⟩
    have s := congrArg Q2.sp (prF_sum ab hz hz' zz)
    rw [map_add, map_one] at s
    have big : ∀ {u} (k : ¬ Q4.excl.perp (e1 Q2) u), 1 / 2 ≤ Q2.sp (Q4.prF (e1 Q2) u) →
        sumOf ((Seq.back xy).pow n).fr ≤ sumOf (Seq.back k).fr := by
      intro u k l
      refine hn.le.trans ?_
      rw [val]
      show _ ≤ (Seq.back k).val _ + (Seq.back k).val _
      have := ms (Seq.back k)
      rw [P.val_back]
      have : (1 / 2 : ℝ) ^ 2 ≤ Q2.sp (Q4.prF (e1 Q2) u) ^ 2 := pow_le_pow_left₀ (by norm_num) l 2
      linarith
    by_cases l : 1 / 2 ≤ Q2.sp (Q4.prF (e1 Q2) z)
    · exact Or.inl (big h l)
    · exact Or.inr (big h' (by push Not at l; linarith))

/-! ### The sixth row -/

/-- **(R6) is needed.** -/
theorem needed_R6 : (Ranking.byVal fun U => Q2.sp (Q4.piF U.2) * Q2.sm (Q4.piF U.2) : Q4.excl.Ranking (e1 Q2)).Total ∧
    let R : Q4.excl.Ranking (e1 Q2) := Ranking.byVal fun U => Q2.sp (Q4.piF U.2) * Q2.sm (Q4.piF U.2)
    R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ ¬ R.R6 := by
  have T := Q4_wt
  have P := Q4_wp
  have M := Q4_wm
  have same : (Ranking.byVal fun U => Q2.sp (Q4.piF U.2) * Q2.sm (Q4.piF U.2) : Q4.excl.Ranking (e1 Q2)) =
      Ranking.byProd fun x y => Q2.sp (Q4.prF x y) * Q2.sm (Q4.prF x y) := by
    unfold Ranking.byProd; congr 1; funext U
    let g : Q2 →* ℝ :=
      { toFun := fun z => Q2.sp z * Q2.sm z
        map_one' := by rw [map_one, map_one, mul_one]
        map_mul' := fun a b => by rw [map_mul, map_mul]; ring }
    exact Seq.val_map g _ U.2
  have ch : Chain Q4.excl fun x y => Q2.sp (Q4.prF x y) * Q2.sm (Q4.prF x y) := fun {x z y} h => by
    have h1 := (chain_of (H := Q4) Q2.sp) h
    have h2 := (chain_of (H := Q4) Q2.sm) h
    beta_reduce at h1 h2 ⊢
    rw [← h1, ← h2]; ring
  rw [same]
  refine ⟨Ranking.byVal_total _, T.r1 ch, T.r2, T.r3, T.r4, T.r5, ?_⟩
  rintro ⟨b, S, ba, h⟩
  -- the line is spanned by `a` and a state that `a` excludes
  obtain ⟨c, h1, h2, h3⟩ := Q4_rich.leaves ba
  have ac := Q4.excl.symm h1
  have line : Q4.excl.Line (e1 Q2) b = Q4.excl.Line (e1 Q2) c := Set.ext fun z =>
    ⟨fun h t ta tc => h t ta (Q4.excl.symm ((h3 t ta).1 (Q4.excl.symm tc))),
      fun h t ta tb => h t ta (Q4.excl.symm ((h3 t ta).2 (Q4.excl.symm tb)))⟩
  have ha := (rep_spec (e1 Q2)).1
  have hc := (rep_spec c).1
  set ε := S.val fun x y => Q2.sp (Q4.prF x y) * Q2.sm (Q4.prF x y) with hε
  have ε0 : 0 < ε := T.val_pos S
  -- the unit `1 + √2` and its conjugate
  set r : Q2 := 1 + Q2.w
  have rp : Q2.sp r = 1 + √2 := by
    show Q2.sp (1 + Q2.w) = _; unfold Q2.w; rw [map_add, map_one, Q2.sp_mk]; norm_num
  have rm : Q2.sm r = 1 - √2 := by
    show Q2.sm (1 + Q2.w) = _; unfold Q2.w; rw [map_add, map_one, Q2.sm_mk]; push_cast; ring
  obtain ⟨b1, b2⟩ := Q2.root_lt
  have g1 : 1 < Q2.sp r ^ 2 := by rw [rp]; nlinarith
  have g2 : Q2.sm r ^ 2 < 1 := by rw [rm]; nlinarith
  have g3 : 0 < Q2.sm r ^ 2 := by
    rw [rm]; have : 1 - √2 ≠ 0 := by linarith
    positivity
  have A := Q4_pos Q2.sp _ ha
  have B := Q4_pos Q2.sp _ hc
  have A' := Q4_pos Q2.sm _ ha
  have B' := Q4_pos Q2.sm _ hc
  set A₁ := Q2.sp (Q4.q (rep (e1 Q2)))
  set B₁ := Q2.sp (Q4.q (rep c))
  set A₂ := Q2.sm (Q4.q (rep (e1 Q2)))
  set B₂ := Q2.sm (Q4.q (rep c))
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (A₁ / (ε * B₁)) g1
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show 0 < ε * A₂ / B₂ by positivity) g2
  set n := max k m
  have r0 : r ^ n ≠ 0 := pow_ne_zero _ fun k => by
    have := congrArg Q2.sp k; rw [rp, map_zero] at this; linarith
  obtain ⟨y, y', hy, hy', yy, ne, ay, ay', e⟩ := exists_alternatives (H := Q4) ac r0
  have s1 : Q2.sp (Q4.prF (e1 Q2) y) < ε := by
    rw [e, map_div₀, map_add, map_mul, map_pow, map_pow]
    show A₁ / (A₁ + (Q2.sp r ^ n) ^ 2 * B₁) < ε
    have h4 : A₁ / (ε * B₁) < (Q2.sp r ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm n 2, pow_mul]; exact hk.trans_le (pow_le_pow_right₀ g1.le (le_max_left _ _))
    rw [div_lt_iff₀ (by positivity)] at h4
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos ε0 A]
  have s2 : Q2.sm (Q4.prF (e1 Q2) y') < ε := by
    have h5 := congrArg Q2.sm (prF_sum ac hy hy' yy)
    rw [map_add, map_one, e, map_div₀, map_add, map_mul, map_pow, map_pow] at h5
    have h6 : Q2.sm (Q4.prF (e1 Q2) y') = 1 - A₂ / (A₂ + (Q2.sm r ^ n) ^ 2 * B₂) := by linarith
    have h4 : (Q2.sm r ^ n) ^ 2 < ε * A₂ / B₂ := by
      rw [← pow_mul, mul_comm n 2, pow_mul]
      exact (pow_le_pow_of_le_one g3.le g2.le (le_max_right _ _)).trans_lt hm
    have h7 : 0 ≤ (Q2.sm r ^ n) ^ 2 := by positivity
    rw [lt_div_iff₀ B'] at h4
    have h8 : 1 - A₂ / (A₂ + (Q2.sm r ^ n) ^ 2 * B₂) = (Q2.sm r ^ n) ^ 2 * B₂ / (A₂ + (Q2.sm r ^ n) ^ 2 * B₂) := by
      field_simp; ring
    rw [h6, h8, div_lt_iff₀ (by positivity)]
    have : 0 ≤ ε * ((Q2.sm r ^ n) ^ 2 * B₂) := by positivity
    linarith
  -- both returns are less plausible than `S`
  have le1 : ∀ {u : Point (Submodule Q2ᵐᵒᵖ (Fin 4 → Q2))} (k : ¬ Q4.excl.perp (e1 Q2) u),
      Q2.sp (Q4.prF (e1 Q2) u) * Q2.sm (Q4.prF (e1 Q2) u) < ε →
        ¬ ε ≤ (Seq.back k).val fun x y => Q2.sp (Q4.prF x y) * Q2.sm (Q4.prF x y) := by
    intro u k l
    rw [T.val_back, not_le]
    have p := T.pos k
    have q := T.val_le (Seq.step k)
    rw [T.val_step] at q
    exact (pow_le_of_le_one p.le q two_ne_zero).trans_lt l
  have up : ∀ {σ : Q2 →+* ℝ} (T : Wts Q4.excl fun x y => σ (Q4.prF x y)) {u : Point (Submodule Q2ᵐᵒᵖ (Fin 4 → Q2))}
      (k : ¬ Q4.excl.perp (e1 Q2) u), σ (Q4.prF (e1 Q2) u) ≤ 1 := by
    intro σ T u k; have := T.val_le (Seq.step k); rwa [T.val_step] at this
  rw [line] at h
  rcases h y y' hy hy' yy ne ay ay' with h | h
  · refine le1 ay ?_ h
    exact (mul_le_of_le_one_right (P.pos ay).le (up M ay)).trans_lt s1
  · refine le1 ay' ?_ h
    exact (mul_le_of_le_one_left (M.pos ay').le (up P ay')).trans_lt s2

end ChainLaw.Excl
