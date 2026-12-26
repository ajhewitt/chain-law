import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Answers.Proofs.Answers
import Answers.Proofs.Plane
import Shared.Table.Addition

/-!
# Three ways, the price of an answer, and the rules of Born and Lüders

* Three ways interfere only in pairs (`Answers.three_ways`), as a statement on sequences.
* Whatever tells the answer to an open question beforehand is itself the answer to an open question,
  and costs something that was certain (`Answers.cost`).
* No finite set of states has three that exclude one another.
* The states are rays, with the Born rule and Lüders' rule (`Answers.born_luders`).
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw

/-- **No finite set of states** has three that exclude one another: the changes form a group, and every
    multiple of a change is a change. -/
theorem Table.Three.infinite {X : Type*} {T : Table X} (h : T.Three) : Infinite X := by
  obtain ⟨a, b, _, ab, -, -⟩ := id h
  obtain ⟨v, -, va, vb⟩ := T.third ab
  have ne : h.nu a v ≠ 0 := by
    intro k
    have e := h.pair_nu_self va
    rw [k, map_zero] at e
    have va1 : v ≠ a := by rintro rfl; exact vb ab
    have e2 : T.p v a = 1 := inv_eq_one.1 (by linarith)
    exact va1 (T.eq_of_one e2)
  have mem : ∀ n : ℤ, n • h.nu a v ∈ h.G a := fun n => (h.G a).zsmul_mem (h.nu_mem va) n
  choose z _ hz using mem
  refine Infinite.of_injective z fun m n hmn => ?_
  have e : m • h.nu a v = n • h.nu a v := by rw [← hz m, ← hz n, hmn]
  have e2 : ((m : ℝ) - n) • h.nu a v = 0 := by
    have k : ((m : ℝ) - n) • h.nu a v = m • h.nu a v - n • h.nu a v := by module
    rw [k, e, sub_self]
  have := (smul_eq_zero.1 e2).resolve_right ne
  exact_mod_cast sub_eq_zero.1 this

end ChainLaw

namespace ChainLaw.World

variable {A : Type*} {W : World A} {ans : W.State → A}

/-- The way by `c`. -/
theorem Premise1.by_yes (H : W.Premise1 ans) (x c : W.State) (v : List A) :
    x.prob (ans c :: v) = x.prob [ans c] * c.prob v := by
  by_cases h : x.prob [ans c] = 0
  · rw [x.prob_cons_zero _ _ h, h, zero_mul]
  · have p : 0 < x.prob [ans c] := lt_of_le_of_ne (x.prob_nonneg _) (Ne.symm h)
    have e : x.run [ans c] p = c := (H.certain c _).1 (Premise1.run_certain x p)
    rw [x.prob_cons _ _ p, e]

/-- What the no to `b` leaves. -/
theorem Premise1.by_no (H : W.Premise1 ans) (x b y : W.State) :
    x.prob [W.no (ans b), ans y] = (1 - H.table.p x b) * H.table.p (H.table.lv b x) y := by
  by_cases h : x = b
  · subst h
    rw [x.prob_cons_zero _ _ (H.no_self x), H.table.self]; ring
  · have p := H.no_pos h
    rw [x.prob_cons _ _ p]
    have e : H.table.lv b x = x.run _ p := by
      show leave ans b x = _
      unfold leave; rw [dif_pos p]
    rw [e]
    have := x.prob_one (ans b)
    show _ = (1 - x.prob [ans b]) * _
    rw [show 1 - x.prob [ans b] = x.prob [W.no (ans b)] by linarith]; rfl

/-- **Three ways interfere only in pairs.** -/
theorem Premise1.three_ways (H : W.Premise1 ans) {c u t : W.State} (cu : Excludes ans c u)
    (ct : Excludes ans c t) (ut : Excludes ans u t) {x : W.State}
    (hx : ∀ z, Excludes ans z c → Excludes ans z u → Excludes ans z t → Excludes ans x z)
    (y : W.State) : x.prob [ans y] - (x.prob [W.no (ans c), ans y] + x.prob [W.no (ans u), ans y] +
      x.prob [W.no (ans t), ans y]) + (x.prob [ans c, ans y] + x.prob [ans u, ans y] +
        x.prob [ans t, ans y]) = 0 := by
  set T := H.table with hT
  have tri : T.Tri c u t := ⟨cu, ct, ut⟩
  have on : T.p x c + T.p x u + T.p x t = 1 :=
    (tri.on3_iff x).2 fun w wc wu wt => T.symm0 (hx w wc wu wt)
  rw [H.by_no, H.by_no, H.by_no, H.by_yes x c [ans y], H.by_yes x u [ans y], H.by_yes x t [ans y]]
  show T.p x y - ((1 - T.p x c) * T.p (T.lv c x) y + (1 - T.p x u) * T.p (T.lv u x) y +
    (1 - T.p x t) * T.p (T.lv t x) y) + (T.p x c * T.p c y + T.p x u * T.p u y + T.p x t * T.p t y) = 0
  have uc : T.p u c = 0 := T.symm0 tri.ab
  have tc : T.p t c = 0 := T.symm0 tri.ac
  have tu : T.p t u = 0 := T.symm0 tri.bc
  by_cases hc : T.p x c = 0
  · -- `x` is on the line of `u` and `t`
    have e0 : T.lv c x = x := T.lv_of_perp hc
    have e1 : (1 - T.p x u) * T.p (T.lv u x) y = T.p x t * T.p t y := by
      by_cases h : x = u
      · subst h
        have : T.p x t = 0 := tri.bc
        rw [T.self, this]; ring
      · rw [T.lv_line (c := u) (u := t) tu (by linarith) h, show 1 - T.p x u = T.p x t by linarith]
    have e2 : (1 - T.p x t) * T.p (T.lv t x) y = T.p x u * T.p u y := by
      by_cases h : x = t
      · subst h
        have : T.p x u = 0 := tu
        rw [T.self, this]; ring
      · rw [T.lv_line (c := t) (u := u) tri.bc (by linarith) h, show 1 - T.p x t = T.p x u by linarith]
    rw [e0, e1, e2, hc]; ring
  · have key := congrArg (fun g : T.F => (g : W.State → ℝ) y) (tri.three_ways tri.three (x := x) on hc)
    have key' : (tri.three.nu c x : W.State → ℝ) y =
      (tri.three.nu c (T.lv t x) : W.State → ℝ) y + (tri.three.nu c (T.lv u x) : W.State → ℝ) y := key
    rw [tri.three.nu_apply, tri.three.nu_apply, tri.three.nu_apply] at key'
    -- the numbers of `x_t` and `x_u`
    have a1 : T.p x c = (1 - T.p x t) * T.p (T.lv t x) c := T.no_eq tri.ac
    have b1 : T.p x c = (1 - T.p x u) * T.p (T.lv u x) c := T.no_eq tri.ab
    have a0 : T.p (T.lv t x) c ≠ 0 := fun k => hc (by rw [a1, k, mul_zero])
    have b0 : T.p (T.lv u x) c ≠ 0 := fun k => hc (by rw [b1, k, mul_zero])
    have xt : x ≠ t := T.ne_of_ne hc tc
    have xu : x ≠ u := T.ne_of_ne hc uc
    -- they are on the lines through `c`
    have a2 : (1 - T.p (T.lv t x) c) * T.p (T.lv c (T.lv t x)) y =
        (1 - T.p (T.lv t x) c) * T.p u y := by
      by_cases h : T.lv t x = c
      · rw [h, T.self]; ring
      · rw [T.lv_line (c := c) (u := u) uc ?_ h]
        have h1 := T.no_eq (x := x) tri.bc
        have n0 : 1 - T.p x t ≠ 0 := by have := T.lt_one xt; intro k; linarith
        refine mul_left_cancel₀ n0 ?_
        rw [mul_add, ← a1, ← h1]; linarith
    have b2 : (1 - T.p (T.lv u x) c) * T.p (T.lv c (T.lv u x)) y =
        (1 - T.p (T.lv u x) c) * T.p t y := by
      by_cases h : T.lv u x = c
      · rw [h, T.self]; ring
      · rw [T.lv_line (c := c) (u := t) tc ?_ h]
        have h1 := T.no_eq (x := x) tu
        have n0 : 1 - T.p x u ≠ 0 := by have := T.lt_one xu; intro k; linarith
        refine mul_left_cancel₀ n0 ?_
        rw [mul_add, ← b1, ← h1]; linarith
    rw [a2, b2] at key'
    have k0 := congrArg (fun r => T.p x c * r) key'
    simp only [mul_add] at k0
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] at k0
    have k1 : T.p x c * (T.p (T.lv t x) c)⁻¹ = 1 - T.p x t := by
      rw [a1, mul_assoc, mul_inv_cancel₀ a0, mul_one]
    have k2 : T.p x c * (T.p (T.lv u x) c)⁻¹ = 1 - T.p x u := by
      rw [b1, mul_assoc, mul_inv_cancel₀ b0, mul_one]
    rw [← mul_assoc, ← mul_assoc, k1, k2] at k0
    linear_combination k0 + T.p c y * (a1 + b1) + T.p u y * (on - a1) + T.p t y * (on - b1)

/-- **Nothing is told for free.** -/
theorem Premise1.cost (H : W.Premise1 ans) {x s : W.State} {L : List A} {Q : A} (hQ : OpenIn x Q)
    (h : Leads x L s) (hs : s.prob [Q] = 1) : (∃ R ∈ L, OpenIn x R) ∧ s.prob [ans x] < 1 := by
  have ne : s ≠ x := by
    rintro rfl
    have := s.prob_one Q
    have := hQ.2
    linarith
  refine ⟨?_, lt_of_le_of_ne (s.prob_le_one _) fun k => ne ((H.certain x s).1 k)⟩
  by_contra no
  refine ne ?_
  clear hQ hs ne
  induction L with
  | nil => exact leads_nil.1 h
  | cons R L ih =>
    obtain ⟨hR, h2⟩ := leads_cons.1 h
    have one : x.prob [R] = 1 := by
      have a := x.prob_one R
      have b := x.prob_nonneg [W.no R]
      by_contra k
      exact no ⟨R, by simp, hR, lt_of_le_of_ne b fun k' => k (by linarith)⟩
    have e : x.run [R] hR = x := H.run_of_certain x one
    rw [e] at h2
    exact ih h2 fun ⟨S, hS, o⟩ => no ⟨S, by simp [hS], o⟩

/-- **The states are rays, with the rules of Born and Lüders.** -/
theorem Rep.born_luders {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {e : H} {Qh : A → H →L[𝕜] H} (R : Rep W e Qh) :
    ∃ ψ : W.State → H, (∀ x, ‖ψ x‖ = 1) ∧ (∀ x L, x.prob L = ‖apply Qh L (ψ x)‖ ^ 2) ∧
      (∀ x L s, Leads x L s ↔ ∃ z : 𝕜, z ≠ 0 ∧ apply Qh L (ψ x) = z • ψ s) ∧
      ∀ x y, (∃ z : 𝕜, ψ y = z • ψ x) → y = x := by
  refine ⟨R.vec, R.norm_vec, R.prob_vec, fun x L s => ⟨R.leads, ?_⟩, fun x y ⟨z, hz⟩ => R.eq_of_ray hz⟩
  rintro ⟨z, z0, hz⟩
  have n : apply Qh L (R.vec x) ≠ 0 := by
    rw [hz]; exact smul_ne_zero z0 (R.vec_ne s)
  obtain ⟨t, ht⟩ := R.leads_of n
  obtain ⟨w, w0, hw⟩ := R.leads ht
  have : R.vec t = (w⁻¹ * z) • R.vec s := by
    rw [mul_smul, ← hz, hw, smul_smul, inv_mul_cancel₀ w0, one_smul]
  rwa [R.eq_of_ray this] at ht

end ChainLaw.World
