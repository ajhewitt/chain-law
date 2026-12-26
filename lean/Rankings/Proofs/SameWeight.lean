import Rankings.Proofs.Order
import Rankings.Proofs.ToRules

/-!
# The ranking determines the Born weights

The opening step of `Rankings.unique`: two spaces that give the same Born
ranking at one state have the same Born weights.
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped RightActions

namespace ChainLaw.Excl

open Herm

variable {X : Type u} {E : Excl X}

section one

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} {C : Subfield K} {H₀ : AddSubgroup V} {φ : X → V}
  (M : E.IsSpace H C H₀ φ)

include M

/-- the squares of two orthogonal parts add up -/
theorem IsSpace.bw_parts {x y z : X} (yz : E.perp y z) {α β : K} (e : φ x = φ y <• α + φ z <• β) :
    bw H φ x y + bw H φ x z = 1 := by
  have I := M.inner
  have x0 := (M.mem x).2
  have y0 := (M.mem y).2
  have z0 := (M.mem z).2
  have o := (M.perp y z).1 yz
  have h1 : H.form (φ y) (φ x) = H.q (φ y) * α := by
    rw [e, H.add_right, H.smul_right, H.smul_right, o, zero_mul, add_zero]; rfl
  have h2 : H.form (φ z) (φ x) = H.q (φ z) * β := by
    rw [e, H.add_right, H.smul_right, H.smul_right, H.symm0 o, zero_mul, zero_add]; rfl
  have q1 : H.len (φ x) ^ 2 = H.len (φ y) ^ 2 * ‖α‖ ^ 2 + H.len (φ z) ^ 2 * ‖β‖ ^ 2 := by
    apply rk_inj (K := K)
    rw [← q_eq I]
    have : H.q (φ x) = H.q (φ y <• α) + H.q (φ z <• β) := by
      rw [e]; exact H.q_add (by rw [H.smul_left, H.smul_right, o, zero_mul, mul_zero])
    rw [this, q_eq I, q_eq I, len_smul I, len_smul I, mul_pow, mul_pow]
    exact (map_add (algebraMap ℝ K) _ _).symm
  have ly := len_pos I y0
  have lz := len_pos I z0
  have lx := len_pos I x0
  have w1 : ∀ {v : V} {γ : K}, v ≠ 0 → H.form v (φ x) = H.q v * γ → H.wt (φ x) v = H.len v ^ 2 * ‖γ‖ ^ 2 / H.len (φ x) ^ 2 := by
    intro v γ v0 h
    have lv := len_pos I v0
    unfold wt
    rw [H.symm v (φ x), Herm.norm_star, h, q_eq I, q_eq I, norm_mul, rk_norm, rk_norm, abs_of_pos (by positivity),
      abs_of_pos (by positivity)]
    field_simp
  show H.wt _ _ + H.wt _ _ = 1
  rw [w1 y0 h1, w1 z0 h2, ← add_div, ← q1]
  exact div_self (by positivity)

/-- the weight of what an exclusion leaves -/
theorem IsSpace.bw_leaves {x z w : X} (xz : x ≠ z) (h : E.Leaves x z w) : bw H φ x z + bw H φ x w = 1 := by
  obtain ⟨c, -, e⟩ := M.leaves_vec xz h
  refine M.bw_parts (E.symm h.1) (α := H.co (φ z) (φ x)) (β := c) ?_
  rw [← e]; unfold Herm.rest; abel

theorem IsSpace.val_pow {a : X} (L : E.Seq a a) (n : ℕ) : (L.pow n).val (bw H φ) = L.val (bw H φ) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => show (L.app (L.pow n)).val _ = _; rw [IsSpace.val_app', ih, pow_succ, mul_comm]

theorem IsSpace.val_rev {x y : X} (U : E.Seq x y) : U.rev.val (bw H φ) = U.val (bw H φ) := by
  induction U with
  | nil => rfl
  | cons x ne k S ih =>
    have k' : ¬ E.perp _ x := fun j => k (E.symm j)
    have e1 : (Seq.cons x ne k S).rev = S.rev.app (Seq.step k') := by rw [Seq.step_ne k' ne.symm]; rfl
    rw [e1, Seq.val_app, Seq.val_step _ _ M.bw_self, ih, M.bw_comm]
    exact mul_comm _ _

end one

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} {C : Subfield K} {H₀ : AddSubgroup V} {φ : X → V}
  (M : E.IsSpace H C H₀ φ)
variable {K' V' : Type*} [NormedDivisionRing K'] [NormedAlgebra ℝ K'] [StarRing K']
  [Scalars K'] [AddCommGroup V'] [Module K'ᵐᵒᵖ V'] {H' : Herm K' V'} {C' : Subfield K'} {H₀' : AddSubgroup V'} {φ' : X → V'}
  (M' : E.IsSpace H' C' H₀' φ')

include M M'

/-- **The ranking determines the Born weights.** -/
theorem bw_same (rich : E.Rich) {a : X} {R : E.Ranking a} (B : R.IsBornBy H φ) (B' : R.IsBornBy H' φ') (x y : X) :
    bw H φ x y = bw H' φ' x y := by
  obtain ⟨L₀, d⟩ := rich.toThree.detour a
  have lg : ∀ {L : E.Seq a a}, L.length ≠ 0 → 0 < -Real.log (L.val (bw H φ)) := fun {L} h =>
    neg_pos.2 (Real.log_neg (M.val_pos L) (M.val_lt_one L h))
  have lg' : ∀ {L : E.Seq a a}, L.length ≠ 0 → 0 < -Real.log (L.val (bw H' φ')) := fun {L} h =>
    neg_pos.2 (Real.log_neg (M'.val_pos L) (M'.val_lt_one L h))
  set κ := Real.log (L₀.val (bw H' φ')) / Real.log (L₀.val (bw H φ)) with hκ
  have P0 := lg d
  have Q0 := lg' d
  have κ0 : 0 < κ := div_pos_of_neg_of_neg (by linarith) (by linarith)
  -- returns
  have ret : ∀ L : E.Seq a a, Real.log (L.val (bw H' φ')) = κ * Real.log (L.val (bw H φ)) := by
    intro L
    by_cases h : L.length = 0
    · rw [Seq.eq_nil L h]; show Real.log 1 = κ * Real.log 1; rw [Real.log_one, mul_zero]
    have cmp : ∀ (L L' : E.Seq a a) (n m : ℕ), n * -Real.log (L.val (bw H φ)) < m * -Real.log (L'.val (bw H φ)) →
        n * -Real.log (L.val (bw H' φ')) ≤ m * -Real.log (L'.val (bw H' φ')) := by
      intro L L' n m h
      have h1 : (L'.pow m).val (bw H φ) < (L.pow n).val (bw H φ) := by
        rw [M.val_pow, M.val_pow, ← Real.log_lt_log_iff (pow_pos (M.val_pos _) _) (pow_pos (M.val_pos _) _),
          Real.log_pow, Real.log_pow]; linarith
      have h2 := (B' _ _).1 ((B (L.pow n).fr (L'.pow m).fr).2 h1.le)
      have h2 : (L'.pow m).val (bw H' φ') ≤ (L.pow n).val (bw H' φ') := h2
      rw [M'.val_pow, M'.val_pow, ← Real.log_le_log_iff (pow_pos (M'.val_pos _) _) (pow_pos (M'.val_pos _) _),
        Real.log_pow, Real.log_pow] at h2
      linarith
    have := rpow_of_order (lg h) P0 Q0 (fun n m h => cmp L L₀ n m h) fun n m h => cmp L₀ L m n h
    rw [hκ, div_mul_eq_mul_div, eq_div_iff (by linarith)]
    linarith
  -- steps
  have stp : ∀ {x y : X}, ¬ E.perp x y → bw H' φ' x y = bw H φ x y ^ κ := by
    intro x y h
    obtain ⟨P⟩ := rich.conn a x
    have h' : ¬ E.perp y x := fun k => h (E.symm k)
    have e1 := ret (P.app P.rev)
    have e2 := ret (P.app ((Seq.back h).app P.rev))
    have p1 := M.val_pos P; have p2 := M'.val_pos P
    have b1 := M.bw_pos h; have b2 := M'.bw_pos h
    have v1 : (P.app ((Seq.back h).app P.rev)).val (bw H φ) = P.val (bw H φ) ^ 2 * bw H φ x y ^ 2 := by
      unfold Seq.back
      rw [IsSpace.val_app', IsSpace.val_app', IsSpace.val_app', M.val_rev, Seq.val_step _ _ M.bw_self,
        Seq.val_step _ _ M.bw_self, M.bw_comm y x]; ring
    have v2 : (P.app ((Seq.back h).app P.rev)).val (bw H' φ') = P.val (bw H' φ') ^ 2 * bw H' φ' x y ^ 2 := by
      unfold Seq.back
      rw [IsSpace.val_app', IsSpace.val_app', IsSpace.val_app', M'.val_rev, Seq.val_step _ _ M'.bw_self,
        Seq.val_step _ _ M'.bw_self, M'.bw_comm y x]; ring
    rw [IsSpace.val_app', IsSpace.val_app', M.val_rev, M'.val_rev, ← pow_two, ← pow_two, Real.log_pow, Real.log_pow] at e1
    rw [v1, v2, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at e2
    push_cast at e1 e2
    have e3 : Real.log (bw H' φ' x y) = κ * Real.log (bw H φ x y) := by linarith
    rw [Real.rpow_def_of_pos b1, mul_comm, ← e3, Real.exp_log b2]
  -- the exponent is one
  have one : κ = 1 := by
    obtain ⟨b, ab⟩ : ∃ b, E.perp a b := by
      obtain ⟨b, c, _, _, bc, -⟩ := rich.four
      by_cases k : a = b
      · exact ⟨c, by rw [k]; exact bc⟩
      · obtain ⟨w, h1, -, -⟩ := rich.leaves (Ne.symm k)
        exact ⟨w, E.symm h1⟩
    obtain ⟨y, hy, ne, -⟩ := M.exists_state ab (one_mem C)
    have ay := ne one_ne_zero
    obtain ⟨w, hw⟩ := rich.leaves ay
    have s1 := M.bw_leaves ay hw
    have s2 := M'.bw_leaves ay hw
    rw [stp hy, stp hw.2.1] at s2
    refine expo_unique (M.bw_pos hy) (M.bw_pos hw.2.1) (M.bw_le_one _ _) (M.bw_le_one _ _) (α := 1) (β := κ) ?_ s2
    rw [Real.rpow_one, Real.rpow_one]; exact s1
  by_cases h : E.perp x y
  · have z : ∀ {K V : Type _} [NormedDivisionRing K] [StarRing K] [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V)
        (φ : X → V), H.form (φ x) (φ y) = 0 → bw H φ x y = 0 := by
      intro K V _ _ _ _ H φ h
      show H.wt _ _ = 0
      unfold wt; rw [h, norm_zero, zero_pow two_ne_zero, zero_div]
    rw [z H φ ((M.perp x y).1 h)]
    have : H'.wt (φ' x) (φ' y) = 0 := by
      unfold wt; rw [(M'.perp x y).1 h, norm_zero, zero_pow two_ne_zero, zero_div]
    exact this.symm
  · rw [stp h, one, Real.rpow_one]

end ChainLaw.Excl
