import Shared.Table.System

/-!
# Turns: the difference between two orders

`turn a u v` is the difference between the two orders of two noes, on the changes along `a`.  Let `H` be another skew map of these changes
whose square is a number.  If `⟪turn g, H g⟫` is never positive and not always zero, and if `H` can be exchanged with all differences
`turn a w v` at one vector, then they are multiples of this one (`turn_multiple`).
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw.Sys

variable {X : Type*} {T : Table X} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {c : X} (S : Sys T c E)

/-- The difference between the two orders of two noes, on the changes along `a`. -/
def turn (a u v : X) : Module.End ℝ E :=
  S.pr a * (S.pr u * (S.pr v * S.pr a)) - S.pr a * (S.pr v * (S.pr u * S.pr a))

section
variable {a b : X} (ha : T.p a c = 0) (hb : T.p b c = 0) (hab : T.p a b = 0)

include ha in
theorem turn_left (u v : X) : S.pr a * S.turn a u v = S.turn a u v := by
  unfold turn; rw [mul_sub, S.idem' ha, S.idem' ha]

include ha in
theorem turn_right (u v : X) : S.turn a u v * S.pr a = S.turn a u v := by
  unfold turn; simp only [sub_mul, mul_assoc, S.idem ha]

include ha hb hab in
theorem turn_eq {u v : X} (hu : T.p u a + T.p u b = 1) (hv : T.p v a + T.p v b = 1) :
    S.turn a u v = S.G a b u v - S.G a b v u := by
  have huc := perp_of ha hb hab hu
  have hvc := perp_of ha hb hab hv
  unfold turn
  rw [S.C_eq ha hb hab huc hv, S.C_eq ha hb hab hvc hu, mul_comm (T.p a u)]; abel

include ha hb hab in
/-- There is no turn if the state that the two orders share is at an end. -/
theorem turn_end (u : X) {v : X} (hv : T.p v a + T.p v b = 1) (e : T.p v a = 0 ∨ T.p b v = 0) :
    S.turn a u v = 0 := by
  have hvc := perp_of ha hb hab hv
  unfold turn
  rcases e with e | e
  · rw [S.nul hvc ha (T.symm0 e), ← mul_assoc (S.pr a) (S.pr v), S.nul ha hvc e]; simp
  · rw [T.eq_of_one (show T.p v a = 1 by rw [T.symm0 e] at hv; linarith), S.idem ha, S.idem' ha, sub_self]

include ha hb hab in
/-- a round trip is a number and half of its `turn` -/
theorem trip_eq {u v : X} (hu : T.p u a + T.p u b = 1) (hv : T.p v a + T.p v b = 1) :
    ∃ r : ℝ, S.pr a * (S.pr u * (S.pr v * S.pr a)) = r • S.pr a + (1 / 2 : ℝ) • S.turn a u v := by
  have huc := perp_of ha hb hab hu
  obtain ⟨r, hr⟩ := S.G_symm ha hb hab hu hv
  refine ⟨T.p a u * T.p a v + r / 2, ?_⟩
  rw [S.C_eq ha hb hab huc hv, S.turn_eq ha hb hab hu hv]
  have e : (r / 2) • S.pr a = (1 / 2 : ℝ) • (S.G a b u v + S.G a b v u) := by rw [hr, smul_smul]; congr 1; ring
  rw [add_smul, e]; module

include ha hb hab in
/-- Two turns that share a state: what they do one after the other, in both orders together, is a number. -/
theorem turn_mul {u v w : X} (hu : T.p u a + T.p u b = 1) (hv : T.p v a + T.p v b = 1) (hw : T.p w a + T.p w b = 1) :
    ∃ s : ℝ, S.turn a w v * S.turn a u v + S.turn a u v * S.turn a w v = s • S.pr a := by
  have hvc := perp_of ha hb hab hv
  obtain ⟨r, hr⟩ := S.G_symm ha hb hab hu hv
  obtain ⟨r', hr'⟩ := S.G_symm ha hb hab hw hv
  obtain ⟨q, hq⟩ := S.G_symm ha hb hab hu hw
  have m1 := S.G_mul (w := u) (z := w) ha hb hvc
  have m2 := S.G_mul (w := w) (z := u) ha hb hvc
  have t1 := S.turn_eq ha hb hab hu hv
  have t2 := S.turn_eq ha hb hab hw hv
  have PP := S.idem ha
  have P1 := S.turn_left ha u v
  have P2 := S.turn_right ha u v
  have P3 := S.turn_left ha w v
  have P4 := S.turn_right ha w v
  set κ := T.p v a * T.p b v
  set U := S.turn a u v
  set V := S.turn a w v
  set P := S.pr a
  have e1 : S.G a b u v = (1 / 2 : ℝ) • (r • P + U) := by rw [← hr, t1]; module
  have e2 : S.G a b v u = (1 / 2 : ℝ) • (r • P - U) := by rw [← hr, t1]; module
  have e3 : S.G a b w v = (1 / 2 : ℝ) • (r' • P + V) := by rw [← hr', t2]; module
  have e4 : S.G a b v w = (1 / 2 : ℝ) • (r' • P - V) := by rw [← hr', t2]; module
  have sum : S.G a b u v * S.G a b v w + S.G a b w v * S.G a b v u = (κ * q) • P := by
    rw [m1, m2, ← smul_add, hq, smul_smul]
  rw [e1, e2, e3, e4] at sum
  simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, P1, P2, P3, P4, PP, smul_add, smul_sub, smul_smul] at sum
  refine ⟨2 * (r * r') - 4 * (κ * q), ?_⟩
  linear_combination (norm := module) (-4 : ℝ) • sum

include ha hb hab in
/-- The square of a turn is a number. -/
theorem turn_sq {u v : X} (hu : T.p u a + T.p u b = 1) (hv : T.p v a + T.p v b = 1) :
    ∃ k : ℝ, S.turn a u v * S.turn a u v = k • S.pr a := by
  obtain ⟨s, hs⟩ := S.turn_mul ha hb hab hu hv hu
  exact ⟨s / 2, by linear_combination (norm := module) (1 / 2 : ℝ) • hs⟩

include hab in
theorem turn_skew {u v : X} (ha : T.p a c = 0) (hb : T.p b c = 0) (hu : T.p u a + T.p u b = 1) (hv : T.p v a + T.p v b = 1) (x y : E) :
    ⟪S.turn a u v x, y⟫_ℝ = -⟪x, S.turn a u v y⟫_ℝ := by
  have huc := perp_of ha hb hab hu
  have hvc := perp_of ha hb hab hv
  show ⟪S.pr a (S.pr u (S.pr v (S.pr a x))) - S.pr a (S.pr v (S.pr u (S.pr a x))), y⟫_ℝ =
    -⟪x, S.pr a (S.pr u (S.pr v (S.pr a y))) - S.pr a (S.pr v (S.pr u (S.pr a y)))⟫_ℝ
  rw [inner_sub_left, inner_sub_right, S.adj ha, S.adj huc, S.adj hvc, S.adj ha, S.adj ha, S.adj hvc, S.adj huc, S.adj ha]
  ring

/-- The square of a skew map that is a number is not positive, and it is zero only for the map zero. -/
theorem skew_sq {J : Module.End ℝ E} {k : ℝ} (sk : ∀ x y, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ) (e : J * J = k • S.pr a) {g₀ : E}
    (h0 : S.pr a g₀ = g₀) (ne : g₀ ≠ 0) : k ≤ 0 ∧ (k = 0 → J = 0) := by
  have e1 : ∀ x, ⟪J x, J x⟫_ℝ = -(k * ⟪S.pr a x, x⟫_ℝ) := fun x => by
    have h1 := sk (J x) x
    have h2 : J (J x) = k • S.pr a x := congrArg (fun A : Module.End ℝ E => A x) e
    rw [h2, inner_smul_left] at h1
    simp only [conj_trivial] at h1
    rw [h1]; ring
  constructor
  · have h1 := e1 g₀
    rw [h0] at h1
    have h2 : 0 ≤ ⟪J g₀, J g₀⟫_ℝ := real_inner_self_nonneg
    have gg : 0 < ⟪g₀, g₀⟫_ℝ := real_inner_self_pos.2 ne
    by_contra k0
    push Not at k0
    nlinarith
  · intro k0
    ext x
    have h1 := e1 x
    rw [k0, zero_mul, neg_zero] at h1
    exact inner_self_eq_zero.1 h1

include ha hb hab in
/-- What a round trip makes of a change that another trip has brought over from `b` -/
theorem trip_on {v w : X} (hv : T.p v a + T.p v b = 1) (hw : T.p w a + T.p w b = 1) {g : E} (hg : S.pr b g = g) :
    S.pr a (S.pr w (S.pr v (S.pr a (S.pr a (S.pr v g))))) =
      T.p v a • (T.p a w • S.pr a (S.pr v g) + T.p b v • S.pr a (S.pr w g)) := by
  have hvc := perp_of ha hb hab hv
  have hwc := perp_of ha hb hab hw
  have e : S.pr a * (S.pr w * (S.pr v * (S.pr a * (S.pr a * (S.pr v * S.pr b))))) =
      T.p v a • (T.p a w • (S.pr a * (S.pr v * S.pr b)) + T.p b v • (S.pr a * (S.pr w * S.pr b))) := by
    rw [S.idem' ha, S.sand hvc ha]
    conv_lhs => rw [← S.line ha hb hab hw]
    simp only [mul_smul_comm, add_mul, mul_add, mul_assoc, S.sand ha hwc, S.pr_mul hb hvc]
  have := congrArg (fun A : Module.End ℝ E => A g) e
  simpa only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply, hg] using this

include ha hb hab in
/-- **If a turn and another skew map never have the same direction, every turn is a multiple of it.**  The square of the other map `H` is
    a number, and at one vector `e` it can be exchanged with all turns. -/
theorem turn_multiple {u v : X} (hu : T.p u a + T.p u b = 1) (hv : T.p v a + T.p v b = 1) {H : Module.End ℝ E} {κ : ℝ}
    (PH : S.pr a * H = H) (skH : ∀ x y, ⟪H x, y⟫_ℝ = -⟪x, H y⟫_ℝ) (HH : H * H = κ • S.pr a) {e : E} (he : S.pr a e = e) (e0 : e ≠ 0)
    (com : ∀ w, T.p w a + T.p w b = 1 → H (S.turn a w v e) = S.turn a w v (H e))
    (neg : ∀ g, S.pr a g = g → ⟪S.turn a u v g, H g⟫_ℝ ≤ 0) {g₀ : E} (some : ⟪S.turn a u v g₀, H g₀⟫_ℝ < 0) :
    (∃ k : ℝ, k < 0 ∧ S.turn a u v * S.turn a u v = k • S.pr a) ∧
      ∀ w, T.p w a + T.p w b = 1 → ∃ l : ℝ, S.turn a w v = l • S.turn a u v := by
  obtain ⟨k, hk⟩ := S.turn_sq ha hb hab hu hv
  have skU := S.turn_skew hab ha hb hu hv
  have k0 : k < 0 := lt_of_le_of_ne (S.skew_sq skU hk he e0).1 fun h => by
    rw [(S.skew_sq skU hk he e0).2 h] at some; simp at some
  have κ0 : κ < 0 := lt_of_le_of_ne (S.skew_sq skH HH he e0).1 fun h => by
    rw [(S.skew_sq skH HH he e0).2 h] at some; simp at some
  refine ⟨⟨k, k0, hk⟩, fun w hw => ?_⟩
  obtain ⟨s, hs⟩ := S.turn_mul ha hb hab hu hv hw
  obtain ⟨k₂, hk₂⟩ := S.turn_sq ha hb hab hw hv
  have skW := S.turn_skew hab ha hb hw hv
  have PU := S.turn_left ha u v
  have PW := S.turn_left ha w v
  have comU := com u hu
  have comW := com w hw
  set U := S.turn a u v
  set V := S.turn a w v
  set P := S.pr a
  have at_ : ∀ {A B : Module.End ℝ E}, A = B → ∀ x, A x = B x := fun h x => by rw [h]
  have UU : ∀ x, U (U x) = k • P x := at_ hk
  have HH' : ∀ x, H (H x) = κ • P x := at_ HH
  have PU' : ∀ x, P (U x) = U x := at_ PU
  have PW' : ∀ x, P (V x) = V x := at_ PW
  have PH' : ∀ x, P (H x) = H x := at_ PH
  -- `H` is a negative multiple of the turn at `e`
  obtain ⟨σ, σ0, hσ⟩ : ∃ σ : ℝ, 0 < σ ∧ σ * σ * κ = k :=
    ⟨Real.sqrt (k / κ), Real.sqrt_pos.2 (div_pos_of_neg_of_neg k0 κ0), by
      rw [Real.mul_self_sqrt (div_pos_of_neg_of_neg k0 κ0).le, div_mul_cancel₀ _ κ0.ne]⟩
  have Ue : U e = -(σ • H e) := by
    set f := U e + σ • H e with hf
    have Pf : P f = f := by rw [hf, map_add, map_smul, PU', PH']
    have e1 : U f = σ • H f := by
      rw [hf, map_add, map_add, map_smul, map_smul, UU, HH', he, comU, smul_add, smul_smul, smul_smul, hσ]; abel
    have e2 := neg f Pf
    rw [e1, inner_smul_left] at e2
    simp only [conj_trivial] at e2
    have e3 : H f = 0 := by
      by_contra n
      have := real_inner_self_pos.2 n
      nlinarith
    have e4 : f = 0 := by
      have := HH' f
      rw [e3, map_zero, Pf] at this
      exact (smul_eq_zero.1 this.symm).resolve_left κ0.ne
    exact eq_neg_of_add_eq_zero_left e4
  -- the part of `V` that has nothing of `U`
  set l := s / (2 * k) with hl
  have lk : 2 * (l * k) = s := by have := k0.ne; rw [hl]; field_simp
  set J := V - l • U with hJ
  have anti : J * U = -(U * J) := by
    rw [hJ, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hk]
    have : s • P = (2 * (l * k)) • P := by rw [lk]
    linear_combination (norm := module) hs + this
  have JJ : J * J = (k₂ - l * s + l * l * k) • P := by
    rw [hJ, sub_mul, mul_sub, mul_sub, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm, hk, hk₂]
    linear_combination (norm := module) (-l) • hs
  have skJ : ∀ x y, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ := fun x y => by
    show ⟪V x - l • U x, y⟫_ℝ = -⟪x, V y - l • U y⟫_ℝ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, skU, skW]
    simp only [conj_trivial]; ring
  have PJ : P (J e) = J e := by
    show P (V e - l • U e) = V e - l • U e
    rw [map_sub, map_smul, PW', PU']
  have comJ : H (J e) = J (H e) := by
    show H (V e - l • U e) = V (H e) - l • U (H e)
    rw [map_sub, map_smul, comW, comU]
  -- at `J e` the two turns have the same direction
  have Je : J e = 0 := by
    have e1 : σ • H (J e) = U (J e) := by
      have h1 : J (U e) = -U (J e) := at_ anti e
      rw [comJ, ← map_smul, ← neg_neg (σ • H e), ← Ue, map_neg, h1, neg_neg]
    have e2 := neg (J e) PJ
    have e3 : ⟪U (J e), U (J e)⟫_ℝ = σ * ⟪U (J e), H (J e)⟫_ℝ := by
      conv_lhs => rw [← e1, inner_smul_right, e1]
    have e4 : U (J e) = 0 := by
      by_contra n
      have := real_inner_self_pos.2 n
      nlinarith
    have := UU (J e)
    rw [e4, map_zero, PJ] at this
    exact (smul_eq_zero.1 this.symm).resolve_left k0.ne
  have k3 : k₂ - l * s + l * l * k = 0 := by
    have : J (J e) = (k₂ - l * s + l * l * k) • P e := at_ JJ e
    rw [Je, map_zero, he] at this
    exact (smul_eq_zero.1 this.symm).resolve_right e0
  exact ⟨l, sub_eq_zero.1 ((S.skew_sq skJ JJ he e0).2 k3)⟩

end

end ChainLaw.Sys
