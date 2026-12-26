import Rankings.Proofs.Isometry

/-!
# The space is unique

`Rankings.unique` for `ℝ`, `ℂ` and `ℍ`: a ranking comes from spaces over
only one of the three, and the space is unique up to an isometry, linear or conjugate-linear, that fixes
every state.
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped RightActions Quaternion

namespace ChainLaw

/-! ### Isometries of the scalars -/

section scalars

variable {K K' : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [NormedDivisionRing K'] [NormedAlgebra ℝ K']

/-- a multiplicative and additive isometry of the scalars is a map of real algebras -/
def realHom (θ : K → K') (h1 : ∀ p q, θ (p + q) = θ p + θ q) (h2 : ∀ p q, θ (p * q) = θ p * θ q) (h3 : θ 1 = 1)
    (h4 : ∀ q, ‖θ q‖ = ‖q‖) : K →ₐ[ℝ] K' := by
  let f : K →+ K' := AddMonoidHom.mk' θ h1
  have cont : Continuous f := AddMonoidHomClass.continuous_of_bound f 1 fun x => by rw [one_mul]; exact (h4 x).le
  let g : K →L[ℝ] K' := f.toRealLinearMap cont
  exact
  { toFun := θ
    map_one' := h3
    map_mul' := h2
    map_zero' := map_zero f
    map_add' := h1
    commutes' := fun r => by
      have : g (r • 1) = r • g 1 := map_smul g r 1
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      have h5 : g 1 = 1 := h3
      rw [h5] at this; exact this }

theorem finrank_same {θ : K → K'} (h1 : ∀ p q, θ (p + q) = θ p + θ q) (h2 : ∀ p q, θ (p * q) = θ p * θ q) (h3 : θ 1 = 1)
    (h4 : ∀ q, ‖θ q‖ = ‖q‖) (h5 : Function.Surjective θ) : Module.finrank ℝ K = Module.finrank ℝ K' := by
  let f := realHom θ h1 h2 h3 h4
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
    have : ‖θ x‖ = 0 := by have hx : θ x = 0 := hx; rw [hx, norm_zero]
    rw [h4] at this; exact norm_eq_zero.1 this
  exact (LinearEquiv.ofBijective f.toLinearMap ⟨inj, h5⟩).finrank_eq

/-- the units of the quaternions -/
def qi : ℍ := ⟨0, 1, 0, 0⟩
def qj : ℍ := ⟨0, 0, 1, 0⟩
def qk : ℍ := ⟨0, 0, 0, 1⟩

theorem qi_re : qi.re = 0 := rfl
theorem qi_i : qi.imI = 1 := rfl
theorem qi_j : qi.imJ = 0 := rfl
theorem qi_k : qi.imK = 0 := rfl
theorem qj_re : qj.re = 0 := rfl
theorem qj_i : qj.imI = 0 := rfl
theorem qj_j : qj.imJ = 1 := rfl
theorem qj_k : qj.imK = 0 := rfl
theorem qk_re : qk.re = 0 := rfl
theorem qk_i : qk.imI = 0 := rfl
theorem qk_j : qk.imJ = 0 := rfl
theorem qk_k : qk.imK = 1 := rfl

/-- compare components -/
macro "quat" : tactic => `(tactic| (
  refine Quaternion.ext _ _ ?_ ?_ ?_ ?_ <;>
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_neg,
    Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
    Quaternion.imK_one, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub, Quaternion.re_add,
    Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add, Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe,
    Quaternion.imK_coe, qi_re, qi_i, qi_j, qi_k, qj_re, qj_i, qj_j, qj_k, qk_re, qk_i, qk_j, qk_k] <;> ring))

/-- **every isometry of `ℍ` that is multiplicative is inner** -/
theorem quat_inner {θ : ℍ → ℍ} (h1 : ∀ p q, θ (p + q) = θ p + θ q) (h2 : ∀ p q, θ (p * q) = θ p * θ q) (h3 : θ 1 = 1)
    (h4 : ∀ q, ‖θ q‖ = ‖q‖) : ∃ u : ℍ, ‖u‖ = 1 ∧ ∀ q, q * u = u * θ q := by
  let f := realHom θ h1 h2 h3 h4
  have fr : ∀ r : ℝ, θ (r : ℍ) = (r : ℍ) := fun r => f.commutes r
  let i : ℍ := qi
  let j : ℍ := qj
  let k : ℍ := qk
  have ii : i * i = -1 := by show qi * qi = -1; quat
  have jj : j * j = -1 := by show qj * qj = -1; quat
  have ij : i * j = k := by show qi * qj = qk; quat
  have ji : j * i = -k := by show qj * qi = -qk; quat
  have ki : k * i = j := by show qk * qi = qj; quat
  have ik : i * k = -j := by show qi * qk = -qj; quat
  have jk : j * k = i := by show qj * qk = qi; quat
  have kj : k * j = -i := by show qk * qj = -qi; quat
  have kk : k * k = -1 := by show qk * qk = -1; quat
  have neg : ∀ q, θ (-q) = -θ q := fun q => map_neg f q
  set i' := θ i
  set j' := θ j
  set k' := θ k
  have ii' : i' * i' = -1 := by rw [← h2, ii, neg, h3]
  have jj' : j' * j' = -1 := by rw [← h2, jj, neg, h3]
  have ij' : i' * j' = k' := by rw [← h2, ij]
  have ji' : j' * i' = -k' := by rw [← h2, ji, neg]
  have ki' : k' * i' = j' := by rw [← h2, ki]
  have kj' : k' * j' = -i' := by rw [← h2, kj, neg]
  -- the mean over the units
  let g : ℍ → ℍ := fun x => x - i * x * i' - j * x * j' - k * x * k'
  have gi : ∀ x, i * g x = g x * i' := by
    intro x
    show i * (x - i * x * i' - j * x * j' - k * x * k') = (x - i * x * i' - j * x * j' - k * x * k') * i'
    have e1 : i * (i * x * i') = -(x * i') := by rw [← mul_assoc, ← mul_assoc, ii]; noncomm_ring
    have e2 : i * (j * x * j') = k * x * j' := by rw [← mul_assoc, ← mul_assoc, ij]
    have e3 : i * (k * x * k') = -(j * x * k') := by rw [← mul_assoc, ← mul_assoc, ik]; noncomm_ring
    have e4 : i * x * i' * i' = -(i * x) := by rw [mul_assoc, ii']; noncomm_ring
    have e5 : j * x * j' * i' = -(j * x * k') := by rw [mul_assoc, ji']; noncomm_ring
    have e6 : k * x * k' * i' = k * x * j' := by rw [mul_assoc, ki']
    rw [mul_sub, mul_sub, mul_sub, sub_mul, sub_mul, sub_mul, e1, e2, e3, e4, e5, e6]; abel
  have gj : ∀ x, j * g x = g x * j' := by
    intro x
    show j * (x - i * x * i' - j * x * j' - k * x * k') = (x - i * x * i' - j * x * j' - k * x * k') * j'
    have e1 : j * (i * x * i') = -(k * x * i') := by rw [← mul_assoc, ← mul_assoc, ji]; noncomm_ring
    have e2 : j * (j * x * j') = -(x * j') := by rw [← mul_assoc, ← mul_assoc, jj]; noncomm_ring
    have e3 : j * (k * x * k') = i * x * k' := by rw [← mul_assoc, ← mul_assoc, jk]
    have e4 : i * x * i' * j' = i * x * k' := by rw [mul_assoc, ij']
    have e5 : j * x * j' * j' = -(j * x) := by rw [mul_assoc, jj']; noncomm_ring
    have e6 : k * x * k' * j' = -(k * x * i') := by rw [mul_assoc, kj']; noncomm_ring
    rw [mul_sub, mul_sub, mul_sub, sub_mul, sub_mul, sub_mul, e1, e2, e3, e4, e5, e6]; abel
  -- it does not vanish everywhere
  have ne : ∃ x, g x ≠ 0 := by
    by_contra no
    push Not at no
    have s : ∀ q : ℍ, q - i * q * i - j * q * j - k * q * k = ((4 * q.re : ℝ) : ℍ) := by
      intro q; show q - qi * q * qi - qj * q * qj - qk * q * qk = _; quat
    have t : g 1 - i * g i - j * g j - k * g k = ((4 : ℝ) : ℍ) := by
      have e : g 1 - i * g i - j * g j - k * g k = (1 - i * i - j * j - k * k) -
          (i - i * i * i - j * i * j - k * i * k) * i' - (j - i * j * i - j * j * j - k * j * k) * j' -
          (k - i * k * i - j * k * j - k * k * k) * k' := by
        show (1 - i * 1 * i' - j * 1 * j' - k * 1 * k') - i * (i - i * i * i' - j * i * j' - k * i * k') -
          j * (j - i * j * i' - j * j * j' - k * j * k') - k * (k - i * k * i' - j * k * j' - k * k * k') = _
        noncomm_ring
      have r1 : i.re = 0 := rfl
      have r2 : j.re = 0 := rfl
      have r3 : k.re = 0 := rfl
      have z : ((4 * 0 : ℝ) : ℍ) = 0 := by rw [mul_zero]; exact Quaternion.coe_zero
      rw [e, s i, s j, s k, ii, jj, kk, r1, r2, r3, z, zero_mul, zero_mul, zero_mul, sub_zero, sub_zero, sub_zero]
      quat
    rw [no, no, no, no] at t
    have := congrArg norm t
    rw [Quaternion.norm_coe] at this
    norm_num at this
  obtain ⟨x, hx⟩ := ne
  set v := g x
  -- `v` conjugates
  have cj : ∀ q, q * v = v * θ q := by
    intro q
    have e : q = (q.re : ℍ) + (q.imI : ℍ) * i + (q.imJ : ℍ) * j + (q.imK : ℍ) * k := by
      show q = (q.re : ℍ) + (q.imI : ℍ) * qi + (q.imJ : ℍ) * qj + (q.imK : ℍ) * qk; quat
    have gk : k * v = v * k' := by rw [← ij, mul_assoc, gj x, ← mul_assoc, gi x, mul_assoc, ij']
    have rc : ∀ (r : ℝ) (z : ℍ), (r : ℍ) * z = z * (r : ℍ) := fun r z => Algebra.commutes r z
    rw [e, h1, h1, h1, h2, h2, h2, fr, fr, fr, fr]
    rw [add_mul, add_mul, add_mul, mul_add, mul_add, mul_add, mul_assoc, mul_assoc, mul_assoc, gi x, gj x, gk,
      rc q.re v, ← mul_assoc, ← mul_assoc, ← mul_assoc, rc q.imI v, rc q.imJ v, rc q.imK v]
    simp only [mul_assoc]; rfl
  have n := norm_pos_iff.2 hx
  refine ⟨((‖v‖⁻¹ : ℝ) : ℍ) * v, ?_, fun q => ?_⟩
  · rw [norm_mul, Quaternion.norm_coe, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ n.ne']
  · have rc : ∀ (r : ℝ) (z : ℍ), (r : ℍ) * z = z * (r : ℍ) := fun r z => Algebra.commutes r z
    rw [← mul_assoc, ← rc, mul_assoc, cj, mul_assoc]

end scalars

namespace Excl

open Herm

variable {X : Type u} {E : Excl X} {a : X} {R : E.Ranking a}

section two

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} {C : Subfield K} {H₀ : AddSubgroup V} {φ : X → V}
  (M : E.IsSpace H C H₀ φ)
variable {K' V' : Type*} [NormedDivisionRing K'] [NormedAlgebra ℝ K'] [StarRing K']
  [Scalars K'] [AddCommGroup V'] [Module K'ᵐᵒᵖ V'] {H' : Herm K' V'} {C' : Subfield K'} {H₀' : AddSubgroup V'} {φ' : X → V'}
  (M' : E.IsSpace H' C' H₀' φ')

include M M' in
/-- **the kind of the scalars is determined** -/
theorem same_kind (rich : E.Rich) (B : R.IsBornBy H φ) (B' : R.IsBornBy H' φ') :
    Module.finrank ℝ K = Module.finrank ℝ K' := by
  obtain ⟨θ, U, h1, h2, h3, -, h5, h6, -⟩ := exists_isometry M M' rich (bw_same M M' rich B B')
  exact finrank_same h1 h2 h3 h5 h6

end two

/-- the isometry is one to one -/
theorem inj_of_form {K V V' : Type*} [NormedDivisionRing K] [StarRing K] [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup V']
    [Module Kᵐᵒᵖ V'] {H : Herm K V} {H' : Herm K V'} {U : V → V'} {θ : K → K} (add : ∀ u v, U (u + v) = U u + U v)
    (form : ∀ u v, H'.form (U u) (U v) = θ (H.form u v)) (norm : ∀ q, ‖θ q‖ = ‖q‖) : Function.Injective U := by
  let f : V →+ V' := AddMonoidHom.mk' U add
  refine (injective_iff_map_eq_zero f).2 fun v hv => ?_
  have hv : U v = 0 := hv
  apply H.aniso
  have := form v v
  rw [hv, H'.zero_left] at this
  rw [← norm_eq_zero, ← norm, ← this, norm_zero]

/-- **`Rankings.unique`, over `ℝ`** -/
theorem unique_real (rich : E.Rich) {V V' : Type*} [AddCommGroup V] [Module ℝᵐᵒᵖ V] [AddCommGroup V'] [Module ℝᵐᵒᵖ V']
    {H : Herm ℝ V} {H' : Herm ℝ V'} {C C' : Subfield ℝ} {H₀ : AddSubgroup V} {H₀' : AddSubgroup V'} {φ : X → V} {φ' : X → V'}
    (M : E.IsSpace H C H₀ φ) (M' : E.IsSpace H' C' H₀' φ') (B : R.IsBornBy H φ) (B' : R.IsBornBy H' φ') :
    IsoOver H H' φ φ' id := by
  obtain ⟨θ, U, h1, h2, h3, -, h5, h6, a1, a2, a3, a4, a5⟩ := exists_isometry M M' rich (bw_same M M' rich B B')
  have e : θ = id := by funext r; exact (realHom θ h1 h2 h3 h5).commutes r
  exact ⟨U, ⟨inj_of_form a1 a3 h5, a4⟩, a1, fun v q => by rw [a2, e], fun u v => by rw [a3, e], a5⟩

/-- **`Rankings.unique`, over `ℂ`**: linear or conjugate-linear -/
theorem unique_complex (rich : E.Rich) {V V' : Type*} [AddCommGroup V] [Module ℂᵐᵒᵖ V] [AddCommGroup V'] [Module ℂᵐᵒᵖ V']
    {H : Herm ℂ V} {H' : Herm ℂ V'} {C C' : Subfield ℂ} {H₀ : AddSubgroup V} {H₀' : AddSubgroup V'} {φ : X → V} {φ' : X → V'}
    (M : E.IsSpace H C H₀ φ) (M' : E.IsSpace H' C' H₀' φ') (B : R.IsBornBy H φ) (B' : R.IsBornBy H' φ') :
    IsoOver H H' φ φ' id ∨ IsoOver H H' φ φ' (starRingEnd ℂ) := by
  obtain ⟨θ, U, h1, h2, h3, -, h5, h6, a1, a2, a3, a4, a5⟩ := exists_isometry M M' rich (bw_same M M' rich B B')
  rcases Complex.real_algHom_eq_id_or_conj (realHom θ h1 h2 h3 h5) with e | e
  · have e : θ = id := by funext z; exact DFunLike.congr_fun e z
    exact Or.inl ⟨U, ⟨inj_of_form a1 a3 h5, a4⟩, a1, fun v q => by rw [a2, e], fun u v => by rw [a3, e], a5⟩
  · have e : θ = starRingEnd ℂ := by funext z; exact DFunLike.congr_fun e z
    exact Or.inr ⟨U, ⟨inj_of_form a1 a3 h5, a4⟩, a1, fun v q => by rw [a2, e], fun u v => by rw [a3, e], a5⟩

/-- **`Rankings.unique`, over `ℍ`** -/
theorem unique_quat (rich : E.Rich) {V V' : Type*} [AddCommGroup V] [Module ℍᵐᵒᵖ V] [AddCommGroup V'] [Module ℍᵐᵒᵖ V']
    {H : Herm ℍ V} {H' : Herm ℍ V'} {C C' : Subfield ℍ} {H₀ : AddSubgroup V} {H₀' : AddSubgroup V'} {φ : X → V} {φ' : X → V'}
    (M : E.IsSpace H C H₀ φ) (M' : E.IsSpace H' C' H₀' φ') (B : R.IsBornBy H φ) (B' : R.IsBornBy H' φ') :
    IsoOver H H' φ φ' id := by
  obtain ⟨θ, U, h1, h2, h3, -, h5, h6, a1, a2, a3, a4, a5⟩ := exists_isometry M M' rich (bw_same M M' rich B B')
  obtain ⟨u, u1, hu⟩ := quat_inner h1 h2 h3 h5
  have u0 : u ≠ 0 := fun k => by rw [k, norm_zero] at u1; exact zero_ne_one u1
  have us : star u⁻¹ = u := by
    have h := star_mul_self (u⁻¹)
    rw [norm_inv, u1, inv_one, one_pow] at h
    have h : star u⁻¹ * u⁻¹ = 1 := h.trans rk_one
    calc star u⁻¹ = star u⁻¹ * u⁻¹ * u := by rw [mul_assoc, inv_mul_cancel₀ u0, mul_one]
      _ = u := by rw [h, one_mul]
  have θe : ∀ q, θ q * u⁻¹ = u⁻¹ * q := fun q => by
    have := hu q
    calc θ q * u⁻¹ = u⁻¹ * (u * θ q) * u⁻¹ := by rw [inv_mul_cancel_left₀ u0]
      _ = u⁻¹ * q := by rw [← this, mul_assoc, mul_assoc, mul_inv_cancel₀ u0, mul_one]
  have inj := inj_of_form a1 a3 h5
  refine ⟨fun v => U v <• u⁻¹, ⟨fun v w h => ?_, fun v' => ?_⟩, fun v w => ?_, fun v q => ?_, fun v w => ?_, fun x => ?_⟩
  · have := congrArg (fun z : V' => z <• u) h
    simp only [← smul_mul, inv_mul_cancel₀ u0, smul_one'] at this
    exact inj this
  · obtain ⟨v, hv⟩ := a4 (v' <• u)
    exact ⟨v, by simp only [hv, ← smul_mul, mul_inv_cancel₀ u0, smul_one']⟩
  · simp only [a1, smul_add]
  · simp only [a2, ← smul_mul, id]; rw [θe]
  · simp only [H'.smul_left, H'.smul_right, a3, us, id]
    rw [θe, mul_inv_cancel_left₀ u0]
  · obtain ⟨q, hq⟩ := a5 x
    exact ⟨q * u⁻¹, by simp only [hq, smul_mul]⟩

end Excl

end ChainLaw
