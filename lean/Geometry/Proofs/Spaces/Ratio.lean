import Geometry.Proofs.Spaces.Main
import Shared.Space.Converse

/-!
# The ratio `q(v_P)/q(v)` over a field

Over a field with the identity as involution the element `q(v)⁻¹ q(v_P)` depends only on the line of `v`.
The transition probabilities, and the symmetric transition possibilities, are functions of it.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

namespace Herm

variable {F V : Type*} [Field F] [StarRing F] [TrivialStar F] [AddCommGroup V] [Module Fᵐᵒᵖ V] [FiniteDimensional Fᵐᵒᵖ V]
variable (H : Herm F V)

theorem ratio_exists (x : Point (Submodule Fᵐᵒᵖ V)) (P : Submodule Fᵐᵒᵖ V) : ∃ r : F, ∃ v hv u, x = line F v hv ∧
    H.IsProj P v u ∧ r = H.q u / H.q v := by
  obtain ⟨v, hv, h⟩ := exists_line x
  obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
  exact ⟨_, v, hv, u, h, hu, rfl⟩

/-- **`b(⟨v⟩, P) = q(v_P)/q(v)`**, an element of the field -/
noncomputable def ratio (x : Point (Submodule Fᵐᵒᵖ V)) (P : Submodule Fᵐᵒᵖ V) : F := Classical.choose (H.ratio_exists x P)

variable {H}

theorem ratio_val {v : V} (hv : v ≠ 0) {P : Submodule Fᵐᵒᵖ V} {u : V} (h : H.IsProj P v u) :
    H.ratio (line F v hv) P = H.q u / H.q v := by
  obtain ⟨w, hw, u', e, h', r⟩ := Classical.choose_spec (H.ratio_exists (line F v hv) P)
  obtain ⟨a, ha, e⟩ := line_eq hv hw e
  have h'' : H.IsProj P v (u' <• a) := by
    refine ⟨P.smul_mem _ h'.1, ?_⟩
    rw [e, ← smul_sub]; exact (H.perp P).smul_mem _ h'.2
  unfold ratio
  rw [r, IsProj.unique H h h'', e, H.q_smul, H.q_smul, star_trivial]
  have := H.q_ne hw
  field_simp

theorem ratio_add (x : Point (Submodule Fᵐᵒᵖ V)) (P : Submodule Fᵐᵒᵖ V) : H.ratio x P + H.ratio x (H.ortho.perp P) = 1 := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
  rw [ratio_val hv hu, H.ortho_perp, ratio_val hv hu.perp, ← add_div, ← H.q_add (hu.2 u hu.1), add_sub_cancel,
    div_self (H.q_ne hv)]

theorem ratio_zero_iff (x : Point (Submodule Fᵐᵒᵖ V)) (P : Submodule Fᵐᵒᵖ V) : H.ratio x P = 0 ↔ x.1 ≤ H.ortho.perp P := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
  rw [ratio_val hv hu, div_eq_zero_iff, or_iff_left (H.q_ne hv), H.ortho_perp, H.line_perp hv hu]
  exact ⟨H.aniso u, fun h => by rw [h]; exact H.zero_right 0⟩

theorem ratio_chain {x : Point (Submodule Fᵐᵒᵖ V)} {P Q : Submodule Fᵐᵒᵖ V} (hQ : Q ≤ P) (hx : ¬ x.1 ≤ H.ortho.perp P)
    {y : Point (Submodule Fᵐᵒᵖ V)} (hy : y.1 = H.ortho.foot x.1 P) : H.ratio x Q = H.ratio x P * H.ratio y Q := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
  obtain ⟨w, hw⟩ := exists_isProj (H := H) Q u
  have u0 : u ≠ 0 := fun k => hx ((H.line_perp hv hu).2 k)
  have e : y = line F u u0 := Subtype.ext (by rw [hy, H.foot_line hv u0 hu])
  have hw' : H.IsProj Q v w := ⟨hw.1, by
    have : v - w = (v - u) + (u - w) := by abel
    rw [this]; exact (H.perp Q).add_mem (H.perp_anti hQ hu.2) hw.2⟩
  rw [e, ratio_val hv hw', ratio_val hv hu, ratio_val u0 hw]
  have := H.q_ne u0; have := H.q_ne hv
  field_simp

theorem ratio_sup (x : Point (Submodule Fᵐᵒᵖ V)) {P Q : Submodule Fᵐᵒᵖ V} (h : P ≤ H.ortho.perp Q) :
    H.ratio x (P ⊔ Q) = H.ratio x P + H.ratio x Q := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
  obtain ⟨w, hw⟩ := exists_isProj (H := H) Q v
  have o : H.form u w = 0 := H.symm0 (h hu.1 w hw.1)
  have huw : H.IsProj (P ⊔ Q) v (u + w) := by
    refine ⟨Submodule.add_mem_sup hu.1 hw.1, fun z hz => ?_⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hz
    have e1 : H.form a (v - (u + w)) = 0 := by
      rw [show v - (u + w) = (v - u) - w by abel, H.sub_right, hu.2 a ha, H.symm0 (h ha w hw.1), sub_zero]
    have e2 : H.form b (v - (u + w)) = 0 := by
      rw [show v - (u + w) = (v - w) - u by abel, H.sub_right, hw.2 b hb, h hu.1 b hb, sub_zero]
    rw [H.add_left, e1, e2, add_zero]
  rw [ratio_val hv huw, ratio_val hv hu, ratio_val hv hw, H.q_add o, add_div]

theorem ratio_line {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) :
    H.ratio (line F v hv) (line F w hw).1 = (H.form w v) ^ 2 / (H.q v * H.q w) := by
  have qw := H.q_ne hw
  have qv := H.q_ne hv
  rw [ratio_val hv (H.isProj_line hw v), H.q_smul, star_trivial]
  unfold Herm.co
  field_simp

theorem ratio_symm (x y : Point (Submodule Fᵐᵒᵖ V)) : H.ratio x y.1 = H.ratio y x.1 := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨w, hw, rfl⟩ := exists_line y
  rw [ratio_line, ratio_line, H.symm v w, star_trivial, mul_comm]

theorem ratio_top (x : Point (Submodule Fᵐᵒᵖ V)) {P : Submodule Fᵐᵒᵖ V} (h : x.1 ≤ P) : H.ratio x P = 1 := by
  have h1 := ratio_add (H := H) x P
  rw [(ratio_zero_iff (H := H) x (H.ortho.perp P)).2 (by rw [H.ortho.invol]; exact h), add_zero] at h1
  exact h1

theorem line_orth {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (h : H.form v w = 0) :
    (line F v hv).1 ≤ H.ortho.perp (line F w hw).1 := by
  rw [H.ortho_perp, line_le hv]
  exact H.mem_perp_span.2 (H.symm0 h)

/-- **A homomorphism into `ℝ` that makes `q` positive gives a transition probability.** -/
theorem ratio_transition [Nontrivial V] (φ : F →+* ℝ) (pos : ∀ v, v ≠ 0 → 0 < φ (H.q v)) :
    H.ortho.IsTransition fun x P => φ (H.ratio x P) := by
  have P : H.Positive φ := fun v w hv hw => ⟨φ ((H.q w)⁻¹ * H.q v), by
    rw [map_mul, map_inv₀]; exact mul_pos (inv_pos.2 (pos w hw)) (pos v hv), rfl⟩
  obtain ⟨p, h, t⟩ := P.exists_transition
  have : p = fun x P => φ (H.ratio x P) := by
    funext x P
    obtain ⟨v, hv, rfl⟩ := exists_line x
    obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
    rw [ratio_val hv hu, div_eq_inv_mul]
    exact h v hv P u hu
  rwa [this] at t

/-- a number that is its own conjugate is real -/
theorem _root_.ChainLaw.Scalars.exists_real {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {z : K}
    (h : star z = z) : ∃ r : ℝ, z = algebraMap ℝ K r := by
  have e : z * z = algebraMap ℝ K (‖z‖ ^ 2) := by
    have := Scalars.star_mul_self' z
    rwa [h] at this
  have k : (z - algebraMap ℝ K ‖z‖) * (z + algebraMap ℝ K ‖z‖) = 0 := by
    rw [sub_mul, mul_add, mul_add, e, ← Algebra.commutes ‖z‖ z, pow_two, map_mul]; abel
  rcases mul_eq_zero.1 k with k | k
  · exact ⟨‖z‖, sub_eq_zero.1 k⟩
  · exact ⟨-‖z‖, by rw [map_neg]; exact eq_neg_of_add_eq_zero_left k⟩

theorem real_hom {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] (φ : F →+* K)
    {p : Point (Submodule Fᵐᵒᵖ V) → Submodule Fᵐᵒᵖ V → ℝ} [Nontrivial V] (hφ : H.Fits p φ) :
    ∃ ψ : F →+* ℝ, (∀ a, φ a = algebraMap ℝ K (ψ a)) ∧ (∀ v w, v ≠ 0 → w ≠ 0 → 0 < ψ ((H.q w)⁻¹ * H.q v)) ∧
      ∀ x P, p x P = ψ (H.ratio x P) := by
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  have st : ∀ a, star (φ a) = φ a := fun a => by
    rw [← hφ.star e a he, star_trivial]
    congr 1
    rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (H.q_ne he), one_mul]
  choose r hr using fun a => Scalars.exists_real (st a)
  have inj : ∀ {a b : ℝ}, algebraMap ℝ K a = algebraMap ℝ K b → a = b := fun h => (algebraMap ℝ K).injective h
  let ψ : F →+* ℝ :=
    { toFun := r
      map_one' := inj (by rw [← hr, map_one, map_one])
      map_mul' := fun a b => inj (by rw [← hr, map_mul, map_mul, ← hr, ← hr])
      map_zero' := inj (by rw [← hr, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [← hr, map_add, map_add, ← hr, ← hr]) }
  refine ⟨ψ, hr, fun v w hv hw => ?_, fun x P => ?_⟩
  · obtain ⟨s, s0, hs⟩ := hφ.pos v w hv hw
    have : ψ ((H.q w)⁻¹ * H.q v) = s := inj (by rw [← hs]; exact (hr _).symm)
    rwa [this]
  · obtain ⟨v, hv, rfl⟩ := exists_line x
    obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
    refine inj ?_
    rw [hφ.born v hv P u hu, ratio_val hv hu, div_eq_inv_mul]
    exact hr _

/-- **and every transition probability on such a space is of this form**: the homomorphism takes its values in
    `ℝ`, because the involution is the identity. -/
theorem transition_ratio (dim : 3 ≤ Module.finrank Fᵐᵒᵖ V) {p : Point (Submodule Fᵐᵒᵖ V) → Submodule Fᵐᵒᵖ V → ℝ}
    (hp : H.ortho.IsTransition p) : ∃ φ : F →+* ℝ, (∀ v w, v ≠ 0 → w ≠ 0 → 0 < φ ((H.q w)⁻¹ * H.q v)) ∧
      ∀ x P, p x P = φ (H.ratio x P) := by
  obtain ⟨e, he, -⟩ := H.big_of_dim dim 0 0
  have : Nontrivial V := ⟨e, 0, he⟩
  obtain ⟨-, ⟨φ, h⟩ | ⟨φ, h⟩ | ⟨φ, h⟩⟩ := main dim hp
  · obtain ⟨ψ, -, h1, h2⟩ := real_hom φ h; exact ⟨ψ, h1, h2⟩
  · obtain ⟨ψ, -, h1, h2⟩ := real_hom φ h; exact ⟨ψ, h1, h2⟩
  · obtain ⟨ψ, -, h1, h2⟩ := real_hom φ h; exact ⟨ψ, h1, h2⟩

end Herm

end ChainLaw
