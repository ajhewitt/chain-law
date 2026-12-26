import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.Length
import Geometry.Proofs.Planes.Consequences
import Geometry.Proofs.Planes.Factors
import Geometry.Proofs.Planes.JUnique
import Geometry.Proofs.Spaces.ModelUnique

/-!
# An octonion plane is no part of a plane over the quaternions

If the points of the plane of `H₃(C, Γ)` are given by unit vectors over `K` with `|⟨u, v⟩|² = φ(tr(x ∘ y))`,
then the dimension of `C` is at most that of `K`.  So an octonion plane embeds in no plane over `ℝ`, `ℂ` or `ℍ`,
and it is not the lattice of subspaces of a Hermitian space.
-/

set_option autoImplicit false

noncomputable section

open scoped Quaternion RightActions

universe u v

namespace ChainLaw

open Scalars

/-- **For planes**, as in `Geometry.into_the_standard_space`: a transition probability on a Hermitian space of
    dimension three is the restriction of the standard one of `K³` -/
theorem Herm.Fits.restricts {D : Type*} {V : Type u} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] {H : Herm D V}
    (d3 : Module.finrank Dᵐᵒᵖ V = 3) {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {φ : D →+* K}
    {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ} (h : H.Fits p φ) : H.ortho.Restricts p (std K (Fin 3)).ortho (stdProb K (Fin 3)) := by
  have ex : ∃ b : Fin 3 → V, H.OrthoBasis b := d3 ▸ H.exists_basis
  obtain ⟨b, B⟩ := ex
  have he := B.ne 0
  choose d d0 hd using fun i => h.pos (b i) (b 0) (B.ne i) he
  have inj := Herm.toStd_inj B h.pos he d0 hd
  have ne : ∀ {v : V}, v ≠ 0 → H.toStd φ b d v ≠ 0 := fun {v} hv k => hv (inj (k.trans (by
    funext i
    show (0 : K) = algebraMap ℝ K (√(d i)) * φ (H.co (b i) 0)
    unfold Herm.co
    rw [H.zero_right, mul_zero, map_zero, mul_zero])))
  choose w hw ew using fun x : Point (Submodule Dᵐᵒᵖ V) => exists_line x
  -- the line of a vector goes to the line of its image
  have lin : ∀ {v : V} (hv : v ≠ 0), H.toStdSub φ b d (line D v hv).1 = (line K _ (ne hv)).1 := by
    intro v hv
    refine le_antisymm (Submodule.span_le.2 ?_) ((line_le (ne hv)).2 (Herm.mem_toStdSub (Submodule.mem_span_singleton_self v)))
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have : H.toStd φ b d (a • v) = H.toStd φ b d v <• φ a.unop := by
      rw [← Herm.toStd_smul]; rfl
    show H.toStd φ b d (a • v) ∈ _
    rw [this]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨H.toStdSub φ b d, fun x => line K _ (ne (hw x)), Herm.toStd_emb B h.pos he d0 hd, fun x => ?_, fun x P => ?_⟩
  · conv_lhs => rw [ew x]
    exact lin (hw x)
  · obtain ⟨u, hu⟩ := Herm.exists_isProj (H := H) P (w x)
    conv_lhs => rw [ew x]
    rw [Herm.toStd_born B h.pos he d0 hd h.born (hw x) hu]
    exact (stdProb_eq (ne (hw x)) (Herm.toStd_proj B h.pos he d0 hd hu)).symm

/-- restrictions compose with isomorphisms -/
theorem Ortho.Restricts.of_iso {L : Type u} [Lattice L] [BoundedOrder L] {L' : Type v} [Lattice L'] [BoundedOrder L'] {L'' : Type*} [Lattice L''] [BoundedOrder L'']
    {O : Ortho L} {O' : Ortho L'} {O'' : Ortho L''} (e : L ≃o L') (he : ∀ P, e (O.perp P) = O'.perp (e P)) {p : Point L → L → ℝ} {p' : Point L' → L' → ℝ}
    {p'' : Point L'' → L'' → ℝ} (hp : ∀ x P, p x P = p' (ptMap e x) (e P)) (h : O'.Restricts p' O'' p'') : O.Restricts p O'' p'' := by
  obtain ⟨F, f, E, h1, h2⟩ := h
  exact ⟨F ∘ e, f ∘ ptMap e, E.trans (Ortho.Emb.of_iso e he), fun x => h1 (ptMap e x), fun x P => by rw [hp, h2]; rfl⟩

namespace JData

variable {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C] (J : JData F C)

theorem q_aff (a : C) : J.q (.aff a 0) = J.g 0 + J.g 1 * J.n a := by
  show J.g 0 * 1 ^ 2 + J.g 1 * J.n a + J.g 2 * J.n 0 = _
  rw [J.n_zero]; ring

theorem q_mid : J.q (.mid 0) = J.g 1 := by
  show J.g 0 * 0 ^ 2 + J.g 1 * J.n J.one + J.g 2 * J.n 0 = _
  rw [J.n_zero, J.n_one]; ring

theorem E_aff (a b : C) : J.E (.aff a 0) (.aff b 0) = J.g 0 ^ 2 + J.g 1 ^ 2 * (J.n a * J.n b) + 2 * (J.g 0 * J.g 1 * J.B a b) := by
  show (J.g 0 * 1 * 1) ^ 2 + J.g 1 ^ 2 * (J.n a * J.n b) + J.g 2 ^ 2 * (J.n 0 * J.n 0) + 2 * (J.g 0 * J.g 1 * (1 * 1) * J.B a b) +
    2 * (J.g 0 * J.g 2 * (1 * 1) * J.B 0 0) + 2 * (J.g 1 * J.g 2 * J.B (J.mul a (J.conj 0)) (J.mul b (J.conj 0))) = _
  rw [J.conj_zero, J.mul_zero, J.mul_zero, J.zero_B, J.n_zero]; ring

theorem E_mid (a : C) : J.E (.mid 0) (.aff a 0) = J.g 1 ^ 2 * J.n a := by
  show (J.g 0 * 0 * 1) ^ 2 + J.g 1 ^ 2 * (J.n J.one * J.n a) + J.g 2 ^ 2 * (J.n 0 * J.n 0) + 2 * (J.g 0 * J.g 1 * (0 * 1) * J.B J.one a) +
    2 * (J.g 0 * J.g 2 * (0 * 1) * J.B 0 0) + 2 * (J.g 1 * J.g 2 * J.B (J.mul J.one (J.conj 0)) (J.mul a (J.conj 0))) = _
  rw [J.conj_zero, J.mul_zero, J.mul_zero, J.zero_B, J.n_zero, J.n_one]; ring

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {V : Type*} [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V}

/-- **Unit vectors over `K` for the points of the plane bound the dimension of `C`.** -/
theorem finrank_le [Module.Finite F C] [FiniteDimensional ℝ K] {φ : F →+* ℝ} (adm : J.Admissible φ) {v : JPt C → V} (one : ∀ x, H.form (v x) (v x) = 1)
    (num : ∀ x y, ‖H.form (v x) (v y)‖ ^ 2 = φ (J.T x y)) : Module.finrank F C ≤ Module.finrank ℝ K := by
  -- the plane of the coordinates `0` and `1`
  set e₁ := v (.aff 0 0) with h1
  set e₂ := v (.mid 0) with h2
  have g0 := J.g_ne 0
  have g1 := J.g_ne 1
  have qa := fun a => J.q_ne (.aff a 0)
  have pinj : Function.Injective φ := φ.injective
  let α : C → K := fun a => H.form e₁ (v (.aff a 0))
  let β : C → K := fun a => H.form e₂ (v (.aff a 0))
  have Nα : ∀ a, ‖α a‖ ^ 2 = φ (J.g 0 / J.q (.aff a 0)) := fun a => by
    show ‖H.form _ _‖ ^ 2 = _
    rw [h1, num]
    congr 1
    unfold JData.T
    have q0 : J.q (.aff 0 0) = J.g 0 := by rw [q_aff, J.n_zero, mul_zero, add_zero]
    have := qa a
    rw [E_aff, q0, J.n_zero, J.zero_B]; field_simp; ring
  have Nβ : ∀ a, ‖β a‖ ^ 2 = φ (J.g 1 * J.n a / J.q (.aff a 0)) := fun a => by
    show ‖H.form _ _‖ ^ 2 = _
    rw [h2, num]
    congr 1
    unfold JData.T
    have := qa a
    rw [E_mid, q_mid]; field_simp
  have sum : ∀ a, ‖α a‖ ^ 2 + ‖β a‖ ^ 2 = 1 := fun a => by
    rw [Nα, Nβ, ← map_add, ← add_div, ← q_aff, div_self (qa a), map_one]
  have e12 : H.form e₁ e₂ = 0 := by
    have := num (.aff 0 0) (.mid 0)
    have z : J.T (.aff 0 0) (.mid 0) = 0 := by unfold JData.T; rw [J.E_symm, E_mid, J.n_zero, mul_zero, zero_div]
    rw [z, map_zero] at this
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  have e21 : H.form e₂ e₁ = 0 := H.symm0 e12
  have o1 : H.form e₁ e₁ = 1 := one _
  have o2 : H.form e₂ e₂ = 1 := one _
  have exp : ∀ a, v (.aff a 0) = e₁ <• α a + e₂ <• β a := by
    intro a
    have ha1 : H.form (v (.aff a 0)) e₁ = star (α a) := H.symm _ _
    have ha2 : H.form (v (.aff a 0)) e₂ = star (β a) := H.symm _ _
    refine sub_eq_zero.1 (H.aniso _ ?_)
    have c1 : H.form e₁ (v (.aff a 0) - (e₁ <• α a + e₂ <• β a)) = 0 := by
      rw [H.sub_right, H.add_right, H.smul_right, H.smul_right, o1, e12, one_mul, zero_mul, add_zero]; exact sub_self _
    have c2 : H.form e₂ (v (.aff a 0) - (e₁ <• α a + e₂ <• β a)) = 0 := by
      rw [H.sub_right, H.add_right, H.smul_right, H.smul_right, o2, e21, one_mul, zero_mul, zero_add]; exact sub_self _
    have c3 : H.form (e₁ <• α a + e₂ <• β a) (v (.aff a 0) - (e₁ <• α a + e₂ <• β a)) = 0 := by
      rw [H.add_left, H.smul_left, H.smul_left, c1, c2, mul_zero, mul_zero, add_zero]
    rw [H.sub_left, c3, sub_zero, H.sub_right, H.add_right, H.smul_right, H.smul_right, one, ha1, ha2, Scalars.star_mul, Scalars.star_mul, ← map_add, sum, map_one, sub_self]
  have form : ∀ a b, H.form (v (.aff a 0)) (v (.aff b 0)) = star (α a) * α b + star (β a) * β b := by
    intro a b
    conv_lhs => rw [exp a]
    rw [H.add_left, H.smul_left, H.smul_left]
  have α0 : ∀ a, α a ≠ 0 := fun a k => by
    have := Nα a
    rw [k, norm_zero] at this
    have h : φ (J.g 0 / J.q (.aff a 0)) = 0 := by rw [← this]; norm_num
    exact div_ne_zero g0 (qa a) (pinj (h.trans (map_zero φ).symm))
  -- the coordinate of a point
  let z : C → K := fun a => β a * (α a)⁻¹
  have key : ∀ a b, re (star (z a) * z b) = φ (J.g 1 / J.g 0 * J.B a b) := by
    intro a b
    have fac : star (α a) * α b + star (β a) * β b = star (α a) * (1 + star (z a) * z b) * α b := by
      have s : star (z a) = (star (α a))⁻¹ * star (β a) := by
        show star (β a * (α a)⁻¹) = _
        rw [StarMul.star_mul, star_inv₀]
      have sα : star (α a) ≠ 0 := fun k => α0 a (by rw [← star_star (α a), k, star_zero])
      rw [s, mul_add, add_mul, mul_one]
      congr 1
      show _ = star (α a) * ((star (α a))⁻¹ * star (β a) * (β b * (α b)⁻¹)) * α b
      rw [mul_assoc (star (α a))⁻¹, mul_inv_cancel_left₀ sα, mul_assoc, mul_assoc, inv_mul_cancel₀ (α0 b), mul_one]
    have h := num (.aff a 0) (.aff b 0)
    rw [form, fac, norm_mul, norm_mul, Scalars.norm_star, mul_pow, mul_pow] at h
    have r : ‖1 + star (z a) * z b‖ ^ 2 = 1 + 2 * re (star (z a) * z b) + ‖star (z a) * z b‖ ^ 2 := by unfold Scalars.re; ring
    have nz : ∀ a, ‖z a‖ ^ 2 = ‖β a‖ ^ 2 / ‖α a‖ ^ 2 := fun a => by
      show ‖β a * (α a)⁻¹‖ ^ 2 = _
      rw [norm_mul, norm_inv, mul_pow, inv_pow, div_eq_mul_inv]
    rw [r, norm_mul, Scalars.norm_star, mul_pow, nz, nz] at h
    have pa := α0 a; have pb := α0 b
    have na : ‖α a‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 pa)
    have nb : ‖α b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 pb)
    have h' : ‖α a‖ ^ 2 * ‖α b‖ ^ 2 * (2 * re (star (z a) * z b)) = φ (J.T (.aff a 0) (.aff b 0)) - ‖α a‖ ^ 2 * ‖α b‖ ^ 2 - ‖β a‖ ^ 2 * ‖β b‖ ^ 2 := by
      rw [← h]; field_simp; ring
    rw [Nα, Nα, Nβ, Nβ, ← map_mul, ← map_mul, ← map_sub, ← map_sub] at h'
    have v2 : J.T (.aff a 0) (.aff b 0) - J.g 0 / J.q (.aff a 0) * (J.g 0 / J.q (.aff b 0)) - J.g 1 * J.n a / J.q (.aff a 0) * (J.g 1 * J.n b / J.q (.aff b 0)) =
        J.g 0 / J.q (.aff a 0) * (J.g 0 / J.q (.aff b 0)) * (2 * (J.g 1 / J.g 0 * J.B a b)) := by
      have := qa a; have := qa b
      unfold JData.T
      rw [E_aff]; field_simp; ring
    have nn : φ (J.g 0 / J.q (.aff a 0) * (J.g 0 / J.q (.aff b 0))) ≠ 0 := fun k =>
      mul_ne_zero (div_ne_zero g0 (qa a)) (div_ne_zero g0 (qa b)) (pinj (k.trans (map_zero φ).symm))
    have h4 : φ (J.g 0 / J.q (.aff a 0) * (J.g 0 / J.q (.aff b 0))) * (2 * re (star (z a) * z b)) =
        φ (J.g 0 / J.q (.aff a 0) * (J.g 0 / J.q (.aff b 0))) * φ (2 * (J.g 1 / J.g 0 * J.B a b)) := by
      rw [← map_mul φ _ (2 * _), ← v2]; exact h'
    have h3 := mul_left_cancel₀ nn h4
    rw [map_mul, map_ofNat] at h3
    linarith
  -- an orthogonal basis stays independent
  have : Invertible (2 : F) := invertibleOfNonzero J.two
  obtain ⟨b, hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis (K := F) (V := C) (B := J.B) ⟨J.symm⟩
  have ind : LinearIndependent ℝ fun i => z (b i) := by
    rw [Fintype.linearIndependent_iff]
    intro r hr j
    have h1 : re (star (z (b j)) * ∑ i, r i • z (b i)) = 0 := by rw [hr, mul_zero, re_zero]
    rw [Finset.mul_sum, re_sum, Finset.sum_eq_single j] at h1
    · rw [mul_smul_comm, re_smul, key] at h1
      refine (mul_eq_zero.1 h1).resolve_right fun k => ?_
      have := pinj (k.trans (map_zero φ).symm)
      exact mul_ne_zero (div_ne_zero g1 g0) (J.n_ne (b.ne_zero j)) this
    · intro i _ ij
      have : J.B (b j) (b i) = 0 := hb ij.symm
      rw [mul_smul_comm, re_smul, key, this, mul_zero, map_zero, mul_zero]
    · intro k; exact absurd (Finset.mem_univ j) k
  have := ind.fintype_card_le_finrank
  rwa [Fintype.card_fin] at this

/-- **No embedding in a plane over `K` if the dimension of `C` is larger.** -/
theorem not_restricts [Module.Finite F C] [FiniteDimensional ℝ K] (dim : Module.finrank ℝ K < Module.finrank F C)
    {p : Point (JIdem J) → JIdem J → ℝ} (hp : (JIdem.ortho J).IsTransition p) : ¬ (JIdem.ortho J).Restricts p (std K (Fin 3)).ortho (stdProb K (Fin 3)) := by
  rintro ⟨E, f, -, h1, h2⟩
  obtain ⟨φ, ⟨adm, e⟩, -⟩ := (J.transition_iff p).1 hp
  choose u hu q eu using fun y : JPt C => exists_unit_vec (f (JIdem.ptEquiv J y))
  refine absurd (J.finrank_le adm (H := std K (Fin 3)) (v := u) q fun x y => ?_) (not_le.2 dim)
  have h3 : p (JIdem.ptEquiv J y) (JIdem.ptEquiv J x).1 = ‖(std K (Fin 3)).form (u x) (u y)‖ ^ 2 := by
    rw [h2, h1, eu x, eu y, stdProb_line (hu y) (hu x) (q y) (q x)]
  rw [← h3, e, J.T_eq]
  show φ (J.tr (J.jordan (J.mat y) (J.mat x))) = _
  rw [← J.T_eq, ← J.T_eq]
  congr 1
  unfold JData.T
  rw [J.E_symm, mul_comm (J.q y)]

/-- the quaternionic space of dimension three -/
instance finiteH3 : Module.Finite ℍᵐᵒᵖ (Fin 3 → ℍ) := Module.Finite.pi

/-- **An octonion plane with a transition probability is no part of a plane over `ℝ`, `ℂ` or `ℍ`.** -/
theorem only_octonions [Module.Finite F C] (dim : Module.finrank F C = 8) {p : Point (JIdem J) → JIdem J → ℝ} (hp : (JIdem.ortho J).IsTransition p) :
    ¬ (JIdem.ortho J).Restricts p (std ℝ (Fin 3)).ortho (stdProb ℝ (Fin 3)) ∧
    ¬ (JIdem.ortho J).Restricts p (std ℂ (Fin 3)).ortho (stdProb ℂ (Fin 3)) ∧
    ¬ (JIdem.ortho J).Restricts p (std ℍ (Fin 3)).ortho (stdProb ℍ (Fin 3)) := by
  refine ⟨J.not_restricts ?_ hp, J.not_restricts ?_ hp, J.not_restricts ?_ hp⟩
  · rw [dim, Module.finrank_self]; norm_num
  · rw [dim, Complex.finrank_real_complex]; norm_num
  · rw [dim, Quaternion.finrank_eq_four]; norm_num

/-- **It is not the lattice of subspaces of a Hermitian space.** -/
theorem not_subspaces [Module.Finite F C] (dim : Module.finrank F C = 8) {p : Point (JIdem J) → JIdem J → ℝ} (hp : (JIdem.ortho J).IsTransition p)
    {D : Type*} {V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)
    (d3 : Module.finrank Dᵐᵒᵖ V = 3) : ¬ ∃ e : JIdem J ≃o Submodule Dᵐᵒᵖ V, ∀ P, e ((JIdem.ortho J).perp P) = H.ortho.perp (e P) := by
  rintro ⟨e, he⟩
  -- the transition probability of the space, and its form over `ℝ`, `ℂ` or `ℍ`
  have he' : ∀ P, e.symm (H.ortho.perp P) = (JIdem.ortho J).perp (e.symm P) := fun P => by
    rw [OrderIso.symm_apply_eq, he, e.apply_symm_apply]
  have hp' := hp.of_iso e.symm he'
  have back : ∀ x P, p x P = p ⟨e.symm (ptMap e x).1, (e.symm.isAtom_iff _).2 (ptMap e x).2⟩ (e.symm (e P)) := fun x P => by
    rw [e.symm_apply_apply]
    congr 1
    exact Subtype.ext (e.symm_apply_apply x.1).symm
  have no := J.only_octonions dim hp
  obtain ⟨-, ⟨φ, h⟩ | ⟨φ, h⟩ | ⟨φ, h⟩⟩ := H.main (by omega) hp'
  · exact no.1 ((h.restricts d3).of_iso e he back)
  · exact no.2.1 ((h.restricts d3).of_iso e he back)
  · exact no.2.2 ((h.restricts d3).of_iso e he back)

end JData

end ChainLaw
