import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Geometry.Proofs.Planes.JMat
import Shared.Plane.Main

/-!
# Associative coordinates: the lattice of subspaces

If the composition algebra is associative, it is a division ring `D` with an involution, and the plane of
`H₃(D, Γ)` is the lattice of subspaces of the right vector space `D³` with the Hermitian form `∑ γᵢ ūᵢ wᵢ`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

universe u v

namespace ChainLaw

/-! ### Isomorphisms from maps of the points -/

section Iso

variable {L : Type u} [Lattice L] [BoundedOrder L] {L' : Type v} [Lattice L'] [BoundedOrder L'] {O : Ortho L} {O' : Ortho L'}

/-- **A bijection of the points that respects orthogonality is an isomorphism of the planes.** -/
theorem Ortho.IsPlane.exists_iso (h : O.IsPlane) (h' : O'.IsPlane) {f : Point L → Point L'} (bij : Function.Bijective f)
    (orth : ∀ x y, x.1 ≤ O.perp y.1 ↔ (f x).1 ≤ O'.perp (f y).1) :
    ∃ e : L ≃o L', (∀ P, e (O.perp P) = O'.perp (e P)) ∧ ∀ x : Point L, e x.1 = (f x).1 := by
  have E := h.ext_emb h' bij.1 orth
  have sur : Function.Surjective (Ortho.IsPlane.ext O O' f) := by
    intro P
    rcases h'.cases P with rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩ | rfl
    · exact ⟨⊥, E.bot⟩
    · obtain ⟨y, rfl⟩ := bij.2 x; exact ⟨y.1, Ortho.IsPlane.ext_pt y⟩
    · obtain ⟨y, rfl⟩ := bij.2 x; exact ⟨O.perp y.1, by rw [E.perp, Ortho.IsPlane.ext_pt]⟩
    · exact ⟨⊤, E.top⟩
  exact ⟨{ Equiv.ofBijective _ ⟨E.inj, sur⟩ with map_rel_iff' := fun {P Q} => E.le_iff }, E.perp, fun x => Ortho.IsPlane.ext_pt x⟩

end Iso

variable {F : Type u} {D : Type v} [Field F] [DivisionRing D] [StarRing D] [Module F D]

namespace JData

/-- the algebra of `J` is the division ring `D` with its involution -/
structure IsRing (J : JData F D) : Prop where
  mul : ∀ x y, J.mul x y = x * y
  one : J.one = 1
  conj : ∀ x, J.conj x = star x

variable {J : JData F D} (h : J.IsRing)

namespace IsRing

include h

theorem smul (r : F) (x : D) : r • x = (r • (1 : D)) * x := by
  have := J.smul_mul r J.one x
  rw [h.mul, h.mul, h.one, one_mul] at this
  exact this.symm

theorem smul' (r : F) (x : D) : r • x = x * (r • (1 : D)) := by
  have := J.mul_smul r x J.one
  rw [h.mul, h.mul, h.one, mul_one] at this
  exact this.symm

theorem smul_mul (r : F) (x y : D) : (r • x) * y = r • (x * y) := by rw [← h.mul, J.smul_mul, h.mul]
theorem mul_smul (r : F) (x y : D) : x * (r • y) = r • (x * y) := by rw [← h.mul, J.mul_smul, h.mul]
theorem star_smul (r : F) (x : D) : star (r • x) = r • star x := by rw [← h.conj, J.conj_smul, h.conj]

theorem star_mul_self (x : D) : star x * x = J.n x • (1 : D) := by
  have := J.conj_mul_self x
  rwa [h.mul, h.conj, h.one] at this

theorem smul_inj {r s : F} (e : r • (1 : D) = s • 1) : r = s := J.smul_one_inj (by rw [h.one]; exact e)

end IsRing

/-- the Hermitian form `∑ γᵢ ūᵢ wᵢ` on `D³` -/
def herm (h : J.IsRing) : Herm D (Fin 3 → D) where
  form u w := ∑ i, J.g i • (star (u i) * w i)
  add_right u v w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, mul_add, smul_add]
  smul_right u v a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by
      show J.g i • (star (u i) * (v i * a)) = _
      rw [h.smul_mul, mul_assoc]
  symm u v := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [h.star_smul, star_mul, star_star]
  aniso v hv := by
    refine J.form v ?_
    refine h.smul_inj ?_
    rw [zero_smul, ← hv, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h.star_mul_self, smul_smul]; rfl

theorem herm_form (h : J.IsRing) (u w : Fin 3 → D) : (herm h).form u w = ∑ i, J.g i • (star (u i) * w i) := rfl

/-- **The numbers of the plane are the norms of the values of the form.** -/
theorem E_form (h : J.IsRing) (x y : JPt D) : J.E x y = J.n ((herm h).form (J.vec x) (J.vec y)) := by
  rw [herm_form, Fin.sum_univ_three, vec0, vec1, vec2, vec0, vec1, vec2, J.n_add, J.n_add, J.n_smul, J.n_smul, J.n_smul]
  have e0 : star ((r x : F) • J.one) * ((r y : F) • J.one) = ((r x : F) * (r y : F)) • J.one := by
    rw [h.star_smul, h.one, star_one, h.smul_mul, h.mul_smul, one_mul, smul_smul]
  have b1 : ∀ z w : D, J.B J.one (star z * w) = J.B z w := fun z w => by
    rw [J.symm, ← h.conj, ← h.mul, J.adj_left, J.conj_conj, J.mul_one, J.symm]
  have b2 : J.B (star (J.a x) * J.a y) (star (J.b x) * J.b y) = J.B (J.mul (J.a x) (J.conj (J.b x))) (J.mul (J.a y) (J.conj (J.b y))) := by
    rw [← h.conj, ← h.conj, ← h.mul, ← h.mul, J.adj_left, J.conj_conj, J.symm, h.mul (J.a x), h.mul (J.conj (J.b x)), ← mul_assoc, ← h.mul (J.a x),
      ← h.mul _ (J.b y), J.adj_right]
  have n1 : ∀ z w : D, J.n (star z * w) = J.n z * J.n w := fun z w => by rw [← h.conj, ← h.mul, J.n_mul, J.n_conj]
  rw [e0, J.B_add, J.B_smul, J.B_smul, J.B_smul, J.B_smul', J.B_smul', J.B_smul', J.B_smul, J.B_smul, b1, b1, b2, J.n_smul, J.n_one, n1, n1]
  unfold E E0
  ring

theorem vec_ne_zero (x : JPt D) : J.vec x ≠ 0 := by
  intro k
  cases x with
  | aff a b =>
    have : (1 : F) • J.one = 0 := congrFun k 0
    rw [one_smul] at this; exact J.one_ne this
  | mid b => exact J.one_ne (congrFun k 1)
  | tip => exact J.one_ne (congrFun k 2)

/-- the line of a point -/
def toLine (J : JData F D) (x : JPt D) : Point (Submodule Dᵐᵒᵖ (Fin 3 → D)) := line D (J.vec x) (vec_ne_zero (J := J) x)

theorem toLine_orth (h : J.IsRing) (x y : JPt D) : (J.toLine x).1 ≤ (herm h).ortho.perp (J.toLine y).1 ↔ J.E x y = 0 := by
  rw [E_form h, J.n_iff, Herm.ortho_perp]
  unfold toLine
  rw [line_le]
  exact (herm h).mem_perp_span.trans ⟨fun k => (herm h).symm0 k, fun k => (herm h).symm0 k⟩

theorem toLine_bij (h : J.IsRing) : Function.Bijective J.toLine := by
  have o := h.one
  constructor
  · intro x y e
    -- the two have the same orthogonal points
    by_contra k
    obtain ⟨u, v, uv, hu, hv⟩ : ∃ u v, u ≠ v ∧ J.E u y = 0 ∧ J.E v y = 0 := by
      obtain ⟨u, v, w, uv, -, -, hu, hv, -⟩ := J.plane.three_on y
      exact ⟨u, v, uv, hu, hv⟩
    have key : ∀ z, J.E z y = 0 → J.E z x = 0 := fun z hz => by
      rw [← toLine_orth h] at hz ⊢; rw [e]; exact hz
    have e1 := J.plane.unique uv (J.plane.symm hu) (J.plane.symm hv)
    have e2 := J.plane.unique uv (J.plane.symm (key u hu)) (J.plane.symm (key v hv))
    exact k (e2.trans e1.symm)
  · intro x
    obtain ⟨v, hv, rfl⟩ := exists_line x
    -- normalize the coordinate of smallest number that does not vanish
    have key : ∀ (y : JPt D) (a : D) (ha : a ≠ 0), v <• a = J.vec y → J.toLine y = line D v hv := by
      intro y a ha e
      rw [← line_smul hv ha]
      unfold toLine
      exact Subtype.ext (by show Submodule.span _ _ = Submodule.span _ _; rw [e])
    by_cases h0 : v 0 = 0
    · by_cases h1 : v 1 = 0
      · have h2 : v 2 ≠ 0 := fun h2 => hv (by funext i; fin_cases i <;> assumption)
        refine ⟨.tip, key .tip (v 2)⁻¹ (inv_ne_zero h2) ?_⟩
        funext i
        fin_cases i
        · show v 0 * (v 2)⁻¹ = (0 : F) • J.one; rw [h0, zero_mul, zero_smul]
        · show v 1 * (v 2)⁻¹ = 0; rw [h1, zero_mul]
        · show v 2 * (v 2)⁻¹ = J.one; rw [mul_inv_cancel₀ h2, o]
      · refine ⟨.mid (v 2 * (v 1)⁻¹), key (.mid _) (v 1)⁻¹ (inv_ne_zero h1) ?_⟩
        funext i
        fin_cases i
        · show v 0 * (v 1)⁻¹ = (0 : F) • J.one; rw [h0, zero_mul, zero_smul]
        · show v 1 * (v 1)⁻¹ = J.one; rw [mul_inv_cancel₀ h1, o]
        · rfl
    · refine ⟨.aff (v 1 * (v 0)⁻¹) (v 2 * (v 0)⁻¹), key (.aff _ _) (v 0)⁻¹ (inv_ne_zero h0) ?_⟩
      funext i
      fin_cases i
      · show v 0 * (v 0)⁻¹ = (1 : F) • J.one; rw [mul_inv_cancel₀ h0, one_smul, o]
      · rfl
      · rfl

theorem finrank_vec3 : Module.finrank Dᵐᵒᵖ (Fin 3 → D) = 3 := by rw [finrank_std, Fintype.card_fin]

/-- **For associative coordinates the plane is the lattice of subspaces of `D³`.** -/
theorem exists_iso_subspaces (h : J.IsRing) : ∃ e : J.plane.Lat ≃o Submodule Dᵐᵒᵖ (Fin 3 → D),
    ∀ P, e (J.plane.lat.perp P) = (herm h).ortho.perp (e P) := by
  have h' : (herm h).ortho.IsPlane := Herm.isPlane (H := herm h) finrank_vec3
  obtain ⟨e, he, -⟩ := Ortho.IsPlane.exists_iso (O := J.plane.lat) J.plane.isPlane h' (f := fun x => J.toLine (J.plane.pointEquiv.symm x))
    ((toLine_bij h).comp J.plane.pointEquiv.symm.bijective) (fun x y => by
      obtain ⟨a, rfl⟩ := PointPlane.exists_pt x
      obtain ⟨b, rfl⟩ := PointPlane.exists_pt y
      rw [PointPlane.symm_pt, PointPlane.symm_pt, toLine_orth h]; exact Iff.rfl)
  exact ⟨e, he⟩

end JData

end ChainLaw
