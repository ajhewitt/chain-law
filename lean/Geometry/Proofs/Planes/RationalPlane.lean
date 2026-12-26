import Geometry.Proofs.Planes.NotHermitian

/-!
# Octonion planes over subfields of the reals

The octonions with coordinates in a field `F` that embeds in `ℝ` give an octonion plane of Hermitian type.  Its
transition probabilities are the maps `φ(tr(x ∘ P))` for the embeddings `φ : F → ℝ`; for `F = ℚ` there is
exactly one.
-/

set_option autoImplicit false

noncomputable section

open scoped Quaternion

universe u

namespace ChainLaw

namespace OctOver

variable (F : Type u) [Field F]

/-- pairs of quaternions with coordinates in `F` -/
abbrev Pair : Type u := ℍ[F] × ℍ[F]

/-- the product of Cayley and Dickson, `(a, b)(c, d) = (a c - d̄ b, d a + b c̄)` -/
def mul : Pair F →ₗ[F] Pair F →ₗ[F] Pair F :=
  LinearMap.mk₂ F (fun x y => (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1))
    (fun x x' y => Prod.ext (by show (x.1 + x'.1) * y.1 - star y.2 * (x.2 + x'.2) = (x.1 * y.1 - star y.2 * x.2) + (x'.1 * y.1 - star y.2 * x'.2); noncomm_ring)
      (by show y.2 * (x.1 + x'.1) + (x.2 + x'.2) * star y.1 = (y.2 * x.1 + x.2 * star y.1) + (y.2 * x'.1 + x'.2 * star y.1); noncomm_ring))
    (fun r x y => Prod.ext (by show (r • x.1) * y.1 - star y.2 * (r • x.2) = r • (x.1 * y.1 - star y.2 * x.2); rw [smul_mul_assoc, mul_smul_comm, smul_sub])
      (by show y.2 * (r • x.1) + (r • x.2) * star y.1 = r • (y.2 * x.1 + x.2 * star y.1); rw [smul_mul_assoc, mul_smul_comm, smul_add]))
    (fun x y y' => Prod.ext (by show x.1 * (y.1 + y'.1) - star (y.2 + y'.2) * x.2 = (x.1 * y.1 - star y.2 * x.2) + (x.1 * y'.1 - star y'.2 * x.2); rw [star_add]; noncomm_ring)
      (by show (y.2 + y'.2) * x.1 + x.2 * star (y.1 + y'.1) = (y.2 * x.1 + x.2 * star y.1) + (y'.2 * x.1 + x.2 * star y'.1); rw [star_add]; noncomm_ring))
    (fun r x y => Prod.ext (by show x.1 * (r • y.1) - star (r • y.2) * x.2 = r • (x.1 * y.1 - star y.2 * x.2); rw [Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
      (by show (r • y.2) * x.1 + x.2 * star (r • y.1) = r • (y.2 * x.1 + x.2 * star y.1); rw [Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_add]))

/-- the sum of the products of the eight coordinates -/
def dot (x y : Pair F) : F :=
  x.1.re * y.1.re + x.1.imI * y.1.imI + x.1.imJ * y.1.imJ + x.1.imK * y.1.imK + (x.2.re * y.2.re + x.2.imI * y.2.imI + x.2.imJ * y.2.imJ + x.2.imK * y.2.imK)

/-- the form -/
def B : Pair F →ₗ[F] Pair F →ₗ[F] F :=
  LinearMap.mk₂ F (dot F) (fun x x' y => by simp [dot]; ring) (fun r x y => by simp [dot]; ring) (fun x y y' => by simp [dot]; ring) (fun r x y => by simp [dot]; ring)

variable {F}

/-- a sum of eight squares that vanishes has only zeros, since `F` embeds in the reals -/
theorem dot_self (φ : F →+* ℝ) {x : Pair F} (h : dot F x x = 0) : x = 0 := by
  have e := congrArg φ h
  unfold dot at e
  simp only [map_add, map_mul, map_zero] at e
  have z : ∀ {t : F}, φ t * φ t = 0 → t = 0 := fun {t} k => φ.injective ((mul_self_eq_zero.1 k).trans (map_zero φ).symm)
  have n : ∀ t : F, 0 ≤ φ t * φ t := fun t => mul_self_nonneg _
  have h1 := n x.1.re; have h2 := n x.1.imI; have h3 := n x.1.imJ; have h4 := n x.1.imK
  have h5 := n x.2.re; have h6 := n x.2.imI; have h7 := n x.2.imJ; have h8 := n x.2.imK
  refine Prod.ext (Quaternion.ext _ _ (z ?_) (z ?_) (z ?_) (z ?_)) (Quaternion.ext _ _ (z ?_) (z ?_) (z ?_) (z ?_)) <;> linarith

theorem dot_pos (φ : F →+* ℝ) (ψ : F →+* ℝ) {x : Pair F} (h : x ≠ 0) : 0 < ψ (dot F x x) := by
  refine lt_of_le_of_ne ?_ fun k => h (dot_self φ (ψ.injective ((map_zero ψ).trans k)).symm)
  unfold dot
  simp only [map_add, map_mul]
  have n : ∀ t : F, 0 ≤ ψ t * ψ t := fun t => mul_self_nonneg _
  have h1 := n x.1.re; have h2 := n x.1.imI; have h3 := n x.1.imJ; have h4 := n x.1.imK
  have h5 := n x.2.re; have h6 := n x.2.imI; have h7 := n x.2.imJ; have h8 := n x.2.imK
  linarith

/-- **the octonions with coordinates in `F`** -/
def alg (φ : F →+* ℝ) : CompAlg F (Pair F) where
  mul := mul F
  one := (1, 0)
  B := B F
  symm x y := by show dot F x y = dot F y x; unfold dot; ring
  one_mul x := Prod.ext (show 1 * x.1 - star x.2 * 0 = x.1 by rw [one_mul, mul_zero, sub_zero]) (show x.2 * 1 + 0 * star x.1 = x.2 by rw [mul_one, zero_mul, add_zero])
  mul_one x := Prod.ext (show x.1 * 1 - star 0 * x.2 = x.1 by rw [mul_one, star_zero, zero_mul, sub_zero]) (show 0 * x.1 + x.2 * star 1 = x.2 by rw [zero_mul, star_one, mul_one, zero_add])
  norm_mul x y := by
    show dot F (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1) (x.1 * y.1 - star y.2 * x.2, y.2 * x.1 + x.2 * star y.1) = dot F x x * dot F y y
    unfold dot
    simp
    ring
  aniso x h := dot_self φ h
  one_ne h := by
    have := congrArg (fun x : Pair F => x.1.re) h
    exact one_ne_zero (this : (1 : F) = 0)
  two h := by
    have := congrArg φ h
    rw [map_ofNat, map_zero] at this
    exact two_ne_zero this

/-- **`H₃(𝕆_F)`** -/
def data (φ : F →+* ℝ) : JData F (Pair F) where
  toCompAlg := alg φ
  g := fun _ => 1
  form v h := by
    have e := congrArg φ h
    rw [map_sum, map_zero] at e
    have n0 : ∀ i, 0 ≤ φ (1 * (alg φ).n (v i)) := fun i => by
      rw [one_mul]
      by_cases k : v i = 0
      · rw [k]; exact (by rw [(alg φ).n_zero, map_zero])
      · exact (dot_pos φ φ k).le
    have z := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => n0 i).1 e
    funext i
    have := z i (Finset.mem_univ i)
    rw [one_mul] at this
    exact dot_self φ (φ.injective (this.trans (map_zero φ).symm))

/-- every embedding of the field is admissible -/
theorem admissible (φ ψ : F →+* ℝ) : (data φ).Admissible ψ :=
  ⟨fun c hc => dot_pos φ ψ hc, .inl fun _ => by show 0 < ψ 1; rw [map_one]; exact one_pos⟩

theorem finrank : Module.finrank F (Pair F) = 8 := by
  rw [Module.finrank_prod, Quaternion.finrank_eq_four]

/-- **`Geometry.octonions_over_a_field`**: the lattice of idempotents of `H₃(𝕆_F)` is an orthocomplemented
    projective plane, its transition probabilities are the maps `φ(tr(x ∘ P))` for the embeddings `φ` of `F` in
    `ℝ`, and it is not the lattice of subspaces of a Hermitian space. -/
theorem transition_iff (φ : F →+* ℝ) (p : Point (JIdem (data φ)) → JIdem (data φ) → ℝ) :
    (JIdem.ortho (data φ)).IsTransition p ↔ ∃! ψ : F →+* ℝ, p = (data φ).pPhi ψ := by
  rw [JData.transition_iff]
  exact existsUnique_congr fun ψ => ⟨fun h => h.2, fun h => ⟨admissible φ ψ, h⟩⟩

theorem isPlane (φ : F →+* ℝ) : (JIdem.ortho (data φ)).IsPlane := JIdem.isPlane _

/-- the inclusion of the rational numbers -/
def rat : ℚ →+* ℝ := Rat.castHom ℝ

/-- **On the rational octonion plane `tr(x ∘ P)` is the only transition probability.** -/
theorem rational (p : Point (JIdem (data rat)) → JIdem (data rat) → ℝ) :
    (JIdem.ortho (data rat)).IsTransition p ↔ p = (data rat).pPhi rat := by
  rw [transition_iff]
  constructor
  · rintro ⟨ψ, h, -⟩; rw [h, Subsingleton.elim ψ rat]
  · intro h; exact ⟨rat, h, fun ψ _ => Subsingleton.elim _ _⟩

/-- it is an octonion plane, and not the lattice of subspaces of a Hermitian space -/
theorem rational_not_subspaces {D : Type*} {V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)
    (d3 : Module.finrank Dᵐᵒᵖ V = 3) : ¬ ∃ e : JIdem (data rat) ≃o Submodule Dᵐᵒᵖ V, ∀ P, e ((JIdem.ortho (data rat)).perp P) = H.ortho.perp (e P) :=
  (data rat).not_subspaces finrank ((rational _).2 rfl) H d3

end OctOver

end ChainLaw
