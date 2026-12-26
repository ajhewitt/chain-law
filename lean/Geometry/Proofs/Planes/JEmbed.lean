import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Positivity
import Geometry.Proofs.Planes.JLattice
import Geometry.Proofs.Planes.JScalars

/-!
# The octonion planes of Hermitian type inside `𝕆P²`

`Geometry.octonion_weight`: an embedding `φ` of the scalars in `ℝ` for which `φ ∘ n` is positive and the `φ(γᵢ)`
have the same sign gives an embedding of the lattice of idempotents of `H₃(C, Γ)` in that of `𝕆P²`, and
`φ(tr(x ∘ P))` is the restriction of the standard transition probability.  The proof is the same for a
composition algebra of any finite dimension.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

universe u v w

namespace ChainLaw

/-! ### Isomorphisms of ortholattices -/

section Iso

variable {L : Type u} [Lattice L] [BoundedOrder L] {L' : Type v} [Lattice L'] [BoundedOrder L'] {O : Ortho L} {O' : Ortho L'}

/-- an isomorphism of ortholattices is an embedding -/
theorem Ortho.Emb.of_iso (e : L ≃o L') (h : ∀ P, e (O.perp P) = O'.perp (e P)) : O.Emb O' e :=
  ⟨e.injective, e.map_sup, e.map_inf, h⟩

/-- being a plane passes to an isomorphic lattice -/
theorem Ortho.IsPlane.of_iso (e : L ≃o L') (h : O.IsPlane) : O'.IsPlane where
  rank P := by
    rcases h.rank (e.symm P) with k | k | k | k
    · exact Or.inl (by rw [← e.apply_symm_apply P, k, map_bot])
    · exact Or.inr (Or.inl ((e.symm.isAtom_iff P).1 k))
    · exact Or.inr (Or.inr (Or.inl ((e.symm.isCoatom_iff P).1 k)))
    · exact Or.inr (Or.inr (Or.inr (by rw [← e.apply_symm_apply P, k, map_top])))
  join x y hx hy xy := by
    have := h.join (e.symm x) (e.symm y) ((e.symm.isAtom_iff x).2 hx) ((e.symm.isAtom_iff y).2 hy) fun k => xy (e.symm.injective k)
    rw [← map_sup] at this
    exact (e.symm.isCoatom_iff _).1 this
  meet l m hl hm lm := by
    have := h.meet (e.symm l) (e.symm m) ((e.symm.isCoatom_iff l).2 hl) ((e.symm.isCoatom_iff m).2 hm) fun k => lm (e.symm.injective k)
    rw [← map_inf] at this
    exact (e.symm.isAtom_iff _).1 this
  quad := by
    obtain ⟨a, b, c, d, ha, hb, hc, hd, ab, h1, h2, h3, h4⟩ := h.quad
    refine ⟨e a, e b, e c, e d, (e.isAtom_iff a).2 ha, (e.isAtom_iff b).2 hb, (e.isAtom_iff c).2 hc, (e.isAtom_iff d).2 hd, e.injective.ne ab, ?_, ?_, ?_, ?_⟩
    all_goals rw [← map_sup, e.le_iff_le]; assumption

end Iso

variable {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C]

/-! ### The orthocomplementation of the idempotents -/

namespace JData

variable (J : JData F C)

/-- the plane and the lattice of idempotents -/
def idemIso : J.plane.Lat ≃o JIdem J := { J.idemEquiv with map_rel_iff' := fun {P R} => JIdem.equiv_le' P R }

theorem idemIso_apply (P : J.plane.Lat) : J.idemIso P = J.toIdem P := rfl

theorem toIdem_perp (P : J.plane.Lat) : J.toIdem (J.plane.lat.perp P) = (J.toIdem P).compl := by
  cases P with
  | bot => rfl
  | pt x => rfl
  | ln x =>
    refine JIdem.ext' ?_
    show J.mat x = J.id3 - (J.id3 - J.mat x)
    rw [sub_sub_cancel]
  | top =>
    refine JIdem.ext' ?_
    show 0 = J.id3 - (J.id3 - 0)
    rw [sub_sub_cancel]

end JData

namespace JIdem

variable {J : JData F C}

/-- **The orthocomplementation `P^⊥ = 1 - P`** -/
def ortho (J : JData F C) : Ortho (JIdem J) where
  perp P := P.compl
  anti {P Q} h := by
    obtain ⟨P, rfl⟩ := J.idemIso.surjective P
    obtain ⟨Q, rfl⟩ := J.idemIso.surjective Q
    rw [J.idemIso_apply, J.idemIso_apply, ← J.toIdem_perp, ← J.toIdem_perp]
    exact J.idemIso.monotone (J.plane.lat.anti (J.idemIso.le_iff_le.1 h))
  invol P := ext' (sub_sub_cancel _ _)
  disj P := by
    obtain ⟨P, rfl⟩ := J.idemIso.surjective P
    have : (J.idemIso P).compl = J.idemIso (J.plane.lat.perp P) := (J.toIdem_perp P).symm
    rw [this, ← map_inf, J.plane.lat.disj, map_bot]

theorem iso_perp (P : J.plane.Lat) : J.idemIso (J.plane.lat.perp P) = (ortho J).perp (J.idemIso P) := J.toIdem_perp P

/-- **It is an orthocomplemented projective plane.** -/
theorem isPlane (J : JData F C) : (ortho J).IsPlane := Ortho.IsPlane.of_iso J.idemIso J.plane.isPlane

theorem isAtom_iff (P : JIdem J) : IsAtom P ↔ ∃ x, P = ofPt J x := by
  rw [← J.idemIso.symm.isAtom_iff, J.plane.isAtom_iff]
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, by rw [← J.idemIso.apply_symm_apply P, hx]; rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨x, J.idemIso.symm_apply_apply (.pt x)⟩

/-- **Its points are the idempotents of trace one.** -/
theorem isAtom_iff_tr (P : JIdem J) : IsAtom P ↔ J.tr P.x = 1 := by
  rw [isAtom_iff]
  constructor
  · rintro ⟨x, rfl⟩; exact J.mat_tr x
  · intro h; obtain ⟨y, hy⟩ := P.of_tr_one h; exact ⟨y, ext' hy⟩

/-- **Its lines are the idempotents of trace two.** -/
theorem isCoatom_iff_tr (P : JIdem J) : IsCoatom P ↔ J.tr P.x = 2 := by
  have h1 : IsCoatom P ↔ IsAtom P.compl := by
    constructor
    · intro h; exact (ortho J).perp_coatom h
    · intro h
      have := (ortho J).perp_atom h
      rwa [show (ortho J).perp P.compl = P from (ortho J).invol P] at this
  rw [h1, isAtom_iff_tr]
  show J.tr (J.id3 - P.x) = 1 ↔ _
  rw [J.tr_sub, J.tr_id]
  constructor <;> intro h <;> linear_combination -h

/-- a point of the lattice and its coordinates -/
def ptEquiv (J : JData F C) : JPt C ≃ Point (JIdem J) :=
  Equiv.ofBijective (fun x => ⟨ofPt J x, (isAtom_iff _).2 ⟨x, rfl⟩⟩) ⟨fun x y h => J.mat_inj (congrArg (fun P : Point (JIdem J) => P.1.x) h), fun P => by
    obtain ⟨x, hx⟩ := (isAtom_iff P.1).1 P.2
    exact ⟨x, Subtype.ext hx.symm⟩⟩

end JIdem

/-! ### Admissible embeddings -/

namespace JData

variable (J : JData F C)

/-- **An admissible embedding of the scalars**: `φ(n(c)) > 0` for `c ≠ 0`, and the `φ(γᵢ)` have the same sign -/
def Admissible (φ : F →+* ℝ) : Prop := J.toCompAlg.Positive φ ∧ ((∀ i, 0 < φ (J.g i)) ∨ ∀ i, φ (J.g i) < 0)

/-- **`φ(tr(x ∘ P))`** -/
def pPhi (φ : F →+* ℝ) (x : Point (JIdem J)) (P : JIdem J) : ℝ := φ (J.tr (J.jordan x.1.x P.x))

/-- the points of `L_J` go to points of `𝕆P²`, and the transition probability is that of `𝕆P²` -/
theorem exists_points [Module.Finite F C] {φ : F →+* ℝ} (h : J.Admissible φ) :
    ∃ f : JPt C → OP2, ∀ x y, (f x).p (f y) = φ (J.tr (J.jordan (J.mat x) (J.mat y))) := by
  obtain ⟨j, j1, j2, j3, j4, j5⟩ := exists_oct J.toCompAlg φ h.1
  have jn : ∀ c, ‖j c‖ ^ 2 = φ (J.n c) := fun c => by rw [← real_inner_self_eq_norm_sq, j5]; rfl
  have jc : ∀ c, Oct.num.conj (j c) = j (J.conj c) := by
    intro c
    unfold LengthMul.conj CompAlg.conj
    rw [← j4, j5, sub_eq_add_neg, sub_eq_add_neg, j1, j2, map_mul, map_ofNat, ← neg_one_smul F c, j2, map_neg, map_one, neg_one_smul]
  have np : ∀ c, 0 ≤ φ (J.n c) := fun c => by rw [← jn]; positivity
  -- the sign
  obtain ⟨σ, hσ, hg⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ ∀ i, 0 < σ * φ (J.g i) := by
    rcases h.2 with h | h
    · exact ⟨1, by norm_num, fun i => by rw [one_mul]; exact h i⟩
    · exact ⟨-1, by norm_num, fun i => by have := h i; linarith⟩
  have qp : ∀ x, 0 < σ * φ (J.q x) := by
    intro x
    have e : σ * φ (J.q x) = σ * φ (J.g 0) * φ (r x) ^ 2 + σ * φ (J.g 1) * φ (J.n (J.a x)) + σ * φ (J.g 2) * φ (J.n (J.b x)) := by
      unfold q q0; rw [map_add, map_add, map_mul, map_mul, map_mul, map_pow]; ring
    have p : 0 ≤ σ * φ (J.q x) := by
      rw [e]
      have h0 := (hg 0).le; have h1 := (hg 1).le; have h2 := (hg 2).le
      have n1 := np (J.a x); have n2 := np (J.b x)
      positivity
    refine lt_of_le_of_ne p fun k => ?_
    rcases mul_eq_zero.1 k.symm with k | k
    · rw [k] at hσ; norm_num at hσ
    · exact J.q_ne x ((map_eq_zero φ).1 k)
  let s : Fin 3 → ℝ := fun i => √(σ * φ (J.g i))
  have ss : ∀ i, s i ^ 2 = σ * φ (J.g i) := fun i => Real.sq_sqrt (hg i).le
  let N : JPt C → ℝ := fun x => √(σ * φ (J.q x))
  have NN : ∀ x, N x ^ 2 = σ * φ (J.q x) := fun x => Real.sq_sqrt (qp x).le
  have N0 : ∀ x, N x ≠ 0 := fun x => (Real.sqrt_pos.2 (qp x)).ne'
  -- the vector of a point
  let t : JPt C → ℝ := fun x => s 0 * φ (r x) / N x
  let al : JPt C → Oct := fun x => (s 1 / N x) • j (J.a x)
  let be : JPt C → Oct := fun x => (s 2 / N x) • j (J.b x)
  have nal : ∀ x, ‖al x‖ ^ 2 = (s 1 / N x) ^ 2 * φ (J.n (J.a x)) := fun x => by
    show ‖(s 1 / N x) • j (J.a x)‖ ^ 2 = _; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, jn]
  have nbe : ∀ x, ‖be x‖ ^ 2 = (s 2 / N x) ^ 2 * φ (J.n (J.b x)) := fun x => by
    show ‖(s 2 / N x) • j (J.b x)‖ ^ 2 = _; rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, jn]
  have one : ∀ x, t x ^ 2 + ‖al x‖ ^ 2 + ‖be x‖ ^ 2 = 1 := by
    intro x
    rw [nal, nbe]
    have e : N x ^ 2 = s 0 ^ 2 * φ (r x) ^ 2 + s 1 ^ 2 * φ (J.n (J.a x)) + s 2 ^ 2 * φ (J.n (J.b x)) := by
      rw [NN, ss, ss, ss]
      unfold q q0; rw [map_add, map_add, map_mul, map_mul, map_mul, map_pow]; ring
    show (s 0 * φ (r x) / N x) ^ 2 + (s 1 / N x) ^ 2 * _ + (s 2 / N x) ^ 2 * _ = 1
    have := N0 x
    have e2 : (s 0 * φ (r x) / N x) ^ 2 + (s 1 / N x) ^ 2 * φ (J.n (J.a x)) + (s 2 / N x) ^ 2 * φ (J.n (J.b x)) =
      (s 0 ^ 2 * φ (r x) ^ 2 + s 1 ^ 2 * φ (J.n (J.a x)) + s 2 ^ 2 * φ (J.n (J.b x))) / N x ^ 2 := by field_simp
    rw [e2, ← e, div_self (pow_ne_zero 2 this)]
  refine ⟨fun x => OP2.ray (t x) (al x) (be x) (one x), fun x y => ?_⟩
  rw [OP2.ray_p, J.tr_mat, map_div₀, map_mul]
  have i1 : ⟪al x, al y⟫_ℝ = s 1 ^ 2 / (N x * N y) * φ (J.B (J.a x) (J.a y)) := by
    show ⟪(s 1 / N x) • j (J.a x), (s 1 / N y) • j (J.a y)⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right, j5]; ring
  have i2 : ⟪be x, be y⟫_ℝ = s 2 ^ 2 / (N x * N y) * φ (J.B (J.b x) (J.b y)) := by
    show ⟪(s 2 / N x) • j (J.b x), (s 2 / N y) • j (J.b y)⟫_ℝ = _
    rw [real_inner_smul_left, real_inner_smul_right, j5]; ring
  have m : ∀ x, Oct.num.mul (al x) (Oct.num.conj (be x)) = (s 1 * s 2 / N x ^ 2) • j (J.mul (J.a x) (J.conj (J.b x))) := by
    intro x
    show Oct.num.mul ((s 1 / N x) • j (J.a x)) (Oct.num.conj ((s 2 / N x) • j (J.b x))) = _
    rw [Oct.num.conj_smul, jc, map_smul, map_smul, LinearMap.smul_apply, ← j3, smul_smul]
    congr 1; ring
  have i3 : ⟪Oct.num.mul (al x) (Oct.num.conj (be x)), Oct.num.mul (al y) (Oct.num.conj (be y))⟫_ℝ =
      s 1 ^ 2 * s 2 ^ 2 / (N x ^ 2 * N y ^ 2) * φ (J.B (J.mul (J.a x) (J.conj (J.b x))) (J.mul (J.a y) (J.conj (J.b y)))) := by
    rw [m, m, real_inner_smul_left, real_inner_smul_right, j5]; ring
  rw [i1, i2, i3, nal, nbe, nal, nbe]
  have qq : φ (J.q x) * φ (J.q y) = N x ^ 2 * N y ^ 2 := by
    rw [NN, NN]; linear_combination (-(φ (J.q x) * φ (J.q y))) * hσ
  rw [qq]
  have hx := N0 x; have hy := N0 y
  have e : φ (J.E x y) = (s 0 ^ 2 * φ (r x) * φ (r y)) ^ 2 + s 1 ^ 2 * s 1 ^ 2 * (φ (J.n (J.a x)) * φ (J.n (J.a y))) +
      s 2 ^ 2 * s 2 ^ 2 * (φ (J.n (J.b x)) * φ (J.n (J.b y))) + 2 * (s 0 ^ 2 * s 1 ^ 2 * (φ (r x) * φ (r y)) * φ (J.B (J.a x) (J.a y))) +
      2 * (s 0 ^ 2 * s 2 ^ 2 * (φ (r x) * φ (r y)) * φ (J.B (J.b x) (J.b y))) +
      2 * (s 1 ^ 2 * s 2 ^ 2 * φ (J.B (J.mul (J.a x) (J.conj (J.b x))) (J.mul (J.a y) (J.conj (J.b y))))) := by
    rw [ss, ss, ss]
    unfold E E0
    simp only [map_add, map_mul, map_pow, map_ofNat]
    linear_combination (-((φ (J.g 0) * φ (r x) * φ (r y)) ^ 2 + φ (J.g 1) ^ 2 * (φ (J.n (J.a x)) * φ (J.n (J.a y))) +
      φ (J.g 2) ^ 2 * (φ (J.n (J.b x)) * φ (J.n (J.b y))) + 2 * (φ (J.g 0) * φ (J.g 1) * (φ (r x) * φ (r y)) * φ (J.B (J.a x) (J.a y))) +
      2 * (φ (J.g 0) * φ (J.g 2) * (φ (r x) * φ (r y)) * φ (J.B (J.b x) (J.b y))) +
      2 * (φ (J.g 1) * φ (J.g 2) * φ (J.B (J.mul (J.a x) (J.conj (J.b x))) (J.mul (J.a y) (J.conj (J.b y))))))) * hσ
  rw [e]
  show (s 0 * φ (r x) / N x) ^ 2 * (s 0 * φ (r y) / N y) ^ 2 + 2 * (s 0 * φ (r x) / N x * (s 0 * φ (r y) / N y)) * _ + _ = _
  field_simp
  ring

end JData

end ChainLaw
