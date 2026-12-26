import Geometry.Proofs.Spaces.ScalarExamples
import Shared.Plane.HermPlane
import Shared.Space.RootTwo

/-!
# Scalars that carry several transition probabilities

`Geometry.two_embeddings`: exactly two on `ℚ(√2)³` with the standard form, exchanged by an automorphism of the
lattice, exactly one for another form, and exactly one on `ℝⁿ`, `ℂⁿ` and `ℍⁿ`.
-/

set_option autoImplicit false

open scoped RightActions Quaternion

namespace ChainLaw

namespace Herm

/-- `v₁² + v₂² + v₃²` on `ℚ(√2)³` -/
noncomputable def R2 : Herm Q2 (Fin 3 → Q2) := threeSquares Q2.sp

abbrev M3 := Submodule Q2ᵐᵒᵖ (Fin 3 → Q2)

/-- **the transition probability of the embedding with `√2 > 0`** -/
noncomputable def pPlus (x : Point M3) (P : M3) : ℝ := Q2.sp (R2.ratio x P)
/-- **the transition probability of the embedding with `√2 < 0`** -/
noncomputable def pMinus (x : Point M3) (P : M3) : ℝ := Q2.sm (R2.ratio x P)

theorem pPlus_transition : R2.ortho.IsTransition pPlus := ratio_transition Q2.sp fun _ hv => threeSquares_pos Q2.sp hv
theorem pMinus_transition : R2.ortho.IsTransition pMinus := ratio_transition Q2.sm fun _ hv => threeSquares_pos Q2.sm hv

theorem w1_ne : (![1, 0, 0] : Fin 3 → Q2) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
theorem wv_ne : (![1, 1 + Q2.w, 0] : Fin 3 → Q2) ≠ 0 := fun k => one_ne_zero (congrFun k 0)

theorem one_add_w : (1 + Q2.w : Q2) = Q2.mk 1 1 := by
  rw [← Q2.mk_one]; unfold Q2.w; rw [Q2.mk_add, Q2.ext_iff]; norm_num

/-- **the values** `1/(4 + 2√2)` and `1/(4 - 2√2)` for `v = (1, 1 + √2, 0)` and `P = ⟨e₁⟩` -/
theorem two_values : pPlus (line Q2 _ wv_ne) (line Q2 _ w1_ne).1 = 1 / (4 + 2 * √2) ∧
    pMinus (line Q2 _ wv_ne) (line Q2 _ w1_ne).1 = 1 / (4 - 2 * √2) := by
  have q : R2.ratio (line Q2 _ wv_ne) (line Q2 _ w1_ne).1 = (Q2.mk 4 2)⁻¹ := by
    unfold R2
    rw [ratio_line, threeSquares_form, threeSquares_q, threeSquares_q]
    simp only [Matrix.cons_val, mul_zero, zero_mul, add_zero, mul_one, one_pow]
    rw [one_div, one_add_w, Q2.mk_mul]
    congr 1
    rw [← Q2.mk_one, Q2.mk_add, Q2.ext_iff]; norm_num
  constructor
  · unfold pPlus; rw [q, map_inv₀, Q2.sp_mk, one_div]; push_cast; ring_nf
  · unfold pMinus; rw [q, map_inv₀, Q2.sm_mk, one_div]; push_cast; ring_nf

theorem plus_ne_minus : pPlus ≠ pMinus := by
  intro h
  have h1 := two_values.1
  rw [h, two_values.2, one_div, one_div] at h1
  have := inv_injective h1
  have := Q2.root_lt.1
  linarith

/-- a homomorphism of `ℚ(√2)` into `ℝ` is one of the two embeddings -/
theorem Q2_hom (φ : Q2 →+* ℝ) : φ = Q2.sp ∨ φ = Q2.sm := by
  rcases Q2.hom_eq φ with h | h
  · exact Or.inl (RingHom.ext h)
  · exact Or.inr (RingHom.ext h)

/-- **There are exactly two transition probabilities on `ℚ(√2)³` with the standard form.** -/
theorem exactly_two (p : Point M3 → M3 → ℝ) : R2.ortho.IsTransition p ↔ p = pPlus ∨ p = pMinus := by
  constructor
  · intro hp
    obtain ⟨φ, -, h⟩ := transition_ratio (by rw [diag_dim]) hp
    rcases Q2_hom φ with rfl | rfl
    · exact Or.inl (funext fun x => funext fun P => h x P)
    · exact Or.inr (funext fun x => funext fun P => h x P)
  · rintro (rfl | rfl)
    · exact pPlus_transition
    · exact pMinus_transition

/-! ### The automorphism that exchanges the two -/

/-- `a + b√2 ↦ a - b√2` -/
noncomputable def conj2 (z : Q2) : Q2 := Q2.mk z.re (-z.im)

theorem conj2_mk (a b : ℚ) : conj2 (Q2.mk a b) = Q2.mk a (-b) := rfl
theorem conj2_conj2 (z : Q2) : conj2 (conj2 z) = z := by
  obtain ⟨a, b, rfl⟩ := Q2.exists_mk z; rw [conj2_mk, conj2_mk, neg_neg]
theorem conj2_add (z w : Q2) : conj2 (z + w) = conj2 z + conj2 w := by
  obtain ⟨a, b, rfl⟩ := Q2.exists_mk z; obtain ⟨c, d, rfl⟩ := Q2.exists_mk w
  rw [Q2.mk_add, conj2_mk, conj2_mk, conj2_mk, Q2.mk_add, Q2.ext_iff]; exact ⟨rfl, by ring⟩
theorem conj2_mul (z w : Q2) : conj2 (z * w) = conj2 z * conj2 w := by
  obtain ⟨a, b, rfl⟩ := Q2.exists_mk z; obtain ⟨c, d, rfl⟩ := Q2.exists_mk w
  rw [Q2.mk_mul, conj2_mk, conj2_mk, conj2_mk, Q2.mk_mul, Q2.ext_iff]; exact ⟨by ring, by ring⟩
theorem conj2_zero : conj2 0 = 0 := by rw [← Q2.mk_zero, conj2_mk, neg_zero]
theorem conj2_inv (z : Q2) : conj2 z⁻¹ = (conj2 z)⁻¹ := by
  by_cases h : z = 0
  · rw [h, inv_zero, conj2_zero, inv_zero]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← conj2_mul, inv_mul_cancel₀ h, ← Q2.mk_one, conj2_mk, neg_zero]
theorem sp_conj2 (z : Q2) : Q2.sp (conj2 z) = Q2.sm z := by
  obtain ⟨a, b, rfl⟩ := Q2.exists_mk z; rw [conj2_mk, Q2.sp_mk, Q2.sm_mk]; push_cast; ring

/-- conjugation of the coordinates -/
noncomputable def cj (v : Fin 3 → Q2) : Fin 3 → Q2 := fun i => conj2 (v i)

theorem cj_cj (v : Fin 3 → Q2) : cj (cj v) = v := funext fun _ => conj2_conj2 _
theorem cj_add (u v : Fin 3 → Q2) : cj (u + v) = cj u + cj v := funext fun _ => conj2_add _ _
theorem cj_smul (v : Fin 3 → Q2) (a : Q2) : cj (v <• a) = cj v <• conj2 a := funext fun _ => conj2_mul _ _
theorem cj_zero : cj 0 = 0 := funext fun _ => conj2_zero
theorem cj_ne {v : Fin 3 → Q2} (h : v ≠ 0) : cj v ≠ 0 := fun k => h (by rw [← cj_cj v, k, cj_zero])
theorem cj_form (u v : Fin 3 → Q2) : R2.form (cj u) (cj v) = conj2 (R2.form u v) := by
  unfold R2; rw [threeSquares_form, threeSquares_form, conj2_add, conj2_add, conj2_mul, conj2_mul, conj2_mul]; rfl

/-- the image of a subspace -/
noncomputable def cjS (P : M3) : M3 where
  carrier := {v | cj v ∈ P}
  add_mem' {u v} hu hv := by show cj (u + v) ∈ P; rw [cj_add]; exact P.add_mem hu hv
  zero_mem' := by show cj 0 ∈ P; rw [cj_zero]; exact P.zero_mem
  smul_mem' a v hv := by
    show cj (a • v) ∈ P
    have := cj_smul v a.unop
    rw [MulOpposite.op_unop] at this
    rw [this]; exact P.smul_mem _ hv

theorem mem_cjS {P : M3} {v : Fin 3 → Q2} : v ∈ cjS P ↔ cj v ∈ P := Iff.rfl

/-- **conjugation as an automorphism of the lattice** -/
noncomputable def cjIso : M3 ≃o M3 where
  toFun := cjS
  invFun := cjS
  left_inv P := by ext v; rw [mem_cjS, mem_cjS, cj_cj]
  right_inv P := by ext v; rw [mem_cjS, mem_cjS, cj_cj]
  map_rel_iff' {P Q} := by
    constructor
    · intro h v hv
      have this : cj (cj v) ∈ Q := h (show cj (cj v) ∈ P by rw [cj_cj]; exact hv)
      rwa [cj_cj] at this
    · intro h v hv; exact h hv

/-- it commutes with `⊥` -/
theorem cjIso_perp (P : M3) : cjIso (R2.ortho.perp P) = R2.ortho.perp (cjIso P) := by
  ext v
  show cj v ∈ R2.perp P ↔ v ∈ R2.perp (cjS P)
  rw [R2.mem_perp, R2.mem_perp]
  constructor
  · intro h u hu
    have := h (cj u) hu
    rw [cj_form] at this
    rw [← conj2_conj2 (R2.form u v), this, conj2_zero]
  · intro h u hu
    have := h (cj u) (by show cj (cj u) ∈ P; rw [cj_cj]; exact hu)
    rw [← cj_cj u, cj_form, this, conj2_zero]

/-- the image of a point -/
noncomputable def cjPt (x : Point M3) : Point M3 := ⟨cjIso x.1, (cjIso.isAtom_iff _).2 x.2⟩

/-- **The automorphism exchanges the two transition probabilities.** -/
theorem exchange (x : Point M3) (P : M3) : pPlus (cjPt x) (cjIso P) = pMinus x P := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu⟩ := exists_isProj (H := R2) P v
  have e : cjPt (line Q2 v hv) = line Q2 (cj v) (cj_ne hv) := by
    refine Subtype.ext ?_
    ext z
    show cj z ∈ Submodule.span Q2ᵐᵒᵖ {v} ↔ z ∈ Submodule.span Q2ᵐᵒᵖ {cj v}
    rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨MulOpposite.op (conj2 a.unop), ?_⟩
      have := cj_smul v a.unop
      rw [MulOpposite.op_unop] at this
      rw [← this, ha, cj_cj]
    · rintro ⟨a, ha⟩
      refine ⟨MulOpposite.op (conj2 a.unop), ?_⟩
      have := cj_smul (cj v) a.unop
      rw [MulOpposite.op_unop, cj_cj, ha] at this
      exact this.symm
  have hu' : R2.IsProj (cjIso P) (cj v) (cj u) := by
    refine ⟨?_, fun w hw => ?_⟩
    · show cj (cj u) ∈ P; rw [cj_cj]; exact hu.1
    · have h := hu.2 (cj w) hw
      have s : cj v - cj u = cj (v - u) := by
        have := cj_add (v - u) u; rw [sub_add_cancel] at this; rw [this, add_sub_cancel_right]
      rw [s, ← cj_cj w, cj_form, h, conj2_zero]
  unfold pPlus pMinus
  rw [e, ratio_val (cj_ne hv) hu', ratio_val hv hu]
  have q : ∀ v, R2.q (cj v) = conj2 (R2.q v) := fun v => cj_form v v
  rw [q, q, div_eq_mul_inv, ← conj2_inv, ← conj2_mul, sp_conj2, div_eq_mul_inv]

/-! ### Another form over the same field, and the complete scalars -/

/-- `v₁² + √2 v₂² + v₃²` on `ℚ(√2)³` -/
noncomputable def R2' : Herm Q2 (Fin 3 → Q2) := diag ![1, Q2.w, 1] fun v h => by
  rw [Fin.sum_univ_three] at h
  simp only [Matrix.cons_val, one_mul] at h
  have h := congrArg Q2.sp h
  have w0 : 0 < Q2.sp Q2.w := by unfold Q2.w; rw [Q2.sp_mk]; have := Q2.root_lt.1; push_cast; linarith
  rw [map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_zero] at h
  have h0 := mul_self_nonneg (Q2.sp (v 0)); have h1 := mul_nonneg w0.le (mul_self_nonneg (Q2.sp (v 1)))
  have h2 := mul_self_nonneg (Q2.sp (v 2))
  have k1 : Q2.sp (v 1) * Q2.sp (v 1) = 0 := by
    rcases mul_eq_zero.1 (show Q2.sp Q2.w * (Q2.sp (v 1) * Q2.sp (v 1)) = 0 by linarith) with k | k
    · exact absurd k w0.ne'
    · exact k
  have k0 : Q2.sp (v 0) * Q2.sp (v 0) = 0 := by linarith
  have k2 : Q2.sp (v 2) * Q2.sp (v 2) = 0 := by linarith
  funext i; fin_cases i
  · exact (map_eq_zero Q2.sp).1 (mul_self_eq_zero.1 k0)
  · exact (map_eq_zero Q2.sp).1 (mul_self_eq_zero.1 k1)
  · exact (map_eq_zero Q2.sp).1 (mul_self_eq_zero.1 k2)

/-- **For this form there is exactly one.** -/
theorem exactly_one : ∃! p, R2'.ortho.IsTransition p := by
  have q : ∀ v : Fin 3 → Q2, R2'.q v = v 0 * v 0 + Q2.w * (v 1 * v 1) + v 2 * v 2 := fun v => by
    show ∑ i, (![1, Q2.w, 1] : Fin 3 → Q2) i * (v i * v i) = _; rw [Fin.sum_univ_three]; simp
  have w0 : 0 < Q2.sp Q2.w := by unfold Q2.w; rw [Q2.sp_mk]; have := Q2.root_lt.1; push_cast; linarith
  refine ⟨fun x P => Q2.sp (R2'.ratio x P), ratio_transition Q2.sp fun v hv => ?_, fun p hp => ?_⟩
  · refine lt_of_le_of_ne ?_ fun k => R2'.q_ne hv ((map_eq_zero Q2.sp).1 k.symm)
    rw [q, map_add, map_add, map_mul, map_mul, map_mul, map_mul]
    have h0 := mul_self_nonneg (Q2.sp (v 0)); have h1 := mul_nonneg w0.le (mul_self_nonneg (Q2.sp (v 1)))
    have h2 := mul_self_nonneg (Q2.sp (v 2))
    linarith
  · obtain ⟨φ, pos, h⟩ := transition_ratio (by rw [diag_dim]) hp
    rcases Q2_hom φ with rfl | rfl
    · exact funext fun x => funext fun P => h x P
    · exfalso
      have n0 : (Pi.single 0 1 : Fin 3 → Q2) ≠ 0 := fun k => by
        have := congrFun k 0; rw [Pi.single_eq_same] at this; exact one_ne_zero this
      have n1 : (Pi.single 1 1 : Fin 3 → Q2) ≠ 0 := fun k => by
        have := congrFun k 1; rw [Pi.single_eq_same] at this; exact one_ne_zero this
      have h := pos _ _ n1 n0
      have q0 : R2'.q (Pi.single 0 1) = 1 := diag_q_single (F := Q2) 0
      have q1 : R2'.q (Pi.single 1 1) = Q2.w := diag_q_single (F := Q2) 1
      rw [q0, q1, inv_one, one_mul] at h
      unfold Q2.w at h; rw [Q2.sm_mk] at h
      have := Q2.root_lt.1
      push_cast at h; linarith

section complete

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]

/-- a homomorphism that makes the standard form positive keeps the absolute value -/
theorem hom_norm {K' : Type*} [NormedDivisionRing K'] [NormedAlgebra ℝ K'] [StarRing K'] [Scalars K'] {ι : Type*} [Fintype ι] [Nonempty ι]
    {φ : K →+* K'} (pos : (std K ι).Positive φ) (a : K) : ‖φ a‖ = ‖a‖ := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  have e0 : (Pi.single i 1 : ι → K) ≠ 0 := fun k => by have := congrFun k i; rw [Pi.single_eq_same] at this; exact one_ne_zero this
  have qe : (std K ι).q (Pi.single i 1) = 1 := by
    show ∑ j, star ((Pi.single i 1 : ι → K) j) * (Pi.single i 1 : ι → K) j = 1
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, star_one, mul_one]
    · intro j _ ji; rw [Pi.single_eq_of_ne ji, mul_zero]
    · intro k; exact absurd (Finset.mem_univ i) k
  have st : ∀ a, φ (star a) = star (φ a) := fun a => by
    have := pos.star_eq e0 a
    rwa [qe, inv_one, one_mul, mul_one] at this
  -- the real numbers go to real numbers, by the only homomorphism of `ℝ`
  have re : ∀ r : ℝ, ∃ s : ℝ, φ (algebraMap ℝ K r) = algebraMap ℝ K' s := fun r =>
    Scalars.exists_real (by rw [← st, Scalars.star_real])
  choose f hf using re
  have inj : ∀ {a b : ℝ}, algebraMap ℝ K' a = algebraMap ℝ K' b → a = b := fun h => (algebraMap ℝ K').injective h
  let ψ : ℝ →+* ℝ :=
    { toFun := f
      map_one' := inj (by rw [← hf, map_one, map_one, map_one])
      map_mul' := fun a b => inj (by rw [← hf, map_mul, map_mul, map_mul, ← hf, ← hf])
      map_zero' := inj (by rw [← hf, map_zero, map_zero, map_zero])
      map_add' := fun a b => inj (by rw [← hf, map_add, map_add, map_add, ← hf, ← hf]) }
  have id : ∀ r, f r = r := fun r => congrArg (fun g : ℝ →+* ℝ => g r) (Subsingleton.elim ψ (RingHom.id ℝ))
  have h1 : algebraMap ℝ K' (‖φ a‖ ^ 2) = algebraMap ℝ K' (‖a‖ ^ 2) := by
    rw [← Scalars.star_mul_self', ← st, ← map_mul, Scalars.star_mul_self', hf, id]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (inj h1)

/-- **On `Kⁿ` with the standard form, `n ≥ 3`, the Born weight is the only transition probability.** -/
theorem standard_only {ι : Type*} [Fintype ι] [Nonempty ι] (dim : 3 ≤ Fintype.card ι) {p : Point (Submodule Kᵐᵒᵖ (ι → K)) → Submodule Kᵐᵒᵖ (ι → K) → ℝ}
    (hp : (std K ι).ortho.IsTransition p) : p = stdProb K ι := by
  have d : 3 ≤ Module.finrank Kᵐᵒᵖ (ι → K) := by rw [finrank_std]; exact dim
  have s : (std K ι).Born (RingHom.id K) (stdProb K ι) := (std_positive (K := K) ι).exists_transition.choose_spec.1
  obtain ⟨-, ⟨φ, h⟩ | ⟨φ, h⟩ | ⟨φ, h⟩⟩ := main d hp
  · exact (Positive.same_iff d h.pos (std_positive ι) h.born s).2 fun a => hom_norm h.pos a
  · exact (Positive.same_iff d h.pos (std_positive ι) h.born s).2 fun a => hom_norm h.pos a
  · exact (Positive.same_iff d h.pos (std_positive ι) h.born s).2 fun a => hom_norm h.pos a

end complete

end Herm

end ChainLaw
