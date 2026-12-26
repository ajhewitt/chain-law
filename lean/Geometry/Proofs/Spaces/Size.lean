import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.Normed.Module.Completion
import Shared.Table.Hurwitz

/-!
# A division ring with a size that obeys the parallelogram law

The arithmetic at the end of the proof of `Geometry.spaces`.  A size on a division ring that is multiplicative
and obeys the parallelogram law is the square of the absolute value of a dense embedding in `ℝ`, `ℂ` or `ℍ`.
The theorems of Ostrowski and Frobenius are not needed.  The completion is a real inner product space in which
lengths multiply, and Hurwitz's theorem, which the library proves, does it at once.
-/

set_option autoImplicit false

open scoped Quaternion InnerProductSpace

namespace ChainLaw

variable {D : Type*} [DivisionRing D]

/-- **A size**: positive except at zero, multiplicative, and with the parallelogram law -/
structure IsSize (c : D → ℝ) : Prop where
  zero : c 0 = 0
  pos : ∀ a, a ≠ 0 → 0 < c a
  mul : ∀ a b, c (a * b) = c a * c b
  par : ∀ a b, c (a + b) + c (a - b) = 2 * c a + 2 * c b

namespace IsSize

variable {c : D → ℝ} (h : IsSize c)

include h

theorem nonneg (a : D) : 0 ≤ c a := by
  by_cases ha : a = 0
  · rw [ha, h.zero]
  · exact (h.pos a ha).le

theorem one : c 1 = 1 := by
  have := h.mul 1 1
  rw [mul_one] at this
  exact (mul_eq_left₀ (h.pos 1 one_ne_zero).ne').1 this.symm

theorem neg (a : D) : c (-a) = c a := by
  have := h.par 0 a
  rw [zero_add, zero_sub, h.zero] at this
  linarith

/-- the polar form is additive -/
theorem polar_add (x y z : D) :
    c (x + (y + z)) - c x - c (y + z) = (c (x + y) - c x - c y) + (c (x + z) - c x - c z) := by
  have h1 := h.par (x + y) z
  have h2 := h.par (x + z) y
  have h3 := h.par x (y - z)
  have h4 := h.par y z
  have e1 : x + z + y = x + y + z := by abel
  have e2 : x + (y - z) = x + y - z := by abel
  have e3 : x - (y - z) = x + z - y := by abel
  rw [e1] at h2
  rw [e2, e3] at h3
  rw [← add_assoc]
  linarith

theorem polar_nsmul (x y : D) (n : ℕ) :
    c (x + n • y) - c x - c (n • y) = n * (c (x + y) - c x - c y) := by
  induction n with
  | zero => rw [zero_smul, add_zero, h.zero]; push_cast; ring
  | succ n ih => rw [succ_nsmul, h.polar_add, ih]; push_cast; ring

theorem nsmul (y : D) (n : ℕ) : c (n • y) = n ^ 2 * c y := by
  induction n with
  | zero => rw [zero_smul, h.zero]; push_cast; ring
  | succ n ih =>
    have h1 := h.polar_nsmul y y n
    have h2 := h.par y y
    rw [sub_self, h.zero] at h2
    rw [succ_nsmul, add_comm]
    have h3 : c (y + y) - c y - c y = 2 * c y := by linarith
    rw [ih, h3] at h1
    push_cast
    linear_combination h1

/-- the inequality of Cauchy and Schwarz for the polar form -/
theorem polar_sq (x y : D) : (c (x + y) - c x - c y) ^ 2 ≤ 4 * c x * c y := by
  set B := c (x + y) - c x - c y with hB
  -- the quadratic polynomial is positive at positive rational numbers, for both signs
  have nat : ∀ (z : D) (m n : ℕ), 0 ≤ m ^ 2 * c x + m * n * (c (x + z) - c x - c z) + n ^ 2 * c z := by
    intro z m n
    have h1 := h.polar_nsmul (m • x) z n
    have h2 := h.polar_nsmul z x m
    have h3 := h.nonneg (m • x + n • z)
    rw [add_comm z (m • x), add_comm z x] at h2
    have h4 := h.nsmul x m
    have h5 := h.nsmul z n
    have : c (m • x + z) - c (m • x) - c z = m * (c (x + z) - c x - c z) := by linarith
    rw [this] at h1
    rw [h4, h5] at h1
    linarith
  have hneg : c (x + -y) - c x - c (-y) = -B := by
    have := h.par x y
    rw [← sub_eq_add_neg, h.neg, hB]; linarith
  have rat : ∀ q : ℚ, 0 ≤ c y * ((q : ℝ) * q) + B * q + c x := by
    intro q
    have dn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    rcases le_total 0 q with hq | hq
    · have k := nat y q.den q.num.toNat
      have e : ((q.num.toNat : ℕ) : ℝ) = q * q.den := by
        have h1 : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
        have h2 : ((q.num.toNat : ℕ) : ℝ) = ((q.num : ℤ) : ℝ) := by exact_mod_cast h1
        rw [h2]
        have := Rat.mul_den_eq_num q
        exact_mod_cast this.symm
      rw [e] at k
      have : 0 ≤ (q.den : ℝ) ^ 2 * (c y * ((q : ℝ) * q) + B * q + c x) := by
        have e2 : (q.den : ℝ) ^ 2 * (c y * ((q : ℝ) * q) + B * q + c x) =
          (q.den : ℝ) ^ 2 * c x + q.den * (q * q.den) * B + (q * q.den) ^ 2 * c y := by ring
        rw [e2]; exact k
      exact nonneg_of_mul_nonneg_right this (by positivity)
    · have k := nat (-y) q.den (-q).num.toNat
      rw [hneg, h.neg] at k
      have e : (((-q).num.toNat : ℕ) : ℝ) = -q * q.den := by
        have h1 : (((-q).num.toNat : ℕ) : ℤ) = (-q).num :=
          Int.toNat_of_nonneg (Rat.num_nonneg.2 (by linarith))
        have h2 : (((-q).num.toNat : ℕ) : ℝ) = (((-q).num : ℤ) : ℝ) := by exact_mod_cast h1
        rw [h2]
        have := Rat.mul_den_eq_num (-q)
        rw [Rat.neg_den] at this
        exact_mod_cast this.symm
      rw [e] at k
      have : 0 ≤ (q.den : ℝ) ^ 2 * (c y * ((q : ℝ) * q) + B * q + c x) := by
        have e2 : (q.den : ℝ) ^ 2 * (c y * ((q : ℝ) * q) + B * q + c x) =
          (q.den : ℝ) ^ 2 * c x + q.den * (-q * q.den) * -B + (-q * q.den) ^ 2 * c y := by ring
        rw [e2]; exact k
      exact nonneg_of_mul_nonneg_right this (by positivity)
  have real : ∀ r : ℝ, 0 ≤ c y * (r * r) + B * r + c x := by
    intro r
    refine Rat.denseRange_cast.induction_on (p := fun r : ℝ => 0 ≤ c y * (r * r) + B * r + c x) r
      ?_ rat
    exact isClosed_le continuous_const (by fun_prop)
  have := discrim_le_zero real
  unfold discrim at this
  nlinarith

theorem sqrt_add (a b : D) : √(c (a + b)) ≤ √(c a) + √(c b) := by
  have h1 := h.polar_sq a b
  have ha := h.nonneg a
  have hb := h.nonneg b
  rw [Real.sqrt_le_left (by positivity)]
  have s1 := Real.sq_sqrt ha
  have s2 := Real.sq_sqrt hb
  have h2 : c (a + b) - c a - c b ≤ 2 * (√(c a) * √(c b)) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    calc _ ≤ 4 * c a * c b := h1
      _ = (2 * (√(c a) * √(c b))) ^ 2 := by rw [mul_pow, mul_pow, s1, s2]; ring
  nlinarith

/-- the norm that belongs to a size -/
noncomputable def toNorm : AddGroupNorm D where
  toFun a := √(c a)
  map_zero' := by rw [h.zero, Real.sqrt_zero]
  add_le' := h.sqrt_add
  neg' a := by rw [h.neg]
  eq_zero_of_map_eq_zero' a ha := by
    by_contra h0
    exact (Real.sqrt_pos.2 (h.pos a h0)).ne' ha

/-- the division ring with that norm -/
@[reducible] noncomputable def toNormed : NormedDivisionRing D :=
  letI : NormedAddCommGroup D := h.toNorm.toNormedAddCommGroup
  { ‹DivisionRing D›, this with
    dist_eq := fun a b => (dist_eq_norm_neg_add a b)
    norm_mul := fun a b => by
      show √(c (a * b)) = √(c a) * √(c b)
      rw [h.mul, Real.sqrt_mul (h.nonneg a)] }

theorem norm_eq (a : D) : letI := h.toNormed; ‖a‖ = √(c a) := rfl

theorem norm_sq (a : D) : letI := h.toNormed; ‖a‖ ^ 2 = c a := Real.sq_sqrt (h.nonneg a)

theorem natCast (n : ℕ) : c (n : D) = (n : ℝ) ^ 2 := by
  have := h.nsmul 1 n
  rwa [nsmul_eq_mul, mul_one, h.one, mul_one] at this

/-- so the characteristic is zero -/
theorem charZero : CharZero D := by
  refine charZero_of_inj_zero fun n hn => ?_
  have := h.natCast n
  rw [hn, h.zero] at this
  exact_mod_cast (pow_eq_zero_iff two_ne_zero).1 this.symm

end IsSize

section completion

open UniformSpace

variable (D) in
/-- a normed division ring whose norm obeys the parallelogram law and has the usual values at the
    natural numbers -/
structure Paral (D : Type*) [NormedDivisionRing D] : Prop where
  par : ∀ a b : D, ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2
  nat : ∀ n : ℕ, ‖(n : D)‖ = n

namespace Paral

variable {D : Type*} [NormedDivisionRing D] [CharZero D] (P : Paral D)

include P

theorem ratCast (q : ℚ) : ‖(q : D)‖ = |(q : ℝ)| := by
  have dn : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have e : (q : D) * (q.den : D) = ((q.num : ℤ) : D) := by
    exact_mod_cast congrArg (fun r : ℚ => (r : D)) (Rat.mul_den_eq_num q)
  have int : ∀ m : ℤ, ‖(m : D)‖ = |(m : ℝ)| := by
    intro m
    obtain ⟨n, rfl | rfl⟩ := m.eq_nat_or_neg
    · push_cast; rw [P.nat, Nat.abs_cast]
    · push_cast; rw [norm_neg, P.nat, abs_neg, Nat.abs_cast]
  have h := congrArg norm e
  rw [norm_mul, P.nat, int] at h
  have h2 : (q : ℝ) * q.den = (q.num : ℝ) := by
    exact_mod_cast congrArg (fun r : ℚ => (r : ℝ)) (Rat.mul_den_eq_num q)
  rw [← h2, abs_mul, abs_of_pos dn] at h
  exact mul_right_cancel₀ dn.ne' h

/-- the rational numbers in the completion -/
noncomputable def ratHom (_ : Paral D) : ℚ →+* Completion D :=
  Completion.coeRingHom.comp (Rat.castHom D)

theorem ratHom_norm (q : ℚ) : ‖P.ratHom q‖ = |(q : ℝ)| := by
  show ‖((q : D) : Completion D)‖ = _
  rw [Completion.norm_coe, P.ratCast]

theorem ratHom_uc : UniformContinuous P.ratHom := by
  refine AddMonoidHomClass.uniformContinuous_of_bound P.ratHom 1 fun q => ?_
  rw [P.ratHom_norm, one_mul]
  exact le_of_eq (Rat.norm_cast_real q)

/-- the real numbers in the completion -/
noncomputable def realHom : ℝ →+* Completion D :=
  IsDenseInducing.extendRingHom (i := Rat.castHom ℝ) (f := P.ratHom)
    Rat.isUniformEmbedding_coe_real.isUniformInducing Rat.denseRange_cast P.ratHom_uc

theorem realHom_cont : Continuous P.realHom :=
  (uniformContinuous_uniformly_extend Rat.isUniformEmbedding_coe_real.isUniformInducing
    Rat.denseRange_cast P.ratHom_uc).continuous

theorem realHom_rat (q : ℚ) : P.realHom (q : ℝ) = ((q : D) : Completion D) :=
  IsDenseInducing.extend_eq
    (Rat.isUniformEmbedding_coe_real.isUniformInducing.isDenseInducing Rat.denseRange_cast)
    P.ratHom_uc.continuous q

theorem realHom_norm (r : ℝ) : ‖P.realHom r‖ = |r| := by
  refine Rat.denseRange_cast.induction_on (p := fun r : ℝ => ‖P.realHom r‖ = |r|) r ?_ fun q => ?_
  · exact isClosed_eq P.realHom_cont.norm continuous_abs
  · rw [P.realHom_rat, Completion.norm_coe, P.ratCast]

theorem realHom_comm (r : ℝ) (x : Completion D) : P.realHom r * x = x * P.realHom r := by
  refine Rat.denseRange_cast.induction_on (p := fun r : ℝ => P.realHom r * x = x * P.realHom r) r
    ?_ fun q => ?_
  · exact isClosed_eq (P.realHom_cont.mul continuous_const) (continuous_const.mul P.realHom_cont)
  · refine Completion.induction_on x ?_ fun a => ?_
    · exact isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)
    · rw [P.realHom_rat, ← Completion.coe_mul, ← Completion.coe_mul]
      congr 1
      exact Rat.cast_commute q a

omit P in
theorem compl_mul (x y : Completion D) : ‖x * y‖ = ‖x‖ * ‖y‖ := by
  refine Completion.induction_on₂ x y ?_ fun a b => ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [← Completion.coe_mul, Completion.norm_coe, Completion.norm_coe, Completion.norm_coe, norm_mul]

theorem compl_par (x y : Completion D) :
    ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  refine Completion.induction_on₂ x y ?_ fun a b => ?_
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [← Completion.coe_add, ← Completion.coe_sub, Completion.norm_coe, Completion.norm_coe,
      Completion.norm_coe, Completion.norm_coe, P.par]

/-- **The completion is `ℝ`, `ℂ` or `ℍ`.** -/
theorem embed :
    (∃ φ : D →+* ℝ, (∀ a, ‖φ a‖ = ‖a‖) ∧ DenseRange φ) ∨
    (∃ φ : D →+* ℂ, (∀ a, ‖φ a‖ = ‖a‖) ∧ DenseRange φ) ∨
    (∃ φ : D →+* ℍ, (∀ a, ‖φ a‖ = ‖a‖) ∧ DenseRange φ) := by
  let E := Completion D
  let algR : Algebra ℝ E := RingHom.toAlgebra' P.realHom P.realHom_comm
  have smul_def : ∀ (r : ℝ) (x : E), r • x = P.realHom r * x := fun r x => Algebra.smul_def r x
  let nsR : NormedSpace ℝ E :=
    { norm_smul_le := fun r x => by
        rw [smul_def, compl_mul, P.realHom_norm, Real.norm_eq_abs] }
  let ipR : InnerProductSpace ℝ E := InnerProductSpace.ofNorm ℝ fun x y => by
    have := P.compl_par x y
    simp only [← pow_two]; linarith
  let C : LengthMul E :=
    { mul := LinearMap.mul ℝ E
      one := 1
      one_mul := fun x => one_mul x
      mul_one := fun x => mul_one x
      norm_one := by
        show ‖((1 : D) : Completion D)‖ = 1
        rw [Completion.norm_coe, norm_one]
      norm_mul := fun x y => compl_mul x y }
  -- what the isomorphism gives
  have fin : ∀ {A : Type} [NormedRing A] [NormedSpace ℝ A] (F : A →ₗᵢ[ℝ] E),
      (∀ x y, F (x * y) = F x * F y) → F 1 = 1 → Function.Surjective F →
      ∃ φ : D →+* A, (∀ a, ‖φ a‖ = ‖a‖) ∧ DenseRange φ := by
    intro A _ _ F mul one sur
    let G := LinearIsometryEquiv.ofSurjective F sur
    have GF : ∀ x, G x = F x := fun _ => rfl
    refine ⟨{ toFun := fun a => G.symm (a : E)
              map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, fun a => ?_, ?_⟩
    · rw [LinearIsometryEquiv.symm_apply_eq, GF, one]; rfl
    · intro a b
      rw [LinearIsometryEquiv.symm_apply_eq, GF, mul, ← GF, ← GF, G.apply_symm_apply,
        G.apply_symm_apply, Completion.coe_mul]
    · show G.symm ((0 : D) : E) = 0
      rw [Completion.coe_zero, map_zero]
    · intro a b
      show G.symm ((a + b : D) : E) = _
      rw [Completion.coe_add, map_add]
    · show ‖G.symm (a : E)‖ = _
      rw [G.symm.norm_map, Completion.norm_coe]
    · exact G.symm.surjective.denseRange.comp Completion.denseRange_coe G.symm.continuous
  rcases C.hurwitz with ⟨F, sur⟩ | ⟨F, sur⟩ | ⟨F, sur⟩ | ⟨F, sur⟩
  · exact Or.inl (fin F.f F.map_mul F.map_one sur)
  · exact Or.inr (Or.inl (fin F.f F.map_mul F.map_one sur))
  · exact Or.inr (Or.inr (fin F.f F.map_mul F.map_one sur))
  · exfalso
    refine Oct.not_assoc fun x y z => F.f.injective ?_
    rw [F.map_mul, F.map_mul, F.map_mul, F.map_mul]
    exact (mul_assoc _ _ _).symm

end Paral

end completion

/-- **A size is the square of the absolute value of a dense embedding in `ℝ`, `ℂ` or `ℍ`.** -/
theorem IsSize.embed {c : D → ℝ} (h : IsSize c) :
    (∃ φ : D →+* ℝ, (∀ a, ‖φ a‖ ^ 2 = c a) ∧ DenseRange φ) ∨
    (∃ φ : D →+* ℂ, (∀ a, ‖φ a‖ ^ 2 = c a) ∧ DenseRange φ) ∨
    (∃ φ : D →+* ℍ, (∀ a, ‖φ a‖ ^ 2 = c a) ∧ DenseRange φ) := by
  let _ := h.toNormed
  have := h.charZero
  have P : Paral D := by
    refine ⟨fun a b => ?_, fun n => ?_⟩
    · rw [h.norm_sq, h.norm_sq, h.norm_sq, h.norm_sq]; exact h.par a b
    · rw [h.norm_eq, h.natCast, Real.sqrt_sq (Nat.cast_nonneg n)]
  rcases P.embed with ⟨φ, h1, h2⟩ | ⟨φ, h1, h2⟩ | ⟨φ, h1, h2⟩
  · exact Or.inl ⟨φ, fun a => by rw [h1, h.norm_sq], h2⟩
  · exact Or.inr (Or.inl ⟨φ, fun a => by rw [h1, h.norm_sq], h2⟩)
  · exact Or.inr (Or.inr ⟨φ, fun a => by rw [h1, h.norm_sq], h2⟩)

end ChainLaw
