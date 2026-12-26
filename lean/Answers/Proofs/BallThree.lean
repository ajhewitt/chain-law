import Answers.Proofs.Systems

/-!
# If all questions here form a qubit, the dimension is three

`Answers.qubit_of_dimension_three`: let *here* and *elsewhere* be as in `Answers.two_systems`, and let all
questions here, apart from the trivial one, form a qubit.  Then its unit vectors fill the unit sphere
of a space of dimension three.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace
open VonNeumannAlgebra

namespace ChainLaw

/-- The space of dimension three. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

theorem inner3 (n m : E3) : ⟪n, m⟫_ℝ = n 0 * m 0 + n 1 * m 1 + n 2 * m 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  ring

/-- The point of the sphere that belongs to a vector with the coordinates `a`, `b`. -/
def bloch (a b : ℂ) : E3 :=
  WithLp.toLp 2 ![2 * (a.re * b.re + a.im * b.im), 2 * (a.re * b.im - a.im * b.re),
    (a.re ^ 2 + a.im ^ 2) - (b.re ^ 2 + b.im ^ 2)]

theorem bloch0 (a b : ℂ) : bloch a b 0 = 2 * (a.re * b.re + a.im * b.im) := rfl
theorem bloch1 (a b : ℂ) : bloch a b 1 = 2 * (a.re * b.im - a.im * b.re) := rfl
theorem bloch2 (a b : ℂ) : bloch a b 2 = (a.re ^ 2 + a.im ^ 2) - (b.re ^ 2 + b.im ^ 2) := rfl

theorem sq_abs2 (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

theorem bloch_inner {a b a' b' : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) (h' : ‖a'‖ ^ 2 + ‖b'‖ ^ 2 = 1) :
    ‖(starRingEnd ℂ) a * a' + (starRingEnd ℂ) b * b'‖ ^ 2 = (1 + ⟪bloch a b, bloch a' b'⟫_ℝ) / 2 := by
  rw [sq_abs2, sq_abs2] at h h'
  rw [inner3, bloch0, bloch1, bloch2, bloch0, bloch1, bloch2, sq_abs2]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im]
  linear_combination ((1 : ℝ) / 2) * (a'.re ^ 2 + a'.im ^ 2 + (b'.re ^ 2 + b'.im ^ 2)) * h +
    (1 : ℝ) / 2 * h'

theorem bloch_norm {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) : ‖bloch a b‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [sq_abs2, sq_abs2] at h
  rw [← real_inner_self_eq_norm_sq, inner3, bloch0, bloch1, bloch2]
  linear_combination (a.re ^ 2 + a.im ^ 2 + (b.re ^ 2 + b.im ^ 2) + 1) * h

theorem bloch_phase {z : ℂ} (hz : ‖z‖ = 1) (a b : ℂ) : bloch (z * a) (z * b) = bloch a b := by
  have h := sq_abs2 z
  rw [hz, one_pow] at h
  ext i
  fin_cases i
  · show bloch _ _ 0 = bloch _ _ 0
    rw [bloch0, bloch0]; simp only [Complex.mul_re, Complex.mul_im]
    linear_combination -(2 * (a.re * b.re + a.im * b.im)) * h
  · show bloch _ _ 1 = bloch _ _ 1
    rw [bloch1, bloch1]; simp only [Complex.mul_re, Complex.mul_im]
    linear_combination -(2 * (a.re * b.im - a.im * b.re)) * h
  · show bloch _ _ 2 = bloch _ _ 2
    rw [bloch2, bloch2]; simp only [Complex.mul_re, Complex.mul_im]
    linear_combination -((a.re ^ 2 + a.im ^ 2) - (b.re ^ 2 + b.im ^ 2)) * h

/-- Every point of the sphere belongs to a vector. -/
theorem bloch_surj {m : E3} (hm : ‖m‖ = 1) :
    ∃ a b : ℂ, ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 ∧ bloch a b = m := by
  have h : m 0 * m 0 + m 1 * m 1 + m 2 * m 2 = 1 := by
    rw [← inner3, real_inner_self_eq_norm_sq, hm, one_pow]
  by_cases h2 : m 2 = -1
  · have h0 : m 0 = 0 := by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)]
    have h1 : m 1 = 0 := by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)]
    refine ⟨0, 1, by simp, ?_⟩
    ext i
    fin_cases i
    · show bloch _ _ 0 = m 0
      rw [bloch0, h0]; simp
    · show bloch _ _ 1 = m 1
      rw [bloch1, h1]; simp
    · show bloch _ _ 2 = m 2
      rw [bloch2, h2]; simp
  · have p : 0 < (1 + m 2) / 2 := by
      have : -1 ≤ m 2 := by nlinarith [sq_nonneg (m 0), sq_nonneg (m 1)]
      have := lt_of_le_of_ne this (Ne.symm h2)
      linarith
    set r := Real.sqrt ((1 + m 2) / 2) with hr
    have r2 : r * r = (1 + m 2) / 2 := Real.mul_self_sqrt p.le
    have r0 : r ≠ 0 := (Real.sqrt_pos.2 p).ne'
    refine ⟨⟨r, 0⟩, ⟨m 0 / (2 * r), m 1 / (2 * r)⟩, ?_, ?_⟩
    · rw [sq_abs2, sq_abs2]
      show r ^ 2 + 0 ^ 2 + ((m 0 / (2 * r)) ^ 2 + (m 1 / (2 * r)) ^ 2) = 1
      field_simp
      nlinarith
    · ext i
      fin_cases i
      · show bloch _ _ 0 = m 0
        rw [bloch0]
        show 2 * (r * (m 0 / (2 * r)) + 0 * _) = _
        field_simp; ring
      · show bloch _ _ 1 = m 1
        rw [bloch1]
        show 2 * (r * (m 1 / (2 * r)) - 0 * _) = _
        field_simp; ring
      · show bloch _ _ 2 = m 2
        rw [bloch2]
        show r ^ 2 + 0 ^ 2 - ((m 0 / (2 * r)) ^ 2 + (m 1 / (2 * r)) ^ 2) = _
        field_simp
        nlinarith

theorem sub_tensorVector {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (x x' : E) (y : F) :
    tensorVector (x - x') y = tensorVector x y - tensorVector x' y :=
  map_sub (withRight (E := E) y) x x'

theorem onRay_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {v : E}
    (hv : ‖v‖ = 1) : (onRay (𝕜 := ℂ) v).1 v = v := by
  rw [onRay_apply hv, inner_self_eq_norm_sq_to_K, hv]; simp

namespace World.Rep

variable {A : Type*} {W : World A} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {e : H} {Qh : A → H →L[ℂ] H} (R : Rep W e Qh)
include R

/-- **`Answers.qubit_of_dimension_three`.**  If all questions here, apart from the trivial one, form a qubit,
    its unit vectors fill the unit sphere of a space of dimension three. -/
theorem ball_three (g : Gapless Qh) {here elsewhere : Set A} (S : W.Split here elsewhere)
    {q : A → A → ℝ} (hq : W.Qubit {Y | Y ∈ here ∧ ¬ W.Trivial Y} q) :
    ∃ n : A → E3, (∀ Y ∈ here, ¬ W.Trivial Y → ‖n Y‖ = 1) ∧
      (∀ m : E3, ‖m‖ = 1 → ∃ Y ∈ here, ¬ W.Trivial Y ∧ n Y = m) ∧
      ∀ Y ∈ here, ¬ W.Trivial Y → ∀ Z ∈ here, ¬ W.Trivial Z → q Y Z = (1 + ⟪n Y, n Z⟫_ℝ) / 2 := by
  classical
  obtain ⟨Y₀, hY₀, -⟩ := hq.two
  -- an answer here that fixes all probabilities here
  have fix : W.FixesAll here := by
    obtain ⟨x, hx⟩ := hq.openIn Y₀ hY₀
    refine ⟨Y₀, hY₀.1, ⟨x, hx.1⟩, fun Z hZ x y hx hy => ?_⟩
    by_cases t : W.Trivial Z
    · rcases t with t | t <;> rw [t, t]
    · rw [hq.prob Y₀ hY₀ Z ⟨hZ, t⟩ x hx, hq.prob Y₀ hY₀ Z ⟨hZ, t⟩ y hy]
  obtain ⟨H₁, H₂, _, _, _, _, _, _, U, h1, -⟩ := (R.two_systems_iff g S).2 fix
  -- a unit vector of `H₂`
  obtain ⟨w, hw⟩ : ∃ w : H₂, ‖w‖ = 1 := by
    by_contra k; push Not at k
    have z : ∀ w : H₂, w = 0 := by
      intro w
      by_contra h0
      apply k ((‖w‖⁻¹ : ℂ) • w)
      rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
    have e0 : e = 0 := by
      rw [← U.apply_symm_apply e]
      have : U.symm e = 0 := by
        have := tensor_top (⊥ : Submodule ℂ (HilbertTensor H₁ H₂))
          (by exact isClosed_singleton) (fun x y => by
            rw [z y, Submodule.mem_bot, ← norm_eq_zero, norm_tensorVector, norm_zero, mul_zero])
          (U.symm e)
        rwa [Submodule.mem_bot] at this
      rw [this, map_zero]
    have := R.unit; rw [e0, norm_zero] at this; exact zero_ne_one this
  -- a state for every unit vector of `H₁`
  have state : ∀ ξ : H₁, ‖ξ‖ = 1 → ∃ x : W.State, ∀ (Q : A) (m : H₁ →L[ℂ] H₁),
      (∀ v, Qh Q (U v) = U (leftAmp m v)) → x.prob [Q] = ‖m ξ‖ ^ 2 := by
    intro ξ hξ
    have n1 : ‖U (tensorVector ξ w)‖ = 1 := by rw [U.norm_map, norm_tensorVector, hξ, hw, one_mul]
    obtain ⟨x, z, hz, hx⟩ := R.state_ray g n1
    refine ⟨x, fun Q m hm => ?_⟩
    have : ‖Qh Q (R.vec x)‖ = ‖m ξ‖ := by
      have e1 : ‖Qh Q (U (tensorVector ξ w))‖ = ‖Qh Q (R.vec x)‖ := by
        rw [hx, map_smul, norm_smul, hz, one_mul]
      rw [← e1, hm, leftAmp_tensorVector, U.norm_map, norm_tensorVector, hw, mul_one]
    rw [R.prob_vec, ← this]; rfl
  -- the question of a ray of `H₁`
  have ask : ∀ ξ : H₁, ‖ξ‖ = 1 → ∃ Q ∈ here, ∀ v, Qh Q (U v) = U (leftAmp (onRay (𝕜 := ℂ) ξ).1 v) := by
    intro ξ hξ
    let a : H₁ →L[ℂ] H₁ := (onRay (𝕜 := ℂ) ξ).1
    have pa : IsStarProjection (leftAmp a : HilbertTensor H₁ H₂ →L[ℂ] _) := leftAmp_proj (onRay ξ).2
    let P : H →L[ℂ] H := (U.toContinuousLinearEquiv : HilbertTensor H₁ H₂ →L[ℂ] H).comp
      ((leftAmp a).comp (U.symm.toContinuousLinearEquiv : H →L[ℂ] HilbertTensor H₁ H₂))
    have hP : ∀ v, P (U v) = U (leftAmp a v) := by
      intro v; show U (leftAmp a (U.symm (U v))) = _; rw [U.symm_apply_apply]
    have pP : IsStarProjection P := by
      constructor
      · ext v
        obtain ⟨v, rfl⟩ := U.surjective v
        show P (P (U v)) = P (U v)
        rw [hP, hP]
        exact congrArg U (congrArg (fun B : HilbertTensor H₁ H₂ →L[ℂ] _ => B v) pa.isIdempotentElem.eq)
      · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
        intro v w
        obtain ⟨v, rfl⟩ := U.surjective v
        obtain ⟨w, rfl⟩ := U.surjective w
        show ⟪P (U v), U w⟫_ℂ = ⟪U v, P (U w)⟫_ℂ
        rw [hP, hP, U.inner_map_map, U.inner_map_map, proj_symm pa]
    obtain ⟨Q, hQ⟩ := g P pP
    have hQ' : ∀ v, Qh Q (U v) = U (leftAmp a v) := fun v => by rw [hQ, hP]
    exact ⟨Q, (h1 Q).2 ⟨a, (onRay ξ).2, hQ'⟩, hQ'⟩
  -- it is not trivial if something is orthogonal to the ray
  have nontriv : ∀ {ξ η : H₁}, ‖ξ‖ = 1 → ‖η‖ = 1 → ⟪ξ, η⟫_ℂ = 0 → ∀ {Q : A},
      (∀ v, Qh Q (U v) = U (leftAmp (onRay (𝕜 := ℂ) ξ).1 v)) → ¬ W.Trivial Q := by
    intro ξ η hξ hη o Q hQ t
    obtain ⟨x, hx⟩ := state ξ hξ
    obtain ⟨y, hy⟩ := state η hη
    have p1 := hx Q _ hQ
    have p2 := hy Q _ hQ
    rw [onRay_self hξ, hξ, one_pow] at p1
    rw [onRay_apply hξ, o, zero_smul, norm_zero] at p2
    rcases t with t | t
    · rw [t] at p2; norm_num at p2
    · rw [t] at p1; norm_num at p1
  -- an answer here that is not trivial asks for a ray of `H₁`
  have ray : ∀ Y ∈ here, ¬ W.Trivial Y → ∃ ξ η : H₁, ‖ξ‖ = 1 ∧ ‖η‖ = 1 ∧ ⟪ξ, η⟫_ℂ = 0 ∧
      ∀ v, Qh Y (U v) = U (leftAmp (onRay (𝕜 := ℂ) ξ).1 v) := by
    intro Y hY t
    obtain ⟨m, pm, hm⟩ := (h1 Y).1 hY
    have scale : ∀ v : H₁, v ≠ 0 → ‖((‖v‖⁻¹ : ℝ) : ℂ) • v‖ = 1 := fun v hv => by
      rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    -- vectors that it keeps, and that it takes to zero
    obtain ⟨u, hu⟩ : ∃ u, m u ≠ 0 := by
      by_contra k; push Not at k
      refine t ((R.trivial_iff Y).2 (Or.inl ?_))
      ext v
      obtain ⟨v, rfl⟩ := U.surjective v
      have : (leftAmp m : HilbertTensor H₁ H₂ →L[ℂ] _) = 0 := tensor_ext fun x y => by
        rw [leftAmp_tensorVector, k]
        show tensorVector 0 y = 0
        rw [← norm_eq_zero, norm_tensorVector, norm_zero, zero_mul]
      rw [hm, this]; simp
    obtain ⟨u', hu'⟩ : ∃ u, u - m u ≠ 0 := by
      by_contra k; push Not at k
      refine t ((R.trivial_iff Y).2 (Or.inr ?_))
      ext v
      obtain ⟨v, rfl⟩ := U.surjective v
      have : (leftAmp m : HilbertTensor H₁ H₂ →L[ℂ] _) = 1 := tensor_ext fun x y => by
        rw [leftAmp_tensorVector, ← sub_eq_zero.1 (k x)]; rfl
      rw [hm, this]; rfl
    set ξ := ((‖m u‖⁻¹ : ℝ) : ℂ) • m u with hξ
    set η := ((‖u' - m u'‖⁻¹ : ℝ) : ℂ) • (u' - m u') with hη
    have nξ : ‖ξ‖ = 1 := scale _ hu
    have nη : ‖η‖ = 1 := scale _ hu'
    have mξ : m ξ = ξ := by rw [hξ, map_smul, proj_twice pm]
    have mη : m η = 0 := by rw [hη, map_smul, map_sub, proj_twice pm, sub_self, smul_zero]
    have o : ⟪ξ, η⟫_ℂ = 0 := by rw [← mξ, proj_symm pm, mη, inner_zero_right]
    refine ⟨ξ, η, nξ, nη, o, ?_⟩
    obtain ⟨Q, hQ, hQ'⟩ := ask ξ nξ
    have tQ := nontriv nξ nη o hQ'
    -- the two answers are certain together
    have one : q Y Q = 1 := by
      obtain ⟨x, hx⟩ := state ξ nξ
      have c : x.prob [Y] = 1 := by rw [hx Y m hm, mξ, nξ, one_pow]
      rw [← hq.prob Y ⟨hY, t⟩ Q ⟨hQ, tQ⟩ x c, hx Q _ hQ', onRay_self nξ, nξ, one_pow]
    have all : ∀ v, m v = (onRay (𝕜 := ℂ) ξ).1 v := by
      intro v
      have key : ∀ ζ : H₁, ‖ζ‖ = 1 → m ζ = ζ → ζ = ⟪ξ, ζ⟫_ℂ • ξ := by
        intro ζ hζ fz
        obtain ⟨x, hx⟩ := state ζ hζ
        have c : x.prob [Y] = 1 := by rw [hx Y m hm, fz, hζ, one_pow]
        have c2 := hq.prob Y ⟨hY, t⟩ Q ⟨hQ, tQ⟩ x c
        rw [one, hx Q _ hQ', onRay_apply nξ, norm_smul, nξ, mul_one] at c2
        exact along_unit nξ (by rw [c2, hζ]; norm_num)
      have k2 : m v = ⟪ξ, m v⟫_ℂ • ξ := by
        by_cases h0 : m v = 0
        · rw [h0, inner_zero_right, zero_smul]
        · have n0 : ((‖m v‖⁻¹ : ℝ) : ℂ) ≠ 0 := by
            simpa using norm_ne_zero_iff.2 h0
          have k := key _ (scale _ h0) (by rw [map_smul, proj_twice pm])
          rw [inner_smul_right, mul_smul] at k
          exact smul_right_injective H₁ n0 k
      rw [k2, ← proj_symm pm, mξ, onRay_apply nξ]
    intro v
    rw [hm]
    have : (leftAmp m : HilbertTensor H₁ H₂ →L[ℂ] _) = leftAmp (onRay (𝕜 := ℂ) ξ).1 :=
      tensor_ext fun x y => by rw [leftAmp_tensorVector, leftAmp_tensorVector, all]
    rw [this]
  -- so `H₁` has dimension two
  obtain ⟨α, β, nα, nβ, oαβ, hα⟩ := ray Y₀ hY₀.1 hY₀.2
  have oβα : ⟪β, α⟫_ℂ = 0 := by rw [← inner_conj_symm, oαβ, map_zero]
  have aa : ⟪α, α⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, nα]; simp
  have bb : ⟪β, β⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, nβ]; simp
  have span : ∀ v : H₁, v = ⟪α, v⟫_ℂ • α + ⟪β, v⟫_ℂ • β := by
    -- the no asks for a ray, too
    have hn := hq.closed Y₀ hY₀
    obtain ⟨γ, _, nγ, -, -, hγ⟩ := ray _ hn.1 hn.2
    have nob : ∀ v : H₁, v - ⟪α, v⟫_ℂ • α = ⟪γ, v⟫_ℂ • γ := by
      intro v
      have h2 : Qh (W.no Y₀) (U (tensorVector v w)) = U (tensorVector v w) - Qh Y₀ (U (tensorVector v w)) := by
        rw [R.no]; rfl
      rw [hγ, hα, ← map_sub, leftAmp_tensorVector, leftAmp_tensorVector] at h2
      have h3 := U.injective h2
      rw [onRay_apply nγ, onRay_apply nα] at h3
      have h4 : tensorVector (v - ⟪α, v⟫_ℂ • α - ⟪γ, v⟫_ℂ • γ) w = 0 := by
        rw [sub_tensorVector, sub_tensorVector, h3]; abel
      have h5 := congrArg norm h4
      rw [norm_tensorVector, hw, mul_one, norm_zero] at h5
      exact sub_eq_zero.1 (norm_eq_zero.1 h5)
    -- `β` is on this ray
    have kb := nob β
    rw [oαβ, zero_smul, sub_zero] at kb
    have c0 : ‖⟪γ, β⟫_ℂ‖ = 1 := by
      have := congrArg norm kb
      rw [norm_smul, nγ, mul_one, nβ] at this; exact this.symm
    intro v
    have h1 := nob v
    have e2 : ⟪β, v⟫_ℂ • β = ⟪γ, v⟫_ℂ • γ := by
      conv_lhs => rw [kb]
      rw [inner_smul_left, smul_smul]
      have : (starRingEnd ℂ) ⟪γ, β⟫_ℂ * ⟪γ, β⟫_ℂ = 1 := by rw [RCLike.conj_mul, c0]; simp
      congr 1
      calc (starRingEnd ℂ) ⟪γ, β⟫_ℂ * ⟪γ, v⟫_ℂ * ⟪γ, β⟫_ℂ
          = ((starRingEnd ℂ) ⟪γ, β⟫_ℂ * ⟪γ, β⟫_ℂ) * ⟪γ, v⟫_ℂ := by ring
        _ = _ := by rw [this, one_mul]
    rw [e2, ← h1]; abel
  have ip : ∀ v v' : H₁, ⟪v, v'⟫_ℂ = (starRingEnd ℂ) ⟪α, v⟫_ℂ * ⟪α, v'⟫_ℂ +
      (starRingEnd ℂ) ⟪β, v⟫_ℂ * ⟪β, v'⟫_ℂ := by
    intro v v'
    conv_lhs => rw [span v]
    rw [inner_add_left, inner_smul_left, inner_smul_left]
  have co : ∀ v : H₁, ‖v‖ = 1 → ‖⟪α, v⟫_ℂ‖ ^ 2 + ‖⟪β, v⟫_ℂ‖ ^ 2 = 1 := by
    intro v hv
    have := ip v v
    rw [inner_self_eq_norm_sq_to_K, hv, RCLike.conj_mul, RCLike.conj_mul] at this
    have h : ((‖⟪α, v⟫_ℂ‖ ^ 2 + ‖⟪β, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
      push_cast; rw [show (1 : ℂ) = (((1 : ℝ) : ℂ)) ^ 2 by norm_num]; exact this.symm
    exact_mod_cast h
  -- the points of the sphere
  have pick : ∀ Y, ∃ ζ : H₁, Y ∈ here → ¬ W.Trivial Y →
      ‖ζ‖ = 1 ∧ ∀ v, Qh Y (U v) = U (leftAmp (onRay (𝕜 := ℂ) ζ).1 v) := by
    intro Y
    by_cases h : Y ∈ here ∧ ¬ W.Trivial Y
    · obtain ⟨ξ, _, n1, -, -, h2⟩ := ray Y h.1 h.2
      exact ⟨ξ, fun _ _ => ⟨n1, h2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ζ hζ using pick
  refine ⟨fun Y => bloch ⟪α, ζ Y⟫_ℂ ⟪β, ζ Y⟫_ℂ, fun Y hY t => bloch_norm (co _ (hζ Y hY t).1),
    fun m hm => ?_, fun Y hY tY Z hZ tZ => ?_⟩
  · obtain ⟨a, b, ab, rfl⟩ := bloch_surj hm
    set v := a • α + b • β with hv
    set v' := -(starRingEnd ℂ) b • α + (starRingEnd ℂ) a • β with hv'
    have va : ⟪α, v⟫_ℂ = a := by rw [hv, inner_add_right, inner_smul_right, inner_smul_right, aa, oαβ]; ring
    have vb : ⟪β, v⟫_ℂ = b := by rw [hv, inner_add_right, inner_smul_right, inner_smul_right, bb, oβα]; ring
    have va' : ⟪α, v'⟫_ℂ = -(starRingEnd ℂ) b := by
      rw [hv', inner_add_right, inner_smul_right, inner_smul_right, aa, oαβ]; ring
    have vb' : ⟪β, v'⟫_ℂ = (starRingEnd ℂ) a := by
      rw [hv', inner_add_right, inner_smul_right, inner_smul_right, bb, oβα]; ring
    have unit : ∀ v : H₁, ‖⟪α, v⟫_ℂ‖ ^ 2 + ‖⟪β, v⟫_ℂ‖ ^ 2 = 1 → ‖v‖ = 1 := by
      intro v h
      have := ip v v
      rw [inner_self_eq_norm_sq_to_K, RCLike.conj_mul, RCLike.conj_mul] at this
      have h2 : ((‖v‖ ^ 2 : ℝ) : ℂ) = ((1 : ℝ) : ℂ) := by
        rw [← h]; push_cast; exact this
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [one_pow]; exact_mod_cast h2)
    have nv : ‖v‖ = 1 := unit v (by rw [va, vb, ab])
    have nv' : ‖v'‖ = 1 := unit v' (by rw [va', vb', norm_neg, RCLike.norm_conj, RCLike.norm_conj, add_comm, ab])
    have o : ⟪v, v'⟫_ℂ = 0 := by rw [ip, va, vb, va', vb']; ring
    obtain ⟨Q, hQ, hQ'⟩ := ask v nv
    have tQ := nontriv nv nv' o hQ'
    refine ⟨Q, hQ, tQ, ?_⟩
    obtain ⟨n1, h2⟩ := hζ Q hQ tQ
    -- `ζ Q` and `v` are on one ray
    have k : ζ Q = ⟪v, ζ Q⟫_ℂ • v := by
      have h3 := (h2 (tensorVector (ζ Q) w)).symm.trans (hQ' (tensorVector (ζ Q) w))
      have h4 := U.injective h3
      rw [leftAmp_tensorVector, leftAmp_tensorVector, onRay_apply n1, onRay_apply nv,
        inner_self_eq_norm_sq_to_K, n1] at h4
      have h5 : tensorVector (ζ Q - ⟪v, ζ Q⟫_ℂ • v) w = 0 := by
        rw [sub_tensorVector, ← h4]; simp
      have h6 := congrArg norm h5
      rw [norm_tensorVector, hw, mul_one, norm_zero] at h6
      exact sub_eq_zero.1 (norm_eq_zero.1 h6)
    have c1 : ‖⟪v, ζ Q⟫_ℂ‖ = 1 := by
      have := congrArg norm k
      rw [norm_smul, nv, mul_one, n1] at this; exact this.symm
    show bloch ⟪α, ζ Q⟫_ℂ ⟪β, ζ Q⟫_ℂ = _
    rw [k, inner_smul_right, inner_smul_right, bloch_phase c1, va, vb]
  · obtain ⟨n1, h2⟩ := hζ Y hY tY
    obtain ⟨n3, h4⟩ := hζ Z hZ tZ
    obtain ⟨x, hx⟩ := state _ n1
    have c : x.prob [Y] = 1 := by
      rw [hx Y _ h2, onRay_self n1, n1, one_pow]
    rw [← hq.prob Y ⟨hY, tY⟩ Z ⟨hZ, tZ⟩ x c, hx Z _ h4, onRay_apply n3, norm_smul, n3, mul_one,
      ← bloch_inner (co _ n1) (co _ n3), ← ip, ← inner_conj_symm, RCLike.norm_conj]

end World.Rep

end ChainLaw
