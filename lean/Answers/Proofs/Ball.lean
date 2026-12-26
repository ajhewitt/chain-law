import Mathlib.Analysis.CStarAlgebra.Matrix
import Answers.Proofs.Commute
import Answers.Proofs.Partners

/-!
# A qubit with the sphere of a space of dimension five

`Answers.qubit_of_dimension_five`: on `ℂ⁴` five reflections, any two of which anticommute, give a qubit whose unit
vectors fill the sphere of a space of dimension five.  Each of its questions has a partner, but only
trivial questions have no order with all of them.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace
open Matrix ChainLaw.World

namespace ChainLaw.Ball

/-- The space `ℂ⁴`. -/
abbrev H4 : Type := EuclideanSpace ℂ (Fin 4)
/-- The space of dimension five. -/
abbrev E5 : Type := EuclideanSpace ℝ (Fin 5)

/-- `∑ nᵢ sᵢ`, for the five reflections `sᵢ`. -/
def M (n : E5) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(n 4 : ℂ), n 2 - Complex.I * n 3, n 0 - Complex.I * n 1, 0;
     n 2 + Complex.I * n 3, -n 4, 0, n 0 - Complex.I * n 1;
     n 0 + Complex.I * n 1, 0, -n 4, -n 2 + Complex.I * n 3;
     0, n 0 + Complex.I * n 1, -n 2 - Complex.I * n 3, n 4]

theorem inner5 (n m : E5) :
    ⟪n, m⟫_ℝ = n 0 * m 0 + n 1 * m 1 + n 2 * m 2 + n 3 * m 3 + n 4 * m 4 := by
  rw [PiLp.inner_apply, Fin.sum_univ_five]
  simp only [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real]
  ring

/-- Two of them anticommute, but for the inner product. -/
theorem anti (n m : E5) : M n * M m + M m * M n = ((2 * ⟪n, m⟫_ℝ : ℝ) : ℂ) • 1 := by
  rw [inner5]
  have I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;>
    simp only [Complex.I_sq] <;> ring

theorem herm (n : E5) : star (M n) = M n := by
  ext i j
  rw [Matrix.star_apply]
  fin_cases i <;> fin_cases j <;> simp [M] <;> ring

theorem neg (n : E5) : M (-n) = -M n := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [M] <;> ring

/-- As maps of `ℂ⁴`. -/
def op (n : E5) : H4 →L[ℂ] H4 := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (M n)

theorem op_anti (n m : E5) : op n * op m + op m * op n = ((2 * ⟪n, m⟫_ℝ : ℝ) : ℂ) • 1 := by
  unfold op
  rw [← map_mul, ← map_mul, ← map_add, anti, map_smul, map_one]

theorem op_sq {n : E5} (hn : ‖n‖ = 1) : op n * op n = 1 := by
  have h := op_anti n n
  rw [real_inner_self_eq_norm_sq, hn] at h
  have : (2 : ℂ) • (op n * op n - 1) = 0 := by
    have e : ((2 * (1 : ℝ) ^ 2 : ℝ) : ℂ) = 2 := by norm_num
    rw [e] at h
    linear_combination (norm := module) h
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left two_ne_zero)

theorem op_anti_v (n m : E5) (v : H4) :
    op n (op m v) + op m (op n v) = ((2 * ⟪n, m⟫_ℝ : ℝ) : ℂ) • v :=
  congrArg (fun A : H4 →L[ℂ] H4 => A v) (op_anti n m)

theorem op_star (n : E5) : star (op n) = op n := by unfold op; rw [← map_star, herm]

theorem op_neg (n : E5) : op (-n) = -op n := by unfold op; rw [neg, map_neg]

theorem op_symm (n : E5) (u w : H4) : ⟪op n u, w⟫_ℂ = ⟪u, op n w⟫_ℂ := by
  conv_lhs => rw [← op_star n]
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- The projection `(1 + ∑ nᵢ sᵢ)/2`. -/
def Q (n : E5) (hn : ‖n‖ = 1) : Proj ℂ H4 :=
  ⟨(2⁻¹ : ℂ) • (1 + op n), by
    constructor
    · ext1 v
      show (2⁻¹ : ℂ) • ((2⁻¹ : ℂ) • (v + op n v) + op n ((2⁻¹ : ℂ) • (v + op n v))) =
        (2⁻¹ : ℂ) • (v + op n v)
      have k : op n (op n v) = v := congrArg (fun A : H4 →L[ℂ] H4 => A v) (op_sq hn)
      rw [map_smul, map_add, k]; module
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u w
      show ⟪(2⁻¹ : ℂ) • (u + op n u), w⟫_ℂ = ⟪u, (2⁻¹ : ℂ) • (w + op n w)⟫_ℂ
      rw [inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, op_symm, map_inv₀,
        Complex.conj_ofNat]⟩

theorem Q_neg (n : E5) (hn : ‖n‖ = 1) :
    (Q (-n) (by rw [norm_neg, hn])).1 = 1 - (Q n hn).1 := by
  show (2⁻¹ : ℂ) • (1 + op (-n)) = 1 - (2⁻¹ : ℂ) • (1 + op n)
  rw [op_neg]; module

/-- In a state in which `Q n` is certain, `Q m` has the probability `(1 + n · m)/2`. -/
theorem prob {n m : E5} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) {v : H4} (hv : ‖v‖ = 1)
    (h : (Q n hn).1 v = v) : ‖(Q m hm).1 v‖ ^ 2 = (1 + ⟪n, m⟫_ℝ) / 2 := by
  have fix : op n v = v := by
    have h' : (2⁻¹ : ℂ) • (v + op n v) = v := h
    have : (2⁻¹ : ℂ) • (op n v - v) = 0 := by linear_combination (norm := module) h'
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left (inv_ne_zero two_ne_zero))
  have vv : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv]; simp
  have k : ⟪v, op m v⟫_ℂ = (⟪n, m⟫_ℝ : ℝ) := by
    have h2 := congrArg (fun A : H4 →L[ℂ] H4 => ⟪v, A v⟫_ℂ) (op_anti n m)
    have e1 : ⟪v, op n (op m v) + op m (op n v)⟫_ℂ = ⟪v, ((2 * ⟪n, m⟫_ℝ : ℝ) : ℂ) • v⟫_ℂ := h2
    rw [inner_add_right, ← op_symm, fix, inner_smul_right, vv, mul_one] at e1
    push_cast at e1 ⊢
    linear_combination e1 / 2
  have p : ⟪(Q m hm).1 v, (Q m hm).1 v⟫_ℂ = ⟪v, (Q m hm).1 v⟫_ℂ := by
    rw [proj_symm (Q m hm).2, proj_twice (Q m hm).2]
  have q : ⟪v, (Q m hm).1 v⟫_ℂ = ((1 + ⟪n, m⟫_ℝ) / 2 : ℝ) := by
    show ⟪v, (2⁻¹ : ℂ) • (v + op m v)⟫_ℂ = _
    rw [inner_smul_right, inner_add_right, vv, k]; push_cast; ring
  have p' : ((‖(Q m hm).1 v‖ ^ 2 : ℝ) : ℂ) = ((1 + ⟪n, m⟫_ℝ) / 2 : ℝ) := by
    rw [← q, ← p, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  exact Complex.ofReal_injective p'

/-- What commutes with the five reflections is a number. -/
theorem commutant {B : Matrix (Fin 4) (Fin 4) ℂ} (h : ∀ n : E5, ‖n‖ = 1 → B * M n = M n * B) :
    B = (B 0 0) • 1 := by
  let b : Fin 5 → E5 := fun i => EuclideanSpace.single i 1
  have hb : ∀ i, ‖b i‖ = 1 := fun i => by
    show ‖EuclideanSpace.single i (1 : ℝ)‖ = 1
    rw [PiLp.norm_single]; simp
  have e : ∀ k i j, (B * M (b k)) i j = (M (b k) * B) i j := fun k i j => by rw [h _ (hb k)]
  have I0 := Complex.I_ne_zero
  have a1 := e 4 0 1; have a2 := e 4 0 2; have a3 := e 4 1 0; have a4 := e 4 2 0
  have a5 := e 4 3 1; have a6 := e 4 3 2; have a7 := e 4 1 3; have a8 := e 4 2 3
  have c1 := e 0 0 2; have c2 := e 0 0 1; have c3 := e 0 1 0
  have d1 := e 2 0 1; have d2 := e 2 2 3; have d3 := e 2 0 2; have d4 := e 3 0 2
  have d5 := e 0 2 3
  simp [M, b, Matrix.mul_apply, Fin.sum_univ_four] at a1 a2 a3 a4 a5 a6 a7 a8 c1 c2 c3 d1 d2 d3 d4 d5
  have two : ∀ z : ℂ, z = -z → z = 0 := fun z hz => by linear_combination hz / 2
  have b01 := two _ a1.symm; have b02 := two _ a2.symm; have b10 := two _ a3
  have b20 := two _ a4; have b31 := two _ a5.symm; have b32 := two _ a6.symm
  have b13 := two _ a7; have b23 := two _ a8
  have d4' : B 0 3 = B 1 2 := mul_right_cancel₀ I0 (by rw [d4, mul_comm])
  have b03 : B 0 3 = 0 := two _ (by rw [d3, d4'])
  have b12 : B 1 2 = 0 := by rw [← d4', b03]
  have b21 : B 2 1 = 0 := by rw [← c2, b03]
  have b30 : B 3 0 = 0 := by rw [← c3, b12]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [b01, b02, b10, b20, b31, b32, b13, b23, b03, b12, b21, b30,
    ← d1, ← c1, ← d2]

/-- Some unit vector is orthogonal to `n`. -/
theorem exists_orth (n : E5) (hn : ‖n‖ = 1) : ∃ m : E5, ‖m‖ = 1 ∧ ⟪n, m⟫_ℝ = 0 := by
  obtain ⟨m, hm, m0⟩ : ∃ m : E5, ⟪n, m⟫_ℝ = 0 ∧ m ≠ 0 := by
    by_contra k
    push Not at k
    have : (Submodule.span ℝ {n})ᗮ = ⊥ := by
      rw [eq_bot_iff]
      intro m hm
      exact k m ((Submodule.mem_orthogonal_singleton_iff_inner_right).1 hm)
    rw [Submodule.orthogonal_eq_bot_iff] at this
    have h2 := finrank_span_singleton (K := ℝ) (v := n) (by
      rintro rfl; rw [norm_zero] at hn; exact zero_ne_one hn)
    rw [this, finrank_top, finrank_euclideanSpace_fin] at h2
    norm_num at h2
  exact ⟨‖m‖⁻¹ • m, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 m0)],
    by rw [real_inner_smul_right, hm, mul_zero]⟩

/-- A vector `≠ 0`. -/
def one : H4 := EuclideanSpace.single 0 1

theorem one_ne : one ≠ 0 := by
  intro h
  have := congrArg (fun v : H4 => v 0) h
  simp [one] at this

/-- A state in which `Q n` is certain. -/
theorem exists_fixed {n : E5} (hn : ‖n‖ = 1) : ∃ v : H4, ‖v‖ = 1 ∧ (Q n hn).1 v = v := by
  obtain ⟨u, hu⟩ : ∃ u, (Q n hn).1 u ≠ 0 := by
    by_contra k; push Not at k
    have h1 : ∀ v, op n v = -v := fun v => by
      have h : (2⁻¹ : ℂ) • (v + op n v) = 0 := k v
      exact eq_neg_of_add_eq_zero_right
        ((smul_eq_zero.1 h).resolve_left (inv_ne_zero (two_ne_zero (α := ℂ))))
    obtain ⟨m, hm, o⟩ := exists_orth n hn
    have h2 := op_anti_v n m one
    rw [o, h1, h1, map_neg] at h2
    have h3 : op m one = 0 := by
      have : (2 : ℂ) • op m one = 0 := by
        have e : ((2 * (0 : ℝ) : ℝ) : ℂ) = 0 := by norm_num
        rw [e, zero_smul] at h2
        linear_combination (norm := module) -h2
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    have h4 := op_anti_v m m one
    rw [h3, map_zero, add_zero, real_inner_self_eq_norm_sq, hm] at h4
    have h5 := (smul_eq_zero.1 h4.symm).resolve_right one_ne
    norm_num at h5
  have n0 : ‖(Q n hn).1 u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  refine ⟨((‖(Q n hn).1 u‖⁻¹ : ℝ) : ℂ) • (Q n hn).1 u, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  · rw [map_smul, proj_twice (Q n hn).2]

theorem Q_inj {n m : E5} (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (h : Q n hn = Q m hm) : n = m := by
  have h2 : ∀ v, op n v = op m v := fun v => by
    have h1 : (2⁻¹ : ℂ) • (v + op n v) = (2⁻¹ : ℂ) • (v + op m v) :=
      congrArg (fun P : Proj ℂ H4 => P.1 v) h
    exact add_left_cancel (smul_right_injective _ (inv_ne_zero (two_ne_zero (α := ℂ))) h1)
  have sq : op m (op m one) = one := congrArg (fun A : H4 →L[ℂ] H4 => A one) (op_sq hm)
  have h3 := op_anti_v n m one
  rw [h2, h2, sq] at h3
  have h4 : (((2 * ⟪n, m⟫_ℝ : ℝ) : ℂ) - 2) • one = 0 := by linear_combination (norm := module) -h3
  have h5 := sub_eq_zero.1 ((smul_eq_zero.1 h4).resolve_right one_ne)
  have h6 : ⟪n, m⟫_ℝ = 1 := by
    have : 2 * ⟪n, m⟫_ℝ = 2 := by exact_mod_cast h5
    linarith
  exact (inner_eq_one_iff_of_norm_eq_one hn hm).1 h6

/-- **`Answers.qubit_of_dimension_five`.**  On `ℂ⁴`, with all projections as answers, some questions form a
    qubit whose unit vectors fill the unit sphere of a space of dimension five.  Each of them has a partner, but
    only trivial questions have no order with all of them. -/
theorem ball (e : H4) (he : ‖e‖ = 1) :
    ∃ (S : Set (Proj ℂ H4)) (q : Proj ℂ H4 → Proj ℂ H4 → ℝ) (n : Proj ℂ H4 → E5),
      (allProj (𝕜 := ℂ) e he).Qubit S q ∧ (∀ Y ∈ S, ‖n Y‖ = 1) ∧
      (∀ m : E5, ‖m‖ = 1 → ∃ Y ∈ S, n Y = m) ∧
      (∀ Y ∈ S, ∀ Z ∈ S, q Y Z = (1 + ⟪n Y, n Z⟫_ℝ) / 2) ∧
      (∀ Y ∈ S, ∃ B, (allProj (𝕜 := ℂ) e he).Partner Y B) ∧
      ∀ B, (∀ Y ∈ S, (allProj (𝕜 := ℂ) e he).NoOrder B Y) → (allProj (𝕜 := ℂ) e he).Trivial B := by
  classical
  set W := allProj (𝕜 := ℂ) e he with hW
  have R : Rep W e (fun Q : Proj ℂ H4 => Q.1) := allProj_rep e he
  have g : Gapless (fun Q : Proj ℂ H4 => Q.1) := fun P hP => ⟨⟨P, hP⟩, rfl⟩
  let S : Set (Proj ℂ H4) := {Y | ∃ n, ∃ hn : ‖n‖ = 1, Y = Q n hn}
  have ex : ∀ Y : Proj ℂ H4, ∃ n : E5, Y ∈ S → ∃ hn : ‖n‖ = 1, Y = Q n hn := by
    intro Y
    by_cases h : Y ∈ S
    · obtain ⟨n, hn⟩ := h; exact ⟨n, fun _ => hn⟩
    · exact ⟨0, fun k => absurd k h⟩
  choose ν hν using ex
  -- a state in which a question is certain
  have state : ∀ {n : E5} (hn : ‖n‖ = 1), ∃ x : W.State, x.prob [Q n hn] = 1 ∧
      ∀ {m : E5} (hm : ‖m‖ = 1), x.prob [Q m hm] = (1 + ⟪n, m⟫_ℝ) / 2 := by
    intro n hn
    obtain ⟨v, hv, fix⟩ := exists_fixed hn
    obtain ⟨x, z, hz, hx⟩ := R.state_ray g hv
    have p : ∀ Q : Proj ℂ H4, x.prob [Q] = ‖Q.1 v‖ ^ 2 := by
      intro Q
      rw [R.prob_vec, hx, map_smul, norm_smul, hz, one_mul]; rfl
    exact ⟨x, by rw [p, fix, hv, one_pow], fun hm => by rw [p]; exact prob hn hm hv fix⟩
  have same : ∀ {Y Z : Proj ℂ H4}, W.Same Y Z → ∀ x : W.State, x.prob [Y] = x.prob [Z] := by
    intro Y Z h x
    obtain ⟨w, _, hx⟩ := x.2
    show x.1 [Y] = x.1 [Z]
    rw [hx, hx, show W.P (w ++ [Y]) = W.P (w ++ [Z]) from h w []]
  have openIn : ∀ Y ∈ S, ∃ x : W.State, OpenIn x Y := by
    rintro _ ⟨n, hn, rfl⟩
    obtain ⟨m, hm, o⟩ := exists_orth n hn
    obtain ⟨x, _, hx⟩ := state hm
    have h1 := hx hn
    rw [real_inner_comm, o] at h1
    have h2 := x.prob_one (Q n hn)
    exact ⟨x, by rw [h1]; norm_num, by rw [h1] at h2; linarith⟩
  have rank : 3 ≤ Module.rank ℂ H4 := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have alone : W.NothingAlone :=
    (R.one.nothing_alone_tfae.1.out 3 1 : W.ThreeStates R.ans ↔ _).1 (R.three rank)
  refine ⟨S, fun Y Z => (1 + ⟪ν Y, ν Z⟫_ℝ) / 2, ν, ⟨?_, openIn, ?_, ?_⟩, fun Y hY => (hν Y hY).1,
    fun m hm => ?_, fun _ _ _ _ => rfl, fun Y hY => alone.2 Y (openIn Y hY), fun B hB => ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact ⟨-n, by rw [norm_neg, hn], Subtype.ext (Q_neg n hn).symm⟩
  · have b1 : ‖(EuclideanSpace.single 0 1 : E5)‖ = 1 := by rw [PiLp.norm_single]; simp
    obtain ⟨m, hm, o⟩ := exists_orth _ b1
    refine ⟨_, ⟨_, b1, rfl⟩, _, ⟨_, hm, rfl⟩, fun h => ?_⟩
    obtain ⟨x, h1, hx⟩ := state b1
    have h2 := hx hm
    rw [o] at h2
    have h3 := x.prob_one (Q m hm)
    rcases h with ⟨k, -⟩ | ⟨k, -⟩
    · have := same k x; rw [h1, h2] at this; norm_num at this
    · have := same k x; rw [h1] at this; linarith
  · intro Y hY Z hZ x hx
    obtain ⟨hn, e1⟩ := hν Y hY
    obtain ⟨hm, e2⟩ := hν Z hZ
    have fix : (Q (ν Y) hn).1 (R.vec x) = R.vec x := by
      have := (R.certain_iff x Y).1 hx
      rw [e1] at this; exact this
    rw [R.prob_vec]
    conv_lhs => rw [e2]
    exact prob hn hm (R.norm_vec x) fix
  · obtain ⟨h, k⟩ := hν (Q m hm) ⟨m, hm, rfl⟩
    exact ⟨_, ⟨m, hm, rfl⟩, (Q_inj hm h k).symm⟩
  · -- what commutes with all of them is a number
    let ψ := Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ)
    have com : ∀ n : E5, ‖n‖ = 1 → ψ.symm B.1 * M n = M n * ψ.symm B.1 := by
      intro n hn
      have h1 : B.1 * (Q n hn).1 = (Q n hn).1 * B.1 :=
        (R.noOrder_iff B (Q n hn)).1 (hB _ ⟨n, hn, rfl⟩)
      have h2 : B.1 * op n = op n * B.1 := by
        ext1 v
        have h3 : B.1 ((2⁻¹ : ℂ) • (v + op n v)) = (2⁻¹ : ℂ) • (B.1 v + op n (B.1 v)) :=
          congrArg (fun A : H4 →L[ℂ] H4 => A v) h1
        rw [map_smul, map_add] at h3
        exact add_left_cancel (smul_right_injective _ (inv_ne_zero (two_ne_zero (α := ℂ))) h3)
      have h4 := congrArg ψ.symm h2
      rw [map_mul, map_mul, show ψ.symm (op n) = M n from ψ.symm_apply_apply _] at h4
      exact h4
    have k := commutant com
    set c := ψ.symm B.1 0 0
    have k3 := proj_twice B.2 e
    have ev : ∀ v, B.1 v = c • v := fun v => by
      have h1 : B.1 = ψ (c • 1) := by rw [← k]; exact (ψ.apply_symm_apply B.1).symm
      have h2 : ψ (c • 1) = c • (1 : H4 →L[ℂ] H4) := by rw [map_smul, map_one]
      exact congrArg (fun A : H4 →L[ℂ] H4 => A v) (h1.trans h2)
    rw [ev, ev, smul_smul] at k3
    have e0 : e ≠ 0 := by rintro rfl; rw [norm_zero] at he; exact zero_ne_one he
    have k4 : (c * c - c) • e = 0 := by rw [sub_smul, k3, sub_self]
    have k5 := (smul_eq_zero.1 k4).resolve_right e0
    have k6 : c * (c - 1) = 0 := by linear_combination k5
    refine (R.trivial_iff B).2 ?_
    show B.1 = 0 ∨ B.1 = 1
    rcases mul_eq_zero.1 k6 with h | h
    · left; ext1 v; rw [ev, h, zero_smul]; rfl
    · right; ext1 v; rw [ev, sub_eq_zero.1 h, one_smul]; rfl

end ChainLaw.Ball
