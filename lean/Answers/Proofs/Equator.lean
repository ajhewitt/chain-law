import Answers.Proofs.OctonionWorld

/-!
# The cases of `Answers.from_premise1` exclude one another

On the sphere of the states between two states `a` and `c` take three points of the equator that are
at right angles to one another.  Over `ℍ` and in the octonion plane there are such points, over `ℝ` and
`ℂ` there are none, not even nearly.  So a world that is quaternionic or octonionic is neither real
nor complex, and what `Answers.what_order_tells` says of each kind holds for every world of that kind.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion

universe u

namespace ChainLaw

/-- The numbers for the two poles `0`, `1` and three points `2`, `3`, `4` of the equator. -/
def pattern (i j : Fin 5) : ℝ := if i = j then 1 else if i.1 + j.1 = 1 then 0 else 1 / 2

/-- Five states with nearly these transition probabilities. -/
def World.Five {A : Type*} (W : World A) (ans : W.State → A) : Prop :=
  ∃ s : Fin 5 → W.State, ∀ i j, |(s i).prob [ans (s j)] - pattern i j| < 1 / 10 ^ 8

/-! ### Not over `ℝ` and `ℂ` -/

/-- Three vectors of the plane cannot be nearly unit vectors that are nearly orthogonal. -/
theorem no_three_near {p1 q1 p2 q2 p3 q3 : ℝ} (h1 : |p1 ^ 2 + q1 ^ 2 - 1| ≤ 1 / 5)
    (h2 : |p2 ^ 2 + q2 ^ 2 - 1| ≤ 1 / 5) (h3 : |p3 ^ 2 + q3 ^ 2 - 1| ≤ 1 / 5)
    (h12 : |p1 * p2 + q1 * q2| ≤ 1 / 5) (h13 : |p1 * p3 + q1 * q3| ≤ 1 / 5)
    (h23 : |p2 * p3 + q2 * q3| ≤ 1 / 5) : False := by
  have d12 : (p1 * q2 - q1 * p2) ^ 2 =
    (p1 ^ 2 + q1 ^ 2) * (p2 ^ 2 + q2 ^ 2) - (p1 * p2 + q1 * q2) ^ 2 := by ring
  have d13 : (p1 * q3 - q1 * p3) ^ 2 =
    (p1 ^ 2 + q1 ^ 2) * (p3 ^ 2 + q3 ^ 2) - (p1 * p3 + q1 * q3) ^ 2 := by ring
  have d : (p1 * q2 - q1 * p2) * (p1 * q3 - q1 * p3) =
    (p1 ^ 2 + q1 ^ 2) * (p2 * p3 + q2 * q3) - (p1 * p2 + q1 * q2) * (p1 * p3 + q1 * q3) := by ring
  generalize p1 ^ 2 + q1 ^ 2 = a at *
  generalize p2 ^ 2 + q2 ^ 2 = b at *
  generalize p3 ^ 2 + q3 ^ 2 = c at *
  generalize p1 * p2 + q1 * q2 = x at *
  generalize p1 * p3 + q1 * q3 = y at *
  generalize p2 * p3 + q2 * q3 = z at *
  generalize p1 * q2 - q1 * p2 = D at *
  generalize p1 * q3 - q1 * p3 = E at *
  have ha := abs_le.1 h1; have hb := abs_le.1 h2; have hc := abs_le.1 h3
  have sx : x ^ 2 ≤ 1 / 25 := by rw [← sq_abs]; nlinarith [abs_nonneg x]
  have sy : y ^ 2 ≤ 1 / 25 := by rw [← sq_abs]; nlinarith [abs_nonneg y]
  have b12 : 3 / 5 ≤ D ^ 2 := by rw [d12]; nlinarith
  have b13 : 3 / 5 ≤ E ^ 2 := by rw [d13]; nlinarith
  have bd : |D * E| ≤ 7 / 25 := by
    rw [d]
    calc |a * z - x * y| ≤ |a * z| + |x * y| := abs_sub _ _
      _ = |a| * |z| + |x| * |y| := by rw [abs_mul, abs_mul]
      _ ≤ 6 / 5 * (1 / 5) + 1 / 5 * (1 / 5) := by
        have : |a| ≤ 6 / 5 := abs_le.2 ⟨by linarith, by linarith⟩
        gcongr
      _ = 7 / 25 := by norm_num
  have s1 : (D * E) ^ 2 ≤ (7 / 25) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) bd 2
  have s2 : 3 / 5 * (3 / 5) ≤ (D * E) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul b12 b13 (by norm_num) (sq_nonneg _)
  norm_num at s1 s2; linarith

section

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- The point of the equator that belongs to a vector `v`, for the poles `C` and `B`. -/
def eq (C B v : H) : 𝕜 := 2 * ((starRingEnd 𝕜) ⟪C, v⟫_𝕜 * ⟪B, v⟫_𝕜)

theorem eq_unit {C B v : H} (h1 : |‖⟪C, v⟫_𝕜‖ ^ 2 - 1 / 2| ≤ 1 / 10 ^ 8)
    (h2 : |‖⟪B, v⟫_𝕜‖ ^ 2 - 1 / 2| ≤ 1 / 10 ^ 8) :
    |RCLike.re (eq C B v : 𝕜) ^ 2 + RCLike.im (eq C B v : 𝕜) ^ 2 - 1| ≤ 1 / 5 := by
  have e : RCLike.re (eq C B v : 𝕜) ^ 2 + RCLike.im (eq C B v : 𝕜) ^ 2 =
      4 * (‖⟪C, v⟫_𝕜‖ ^ 2 * ‖⟪B, v⟫_𝕜‖ ^ 2) := by
    have : ‖(eq C B v : 𝕜)‖ ^ 2 = 4 * (‖⟪C, v⟫_𝕜‖ ^ 2 * ‖⟪B, v⟫_𝕜‖ ^ 2) := by
      unfold eq
      rw [norm_mul, norm_mul, RCLike.norm_conj, mul_pow, mul_pow]; norm_num
    rw [← this, RCLike.norm_sq_eq_def]; ring
  rw [e]
  generalize ‖⟪C, v⟫_𝕜‖ ^ 2 = x at *
  generalize ‖⟪B, v⟫_𝕜‖ ^ 2 = y at *
  rw [abs_le] at *
  constructor <;> nlinarith

theorem eq_perp {C B s t : H} (nC : ‖C‖ = 1) (nB : ‖B‖ = 1) (ns : ‖s‖ = 1) (nt : ‖t‖ = 1)
    (h0 : ‖⟪C, B⟫_𝕜‖ ^ 2 ≤ 1 / 10 ^ 8)
    (h1 : |‖⟪C, s⟫_𝕜‖ ^ 2 - 1 / 2| ≤ 1 / 10 ^ 8) (h2 : |‖⟪B, s⟫_𝕜‖ ^ 2 - 1 / 2| ≤ 1 / 10 ^ 8)
    (h3 : |‖⟪C, t⟫_𝕜‖ ^ 2 - 1 / 2| ≤ 1 / 10 ^ 8) (h4 : |‖⟪B, t⟫_𝕜‖ ^ 2 - 1 / 2| ≤ 1 / 10 ^ 8)
    (h5 : |‖⟪t, s⟫_𝕜‖ ^ 2 - 1 / 2| ≤ 1 / 10 ^ 8) :
    |RCLike.re (eq C B s : 𝕜) * RCLike.re (eq C B t : 𝕜) +
      RCLike.im (eq C B s : 𝕜) * RCLike.im (eq C B t : 𝕜)| ≤ 1 / 5 := by
  set α := ⟪C, s⟫_𝕜 with hα
  set β := ⟪B, s⟫_𝕜 with hβ
  set γ := ⟪C, t⟫_𝕜 with hγ
  set δ := ⟪B, t⟫_𝕜 with hδ
  set κ := ⟪C, B⟫_𝕜 with hκ
  let ρ : H := t - (γ • C + δ • B)
  have CC : ⟪C, C⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, nC]; simp
  have BB : ⟪B, B⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, nB]; simp
  have tt : ⟪t, t⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, nt]; simp
  have BC : ⟪B, C⟫_𝕜 = (starRingEnd 𝕜) κ := (inner_conj_symm _ _).symm
  have tC : ⟪t, C⟫_𝕜 = (starRingEnd 𝕜) γ := (inner_conj_symm _ _).symm
  have tB : ⟪t, B⟫_𝕜 = (starRingEnd 𝕜) δ := (inner_conj_symm _ _).symm
  -- what is not on the line of the poles is small
  have small : ‖ρ‖ ≤ 1 / 70 := by
    have e : ⟪ρ, ρ⟫_𝕜 = 1 - ((starRingEnd 𝕜) γ * γ + (starRingEnd 𝕜) δ * δ) +
        ((starRingEnd 𝕜) γ * δ * κ + (starRingEnd 𝕜) ((starRingEnd 𝕜) γ * δ * κ)) := by
      simp only [ρ, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, CC, BB, tt, BC, tC, tB, ← hγ, ← hδ, ← hκ, map_mul, RCLike.conj_conj]
      ring
    have e2 : ‖ρ‖ ^ 2 = 1 - (‖γ‖ ^ 2 + ‖δ‖ ^ 2) + 2 * RCLike.re ((starRingEnd 𝕜) γ * δ * κ) := by
      have := congrArg RCLike.re e
      rw [inner_self_eq_norm_sq] at this
      rw [this, RCLike.conj_mul, RCLike.conj_mul, RCLike.add_conj]
      simp only [map_add, map_sub, RCLike.one_re]
      norm_cast
    have k : ‖κ‖ ≤ 1 / 10 ^ 4 := by
      refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 (h0.trans (by norm_num))
    have g1 : ‖γ‖ ≤ 1 := by
      have := norm_inner_le_norm (𝕜 := 𝕜) C t; rwa [nC, nt, one_mul] at this
    have d1 : ‖δ‖ ≤ 1 := by
      have := norm_inner_le_norm (𝕜 := 𝕜) B t; rwa [nB, nt, one_mul] at this
    have r : RCLike.re ((starRingEnd 𝕜) γ * δ * κ) ≤ 1 / 10 ^ 4 := by
      refine (RCLike.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      calc ‖γ‖ * ‖δ‖ * ‖κ‖ ≤ 1 * 1 * (1 / 10 ^ 4) := by gcongr
        _ = 1 / 10 ^ 4 := by norm_num
    have a3 := abs_le.1 h3
    have a4 := abs_le.1 h4
    refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 ?_
    rw [e2]; norm_num at a3 a4 r ⊢; linarith
  set r := ⟪ρ, s⟫_𝕜 with hr
  have r1 : ‖r‖ ≤ 1 / 70 := by
    have := norm_inner_le_norm (𝕜 := 𝕜) ρ s
    rw [ns, mul_one] at this; exact this.trans small
  set m := (starRingEnd 𝕜) γ * α + (starRingEnd 𝕜) δ * β with hm
  have e1 : ⟪t, s⟫_𝕜 = m + r := by
    simp only [hr, ρ, inner_sub_left, inner_add_left, inner_smul_left, ← hα, ← hβ, hm]; ring
  rw [e1] at h5
  have n1 : ‖m + r‖ ≤ 1 := by
    rw [← e1]; have := norm_inner_le_norm (𝕜 := 𝕜) t s; rwa [nt, ns, one_mul] at this
  have n2 : ‖m‖ ≤ ‖m + r‖ + 1 / 70 := by
    calc ‖m‖ = ‖m + r - r‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖m + r‖ + ‖r‖ := norm_sub_le _ _
      _ ≤ _ := by gcongr
  have n3 : ‖m + r‖ ≤ ‖m‖ + 1 / 70 := (norm_add_le _ _).trans (by gcongr)
  have e3 : |‖m‖ ^ 2 - 1 / 2| ≤ 1 / 30 := by
    have a5 := abs_le.1 h5
    have p0 := norm_nonneg m
    have p1 := norm_nonneg (m + r)
    rw [abs_le]; norm_num at a5 ⊢
    constructor <;> nlinarith
  have e4 : RCLike.re (eq C B s : 𝕜) * RCLike.re (eq C B t : 𝕜) +
      RCLike.im (eq C B s : 𝕜) * RCLike.im (eq C B t : 𝕜) =
        2 * (‖m‖ ^ 2 - ‖α‖ ^ 2 * ‖γ‖ ^ 2 - ‖β‖ ^ 2 * ‖δ‖ ^ 2) := by
    unfold eq
    rw [← hα, ← hβ, ← hγ, ← hδ, hm]
    simp only [RCLike.norm_sq_eq_def, map_add, RCLike.mul_re, RCLike.mul_im, RCLike.conj_re,
      RCLike.conj_im, RCLike.ofNat_re, RCLike.ofNat_im]
    ring
  rw [e4]
  generalize ‖m‖ ^ 2 = x at *
  generalize ‖α‖ ^ 2 = a at *
  generalize ‖β‖ ^ 2 = b at *
  generalize ‖γ‖ ^ 2 = c at *
  generalize ‖δ‖ ^ 2 = d at *
  rw [abs_le] at *
  constructor <;> nlinarith

end

namespace World

variable {A : Type*} {W : World A} {ans : W.State → A}

/-- Over `ℝ` and `ℂ` there are no such five states. -/
theorem Rep.not_five {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {e : H} {Qh : A → H →L[𝕜] H} (R : Rep W e Qh)
    (O : W.Premise1 ans) : ¬ W.Five ans := by
  rintro ⟨s, h⟩
  have born : ∀ s t : W.State, s.prob [ans t] = ‖⟪R.vec t, R.vec s⟫_𝕜‖ ^ 2 := by
    intro s t
    rw [← R.prob_ans]
    have h := O.same_of_certain (Q := ans t) (R := R.ans t) fun s => by
      rw [O.certain, R.one.certain]
    obtain ⟨w, _, hs⟩ := s.2
    show s.1 [ans t] = s.1 [R.ans t]
    rw [hs, hs, show W.P (w ++ [ans t]) = W.P (w ++ [R.ans t]) from h w []]
  simp only [born] at h
  have n := fun i => R.norm_vec (s i)
  have hh : ∀ i j, |‖⟪R.vec (s j), R.vec (s i)⟫_𝕜‖ ^ 2 - pattern i j| ≤ 1 / 10 ^ 8 :=
    fun i j => (h i j).le
  have h0 : ‖⟪R.vec (s 0), R.vec (s 1)⟫_𝕜‖ ^ 2 ≤ 1 / 10 ^ 8 := by
    have := hh 1 0
    rw [show pattern 1 0 = 0 from rfl, sub_zero] at this
    exact (le_abs_self _).trans this
  have hc : ∀ i : Fin 5, pattern i 0 = 1 / 2 → |‖⟪R.vec (s 0), R.vec (s i)⟫_𝕜‖ ^ 2 - 1 / 2| ≤ 1 / 10 ^ 8 :=
    fun i hi => hi ▸ hh i 0
  have hb : ∀ i : Fin 5, pattern i 1 = 1 / 2 → |‖⟪R.vec (s 1), R.vec (s i)⟫_𝕜‖ ^ 2 - 1 / 2| ≤ 1 / 10 ^ 8 :=
    fun i hi => hi ▸ hh i 1
  have hp : ∀ i j : Fin 5, pattern i j = 1 / 2 →
      |‖⟪R.vec (s j), R.vec (s i)⟫_𝕜‖ ^ 2 - 1 / 2| ≤ 1 / 10 ^ 8 := fun i j hi => hi ▸ hh i j
  have v : ∀ i j : Fin 5, i ≠ j → i.1 + j.1 ≠ 1 → pattern i j = 1 / 2 := fun i j h1 h2 => by
    unfold pattern; rw [if_neg h1, if_neg h2]
  have c2 := hc 2 (v _ _ (by decide) (by decide))
  have c3 := hc 3 (v _ _ (by decide) (by decide))
  have c4 := hc 4 (v _ _ (by decide) (by decide))
  have b2 := hb 2 (v _ _ (by decide) (by decide))
  have b3 := hb 3 (v _ _ (by decide) (by decide))
  have b4 := hb 4 (v _ _ (by decide) (by decide))
  exact no_three_near (eq_unit c2 b2) (eq_unit c3 b3) (eq_unit c4 b4)
    (eq_perp (n 0) (n 1) (n 2) (n 3) h0 c2 b2 c3 b3 (hp 2 3 (v _ _ (by decide) (by decide))))
    (eq_perp (n 0) (n 1) (n 2) (n 4) h0 c2 b2 c4 b4 (hp 2 4 (v _ _ (by decide) (by decide))))
    (eq_perp (n 0) (n 1) (n 3) (n 4) h0 c3 b3 c4 b4 (hp 3 4 (v _ _ (by decide) (by decide))))

end World

/-! ### In a dense set there are points near to given ones -/

theorem near_dense {T : Type*} [TopologicalSpace T] {D : Set T} (hD : Dense D) {g : T → T → ℝ}
    (t : Fin 5 → T) (hg : ∀ i j, ContinuousAt (fun q : T × T => g q.1 q.2) (t i, t j)) :
    ∃ s : Fin 5 → T, (∀ i, s i ∈ D) ∧ ∀ i j, |g (s i) (s j) - g (t i) (t j)| < 1 / 10 ^ 8 := by
  have d : Dense (Set.pi Set.univ fun _ : Fin 5 => D) := dense_pi _ fun _ _ => hD
  have n : ∀ i j, {s : Fin 5 → T | |g (s i) (s j) - g (t i) (t j)| < 1 / 10 ^ 8} ∈ nhds t := by
    intro i j
    have c : ContinuousAt (fun s : Fin 5 → T => (s i, s j)) t :=
      ((continuous_apply i).prodMk (continuous_apply j)).continuousAt
    have c2 : ContinuousAt (fun s : Fin 5 → T => g (s i) (s j)) t :=
      ContinuousAt.comp (f := fun s : Fin 5 → T => (s i, s j)) (g := fun q : T × T => g q.1 q.2)
        (hg i j) c
    have := Metric.tendsto_nhds.1 c2 (1 / 10 ^ 8) (by norm_num)
    exact this
  have n' : {s : Fin 5 → T | ∀ i j, |g (s i) (s j) - g (t i) (t j)| < 1 / 10 ^ 8} ∈ nhds t := by
    simp only [Set.ofPred_forall]
    exact Filter.iInter_mem.2 fun i => Filter.iInter_mem.2 fun j => n i j
  obtain ⟨s, h1, h2⟩ := d.inter_nhds_nonempty n'
  exact ⟨s, fun i => h1 i (Set.mem_univ _), h2⟩

/-! ### Over `ℍ` -/

/-- The four units of the quaternions. -/
def unitq : Fin 4 → ℍ := ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (R : RightMul ℍ H)

/-- The part of `v` along the ray of `w`, squared, times `|w|²`. -/
def raySq (w v : H) : ℝ := ∑ k, ⟪R.rt (unitq k) w, v⟫_ℝ ^ 2

theorem dot_eq (p q : ℍ) : RightMul.dot p q = p.re * q.re + p.imI * q.imI + p.imJ * q.imJ + p.imK * q.imK := by
  unfold RightMul.dot
  have n : ∀ x : ℍ, ‖x‖ ^ 2 = x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 + x.imK ^ 2 := fun x => by
    rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  rw [n, n, n, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add]; ring

theorem raySq_rt (w : H) (q : ℍ) : raySq R w (R.rt q w) = ‖w‖ ^ 4 * ‖q‖ ^ 2 := by
  have n : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
    rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  unfold raySq
  simp only [R.inner_dot, dot_eq, Fin.sum_univ_four, n]
  simp only [unitq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Quaternion.re_one,
    Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]
  ring

theorem raySq_perp {w v : H} (h : R.Perp w v) : raySq R w v = 0 := by
  unfold raySq
  exact Finset.sum_eq_zero fun k _ => by rw [h]; norm_num

/-- It is given by the projection on the ray. -/
theorem raySq_proj [CompleteSpace H] {P : H →L[ℝ] H} (hP : IsStarProjection P) {w : H}
    (hw : ∀ x, P x = x ↔ ∃ q, x = R.rt q w) (x : H) : raySq R w x = ‖w‖ ^ 2 * ‖P x‖ ^ 2 := by
  have idem : P (P x) = P x := congrArg (fun B : H →L[ℝ] H => B x) hP.isIdempotentElem.eq
  have sym : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := by
    intro x y
    have h := hP.isSelfAdjoint
    rw [ContinuousLinearMap.isSelfAdjoint_iff'] at h
    conv_lhs => rw [← h]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  obtain ⟨q, hq⟩ := (hw _).1 idem
  have e1 : raySq R w x = raySq R w (R.rt q w) := by
    unfold raySq
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hq, ← sym, (hw _).2 ⟨_, rfl⟩]
  rw [e1, raySq_rt, hq, R.norm]; ring

/-- The transition probability of two rays. -/
def rayP (v w : H) : ℝ := raySq R w v / (‖w‖ ^ 2 * ‖v‖ ^ 2)

theorem rayP_cont {v w : H} (hv : v ≠ 0) (hw : w ≠ 0) :
    ContinuousAt (fun q : H × H => rayP R q.1 q.2) (v, w) := by
  unfold rayP raySq
  refine ContinuousAt.div ?_ ?_ ?_
  · refine Continuous.continuousAt (continuous_finsetSum _ fun k _ => ?_)
    exact (((R.continuous _).comp continuous_snd).inner continuous_fst).pow 2
  · fun_prop
  · exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 hw)) (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))

end

namespace World

variable {A : Type*} {W : World A} {ans : W.State → A}

/-- The transition probability of two states is that of their rays. -/
theorem RightRep.rayP {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {R : RightMul ℍ H} {e : H} {Qh : A → H →L[ℝ] H} (h : RightRep W R e Qh) (O : W.Premise1 ans)
    {L M : List A} (hL : 0 < (own W).prob L) (hM : 0 < (own W).prob M) {k l : ℍ} (hk : k ≠ 0)
    (hl : l ≠ 0) : ((own W).run L hL).prob [ans ((own W).run M hM)] =
      rayP R (R.rt k (apply Qh L e)) (R.rt l (apply Qh M e)) := by
  set v := apply Qh L e with hv
  set w := apply Qh M e with hw
  have nz : ∀ {L : List A}, 0 < (own W).prob L → apply Qh L e ≠ 0 := by
    intro L hL k
    have : 0 < W.P L := hL
    rw [h.born, k, norm_zero] at this; norm_num at this
  have hv0 : v ≠ 0 := nz hL
  have hw0 : w ≠ 0 := nz hM
  -- probabilities after a sequence
  have pr : ∀ {L : List A} (hL : 0 < (own W).prob L) (Q : A),
      ((own W).run L hL).prob [Q] = ‖Qh Q (apply Qh L e)‖ ^ 2 / ‖apply Qh L e‖ ^ 2 := by
    intro L hL Q
    rw [State.run_prob]
    show W.P (L ++ [Q]) / W.P L = _
    rw [h.born, h.born, apply_append]; rfl
  -- the question for the ray of `w`
  obtain ⟨Q, hQ⟩ := h.ray M hw0
  have idem : ∀ x, Qh Q (Qh Q x) = Qh Q x := fun x =>
    congrArg (fun B : H →L[ℝ] H => B x) (h.proj Q).isIdempotentElem.eq
  have sym : ∀ x y, ⟪Qh Q x, y⟫_ℝ = ⟪x, Qh Q y⟫_ℝ := by
    intro x y
    have h := (h.proj Q).isSelfAdjoint
    rw [ContinuousLinearMap.isSelfAdjoint_iff'] at h
    conv_lhs => rw [← h]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have hwn : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hw0)
  -- it is the question of the state
  have own' : ∀ z : W.State, z.prob [Q] = 1 ↔ z.prob [ans ((own W).run M hM)] = 1 := by
    have fixed : ((own W).run M hM).prob [Q] = 1 := by
      rw [pr, (hQ _).2 ⟨1, (R.one _).symm⟩, div_self hwn]
    intro z
    rw [O.certain]
    constructor
    · intro hz
      obtain ⟨N, hN, hz'⟩ := z.2
      have hN' : 0 < (own W).prob N := hN
      have ez : z = (own W).run N hN' := State.ext hz'
      rw [ez] at hz ⊢
      rw [pr] at hz
      have n0 : ‖apply Qh N e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (nz hN'))
      rw [div_eq_one_iff_eq n0] at hz
      have fix : Qh Q (apply Qh N e) = apply Qh N e := by
        rw [← sub_eq_zero, ← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero, norm_sub_sq_real, sym, ← hz,
          ← real_inner_self_eq_norm_sq (Qh Q _), sym, idem]
        have : ⟪apply Qh N e, Qh Q (apply Qh N e)⟫_ℝ = ‖Qh Q (apply Qh N e)‖ ^ 2 := by
          rw [← idem, ← sym, idem, real_inner_self_eq_norm_sq]
        rw [this]; ring
      obtain ⟨q, hq⟩ := (hQ _).1 fix
      have hq0 : ‖q‖ ^ 2 ≠ 0 := by
        intro k
        rw [hq, R.norm, mul_pow, k, mul_zero] at n0; exact n0 rfl
      have lin : ∀ (u : List A) (y : H), apply Qh u (R.rt q y) = R.rt q (apply Qh u y) := by
        intro u
        induction u with
        | nil => intro y; rfl
        | cons B u ih => intro y; show apply Qh u (Qh B _) = _; rw [h.lin, ih]; rfl
      refine State.ext fun u => ?_
      rw [State.run_prob, State.run_prob]
      show W.P (N ++ u) / W.P N = W.P (M ++ u) / W.P M
      rw [h.born, h.born, h.born, h.born, apply_append, apply_append, hq, lin, R.norm, R.norm, mul_pow,
        mul_pow, mul_div_mul_right _ _ hq0]
    · rintro rfl; exact fixed
  have same := O.same_of_certain own'
  have e2 : ((own W).run L hL).prob [ans ((own W).run M hM)] = ((own W).run L hL).prob [Q] := by
    rw [State.run_prob, State.run_prob]
    congr 1
    exact (same L []).symm
  -- a multiple of `w` has the same ray
  have hQ' : ∀ x, Qh Q x = x ↔ ∃ q, x = R.rt q (R.rt l w) := fun x => (hQ x).trans
    ⟨fun ⟨q, hq⟩ => ⟨l⁻¹ * q, by rw [← R.mul, mul_inv_cancel_left₀ hl, hq]⟩,
      fun ⟨q, hq⟩ => ⟨l * q, by rw [R.mul, hq]⟩⟩
  have kn : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hk)
  have ln : ‖l‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hl)
  have hvn : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv0)
  rw [e2, pr]
  unfold ChainLaw.rayP
  rw [raySq_proj R (h.proj Q) hQ', h.lin, R.norm, R.norm, R.norm, mul_div_mul_left _ _
    (by rw [mul_pow]; exact mul_ne_zero hwn ln), mul_pow, mul_pow, mul_div_mul_right _ _ kn]

/-- Over `ℍ` there are five such states. -/
theorem RightRep.five {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {R : RightMul ℍ H} {e : H} {Qh : A → H →L[ℝ] H} (h : RightRep W R e Qh) (h3 : R.Three)
    (O : W.Premise1 ans) : W.Five ans := by
  obtain ⟨f₁, f₂, f₃, n1, n2, -, o⟩ := h3
  set c := ‖f₁‖⁻¹ • f₁ with hc
  set a := ‖f₂‖⁻¹ • f₂ with ha
  have nc : ‖c‖ = 1 := by
    rw [hc, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 n1)]
  have na : ‖a‖ = 1 := by
    rw [ha, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 n2)]
  have ca : R.Perp c a := fun q => by
    rw [hc, ha, map_smul, real_inner_smul_left, real_inner_smul_right, (o q).1, mul_zero, mul_zero]
  -- the five rays
  let comb : ℍ → ℍ → H := fun p q => R.rt p c + R.rt q a
  have ip : ∀ p q p' q', ⟪comb p q, comb p' q'⟫_ℝ = RightMul.dot p p' + RightMul.dot q q' := by
    intro p q p' q'
    show ⟪R.rt p c + R.rt q a, R.rt p' c + R.rt q' a⟫_ℝ = _
    rw [inner_add_left, inner_add_right, inner_add_right, R.inner_dot, R.inner_dot, ca.rt, ca.symm.rt,
      nc, na]; ring
  have nr : ∀ p q, ‖comb p q‖ ^ 2 = RightMul.dot p p + RightMul.dot q q := fun p q => by
    rw [← real_inner_self_eq_norm_sq, ip]
  have mul : ∀ p q k, R.rt k (comb p q) = comb (p * k) (q * k) := fun p q k => by
    show R.rt k (R.rt p c + R.rt q a) = _
    rw [map_add, ← R.mul, ← R.mul]
  let p : Fin 5 → ℍ := ![1, 0, 1, 1, 1]
  let q : Fin 5 → ℍ := ![0, 1, 1, unitq 1, unitq 2]
  let t : Fin 5 → H := fun i => comb (p i) (q i)
  have val : ∀ i j, ChainLaw.rayP R (t i) (t j) = pattern i j := by
    intro i j
    unfold ChainLaw.rayP raySq
    simp only [t, mul, ip, nr, dot_eq, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Fin.sum_univ_four, pattern]
    fin_cases i <;> fin_cases j <;> simp [p, q, unitq] <;> norm_num
  have t0 : ∀ i, t i ≠ 0 := fun i k => by
    have := val i i
    unfold ChainLaw.rayP at this
    rw [k, norm_zero] at this
    norm_num [pattern] at this
  obtain ⟨s, s1, s2⟩ := near_dense h.dense t fun i j => rayP_cont R (t0 i) (t0 j)
  -- they are near to states
  have s0 : ∀ i, s i ≠ 0 := fun i k => by
    have := s2 i i
    rw [val, k] at this
    unfold ChainLaw.rayP at this
    rw [norm_zero] at this
    norm_num [pattern] at this
  choose L l hl using s1
  have l0 : ∀ i, l i ≠ 0 := fun i k => s0 i (by rw [hl, k, map_zero]; rfl)
  have pos : ∀ i, 0 < (own W).prob (L i) := fun i => by
    show 0 < W.P (L i)
    rw [h.born]
    have : apply Qh (L i) e ≠ 0 := fun k => s0 i (by rw [hl, k, map_zero])
    have := norm_pos_iff.2 this
    positivity
  refine ⟨fun i => (own W).run (L i) (pos i), fun i j => ?_⟩
  rw [h.rayP O (pos i) (pos j) (l0 i) (l0 j), ← hl, ← hl, ← val]
  exact s2 i j

end World

/-! ### In the octonion plane -/

theorem OP2.p_cont : Continuous fun q : OP2 × OP2 => q.1.p q.2 := by
  have c : Continuous OP2.x := continuous_induced_dom
  have e : ∀ i j, Continuous fun X : OP2 => X.x i j := fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp c)
  unfold OP2.p
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((e i j).comp continuous_fst).inner ((e i j).comp continuous_snd)

namespace World

variable {A : Type*} {W : World A} {ans : W.State → A}

/-- In the octonion plane there are five such states. -/
theorem OctonionRep.five {Φ : W.State → OP2} (h : W.OctonionRep ans Φ) : W.Five ans := by
  obtain ⟨i, j, hi, hj, i1, j1, ij⟩ := quat_units
  have nm : ∀ q : ℍ, ‖q‖ = 1 → ‖Oct.mk q 0‖ = 1 := fun q hq => by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [Oct.sq]; show ‖q‖ ^ 2 + ‖(0 : ℍ)‖ ^ 2 = _; rw [hq, norm_zero]; norm_num
  have ip : ∀ p q : ℍ, ⟪Oct.mk p 0, Oct.mk q 0⟫_ℝ = ⟪p, q⟫_ℝ := fun p q => by
    rw [WithLp.prod_inner_apply]
    show ⟪p, q⟫_ℝ + ⟪(0 : ℍ), (0 : ℍ)⟫_ℝ = _
    rw [inner_zero_left, add_zero]
  let x := Pt.half _ (nm 1 norm_one)
  let y := Pt.half _ (nm i hi)
  let z := Pt.half _ (nm j hj)
  let t : Fin 5 → Pt := ![Pt.o, Pt.o1, x, y, z]
  have xy : x.p y = 1 / 2 := by rw [Pt.half_p, ip, i1, add_zero]
  have xz : x.p z = 1 / 2 := by rw [Pt.half_p, ip, j1, add_zero]
  have yz : y.p z = 1 / 2 := by rw [Pt.half_p, ip, ij, add_zero]
  have val : ∀ i j, (t i).p (t j) = pattern i j := by
    have self : ∀ s : Pt, s.p s = 1 := Pt.p_self
    have up : ∀ m n : Fin 5, m < n → (t m).p (t n) = pattern m n := by
      intro m n hij
      fin_cases m <;> fin_cases n <;> first
        | exact absurd hij (by decide)
        | skip
      · exact (Pt.p_comm _ _).trans (Pt.p_o _)
      · exact (Pt.p_comm _ _).trans (Pt.half_o _ (nm 1 norm_one))
      · exact (Pt.p_comm _ _).trans (Pt.half_o _ (nm i hi))
      · exact (Pt.p_comm _ _).trans (Pt.half_o _ (nm j hj))
      · exact (Pt.p_comm _ _).trans (Pt.half_o1 _ (nm 1 norm_one))
      · exact (Pt.p_comm _ _).trans (Pt.half_o1 _ (nm i hi))
      · exact (Pt.p_comm _ _).trans (Pt.half_o1 _ (nm j hj))
      · exact xy
      · exact xz
      · exact yz
    have sym : ∀ i j, pattern i j = pattern j i := fun i j => by
      by_cases h : i = j
      · rw [h]
      · unfold pattern; rw [if_neg h, if_neg (Ne.symm h), add_comm]
    intro i j
    rcases lt_trichotomy i j with h | rfl | h
    · exact up i j h
    · rw [self]; unfold pattern; rw [if_pos rfl]
    · rw [Pt.p_comm, up j i h, sym]
  obtain ⟨s, s1, s2⟩ := near_dense (D := Set.range Φ) h.dense (g := fun X Y => X.p Y)
    (fun i => (t i).toOP2) fun i j => OP2.p_cont.continuousAt
  choose u hu using s1
  refine ⟨u, fun i j => ?_⟩
  rw [h.born, hu, hu, ← val, ← Pt.toOP2_p]
  exact s2 i j

end World

/-! ### The rows of the table -/

namespace World

variable {A : Type u} {W : World A} {ans : W.State → A}

/-- With such states the table has the row of `ℍ` or `𝕆`: the order of two noes matters, and that of two round
    trips too. -/
theorem Premise1.closing_row (H : W.Premise1 ans) (five : W.Five ans) {a b c : W.State} (ab : Excludes ans a b)
    (ac : Excludes ans a c) (bc : Excludes ans b c) :
    OrderCanMatter ans a b c ∧ ¬ RoundTripsExchange ans a b c := by
  rcases H.space ⟨a, b, c, ab, ac, bc⟩ with
    ⟨⟨_, _, _, _, _, _, R, -⟩, -⟩ | ⟨⟨_, _, _, _, _, _, R, -⟩, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd five (R.not_five H)
  · exact absurd five (R.not_five H)
  · exact h a b c ab ac bc
  · exact h a b c ab ac bc

/-- In a complex world the order of two noes can matter, and any two round trips can be exchanged. -/
theorem Premise1.complex_row (H : W.Premise1 ans) (C : W.IsComplex) {a b c : W.State} (ab : Excludes ans a b)
    (ac : Excludes ans a c) (bc : Excludes ans b c) : OrderCanMatter ans a b c ∧ RoundTripsExchange ans a b c := by
  obtain ⟨_, _, _, _, e, Qh, R, -⟩ := C
  obtain ⟨h1, h2⟩ := R.two_all ((excludes_choice H R.one).1 ab) ((excludes_choice H R.one).1 ac)
    ((excludes_choice H R.one).1 bc)
  exact ⟨can_choice R.one H h1, exchange_choice R.one H h2⟩

/-- **`Answers.all_round_trips`**: what (2) says of one round trip holds for all. -/
theorem Premise1.all_round_trips (H : W.Premise1 ans) (H2 : W.Premise2 ans) {a b c : W.State} (ab : Excludes ans a b)
    (ac : Excludes ans a c) (bc : Excludes ans b c) : OrderCanMatter ans a b c ∧ RoundTripsExchange ans a b c :=
  H.complex_row (forward ⟨ans, H, H2⟩) ab ac bc

/-- So where some round trips cannot be exchanged, none in which the order of the two noes matters in a state can be exchanged
    there with all those that begin with the same no. -/
theorem Premise1.none_exchanges (H : W.Premise1 ans) {a b c : W.State} (ab : Excludes ans a b) (ac : Excludes ans a c)
    (bc : Excludes ans b c) (h : OrderCanMatter ans a b c ∧ ¬ RoundTripsExchange ans a b c) :
    OrderCanMatter ans a b c ∧ ∀ x y z, Between ans a c x → Between ans a b y → Between ans a b z →
      OrderMatters ans b x y z → ∃ r, Between ans a b r ∧ ¬ Exchange x (noes ans [y, z] b) (noes ans [y, r] b) := by
  refine ⟨h.1, fun x y z hx hy hz om => ?_⟩
  by_contra k
  push Not at k
  exact h.2 (H.all_round_trips ⟨a, b, c, x, y, z, ⟨ab, ac, bc⟩, hx, hy, hz, om, k⟩ ab ac bc).2

/-- **`Answers.what_order_tells`, for every world of each kind.** -/
theorem Premise1.rows (H : W.Premise1 ans) {a b c : W.State} (ab : Excludes ans a b)
    (ac : Excludes ans a c) (bc : Excludes ans b c) :
    (W.IsReal → ¬ OrderCanMatter ans a b c ∧ RoundTripsExchange ans a b c) ∧
    (W.IsComplex → OrderCanMatter ans a b c ∧ RoundTripsExchange ans a b c) ∧
    (W.IsQuaternionic → OrderCanMatter ans a b c ∧ ∀ x y z, Between ans a c x → Between ans a b y → Between ans a b z →
      OrderMatters ans b x y z → ∃ r, Between ans a b r ∧ ¬ Exchange x (noes ans [y, z] b) (noes ans [y, r] b)) ∧
    (W.IsOctonionic ans → OrderCanMatter ans a b c ∧ ∀ x y z, Between ans a c x → Between ans a b y → Between ans a b z →
      OrderMatters ans b x y z → ∃ r, Between ans a b r ∧ ¬ Exchange x (noes ans [y, z] b) (noes ans [y, r] b)) := by
  refine ⟨?_, fun C => H.complex_row C ab ac bc, ?_, ?_⟩
  · rintro ⟨_, _, _, _, e, Qh, R, -⟩
    obtain ⟨h1, h2⟩ := R.real_row ((excludes_choice H R.one).1 ab) ((excludes_choice H R.one).1 ac)
      ((excludes_choice H R.one).1 bc)
    exact ⟨fun h => h1 (can_choice H R.one h), exchange_choice R.one H h2⟩
  · rintro ⟨_, _, _, _, R, e, Qh, h, h3⟩
    exact H.none_exchanges ab ac bc (H.closing_row (h.five h3 H) ab ac bc)
  · rintro ⟨Φ, h⟩
    exact H.none_exchanges ab ac bc (H.closing_row h.five ab ac bc)

end World

end ChainLaw
