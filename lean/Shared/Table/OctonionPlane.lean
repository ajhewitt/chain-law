import Shared.Table.Hurwitz

/-!
# The octonion plane

The octonions are an algebra in which lengths multiply (`Oct.num`), so the definition is the right
one.  A unit vector `(t, α, β)` with real `t` gives a point of the octonion plane, `v v*`
(`OP2.ray`), and every point comes from such a vector (`OP2.exists_ray`).
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion

namespace ChainLaw

theorem quat_sq (q : ℍ) : ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := by
  rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']

theorem Oct.sq (x : Oct) : ‖x‖ ^ 2 = ‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 x

/-- **In the octonions lengths multiply.** -/
theorem Oct.norm_mul (x y : Oct) : ‖Oct.mul x y‖ = ‖x‖ * ‖y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, Oct.sq, Oct.sq x, Oct.sq y]
  show ‖x.fst * y.fst - star y.snd * x.snd‖ ^ 2 + ‖y.snd * x.fst + x.snd * star y.fst‖ ^ 2 = _
  simp only [quat_sq, Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
    Quaternion.imK_sub, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
    Quaternion.imK_add, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

theorem Oct.ext {x y : Oct} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

/-- The octonions as an algebra in which lengths multiply. -/
def Oct.num : LengthMul Oct where
  mul := LinearMap.mk₂ ℝ Oct.mul
    (fun x x' y => Oct.ext
      (show (x.fst + x'.fst) * y.fst - star y.snd * (x.snd + x'.snd) =
        (x.fst * y.fst - star y.snd * x.snd) + (x'.fst * y.fst - star y.snd * x'.snd) by
          rw [add_mul, mul_add]; abel)
      (show y.snd * (x.fst + x'.fst) + (x.snd + x'.snd) * star y.fst =
        (y.snd * x.fst + x.snd * star y.fst) + (y.snd * x'.fst + x'.snd * star y.fst) by
          rw [add_mul, mul_add]; abel))
    (fun r x y => Oct.ext
      (show (r • x.fst) * y.fst - star y.snd * (r • x.snd) =
        r • (x.fst * y.fst - star y.snd * x.snd) by
          rw [smul_mul_assoc, mul_smul_comm, smul_sub])
      (show y.snd * (r • x.fst) + (r • x.snd) * star y.fst =
        r • (y.snd * x.fst + x.snd * star y.fst) by
          rw [smul_mul_assoc, mul_smul_comm, smul_add]))
    (fun x y y' => Oct.ext
      (show x.fst * (y.fst + y'.fst) - star (y.snd + y'.snd) * x.snd =
        (x.fst * y.fst - star y.snd * x.snd) + (x.fst * y'.fst - star y'.snd * x.snd) by
          rw [mul_add, star_add, add_mul]; abel)
      (show (y.snd + y'.snd) * x.fst + x.snd * star (y.fst + y'.fst) =
        (y.snd * x.fst + x.snd * star y.fst) + (y'.snd * x.fst + x.snd * star y'.fst) by
          rw [star_add, mul_add, add_mul]; abel))
    (fun r x y => Oct.ext
      (show x.fst * (r • y.fst) - star (r • y.snd) * x.snd =
        r • (x.fst * y.fst - star y.snd * x.snd) by
          rw [Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_sub])
      (show (r • y.snd) * x.fst + x.snd * star (r • y.fst) =
        r • (y.snd * x.fst + x.snd * star y.fst) by
          rw [Quaternion.star_smul, smul_mul_assoc, mul_smul_comm, smul_add]))
  one := Oct.mk 1 0
  one_mul x := Oct.ext
    (show 1 * x.fst - star x.snd * 0 = x.fst by rw [one_mul, mul_zero, sub_zero])
    (show x.snd * 1 + 0 * star x.fst = x.snd by rw [mul_one, zero_mul, add_zero])
  mul_one x := Oct.ext
    (show x.fst * 1 - star 0 * x.snd = x.fst by rw [mul_one, star_zero, zero_mul, sub_zero])
    (show 0 * x.fst + x.snd * star 1 = x.snd by rw [star_one, mul_one, zero_mul, zero_add])
  norm_one := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [Oct.sq]
    show ‖(1 : ℍ)‖ ^ 2 + ‖(0 : ℍ)‖ ^ 2 = 1 ^ 2
    rw [norm_one, norm_zero]; norm_num
  norm_mul := Oct.norm_mul

theorem Oct.num_mul (x y : Oct) : Oct.num.mul x y = Oct.mul x y := rfl

theorem Oct.num_conj (x : Oct) : Oct.num.conj x = Oct.conj x := by
  have h : ⟪x, Oct.mk 1 0⟫_ℝ = x.fst.re := by
    rw [WithLp.prod_inner_apply]
    show ⟪x.fst, (1 : ℍ)⟫_ℝ + ⟪x.snd, (0 : ℍ)⟫_ℝ = _
    rw [inner_zero_right, add_zero, Quaternion.inner_def, star_one, mul_one]
  unfold LengthMul.conj
  show (2 * ⟪x, Oct.mk 1 0⟫_ℝ) • Oct.mk 1 0 - x = _
  rw [h]
  refine Oct.ext ?_ ?_
  · show (2 * x.fst.re) • (1 : ℍ) - x.fst = star x.fst
    ext <;> simp; ring
  · show (2 * x.fst.re) • (0 : ℍ) - x.snd = -x.snd
    rw [smul_zero, zero_sub]

/-! ### Rays -/

namespace OP2

/-- The vector `(t, α, β)`. -/
def vec (t : ℝ) (α β : Oct) : Fin 3 → Oct := ![t • Oct.num.one, α, β]

/-- In a product `(x ȳ)(y z̄)` the middle can be taken out if one of the three is real or two of them
    are the same. -/
theorem middle {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] (C : LengthMul K)
    (x y z : K) : (∃ r : ℝ, x = r • C.one) ∨ (∃ r : ℝ, y = r • C.one) ∨ (∃ r : ℝ, z = r • C.one) ∨
      x = y ∨ y = z ∨ x = z →
    C.mul (C.mul x (C.conj y)) (C.mul y (C.conj z)) = ‖y‖ ^ 2 • C.mul x (C.conj z) := by
  -- `x̄(x y) = |x|² y` and its mirror image
  have l1 : ∀ x y, C.mul (C.conj x) (C.mul x y) = ‖x‖ ^ 2 • y := by
    intro x y
    have h := C.alt_left x x y
    rw [real_inner_self_eq_norm_sq] at h
    have : (2 : ℝ) • (C.mul (C.conj x) (C.mul x y) - ‖x‖ ^ 2 • y) = 0 := by
      linear_combination (norm := module) h
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left two_ne_zero)
  have l2 : ∀ x y, C.mul (C.mul y x) (C.conj x) = ‖x‖ ^ 2 • y := by
    intro x y
    have h := C.alt_right x x y
    rw [real_inner_self_eq_norm_sq] at h
    have : (2 : ℝ) • (C.mul (C.mul y x) (C.conj x) - ‖x‖ ^ 2 • y) = 0 := by
      linear_combination (norm := module) h
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left two_ne_zero)
  have nc : ∀ x, ‖C.conj x‖ ^ 2 = ‖x‖ ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, C.conj_inner, C.conj_conj, real_inner_self_eq_norm_sq]
  have l3 : ∀ x y, C.mul (C.mul x (C.conj y)) y = ‖y‖ ^ 2 • x := by
    intro x y
    have := l2 (C.conj y) x
    rwa [C.conj_conj, nc] at this
  have l4 : ∀ x : K, C.mul x (C.conj x) = ‖x‖ ^ 2 • C.one := by
    intro x
    have := l2 x C.one
    rwa [C.one_mul] at this
  have cr : ∀ r : ℝ, C.conj (r • C.one) = r • C.one := fun r => by rw [C.conj_smul, C.conj_one]
  rintro (⟨r, rfl⟩ | ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl | rfl | rfl)
  · simp only [map_smul, LinearMap.smul_apply, C.one_mul]
    rw [l1]; module
  · rw [cr, norm_smul, C.norm_one]
    simp only [map_smul, LinearMap.smul_apply, C.one_mul, C.mul_one, smul_smul]
    rw [_root_.mul_one, Real.norm_eq_abs, sq_abs, pow_two]
  · rw [cr]
    simp only [map_smul, C.mul_one]
    rw [l3]; module
  · rw [l4, map_smul, LinearMap.smul_apply, C.one_mul]
  · rw [l4, map_smul, C.mul_one]
  · have : C.mul y (C.conj x) = C.conj (C.mul x (C.conj y)) := by rw [C.conj_mul, C.conj_conj]
    rw [this, l4, l4, C.norm_mul, mul_pow, nc, smul_smul, mul_comm]

/-- **The ray of a unit vector** `v = (t, α, β)` with real `t`: the matrix `v v*`. -/
def ray (t : ℝ) (α β : Oct) (h : t ^ 2 + ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) : OP2 where
  x i j := Oct.num.mul (vec t α β i) (Oct.num.conj (vec t α β j))
  herm i j := by rw [← Oct.num_conj, Oct.num.conj_mul, Oct.num.conj_conj]
  idem i j := by
    have n : ∑ k, ‖vec t α β k‖ ^ 2 = 1 := by
      rw [Fin.sum_univ_three]
      show ‖t • Oct.num.one‖ ^ 2 + ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1
      rw [norm_smul, Oct.num.norm_one, mul_one, Real.norm_eq_abs, sq_abs, h]
    have m : ∀ k, Oct.mul (Oct.num.mul (vec t α β i) (Oct.num.conj (vec t α β k)))
        (Oct.num.mul (vec t α β k) (Oct.num.conj (vec t α β j))) =
        ‖vec t α β k‖ ^ 2 • Oct.num.mul (vec t α β i) (Oct.num.conj (vec t α β j)) := by
      intro k
      refine middle Oct.num _ _ _ ?_
      by_cases hi : i = 0
      · subst hi; exact Or.inl ⟨t, rfl⟩
      by_cases hk : k = 0
      · subst hk; exact Or.inr (Or.inl ⟨t, rfl⟩)
      by_cases hj : j = 0
      · subst hj; exact Or.inr (Or.inr (Or.inl ⟨t, rfl⟩))
      have : i = k ∨ k = j ∨ i = j := by omega
      rcases this with rfl | rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    rw [Finset.sum_congr rfl fun k _ => m k, ← Finset.sum_smul, n, one_smul]
  trace := by
    have l4 : ∀ x : Oct, Oct.num.mul x (Oct.num.conj x) = ‖x‖ ^ 2 • Oct.num.one := by
      intro x
      have h := Oct.num.alt_right x x Oct.num.one
      rw [real_inner_self_eq_norm_sq, Oct.num.one_mul] at h
      have : (2 : ℝ) • (Oct.num.mul x (Oct.num.conj x) - ‖x‖ ^ 2 • Oct.num.one) = 0 := by
        linear_combination (norm := module) h
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left two_ne_zero)
    rw [Finset.sum_congr rfl fun i _ => l4 _, ← Finset.sum_smul, Fin.sum_univ_three]
    show (‖t • Oct.num.one‖ ^ 2 + ‖α‖ ^ 2 + ‖β‖ ^ 2) • Oct.num.one = Oct.mk 1 0
    rw [norm_smul, Oct.num.norm_one, mul_one, Real.norm_eq_abs, sq_abs, h, one_smul]; rfl

/-- The transition probability of two rays. -/
theorem ray_p (t s : ℝ) (α β γ δ : Oct) (h : t ^ 2 + ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1)
    (h' : s ^ 2 + ‖γ‖ ^ 2 + ‖δ‖ ^ 2 = 1) : (ray t α β h).p (ray s γ δ h') =
      t ^ 2 * s ^ 2 + 2 * (t * s) * (⟪α, γ⟫_ℝ + ⟪β, δ⟫_ℝ) + (‖α‖ ^ 2 * ‖γ‖ ^ 2 + ‖β‖ ^ 2 * ‖δ‖ ^ 2 +
        2 * ⟪Oct.num.mul α (Oct.num.conj β), Oct.num.mul γ (Oct.num.conj δ)⟫_ℝ) := by
  have cc : ∀ x y : Oct, ⟪Oct.num.conj x, Oct.num.conj y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
    rw [Oct.num.conj_inner, Oct.num.conj_conj]
  have sw : ∀ x y z w : Oct, ⟪Oct.num.mul x (Oct.num.conj y), Oct.num.mul z (Oct.num.conj w)⟫_ℝ =
      ⟪Oct.num.mul y (Oct.num.conj x), Oct.num.mul w (Oct.num.conj z)⟫_ℝ := by
    intro x y z w
    rw [← cc, Oct.num.conj_mul, Oct.num.conj_mul, Oct.num.conj_conj, Oct.num.conj_conj]
  have cr : ∀ r : ℝ, Oct.num.conj (r • Oct.num.one) = r • Oct.num.one := fun r => by
    rw [Oct.num.conj_smul, Oct.num.conj_one]
  have dd : ∀ x y : Oct, ⟪Oct.num.mul x (Oct.num.conj x), Oct.num.mul y (Oct.num.conj y)⟫_ℝ =
      ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
    intro x y
    have l4 : ∀ x : Oct, Oct.num.mul x (Oct.num.conj x) = ‖x‖ ^ 2 • Oct.num.one := by
      intro x
      have h := Oct.num.alt_right x x Oct.num.one
      rw [real_inner_self_eq_norm_sq, Oct.num.one_mul] at h
      have : (2 : ℝ) • (Oct.num.mul x (Oct.num.conj x) - ‖x‖ ^ 2 • Oct.num.one) = 0 := by
        linear_combination (norm := module) h
      exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left two_ne_zero)
    rw [l4, l4, real_inner_smul_left, real_inner_smul_right, Oct.num.one_one, mul_one]
  have nt : ∀ r : ℝ, ‖r • Oct.num.one‖ ^ 2 = r ^ 2 := fun r => by
    rw [norm_smul, Oct.num.norm_one, mul_one, Real.norm_eq_abs, sq_abs]
  have tm : ∀ (r q : ℝ) (x y : Oct), ⟪Oct.num.mul x (Oct.num.conj (r • Oct.num.one)),
      Oct.num.mul y (Oct.num.conj (q • Oct.num.one))⟫_ℝ = r * q * ⟪x, y⟫_ℝ := by
    intro r q x y
    rw [cr, cr, map_smul, map_smul, Oct.num.mul_one, Oct.num.mul_one, real_inner_smul_left,
      real_inner_smul_right]; ring
  unfold p
  simp only [Fin.sum_univ_three]
  show ⟪Oct.num.mul (t • Oct.num.one) (Oct.num.conj (t • Oct.num.one)),
        Oct.num.mul (s • Oct.num.one) (Oct.num.conj (s • Oct.num.one))⟫_ℝ +
      ⟪Oct.num.mul (t • Oct.num.one) (Oct.num.conj α),
        Oct.num.mul (s • Oct.num.one) (Oct.num.conj γ)⟫_ℝ +
      ⟪Oct.num.mul (t • Oct.num.one) (Oct.num.conj β),
        Oct.num.mul (s • Oct.num.one) (Oct.num.conj δ)⟫_ℝ +
      (⟪Oct.num.mul α (Oct.num.conj (t • Oct.num.one)),
        Oct.num.mul γ (Oct.num.conj (s • Oct.num.one))⟫_ℝ +
      ⟪Oct.num.mul α (Oct.num.conj α), Oct.num.mul γ (Oct.num.conj γ)⟫_ℝ +
      ⟪Oct.num.mul α (Oct.num.conj β), Oct.num.mul γ (Oct.num.conj δ)⟫_ℝ) +
      (⟪Oct.num.mul β (Oct.num.conj (t • Oct.num.one)),
        Oct.num.mul δ (Oct.num.conj (s • Oct.num.one))⟫_ℝ +
      ⟪Oct.num.mul β (Oct.num.conj α), Oct.num.mul δ (Oct.num.conj γ)⟫_ℝ +
      ⟪Oct.num.mul β (Oct.num.conj β), Oct.num.mul δ (Oct.num.conj δ)⟫_ℝ) = _
  rw [sw (t • Oct.num.one) α, sw (t • Oct.num.one) β, sw β α]
  simp only [dd, tm, nt]
  ring

/-! ### Every point is a ray, and the rays with `t ≠ 0` are dense -/

theorem ext' {X Y : OP2} (h : ∀ i j, X.x i j = Y.x i j) : X = Y := by
  cases X; cases Y
  congr
  exact funext fun i => funext fun j => h i j

theorem num_sq (x : Oct) : Oct.num.mul x (Oct.num.conj x) = ‖x‖ ^ 2 • Oct.num.one := by
  have h := Oct.num.alt_right x x Oct.num.one
  rw [real_inner_self_eq_norm_sq, Oct.num.one_mul] at h
  have : (2 : ℝ) • (Oct.num.mul x (Oct.num.conj x) - ‖x‖ ^ 2 • Oct.num.one) = 0 := by
    linear_combination (norm := module) h
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left two_ne_zero)

/-- Every point of the octonion plane is the ray of a vector `(t, α, β)` with real `t`. -/
theorem exists_ray (X : OP2) : ∃ t α β h, X = ray t α β h := by
  have herm : ∀ i j, X.x j i = Oct.num.conj (X.x i j) := fun i j => by
    rw [Oct.num_conj]; exact X.herm i j
  have cr : ∀ r : ℝ, Oct.num.conj (r • Oct.num.one) = r • Oct.num.one := fun r => by
    rw [Oct.num.conj_smul, Oct.num.conj_one]
  -- the numbers on the diagonal
  have diag : ∀ i, X.x i i = ⟪X.x i i, Oct.num.one⟫_ℝ • Oct.num.one := by
    intro i
    have h := herm i i
    unfold LengthMul.conj at h
    have e : (2 : ℝ) • (X.x i i - ⟪X.x i i, Oct.num.one⟫_ℝ • Oct.num.one) = 0 := by
      linear_combination (norm := module) h
    exact sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left two_ne_zero)
  set d : Fin 3 → ℝ := fun i => ⟪X.x i i, Oct.num.one⟫_ℝ with hd
  have inj : ∀ {r s : ℝ}, r • Oct.num.one = s • Oct.num.one → r = s := by
    intro r s h
    have := congrArg (fun x : Oct => ⟪x, Oct.num.one⟫_ℝ) h
    simpa only [real_inner_smul_left, Oct.num.one_one, mul_one] using this
  have sum : d 0 + d 1 + d 2 = 1 := by
    have h := X.trace
    rw [Fin.sum_univ_three, diag 0, diag 1, diag 2, ← add_smul, ← add_smul] at h
    refine inj (h.trans ?_)
    rw [one_smul]; rfl
  have sq : ∀ i, ‖X.x i 0‖ ^ 2 + ‖X.x i 1‖ ^ 2 + ‖X.x i 2‖ ^ 2 = d i := by
    intro i
    have h := X.idem i i
    rw [Fin.sum_univ_three, herm i 0, herm i 1, herm i 2, ← Oct.num_mul, ← Oct.num_mul,
      ← Oct.num_mul, num_sq, num_sq, num_sq, ← add_smul, ← add_smul, diag i] at h
    exact inj h
  have nd : ∀ i, ‖X.x i i‖ ^ 2 = d i ^ 2 := fun i => by
    rw [diag i, norm_smul, Oct.num.norm_one, mul_one, Real.norm_eq_abs, sq_abs]
  have nc : ∀ i j, ‖X.x j i‖ ^ 2 = ‖X.x i j‖ ^ 2 := fun i j => by
    rw [herm i j, ← real_inner_self_eq_norm_sq, Oct.num.conj_inner, Oct.num.conj_conj,
      real_inner_self_eq_norm_sq]
  have s0 := sq 0
  have s1 := sq 1
  have s2 := sq 2
  rw [nd 0] at s0
  rw [nd 1, nc 0 1] at s1
  rw [nd 2, nc 0 2, nc 1 2] at s2
  have a : ‖X.x 0 1‖ ^ 2 = d 0 * d 1 := by
    have e : d 2 = 1 - d 0 - d 1 := by linarith
    rw [e] at s2; nlinarith
  have b : ‖X.x 0 2‖ ^ 2 = d 0 * d 2 := by
    have e : d 1 = 1 - d 0 - d 2 := by linarith
    rw [e] at s1; nlinarith
  have c : ‖X.x 1 2‖ ^ 2 = d 1 * d 2 := by
    have e : d 0 = 1 - d 1 - d 2 := by linarith
    rw [e] at s0; nlinarith
  have pos : ∀ i, 0 ≤ d i := fun i => by rw [← sq i]; positivity
  -- it is enough to compare the diagonal and three entries
  have build : ∀ t α β (h : t ^ 2 + ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1), t ^ 2 = d 0 → ‖α‖ ^ 2 = d 1 →
      ‖β‖ ^ 2 = d 2 → t • α = X.x 1 0 → t • β = X.x 2 0 →
      Oct.num.mul α (Oct.num.conj β) = X.x 1 2 → X = ray t α β h := by
    intro t α β h h0 h1 h2 h3 h4 h5
    have r00 : (ray t α β h).x 0 0 = X.x 0 0 := by
      show Oct.num.mul (t • Oct.num.one) (Oct.num.conj (t • Oct.num.one)) = _
      rw [num_sq, norm_smul, Oct.num.norm_one, mul_one, Real.norm_eq_abs, sq_abs, h0, ← diag]
    have r11 : (ray t α β h).x 1 1 = X.x 1 1 := by
      show Oct.num.mul α (Oct.num.conj α) = _
      rw [num_sq, h1, ← diag]
    have r22 : (ray t α β h).x 2 2 = X.x 2 2 := by
      show Oct.num.mul β (Oct.num.conj β) = _
      rw [num_sq, h2, ← diag]
    have r10 : (ray t α β h).x 1 0 = X.x 1 0 := by
      show Oct.num.mul α (Oct.num.conj (t • Oct.num.one)) = _
      rw [cr, map_smul, Oct.num.mul_one, h3]
    have r20 : (ray t α β h).x 2 0 = X.x 2 0 := by
      show Oct.num.mul β (Oct.num.conj (t • Oct.num.one)) = _
      rw [cr, map_smul, Oct.num.mul_one, h4]
    have r12 : (ray t α β h).x 1 2 = X.x 1 2 := h5
    have op : ∀ i j, (ray t α β h).x i j = X.x i j → (ray t α β h).x j i = X.x j i := by
      intro i j e; rw [(ray t α β h).herm i j, X.herm i j, e]
    refine ext' fun i j => ?_
    fin_cases i <;> fin_cases j
    exacts [r00.symm, (op 1 0 r10).symm, (op 2 0 r20).symm, r10.symm, r11.symm, r12.symm, r20.symm,
      (op 1 2 r12).symm, r22.symm]
  have nr : ∀ (r : ℝ) (x : Oct), ‖r • x‖ ^ 2 = r ^ 2 * ‖x‖ ^ 2 := fun r x => by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  by_cases d0 : d 0 = 0
  · -- the point is on the line of the coordinates `1` and `2`
    have z1 : X.x 1 0 = 0 := by
      have : ‖X.x 1 0‖ ^ 2 = 0 := by rw [nc 0 1, a, d0, zero_mul]
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have z2 : X.x 2 0 = 0 := by
      have : ‖X.x 2 0‖ ^ 2 = 0 := by rw [nc 0 2, b, d0, zero_mul]
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    by_cases d1 : d 1 = 0
    · have d2 : d 2 = 1 := by linarith
      have z3 : X.x 1 2 = 0 := by
        have : ‖X.x 1 2‖ ^ 2 = 0 := by rw [c, d1, zero_mul]
        exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      have h : (0 : ℝ) ^ 2 + ‖(0 : Oct)‖ ^ 2 + ‖Oct.num.one‖ ^ 2 = 1 := by
        rw [norm_zero, Oct.num.norm_one]; norm_num
      exact ⟨0, 0, Oct.num.one, h, build _ _ _ h (by rw [d0]; norm_num) (by rw [d1, norm_zero]; norm_num)
        (by rw [d2, Oct.num.norm_one]; norm_num) (by rw [z1, zero_smul]) (by rw [z2, zero_smul])
        (by rw [z3, map_zero, LinearMap.zero_apply])⟩
    · have r0 : Real.sqrt (d 1) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (pos 1) (Ne.symm d1))).ne'
      have rr : Real.sqrt (d 1) ^ 2 = d 1 := Real.sq_sqrt (pos 1)
      have n1 : ‖Real.sqrt (d 1) • Oct.num.one‖ ^ 2 = d 1 := by
        rw [nr, rr, Oct.num.norm_one]; ring
      have n2 : ‖(Real.sqrt (d 1))⁻¹ • Oct.num.conj (X.x 1 2)‖ ^ 2 = d 2 := by
        rw [nr, ← herm, nc 1 2, c, inv_pow, rr, ← mul_assoc, inv_mul_cancel₀ d1, one_mul]
      have h : (0 : ℝ) ^ 2 + ‖Real.sqrt (d 1) • Oct.num.one‖ ^ 2 +
          ‖(Real.sqrt (d 1))⁻¹ • Oct.num.conj (X.x 1 2)‖ ^ 2 = 1 := by rw [n1, n2]; linarith
      exact ⟨0, _, _, h, build _ _ _ h (by rw [d0]; norm_num) n1 n2 (by rw [z1, zero_smul])
        (by rw [z2, zero_smul]) (by
          rw [Oct.num.conj_smul, Oct.num.conj_conj, map_smul, map_smul, LinearMap.smul_apply,
            Oct.num.one_mul, smul_smul, inv_mul_cancel₀ r0, one_smul])⟩
  · have r0 : Real.sqrt (d 0) ≠ 0 := (Real.sqrt_pos.2 (lt_of_le_of_ne (pos 0) (Ne.symm d0))).ne'
    have rr : Real.sqrt (d 0) ^ 2 = d 0 := Real.sq_sqrt (pos 0)
    have n1 : ‖(Real.sqrt (d 0))⁻¹ • X.x 1 0‖ ^ 2 = d 1 := by
      rw [nr, nc 0 1, a, inv_pow, rr, ← mul_assoc, inv_mul_cancel₀ d0, one_mul]
    have n2 : ‖(Real.sqrt (d 0))⁻¹ • X.x 2 0‖ ^ 2 = d 2 := by
      rw [nr, nc 0 2, b, inv_pow, rr, ← mul_assoc, inv_mul_cancel₀ d0, one_mul]
    have h : Real.sqrt (d 0) ^ 2 + ‖(Real.sqrt (d 0))⁻¹ • X.x 1 0‖ ^ 2 +
        ‖(Real.sqrt (d 0))⁻¹ • X.x 2 0‖ ^ 2 = 1 := by rw [n1, n2, rr]; exact sum
    refine ⟨_, _, _, h, build _ _ _ h rr n1 n2 (by rw [smul_smul, mul_inv_cancel₀ r0, one_smul])
      (by rw [smul_smul, mul_inv_cancel₀ r0, one_smul]) ?_⟩
    have k := X.idem 1 2
    rw [Fin.sum_univ_three, ← Oct.num_mul, ← Oct.num_mul, ← Oct.num_mul, diag 1, diag 2, map_smul,
      LinearMap.smul_apply, Oct.num.one_mul, map_smul, Oct.num.mul_one] at k
    have k2 : Oct.num.mul (X.x 1 0) (X.x 0 2) = d 0 • X.x 1 2 := by
      have e : d 0 = 1 - d 1 - d 2 := by linarith
      rw [e]
      show _ = (1 - ⟪X.x 1 1, Oct.num.one⟫_ℝ - ⟪X.x 2 2, Oct.num.one⟫_ℝ) • X.x 1 2
      linear_combination (norm := module) k
    rw [Oct.num.conj_smul, ← herm, map_smul, map_smul, LinearMap.smul_apply, k2, smul_smul, smul_smul]
    have : (Real.sqrt (d 0))⁻¹ * (Real.sqrt (d 0))⁻¹ * d 0 = 1 := by
      rw [← pow_two, inv_pow, rr, inv_mul_cancel₀ d0]
    rw [this, one_smul]

theorem continuous_mul : Continuous fun p : Oct × Oct => Oct.num.mul p.1 p.2 := by
  have h : Continuous fun p : Oct × Oct => LinearMap.toContinuousLinearMap (Oct.num.mul p.1) p.2 := by
    have h1 : Continuous fun p : Oct × Oct =>
        LinearMap.toContinuousLinearMap (Oct.num.mul p.1) :=
      ((LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ Oct.num.mul).continuous_of_finiteDimensional).comp
        continuous_fst
    exact h1.clm_apply continuous_snd
  exact h

theorem continuous_conj : Continuous Oct.num.conj := by
  show Continuous fun x : Oct => (2 * ⟪x, Oct.num.one⟫_ℝ) • Oct.num.one - x
  fun_prop

/-- The matrix `v v* / |v|²` of the vector `(s, α, β)`. -/
def quot (p : ℝ × Oct × Oct) (i j : Fin 3) : Oct :=
  (p.1 ^ 2 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2)⁻¹ •
    Oct.num.mul (vec p.1 p.2.1 p.2.2 i) (Oct.num.conj (vec p.1 p.2.1 p.2.2 j))

theorem quot_continuousAt (p : ℝ × Oct × Oct) (h : p.1 ^ 2 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2 ≠ 0) :
    ContinuousAt quot p := by
  have cv : ∀ i, Continuous fun p : ℝ × Oct × Oct => vec p.1 p.2.1 p.2.2 i := by
    intro i
    fin_cases i
    · show Continuous fun p : ℝ × Oct × Oct => p.1 • Oct.num.one
      fun_prop
    · exact continuous_snd.fst
    · exact continuous_snd.snd
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  have c1 : ContinuousAt (fun p : ℝ × Oct × Oct => (p.1 ^ 2 + ‖p.2.1‖ ^ 2 + ‖p.2.2‖ ^ 2)⁻¹) p :=
    ContinuousAt.inv₀ (Continuous.continuousAt (by fun_prop)) h
  have c2 : ContinuousAt (fun p : ℝ × Oct × Oct =>
      Oct.num.mul (vec p.1 p.2.1 p.2.2 i) (Oct.num.conj (vec p.1 p.2.1 p.2.2 j))) p :=
    (continuous_mul.comp ((cv i).prodMk (continuous_conj.comp (cv j)))).continuousAt
  exact c1.smul c2

/-- The point with the coordinates `(s, α, β)`, `s ≠ 0`, that need not be normed. -/
theorem quot_ray {t : ℝ} {α β : Oct} (h : t ^ 2 + ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) {r : ℝ} (hr : r ≠ 0) :
    quot (r * t, r • α, r • β) = (ray t α β h).x := by
  funext i j
  have v : ∀ i, vec (r * t) (r • α) (r • β) i = r • vec t α β i := by
    intro i
    fin_cases i
    · exact mul_smul _ _ _
    · rfl
    · rfl
  have n : ((r * t) ^ 2 + ‖r • α‖ ^ 2 + ‖r • β‖ ^ 2)⁻¹ * r * r = 1 := by
    have : (r * t) ^ 2 + ‖r • α‖ ^ 2 + ‖r • β‖ ^ 2 = r * r := by
      rw [norm_smul, norm_smul, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_add,
        ← mul_add, h]; ring
    rw [this, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hr hr)]
  show ((r * t) ^ 2 + ‖r • α‖ ^ 2 + ‖r • β‖ ^ 2)⁻¹ • Oct.num.mul (vec (r * t) (r • α) (r • β) i)
    (Oct.num.conj (vec (r * t) (r • α) (r • β) j)) = Oct.num.mul _ _
  rw [v, v, Oct.num.conj_smul, map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul, n,
    one_smul]

/-- **The points with coordinates from a dense set are dense in the octonion plane.** -/
theorem dense_of {D : Set (Oct × Oct)} (hD : Dense D) {S : Set OP2}
    (h : ∀ p ∈ D, ∃ X ∈ S, X.x = quot (1, p)) : Dense S := by
  have ind : Topology.IsInducing OP2.x := ⟨rfl⟩
  intro X
  rw [ind.closure_eq_preimage_closure_image]
  show X.x ∈ closure (OP2.x '' S)
  -- all points with `t ≠ 0`
  have one : ∀ p : Oct × Oct, quot (1, p) ∈ closure (OP2.x '' S) := by
    intro p
    have c : ContinuousAt (fun p : Oct × Oct => quot (1, p)) p :=
      ContinuousAt.comp (f := fun p : Oct × Oct => ((1 : ℝ), p)) (g := quot)
        (quot_continuousAt (1, p) (by
          show (1 : ℝ) ^ 2 + ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 ≠ 0
          positivity))
        (by fun_prop)
    refine closure_mono ?_ (mem_closure_image (f := fun p : Oct × Oct => quot (1, p)) c (hD p))
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨Y, hY, e⟩ := h q hq
    exact ⟨Y, hY, e⟩
  have two : ∀ (t : ℝ) (α β : Oct), t ≠ 0 → quot (t, α, β) ∈ closure (OP2.x '' S) := by
    intro t α β ht
    have n : t ^ 2 + ‖α‖ ^ 2 + ‖β‖ ^ 2 ≠ 0 := by positivity
    convert one (t⁻¹ • α, t⁻¹ • β) using 1
    funext i j
    have v : ∀ i, vec t α β i = t • vec 1 (t⁻¹ • α) (t⁻¹ • β) i := by
      intro i
      fin_cases i
      · show t • Oct.num.one = t • ((1 : ℝ) • Oct.num.one)
        rw [one_smul]
      · show α = t • (t⁻¹ • α)
        rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
      · show β = t • (t⁻¹ • β)
        rw [smul_smul, mul_inv_cancel₀ ht, one_smul]
    show (t ^ 2 + ‖α‖ ^ 2 + ‖β‖ ^ 2)⁻¹ • Oct.num.mul (vec t α β i) (Oct.num.conj (vec t α β j)) =
      ((1 : ℝ) ^ 2 + ‖t⁻¹ • α‖ ^ 2 + ‖t⁻¹ • β‖ ^ 2)⁻¹ • Oct.num.mul _ _
    rw [v, v, Oct.num.conj_smul, map_smul, map_smul, LinearMap.smul_apply, smul_smul, smul_smul]
    congr 1
    rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
  obtain ⟨t, α, β, n, rfl⟩ := exists_ray X
  rw [← quot_ray n one_ne_zero, one_mul, one_smul, one_smul]
  by_cases ht : t = 0
  · subst ht
    have c : ContinuousAt (fun s : ℝ => quot (s, α, β)) 0 :=
      ContinuousAt.comp (f := fun s : ℝ => (s, α, β)) (g := quot)
        (quot_continuousAt (0, α, β) (by
          show (0 : ℝ) ^ 2 + ‖α‖ ^ 2 + ‖β‖ ^ 2 ≠ 0
          rw [n]; exact one_ne_zero))
        (by fun_prop)
    have lim : Filter.Tendsto (fun s : ℝ => quot (s, α, β)) (nhdsWithin 0 {0}ᶜ)
        (nhds (quot (0, α, β))) := c.tendsto.mono_left nhdsWithin_le_nhds
    exact isClosed_closure.mem_of_tendsto lim
      (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => two s α β hs)
  · exact two t α β ht

end OP2

end ChainLaw
