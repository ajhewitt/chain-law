import Rankings.Proofs.Sizes

/-!
# Comparing sequences at a common size

`Cm w U V` says that `U` and `V`, brought down to the size `w` by detours, are related.  For a triangle
with positive inner products the direct step and the way through the third corner compare at every size
that both have; this is `Rankings.triangle`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open Excl

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V}

variable (H) in
omit [Scalars K] in
/-- the size of a sequence, the absolute value of its amplitude -/
def sz {x y : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) : ℝ := √(H.pi U)

variable (I : H.Inner)

include I

theorem sz_pos {x y : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) : 0 < H.sz U := Real.sqrt_pos.2 (pi_pos I U)

theorem sz_le_one {x y : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) : H.sz U ≤ 1 :=
  Real.sqrt_le_one.2 (pi_le_one I U)

theorem sz_app {x y z : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) (W : H.excl.Seq y z) :
    H.sz (U.app W) = H.sz U * H.sz W := by
  unfold sz; rw [pi_app, Real.sqrt_mul (pi_pos I U).le]

theorem sz_eqv {x y : Point (Submodule Kᵐᵒᵖ V)} {U W : H.excl.Seq x y} (h : Seq.Eqv U W) : H.sz U = H.sz W := by
  unfold sz; rw [pi_eqv I h]

variable (big : H.Big4)

include big

theorem sz_fp (x : Point (Submodule Kᵐᵒᵖ V)) {p : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) : H.sz (H.fp x p) = p := by
  unfold sz; rw [pi_fp I big x p0 p1, Real.sqrt_sq p0.le]

variable (H) in
omit I big [Scalars K] in
/-- **`U` and `V` compare at the size `w`** -/
def Cm {x y : Point (Submodule Kᵐᵒᵖ V)} (w : ℝ) (U W : H.excl.Seq x y) : Prop :=
  w ≤ H.sz U ∧ w ≤ H.sz W ∧ Seq.Eqv ((H.fp x (w / H.sz U)).app U) ((H.fp x (w / H.sz W)).app W)

variable {x y z : Point (Submodule Kᵐᵒᵖ V)} {U W S : H.excl.Seq x y} {w w' : ℝ}

omit I big [Scalars K] in
theorem Cm.refl (h : w ≤ H.sz U) : H.Cm w U U := ⟨h, h, .refl _⟩

omit I big [Scalars K] in
theorem Cm.symm (h : H.Cm w U W) : H.Cm w W U := ⟨h.2.1, h.1, h.2.2.symm⟩

omit I big [Scalars K] in
theorem Cm.trans (h : H.Cm w U W) (h' : H.Cm w W S) : H.Cm w U S := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

/-- detours on top of each other -/
theorem fp_fp (U : H.excl.Seq x y) {p p' : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) (p0' : 0 < p') (p1' : p' ≤ 1) :
    Seq.Eqv ((H.fp x p).app ((H.fp x p').app U)) ((H.fp x (p * p')).app U) := by
  rw [← Seq.app_assoc]; exact (fp_mul I big x p0 p1 p0' p1').right U

theorem Cm.mono (h : H.Cm w U W) (w0 : 0 < w') (l : w' ≤ w) : H.Cm w' U W := by
  obtain ⟨h1, h2, h3⟩ := h
  have ww : 0 < w := w0.trans_le l
  have key : ∀ {U : H.excl.Seq x y}, w ≤ H.sz U →
      Seq.Eqv ((H.fp x (w' / w)).app ((H.fp x (w / H.sz U)).app U)) ((H.fp x (w' / H.sz U)).app U) := by
    intro U hU
    have s0 := sz_pos I U
    have := fp_fp I big U (p := w' / w) (p' := w / H.sz U) (by positivity) ((div_le_one ww).2 l)
      (by positivity) ((div_le_one s0).2 hU)
    rwa [div_mul_div_cancel₀ ww.ne'] at this
  exact ⟨l.trans h1, l.trans h2, (key h1).symm.trans ((h3.left _).trans (key h2))⟩

omit big in
theorem Cm.of_eqv (h : Seq.Eqv U W) (l : w ≤ H.sz U) : H.Cm w U W :=
  ⟨l, by rwa [← sz_eqv I h], by rw [sz_eqv I h]; exact h.left _⟩

/-- a sequence is a detour followed by another one -/
theorem Cm.of_fp {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1) (h : Seq.Eqv U ((H.fp x t).app W)) (w0 : 0 < w)
    (l : w ≤ H.sz U) : H.Cm w U W := by
  have e := sz_eqv I h
  rw [sz_app I, sz_fp I big x t0 t1] at e
  have s0 := sz_pos I U
  have s1 := sz_pos I W
  refine ⟨l, l.trans (by rw [e]; exact mul_le_of_le_one_left s1.le t1), ?_⟩
  have h1 := h.left (H.fp x (w / H.sz U))
  have h2 := fp_fp I big W (p := w / H.sz U) (p' := t) (by positivity) ((div_le_one s0).2 l) t0 t1
  have e2 : w / H.sz U * t = w / H.sz W := by rw [e]; field_simp
  rw [e2] at h2
  exact h1.trans h2

/-- **comparisons are multiplied** -/
theorem Cm.app {U W : H.excl.Seq x y} {U' W' : H.excl.Seq y z} (h : H.Cm w U W) (h' : H.Cm w' U' W')
    (w0 : 0 < w) (w0' : 0 < w') : H.Cm (w * w') (U.app U') (W.app W') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have key : ∀ {U : H.excl.Seq x y} {U' : H.excl.Seq y z}, w ≤ H.sz U → w' ≤ H.sz U' →
      Seq.Eqv ((H.fp x (w * w' / H.sz (U.app U'))).app (U.app U'))
        (((H.fp x (w / H.sz U)).app U).app ((H.fp y (w' / H.sz U')).app U')) := by
    intro U U' hU hU'
    have s0 := sz_pos I U
    have s0' := sz_pos I U'
    have p0 : 0 < w / H.sz U := by positivity
    have p1 : w / H.sz U ≤ 1 := (div_le_one s0).2 hU
    have p0' : 0 < w' / H.sz U' := by positivity
    have p1' : w' / H.sz U' ≤ 1 := (div_le_one s0').2 hU'
    have e : w * w' / H.sz (U.app U') = w / H.sz U * (w' / H.sz U') := by rw [sz_app I]; field_simp
    rw [e]
    have h1 := (fp_mul I big x p0 p1 p0' p1').symm.right (U.app U')
    have h2 := ((fp_comm I big U p0' p1').symm.right U').left (H.fp x (w / H.sz U))
    simp only [Seq.app_assoc] at h1 h2 ⊢
    exact h1.trans h2
  have s0 := sz_pos I U
  have s0' := sz_pos I W
  refine ⟨?_, ?_, (key h1 h1').trans ((h3.app h3').trans (key h2 h2').symm)⟩
  · rw [sz_app I]; exact mul_le_mul h1 h1' w0'.le s0.le
  · rw [sz_app I]; exact mul_le_mul h2 h2' w0'.le s0'.le

/-- **sequences that compare at their own size are related** -/
theorem Cm.eqv (h : H.Cm w U W) (h1 : w = H.sz U) (h2 : w = H.sz W) : Seq.Eqv U W := by
  have key : ∀ {U : H.excl.Seq x y}, w = H.sz U → Seq.Eqv ((H.fp x (w / H.sz U)).app U) U := by
    intro U e
    rw [← e, div_self (by rw [e]; exact (sz_pos I U).ne')]
    exact (fp_one I big x).right U
  exact (key h1).symm.trans (h.2.2.trans (key h2))

/-! ### Triangles -/

section triangle

variable {u k v : V} {a b c p q r : ℝ}

/-- `k` lies between `u` and `v` -/
theorem tri_between (ku : H.form k u = rk a) (vk : H.form v k = rk b) (vu : H.form v u = rk c)
    (kk : H.form k k = rk q) (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) (q0 : 0 < q) (h : c * q ≤ a * b)
    (uk : H.form k u ≠ 0) (kv : H.form v k ≠ 0) (uv : H.form v u ≠ 0) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧ Seq.Eqv (stp uv) ((H.fp _ t).app ((stp uk).app (stp kv))) := by
  obtain ⟨n, nn, un, kn, vn⟩ := exists_unit3 I big u k v
  have i : 0 ≤ a * b / c - q := by rw [sub_nonneg, le_div_iff₀ c0]; linarith
  set s := √(a * b / c - q) with hs
  have s2 : s ^ 2 = a * b / c - q := Real.sq_sqrt i
  set z := k + n <• (rk s : K) with hz
  have on : H.form (n <• (rk s : K)) u = 0 := H.symm0 (by rw [H.smul_right, un, zero_mul])
  have zu : H.form z u = rk a := by rw [hz, H.add_left, on, add_zero, ku]
  have vz : H.form v z = rk b := by rw [hz, H.add_right, H.smul_right, vn, zero_mul, add_zero, vk]
  have kz : H.form k z = rk q := by rw [hz, H.add_right, H.smul_right, kn, zero_mul, add_zero, kk]
  have zk : H.form z k = rk q := by rw [H.symm k z, kz, star_rk]
  have zz : H.form z z = rk (a * b / c) := by
    have o : H.form k (n <• (rk s : K)) = 0 := by rw [H.smul_right, kn, zero_mul]
    have := H.q_add o
    rw [H.q_smul, show H.q n = 1 from nn, mul_one, star_rk, show H.q k = rk q from kk, ← rk_mul] at this
    refine this.trans ?_
    show algebraMap ℝ K _ + algebraMap ℝ K _ = algebraMap ℝ K _
    rw [← map_add]; congr 1; linear_combination s2
  have uz : H.form z u ≠ 0 := by rw [zu]; exact rk_ne a0.ne'
  have zv : H.form v z ≠ 0 := by rw [vz]; exact rk_ne b0.ne'
  have kz' : H.form z k ≠ 0 := by rw [zk]; exact rk_ne q0.ne'
  have zk' : H.form k z ≠ 0 := by rw [kz]; exact rk_ne q0.ne'
  have m1 : Seq.Eqv (stp uv) ((stp uz).app (stp zv)) := ins_real uv uz zv vz zu zz vu (by field_simp)
  have m2 : Seq.Eqv (stp uz) ((stp uk).app (stp kz')) := ins_real uz uk kz' zk ku kk zu (by ring)
  have m3 : Seq.Eqv (stp zv) ((stp zk').app (stp kv)) := ins_real zv zk' kv vk kz kk vz (by ring)
  have m4 := m1.trans (m2.app m3)
  have t0 := pr_pos I (ne_perp kz')
  have t1 := pr_le_one I (line K k (ne_right H kz')) (line K z (ne_left H kz'))
  refine ⟨_, t0, t1, m4.trans ?_⟩
  have m5 := ((fp_back I big (ne_perp kz')).symm.right (stp kv)).left (stp uk)
  have m6 := (fp_comm I big (stp uk) t0 t1).right (stp kv)
  simp only [Seq.app_assoc] at m5 m6 ⊢
  refine Seq.Eqv.trans (.of_eq ?_) (m5.trans m6)
  rw [back_eq_dt]; unfold dt; rw [Seq.app_assoc]

/-- **`Rankings.triangle`**: the way through the third corner compares with the direct step. -/
theorem triangle (ku : H.form k u = rk a) (vk : H.form v k = rk b) (vu : H.form v u = rk c)
    (uu : H.form u u = rk p) (kk : H.form k k = rk q) (vv : H.form v v = rk r)
    (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) (p0 : 0 < p) (q0 : 0 < q) (r0 : 0 < r)
    (uk : H.form k u ≠ 0) (kv : H.form v k ≠ 0) (uv : H.form v u ≠ 0) (w0 : 0 < w)
    (h1 : w ≤ H.sz (stp uv)) (h2 : w ≤ H.sz ((stp uk).app (stp kv))) :
    H.Cm w (stp uv) ((stp uk).app (stp kv)) := by
  have uk' : H.form u k = rk a := by rw [H.symm k u, ku, star_rk]
  have kv' : H.form k v = rk b := by rw [H.symm v k, vk, star_rk]
  have uv' : H.form u v = rk c := by rw [H.symm v u, vu, star_rk]
  by_cases c1 : c * q ≤ a * b
  · obtain ⟨t, t0, t1, e⟩ := tri_between I big ku vk vu kk a0 b0 c0 q0 c1 uk kv uv
    exact Cm.of_fp I big t0 t1 e w0 h1
  by_cases c2 : b * p ≤ a * c
  · -- `u` lies between `k` and `v`
    obtain ⟨t, t0, t1, e⟩ := tri_between I big uk' vu vk uu a0 c0 b0 p0 c2 (H.symm_ne uk) uv kv
    have t0' := pr_pos I (ne_perp uk)
    have t1' := pr_le_one I (line K u (ne_right H uk)) (line K k (ne_left H uk))
    refine (Cm.of_fp I big (t := t * _) (mul_pos t0 t0') (mul_le_one₀ t1 t0'.le t1') ?_ w0 h2).symm
    have m1 := e.left (stp uk)
    have m2 := (fp_comm I big (stp uk) t0 t1).right ((stp (H.symm_ne uk)).app (stp uv))
    have m3 := ((fp_back I big (ne_perp uk)).symm.right (stp uv)).left (H.fp _ t)
    have m4 := fp_fp I big (stp uv) t0 t1 t0' t1'
    simp only [Seq.app_assoc] at m2
    refine (m1.trans m2).trans (Seq.Eqv.trans (.of_eq ?_) (m3.trans m4))
    rw [back_eq_dt]; unfold dt; rw [Seq.app_assoc]
  by_cases c3 : a * r ≤ c * b
  · -- `v` lies between `u` and `k`
    obtain ⟨t, t0, t1, e⟩ := tri_between I big vu kv' ku vv c0 b0 a0 r0 c3 uv (H.symm_ne kv) uk
    have t0' := pr_pos I (ne_perp (H.symm_ne kv))
    have t1' := pr_le_one I (line K v (ne_right H (H.symm_ne kv))) (line K k (ne_left H (H.symm_ne kv)))
    refine (Cm.of_fp I big (t := t * _) (mul_pos t0 t0') (mul_le_one₀ t1 t0'.le t1') ?_ w0 h2).symm
    have m1 := e.right (stp kv)
    have m2 := ((fp_back I big (ne_perp (H.symm_ne kv))).symm.left (stp uv)).left (H.fp _ t)
    have m3 := (fp_comm I big (stp uv) t0' t1').left (H.fp _ t)
    have m4 := fp_fp I big (stp uv) t0 t1 t0' t1'
    simp only [Seq.app_assoc] at m1
    refine m1.trans (Seq.Eqv.trans (.of_eq ?_) (m2.trans (m3.trans m4)))
    rw [back_eq_dt]; unfold dt; rfl
  -- the foot of `k`
  push Not at c1 c2 c3
  have det : 0 < p * r - c ^ 2 := by
    have h3 : a * c * (c * b) < b * p * (a * r) := mul_lt_mul'' c2 c3 (by positivity) (by positivity)
    have h4 : 0 < a * b * (p * r - c ^ 2) := by nlinarith
    exact pos_of_mul_pos_right h4 (by positivity)
  set d := p * r - c ^ 2 with hd
  set α := (a * r - c * b) / d with hα
  set β := (b * p - a * c) / d with hβ
  have α0 : 0 < α := div_pos (by linarith) det
  have β0 : 0 < β := div_pos (by linarith) det
  set k₀ := cb (K := K) u v α β with hk
  have x1 : d * α = a * r - c * b := by rw [hα]; exact mul_div_cancel₀ _ det.ne'
  have x2 : d * β = b * p - a * c := by rw [hβ]; exact mul_div_cancel₀ _ det.ne'
  have e1 : α * p + β * c = a := mul_left_cancel₀ det.ne' (by linear_combination p * x1 + c * x2 - a * hd)
  have e2 : α * c + β * r = b := mul_left_cancel₀ det.ne' (by linear_combination c * x1 + r * x2 - b * hd)
  set q₀ := α * a + β * b with hq
  have q00 : 0 < q₀ := by positivity
  have fl : ∀ {s : V} {x1 x2 : ℝ}, H.form u s = rk x1 → H.form v s = rk x2 →
      H.form k₀ s = rk (α * x1 + β * x2) := by
    intro s x1 x2 hx1 hx2
    rw [hk]; unfold cb
    rw [H.add_left, form_rk_smul, form_rk_smul, hx1, hx2, ← rk_mul, ← rk_mul]
    exact (map_add (algebraMap ℝ K) _ _).symm
  have k0u : H.form k₀ u = rk a := by rw [fl uu vu, e1]
  have k0v : H.form k₀ v = rk b := by rw [fl uv' vv, e2]
  have uk0 : H.form u k₀ = rk a := by rw [H.symm k₀ u, k0u, star_rk]
  have vk0 : H.form v k₀ = rk b := by rw [H.symm k₀ v, k0v, star_rk]
  have k0k : H.form k₀ k = rk q₀ := fl uk' vk
  have kk0 : H.form k k₀ = rk q₀ := by rw [H.symm k₀ k, k0k, star_rk]
  have k00 : H.form k₀ k₀ = rk q₀ := fl uk0 vk0
  have n1 : H.form k₀ u ≠ 0 := by rw [k0u]; exact rk_ne a0.ne'
  have n2 : H.form v k₀ ≠ 0 := by rw [vk0]; exact rk_ne b0.ne'
  have n3 : H.form k k₀ ≠ 0 := by rw [kk0]; exact rk_ne q00.ne'
  have n3' : H.form k₀ k ≠ 0 := by rw [k0k]; exact rk_ne q00.ne'
  have m1 : Seq.Eqv (stp uk) ((stp n1).app (stp n3)) := ins_real uk n1 n3 kk0 k0u k00 ku rfl
  have m2 : Seq.Eqv (stp kv) ((stp n3').app (stp n2)) := ins_real kv n3' n2 vk0 k0k k00 vk (by ring)
  have t0' := pr_pos I (ne_perp n3)
  have t1' := pr_le_one I (line K k₀ (ne_right H n3)) (line K k (ne_left H n3))
  have m3 : Seq.Eqv ((stp uk).app (stp kv)) ((H.fp _ (H.pr (line K k₀ (ne_right H n3))
      (line K k (ne_left H n3)))).app ((stp n1).app (stp n2))) := by
    have m4 := ((fp_back I big (ne_perp n3)).symm.right (stp n2)).left (stp n1)
    have m5 := (fp_comm I big (stp n1) t0' t1').right (stp n2)
    simp only [Seq.app_assoc] at m5
    refine (m1.app m2).trans (Seq.Eqv.trans (.of_eq ?_) (m4.trans m5))
    show _ = (stp n1).app ((dt n3).app (stp n2))
    unfold dt; simp only [Seq.app_assoc]
  have le : c * q₀ ≤ a * b := by
    have h5 : d * (a * b - c * q₀) = (a * r - c * b) * (b * p - a * c) := by
      rw [hq]
      linear_combination a * b * hd - c * a * x1 - c * b * x2
    have h6 : 0 ≤ d * (a * b - c * q₀) := by
      rw [h5]; exact mul_nonneg (by linarith) (by linarith)
    have := nonneg_of_mul_nonneg_right h6 det
    linarith
  obtain ⟨t, t0, t1, e⟩ := tri_between I big k0u vk0 vu k00 a0 b0 c0 q00 le n1 n2 uv
  exact (Cm.of_fp I big t0 t1 e w0 h1).trans (Cm.of_fp I big t0' t1' m3 w0 h2).symm

end triangle

end ChainLaw.Herm
