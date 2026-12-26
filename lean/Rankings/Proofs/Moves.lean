import Rankings.Proofs.Turn

/-!
# Moving a detour along a step

One part of `Rankings.detours`, in dimension at least four.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open Excl

section dim

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] (H : Herm D V)

/-- there is a vector orthogonal to any three vectors: the dimension is at least four -/
def Big4 : Prop := ∀ u v w, ∃ t, t ≠ 0 ∧ H.form u t = 0 ∧ H.form v t = 0 ∧ H.form w t = 0

variable {H}

theorem Big4.big (h : H.Big4) : H.Big := fun u v => by
  obtain ⟨t, t0, h1, h2, -⟩ := h u v 0; exact ⟨t, t0, h1, h2⟩

end dim

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V}

/-- an insertion, with real numbers -/
theorem ins_real {v z u : V} {a b c d : ℝ} (h : H.form u v ≠ 0) (h1 : H.form z v ≠ 0)
    (h2 : H.form u z ≠ 0) (e1 : H.form u z = rk a) (e2 : H.form z v = rk b) (e3 : H.form z z = rk c)
    (e4 : H.form u v = rk d) (e : a * b = c * d) : Seq.Eqv (stp h) ((stp h1).app (stp h2)) := by
  refine stp_ins h h1 h2 ?_
  have c0 : (rk c : K) ≠ 0 := by rw [← e3]; exact H.q_ne (ne_left H h1)
  rw [show H.q z = rk c from e3, e1, e2, e4]
  show algebraMap ℝ K a * (algebraMap ℝ K c)⁻¹ * algebraMap ℝ K b = algebraMap ℝ K d
  have c0' : c ≠ 0 := fun k => c0 (by rw [k]; exact map_zero _)
  rw [← map_inv₀, ← map_mul, ← map_mul]
  congr 1
  field_simp
  linarith

/-- the detour from the ray of `v` to the ray of `w` and back -/
def dt {v w : V} (h : H.form w v ≠ 0) :
    H.excl.Seq (line K v (ne_right H h)) (line K v (ne_right H h)) :=
  (stp h).app (stp fun k => h (H.symm0 k))

/-- the real inner products of four orthonormal vectors -/
theorem frame4 {b : Fin 4 → V} (h : H.ON b) (x y : Fin 4 → ℝ) :
    H.form (lc (K := K) b x) (lc (K := K) b y) = rk (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) := by
  rw [form_lc h, Fin.sum_univ_four]

/-- **the chain of six moves** for given real coordinates -/
theorem chain {b : Fin 4 → V} (hb : H.ON b) {D r E C S β t : ℝ} (r0 : 0 < r) (hE : E ^ 2 = 1 + D ^ 2)
    (hCS : C ^ 2 + S ^ 2 = 1) (b0 : 0 ≤ β) (ht : t ^ 2 = β * D ^ 2 * (r ^ 2 + 1 - β))
    (hF : (r * C + t * S) * E = r * (1 + β * D ^ 2)) {x z y h : V}
    (hx : x = lc (K := K) b ![1, 0, 0, 0]) (hz : z = lc (K := K) b ![1, D, 0, 0])
    (hy : y = lc (K := K) b ![1, D, r * E, 0]) (hh : h = lc (K := K) b ![1, 0, r * C, r * S])
    (xz : H.form z x ≠ 0) (zy : H.form y z ≠ 0) (xh : H.form h x ≠ 0) :
    Seq.Eqv ((stp xz).app (dt zy)) ((dt xh).app (stp xz)) := by
  subst hx hz hy hh
  set k := lc (K := K) b ![1, β * D, r * C + t * S, r * S - t * C] with hk
  have bD : 0 ≤ β * D ^ 2 := mul_nonneg b0 (sq_nonneg _)
  have r2 : 0 < r ^ 2 := by positivity
  have fr := frame4 hb
  -- the products
  have hxx : H.form (lc (K := K) b ![1, 0, 0, 0]) (lc (K := K) b ![1, 0, 0, 0]) = rk 1 := by
    rw [fr]; congr 1; simp
  have hzx : H.form (lc (K := K) b ![1, D, 0, 0]) (lc (K := K) b ![1, 0, 0, 0]) = rk 1 := by
    rw [fr]; congr 1; simp
  have hyx : H.form (lc (K := K) b ![1, D, r * E, 0]) (lc (K := K) b ![1, 0, 0, 0]) = rk 1 := by
    rw [fr]; congr 1; simp
  have hhx : H.form (lc (K := K) b ![1, 0, r * C, r * S]) (lc (K := K) b ![1, 0, 0, 0]) = rk 1 := by
    rw [fr]; congr 1; simp
  have hkx : H.form k (lc (K := K) b ![1, 0, 0, 0]) = rk 1 := by rw [hk, fr]; congr 1; simp
  have hzz : H.form (lc (K := K) b ![1, D, 0, 0]) (lc (K := K) b ![1, D, 0, 0]) = rk (1 + D ^ 2) := by
    rw [fr]; congr 1; simp; ring
  have hyz : H.form (lc (K := K) b ![1, D, r * E, 0]) (lc (K := K) b ![1, D, 0, 0]) = rk (1 + D ^ 2) := by
    rw [fr]; congr 1; simp; ring
  have hyy : H.form (lc (K := K) b ![1, D, r * E, 0]) (lc (K := K) b ![1, D, r * E, 0]) =
      rk ((1 + D ^ 2) * (1 + r ^ 2)) := by
    rw [fr]; congr 1; simp; linear_combination r ^ 2 * hE
  have hhh : H.form (lc (K := K) b ![1, 0, r * C, r * S]) (lc (K := K) b ![1, 0, r * C, r * S]) =
      rk (1 + r ^ 2) := by
    rw [fr]; congr 1; simp; linear_combination r ^ 2 * hCS
  have hkk : H.form k k = rk ((1 + r ^ 2) * (1 + β * D ^ 2)) := by
    rw [hk, fr]; congr 1; simp; linear_combination (r ^ 2 + t ^ 2) * hCS + ht
  have hyk : H.form (lc (K := K) b ![1, D, r * E, 0]) k = rk ((1 + β * D ^ 2) * (1 + r ^ 2)) := by
    rw [hk, fr]; congr 1; simp; linear_combination r * hF
  have hzk : H.form (lc (K := K) b ![1, D, 0, 0]) k = rk (1 + β * D ^ 2) := by
    rw [hk, fr]; congr 1; simp; ring
  have hkh : H.form k (lc (K := K) b ![1, 0, r * C, r * S]) = rk (1 + r ^ 2) := by
    rw [hk, fr]; congr 1; simp; linear_combination r ^ 2 * hCS
  have hzh : H.form (lc (K := K) b ![1, D, 0, 0]) (lc (K := K) b ![1, 0, r * C, r * S]) = rk 1 := by
    rw [fr]; congr 1; simp
  have hxh : H.form (lc (K := K) b ![1, 0, 0, 0]) (lc (K := K) b ![1, 0, r * C, r * S]) = rk 1 := by
    rw [fr]; congr 1; simp
  have hzy : H.form (lc (K := K) b ![1, D, 0, 0]) (lc (K := K) b ![1, D, r * E, 0]) = rk (1 + D ^ 2) := by
    rw [fr]; congr 1; simp; ring
  -- all steps are possible
  have p1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have p2 : 1 + D ^ 2 ≠ 0 := by positivity
  have p3 : 1 + β * D ^ 2 ≠ 0 := by positivity
  have p4 : 1 + r ^ 2 ≠ 0 := by positivity
  have yx : H.form (lc (K := K) b ![1, D, r * E, 0]) (lc (K := K) b ![1, 0, 0, 0]) ≠ 0 := by
    rw [hyx]; exact rk_ne p1
  have kx : H.form k (lc (K := K) b ![1, 0, 0, 0]) ≠ 0 := by rw [hkx]; exact rk_ne p1
  have yk : H.form (lc (K := K) b ![1, D, r * E, 0]) k ≠ 0 := by rw [hyk]; exact rk_ne (mul_ne_zero p3 p4)
  have zk : H.form (lc (K := K) b ![1, D, 0, 0]) k ≠ 0 := by rw [hzk]; exact rk_ne p3
  have kh : H.form k (lc (K := K) b ![1, 0, r * C, r * S]) ≠ 0 := by rw [hkh]; exact rk_ne p4
  have zh : H.form (lc (K := K) b ![1, D, 0, 0]) (lc (K := K) b ![1, 0, r * C, r * S]) ≠ 0 := by
    rw [hzh]; exact rk_ne p1
  have zy' : H.form (lc (K := K) b ![1, D, 0, 0]) (lc (K := K) b ![1, D, r * E, 0]) ≠ 0 := by
    rw [hzy]; exact rk_ne p2
  have xh' : H.form (lc (K := K) b ![1, 0, 0, 0]) (lc (K := K) b ![1, 0, r * C, r * S]) ≠ 0 := by
    rw [hxh]; exact rk_ne p1
  -- the six moves
  have m1 : Seq.Eqv (stp yx) ((stp xz).app (stp zy)) := ins_real yx xz zy hyz hzx hzz hyx rfl
  have m2 : Seq.Eqv (stp yx) ((stp kx).app (stp yk)) := ins_real yx kx yk hyk hkx hkk hyx (by ring)
  have m3 : Seq.Eqv (stp zk) ((stp yk).app (stp zy')) := ins_real zk yk zy' hzy hyk hyy hzk (by ring)
  have m4 : Seq.Eqv (stp kx) ((stp xh).app (stp kh)) := ins_real kx xh kh hkh hhx hhh hkx rfl
  have m5 : Seq.Eqv (stp zh) ((stp kh).app (stp zk)) := ins_real zh kh zk hzk hkh hkk hzh (by ring)
  have m6 : Seq.Eqv (stp zh) ((stp xh').app (stp xz)) := ins_real zh xh' xz hzx hxh hxx hzh rfl
  have q1 := (m1.symm.trans m2).right (stp zy')
  have q2 := m3.symm.left (stp kx)
  have q3 := m4.right (stp zk)
  have q4 := (m5.symm.trans m6).left (stp xh)
  unfold dt
  rw [Seq.app_assoc] at q1 q3 ⊢
  rw [Seq.app_assoc] at q1
  exact ((q1.trans q2).trans q3).trans q4

/-- four orthonormal vectors -/
theorem on4 {e d c g : V} (ee : H.form e e = 1) (dd : H.form d d = 1) (cc : H.form c c = 1)
    (gg : H.form g g = 1) (ed : H.form e d = 0) (ec : H.form e c = 0) (eg : H.form e g = 0)
    (dc : H.form d c = 0) (dg : H.form d g = 0) (cg : H.form c g = 0) : H.ON ![e, d, c, g] := by
  have de := H.symm0 ed
  have ce := H.symm0 ec
  have ge := H.symm0 eg
  have cd := H.symm0 dc
  have gd := H.symm0 dg
  have gc := H.symm0 cg
  intro i j
  fin_cases i <;> fin_cases j <;> simp [ee, dd, cc, gg, ed, ec, eg, dc, dg, cg, de, ce, ge, cd, gd, gc]

omit [Scalars K] [StarRing K] in
theorem lc4 (e d c g : V) (x0 x1 x2 x3 : ℝ) : lc (K := K) ![e, d, c, g] ![x0, x1, x2, x3] =
    e <• (rk x0 : K) + d <• (rk x1 : K) + c <• (rk x2 : K) + g <• (rk x3 : K) := by
  unfold lc; rw [Fin.sum_univ_four]; rfl

variable (I : H.Inner)

include I

/-- **a detour moves along a step**, for directions at a small angle -/
theorem move_small {e d c g : V} {D r E C S : ℝ} (ee : H.form e e = 1) (dd : H.form d d = 1)
    (cc : H.form c c = 1) (gg : H.form g g = 1) (ed : H.form e d = 0) (ec : H.form e c = 0)
    (eg : H.form e g = 0) (dc : H.form d c = 0) (dg : H.form d g = 0) (cg : H.form c g = 0)
    (D0 : 0 < D) (r0 : 0 < r) (E0 : 0 < E) (hE : E ^ 2 = 1 + D ^ 2) (hCS : C ^ 2 + S ^ 2 = 1)
    (hC : 1 ≤ C * E) {x z y h : V} (hx : x = e) (hz : z = e + d <• (rk D : K))
    (hy : y = e + d <• (rk D : K) + c <• (rk (r * E) : K))
    (hh : h = e + cb (K := K) c g C S <• (rk r : K))
    (xz : H.form z x ≠ 0) (zy : H.form y z ≠ 0) (xh : H.form h x ≠ 0) :
    Seq.Eqv ((stp xz).app (dt zy)) ((dt xh).app (stp xz)) := by
  -- the intermediate value theorem
  let t : ℝ → ℝ := fun β => √(β * D ^ 2 * (r ^ 2 + 1 - β))
  let F : ℝ → ℝ := fun β => (r * C + t β * S) * E - r * (1 + β * D ^ 2)
  have cont : ContinuousOn F (Set.Icc 0 1) := by
    apply Continuous.continuousOn
    fun_prop
  have F0 : 0 ≤ F 0 := by
    have : t 0 = 0 := by show √_ = 0; rw [zero_mul, zero_mul, Real.sqrt_zero]
    show 0 ≤ (r * C + t 0 * S) * E - r * (1 + 0 * D ^ 2)
    rw [this]
    nlinarith
  have F1 : F 1 ≤ 0 := by
    have : t 1 = D * r := by
      show √_ = _
      rw [show 1 * D ^ 2 * (r ^ 2 + 1 - 1) = (D * r) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    show (r * C + t 1 * S) * E - r * (1 + 1 * D ^ 2) ≤ 0
    rw [this]
    have h1 : C + D * S ≤ E := by
      have h2 : (C + D * S) ^ 2 ≤ E ^ 2 := by nlinarith [sq_nonneg (S - D * C)]
      exact le_of_sq_le_sq h2 E0.le
    have h3 : (r * C + D * r * S) * E - r * (1 + 1 * D ^ 2) = r * E * (C + D * S - E) := by
      linear_combination r * hE
    rw [h3]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  obtain ⟨β, hβ, h0⟩ := intermediate_value_Icc' zero_le_one cont ⟨F1, F0⟩
  have ht : t β ^ 2 = β * D ^ 2 * (r ^ 2 + 1 - β) := by
    refine Real.sq_sqrt (mul_nonneg (mul_nonneg hβ.1 (sq_nonneg _)) ?_)
    have := hβ.2; have := sq_nonneg r; linarith
  have on := on4 ee dd cc gg ed ec eg dc dg cg
  have z1 : (rk 0 : K) = 0 := map_zero _
  have o1 : (rk 1 : K) = 1 := map_one _
  refine chain on r0 hE hCS hβ.1 ht (sub_eq_zero.1 h0) ?_ ?_ ?_ ?_ xz zy xh
  · rw [hx, lc4, z1, o1, smul_zero', smul_zero', smul_zero', smul_one']; simp
  · rw [hz, lc4, z1, o1, smul_zero', smul_zero', smul_one']; simp
  · rw [hy, lc4, z1, o1, smul_zero', smul_one']; simp
  · have m : ∀ a : ℝ, (rk (r * a) : K) = rk a * rk r := fun a => by
      show algebraMap ℝ K _ = algebraMap ℝ K _ * algebraMap ℝ K _
      rw [← map_mul, mul_comm]
    rw [hh, lc4, z1, o1, smul_zero', smul_one', m, m, smul_mul, smul_mul]
    unfold cb; rw [smul_add]; abel

end ChainLaw.Herm
