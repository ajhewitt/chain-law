import Rankings.Proofs.Compare

/-!
# Steps divided into small parts

One half of `Rankings.nothing_to_cancel`.  `Sg k P Q A` says that `A` leads
from the ray of `P` to the ray of `Q` through the points that divide the segment from `P` to `Q` into `2^k`
equal parts.  Around a triangle whose corners have inner products at least one, the two ways compare at
sizes that tend to one.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open Excl

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V}

/-- the middle of two vectors -/
def md (P Q : V) : V := (P + Q) <• (rk (1 / 2) : K)

variable (H) in
omit [Scalars K] in
/-- the inner product is a real number, at least one -/
def Al (P Q : V) : Prop := ∃ a : ℝ, 1 ≤ a ∧ H.form P Q = rk a

theorem Al.symm {P Q : V} (h : H.Al P Q) : H.Al Q P := by
  obtain ⟨a, a1, e⟩ := h; exact ⟨a, a1, by rw [H.symm P Q, e, star_rk]⟩

theorem Al.md {P Q R : V} (h : H.Al P R) (h' : H.Al Q R) : H.Al (md (K := K) P Q) R := by
  obtain ⟨a, a1, e⟩ := h
  obtain ⟨b, b1, e'⟩ := h'
  refine ⟨(a + b) / 2, by linarith, ?_⟩
  unfold Herm.md
  rw [form_rk_smul, H.add_left, e, e']
  show algebraMap ℝ K _ * (algebraMap ℝ K _ + algebraMap ℝ K _) = algebraMap ℝ K _
  rw [← map_add, ← map_mul]; congr 1; ring

theorem Al.ne {P Q : V} (h : H.Al P Q) : H.form P Q ≠ 0 := by
  obtain ⟨a, a1, e⟩ := h; rw [e]; exact rk_ne (by linarith)

omit [Scalars K] [StarRing K] in
theorem half_add (v : V) : v <• (rk (1 / 2) : K) + v <• (rk (1 / 2) : K) = v := by
  rw [← add_smul, ← MulOpposite.op_add]
  have : (rk (1 / 2) : K) + rk (1 / 2) = 1 := by
    show algebraMap ℝ K _ + algebraMap ℝ K _ = 1
    rw [← map_add, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, map_one]
  rw [this, smul_one']

omit [Scalars K] [StarRing K] in
theorem md_self (P : V) : md (K := K) P P = P := by
  unfold md; rw [smul_add]; exact half_add P

omit [Scalars K] [StarRing K] in
theorem md_comm (P Q : V) : md (K := K) P Q = md (K := K) Q P := by unfold md; rw [add_comm]

theorem md_smul (P Q : V) (l : K) : md (K := K) (P <• l) (Q <• l) = md (K := K) P Q <• l := by
  unfold md; rw [← smul_add, ← smul_mul, ← smul_mul, rk_comm]

omit [Scalars K] [StarRing K] in
theorem sub_md (P Q : V) : P - md (K := K) P Q = (P - Q) <• (rk (1 / 2) : K) := by
  have h := half_add (K := K) P
  unfold md
  rw [smul_add, smul_sub]
  nth_rw 1 [← h]; abel

omit [Scalars K] [StarRing K] in
theorem md_sub_md (P Q R : V) : md (K := K) P Q - md (K := K) P R = (Q - R) <• (rk (1 / 2) : K) := by
  unfold md; rw [← smul_sub]; congr 1; abel

/-- **the segment from `P` to `Q` in `2^k` parts** -/
def Sg (H : Herm K V) : ℕ → V → V → ∀ {x y : Point (Submodule Kᵐᵒᵖ V)}, H.excl.Seq x y → Prop
  | 0, P, Q, x, y, U => P ∈ x.1 ∧ Q ∈ y.1 ∧ ∃ h, U = Seq.step h
  | k + 1, P, Q, x, y, U => ∃ (m : Point (Submodule Kᵐᵒᵖ V)) (A : H.excl.Seq x m) (B : H.excl.Seq m y),
      H.Sg k P (md (K := K) P Q) A ∧ H.Sg k (md (K := K) P Q) Q B ∧ U = A.app B

omit [Scalars K] in
theorem Sg.mem : ∀ {k : ℕ} {P Q : V} {x y : Point (Submodule Kᵐᵒᵖ V)} {U : H.excl.Seq x y},
    H.Sg k P Q U → P ∈ x.1 ∧ Q ∈ y.1
  | 0, _, _, _, _, _, h => ⟨h.1, h.2.1⟩
  | _ + 1, _, _, _, _, _, ⟨_, _, _, h, h', _⟩ => ⟨h.mem.1, h'.mem.2⟩

omit [Scalars K] [NormedAlgebra ℝ K] in
theorem line_of_mem {P : V} (h : P ≠ 0) {x : Point (Submodule Kᵐᵒᵖ V)} (hP : P ∈ x.1) : x = line K P h := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 hP
  have a0 : a.unop ≠ 0 := fun k => h (by rw [← e, ← MulOpposite.op_unop a, k, smul_zero'])
  have := line_smul (D := K) hv a0
  rw [← this]; congr 1

omit [Scalars K] [NormedAlgebra ℝ K] in
theorem possible {P Q : V} (h : H.form P Q ≠ 0) {x y : Point (Submodule Kᵐᵒᵖ V)} (hP : P ∈ x.1) (hQ : Q ∈ y.1) :
    ¬ H.excl.perp x y := by
  rw [line_of_mem (ne_left H h) hP, line_of_mem (ne_right H h) hQ, H.perp_line]; exact h

theorem Sg.exists {k : ℕ} : ∀ {P Q : V} {x y : Point (Submodule Kᵐᵒᵖ V)}, P ∈ x.1 → Q ∈ y.1 → H.Al P P →
    H.Al Q Q → H.Al P Q → ∃ U : H.excl.Seq x y, H.Sg k P Q U := by
  induction k with
  | zero =>
    intro P Q x y hP hQ _ _ h
    exact ⟨Seq.step (possible h.ne hP hQ), hP, hQ, _, rfl⟩
  | succ k ih =>
    intro P Q x y hP hQ h1 h2 h
    have m1 : H.Al (md (K := K) P Q) P := h1.md h.symm
    have m2 : H.Al (md (K := K) P Q) Q := h.md h2
    have m0 : H.Al (md (K := K) P Q) (md (K := K) P Q) := m1.symm.md m2.symm |>.symm |> fun h => h
    have n := ne_left H m0.ne
    have hm : md (K := K) P Q ∈ (line K _ n).1 := Submodule.mem_span_singleton_self _
    obtain ⟨A, hA⟩ := ih hP hm h1 m0 m1.symm
    obtain ⟨B, hB⟩ := ih hm hQ m0 h2 m2
    exact ⟨A.app B, _, A, B, hA, hB, rfl⟩

/-- **the parts depend only on the segment, up to a common factor** -/
theorem Sg.unique {k : ℕ} : ∀ {P Q : V} {l : K} {x y : Point (Submodule Kᵐᵒᵖ V)} {U W : H.excl.Seq x y},
    H.Al P P → H.Al Q Q → H.Al P Q → l ≠ 0 → H.Sg k P Q U → H.Sg k (P <• l) (Q <• l) W → U = W := by
  induction k with
  | zero => rintro P Q l x y U W _ _ _ _ ⟨_, _, _, rfl⟩ ⟨_, _, _, rfl⟩; rfl
  | succ k ih =>
    rintro P Q l x y U W h1 h2 h l0 ⟨m, A, B, hA, hB, rfl⟩ ⟨m', A', B', hA', hB', rfl⟩
    have m1 : H.Al (md (K := K) P Q) P := h1.md h.symm
    have m2 : H.Al (md (K := K) P Q) Q := h.md h2
    have m0 : H.Al (md (K := K) P Q) (md (K := K) P Q) := (m1.symm.md m2.symm)
    rw [md_smul] at hA' hB'
    have n := ne_left H m0.ne
    have e : m = m' := by
      rw [line_of_mem n hA.mem.2, line_of_mem (smul_ne n l0) hA'.mem.2, line_smul n l0]
    subst e
    rw [ih h1 m0 m1.symm l0 hA hA', ih m0 h2 m2 l0 hB hB']

variable (I : H.Inner)

include I

theorem len_half (v : V) : H.len (v <• (rk (1 / 2) : K)) = H.len v / 2 := by
  rw [len_smul I, rk_norm, abs_of_pos (by norm_num)]; ring

theorem len_sub_comm (P Q : V) : H.len (P - Q) = H.len (Q - P) := by
  have : P - Q = (Q - P) <• (rk (-1) : K) := by
    have : (rk (-1) : K) = -1 := by show algebraMap ℝ K _ = _; rw [map_neg, map_one]
    rw [this, MulOpposite.op_neg, neg_smul, MulOpposite.op_one, one_smul]; abel
  rw [this, len_smul I, rk_norm]; norm_num

/-- **the size of a short step is almost one** -/
theorem sz_step {P Q : V} (h1 : H.Al P P) (h2 : H.Al Q Q) (h : H.Al P Q) (n : H.form Q P ≠ 0) :
    1 - H.len (P - Q) ^ 2 / 2 ≤ H.sz (stp n) := by
  obtain ⟨p, p1, e1⟩ := h1
  obtain ⟨q, q1, e2⟩ := h2
  obtain ⟨a, a1, e3⟩ := h.symm
  have e4 : H.form P Q = rk a := by rw [H.symm Q P, e3, star_rk]
  have d : H.len (P - Q) ^ 2 = p + q - 2 * a := by
    refine rk_inj (K := K) ((q_eq I _).symm.trans ?_)
    show H.form (P - Q) (P - Q) = _
    rw [H.sub_left, H.sub_right, H.sub_right, e1, e2, e3, e4]
    show algebraMap ℝ K _ - algebraMap ℝ K _ - (algebraMap ℝ K _ - algebraMap ℝ K _) = algebraMap ℝ K _
    rw [← map_sub, ← map_sub, ← map_sub]; congr 1; ring
  have s : H.sz (stp n) = a / √(p * q) := by
    unfold sz stp
    rw [pi_step I, pr_line]
    unfold wt
    rw [e4, show H.q P = rk p from e1, show H.q Q = rk q from e2, rk_norm, rk_norm, rk_norm, sq_abs,
      abs_of_pos (by linarith), abs_of_pos (by linarith), Real.sqrt_div (sq_nonneg _),
      Real.sqrt_sq (by linarith)]
  rw [s, d]
  have g1 : 1 ≤ √(p * q) := Real.one_le_sqrt.2 (one_le_mul_of_one_le_of_one_le p1 q1)
  have g2 : √(p * q) ^ 2 = p * q := Real.sq_sqrt (by nlinarith)
  set g := √(p * q)
  -- the geometric mean
  have g3 : 2 * g ≤ p + q := by
    have : (2 * g) ^ 2 ≤ (p + q) ^ 2 := by nlinarith [sq_nonneg (p - q)]
    exact le_of_sq_le_sq this (by linarith)
  have p0 : 0 ≤ p + q - 2 * a := by rw [← d]; positivity
  rw [le_div_iff₀ (by linarith)]
  nlinarith

/-- **the size of a divided segment** -/
theorem Sg.size {k : ℕ} : ∀ {P Q : V} {x y : Point (Submodule Kᵐᵒᵖ V)} {U : H.excl.Seq x y},
    H.Al P P → H.Al Q Q → H.Al P Q → H.Sg k P Q U → 1 - H.len (P - Q) ^ 2 / 2 ^ (k + 1) ≤ H.sz U := by
  induction k with
  | zero =>
    rintro P Q x y U h1 h2 h ⟨hP, hQ, n, rfl⟩
    obtain rfl := line_of_mem (ne_left H h.ne) hP
    obtain rfl := line_of_mem (ne_right H h.ne) hQ
    have := sz_step I h1 h2 h h.symm.ne
    rw [zero_add, pow_one]; exact this
  | succ k ih =>
    rintro P Q x y U h1 h2 h ⟨m, A, B, hA, hB, rfl⟩
    have m1 : H.Al (Herm.md (K := K) P Q) P := h1.md h.symm
    have m2 : H.Al (Herm.md (K := K) P Q) Q := h.md h2
    have m0 : H.Al (Herm.md (K := K) P Q) (Herm.md (K := K) P Q) := m1.symm.md m2.symm
    have i1 := ih h1 m0 m1.symm hA
    have i2 := ih m0 h2 m2 hB
    have d1 : H.len (P - Herm.md (K := K) P Q) = H.len (P - Q) / 2 := by rw [sub_md, len_half I]
    have d2 : H.len (Herm.md (K := K) P Q - Q) = H.len (P - Q) / 2 := by
      rw [len_sub_comm I, md_comm, sub_md, len_half I, len_sub_comm I]
    rw [d1] at i1; rw [d2] at i2
    rw [sz_app I]
    have s1 := sz_le_one I A
    have s2 := sz_le_one I B
    have e : H.len (P - Q) ^ 2 / 2 ^ (k + 1 + 1) = 2 * ((H.len (P - Q) / 2) ^ 2 / 2 ^ (k + 1)) := by
      rw [pow_succ 2 (k + 1)]; field_simp
    rw [e]
    nlinarith [mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 s2)]

variable (big : H.Big4)

include big

/-- the divided segment compares with the step -/
theorem Sg.lift {k : ℕ} : ∀ {P Q : V} {x y : Point (Submodule Kᵐᵒᵖ V)} {U : H.excl.Seq x y},
    H.Al P P → H.Al Q Q → H.Al P Q → H.Sg k P Q U → ∀ n : ¬ H.excl.perp x y,
      H.Cm (H.sz (Seq.step n)) (Seq.step n) U := by
  induction k with
  | zero => rintro P Q x y U h1 h2 h ⟨hP, hQ, n, rfl⟩ _; exact Cm.refl le_rfl
  | succ k ih =>
    rintro P Q x y U h1 h2 h ⟨m, A, B, hA, hB, rfl⟩ n
    have m1 : H.Al (Herm.md (K := K) P Q) P := h1.md h.symm
    have m2 : H.Al (Herm.md (K := K) P Q) Q := h.md h2
    have m0 : H.Al (Herm.md (K := K) P Q) (Herm.md (K := K) P Q) := m1.symm.md m2.symm
    obtain rfl := line_of_mem (ne_left H h.ne) hA.mem.1
    obtain rfl := line_of_mem (ne_right H h.ne) hB.mem.2
    obtain rfl := line_of_mem (ne_left H m0.ne) hA.mem.2
    have i1 := ih h1 m0 m1.symm hA (ne_perp m1.ne)
    have i2 := ih m0 h2 m2 hB (ne_perp m2.symm.ne)
    have j := i1.app I big i2 (sz_pos I _) (sz_pos I _)
    -- the middle lies between
    obtain ⟨p, p1, e1⟩ := h1
    obtain ⟨q, q1, e2⟩ := h2
    obtain ⟨c, c1, e3⟩ := h
    have e4 : H.form Q P = rk c := by rw [H.symm P Q, e3, star_rk]
    have f : ∀ {s : V} {a b : ℝ}, H.form P s = rk a → H.form Q s = rk b →
        H.form (Herm.md (K := K) P Q) s = rk ((a + b) / 2) := by
      intro s a b ha hb
      unfold Herm.md
      rw [form_rk_smul, H.add_left, ha, hb]
      show algebraMap ℝ K _ * (algebraMap ℝ K _ + algebraMap ℝ K _) = algebraMap ℝ K _
      rw [← map_add, ← map_mul]; congr 1; ring
    have f1 := f e1 e4
    have f2 := f e3 e2
    have f1' : H.form P (Herm.md (K := K) P Q) = rk ((p + c) / 2) := by
      rw [H.symm (Herm.md (K := K) P Q) P, f1, star_rk]
    have f2' : H.form Q (Herm.md (K := K) P Q) = rk ((c + q) / 2) := by
      rw [H.symm (Herm.md (K := K) P Q) Q, f2, star_rk]
    have f3 := f f1' f2'
    have cs : c ^ 2 ≤ p * q := by
      have h5 := pr_le_one I (line K P (ne_right H (m1.ne))) (line K Q (ne_right H m2.ne))
      rw [pr_line] at h5
      unfold wt at h5
      rw [e3, show H.q P = rk p from e1, show H.q Q = rk q from e2, rk_norm, rk_norm, rk_norm, sq_abs,
        abs_of_pos (by linarith), abs_of_pos (by linarith), div_le_one (by nlinarith)] at h5
      exact h5
    have nn : H.form Q P ≠ 0 := by rw [e4]; exact rk_ne (by linarith)
    obtain ⟨t, t0, t1, e⟩ := tri_between I big (u := P) (k := Herm.md (K := K) P Q) (v := Q) f1 f2' e4 f3
      (by linarith) (by linarith) (by linarith) (by linarith) (by nlinarith) m1.ne m2.symm.ne nn
    have j1 := Cm.of_fp I big t0 t1 e (sz_pos I _) le_rfl
    have l : H.sz (Seq.step n) ≤ H.sz (Seq.step (ne_perp m1.ne)) * H.sz (Seq.step (ne_perp m2.symm.ne)) := by
      rw [← sz_app I]; exact j1.2.1
    exact j1.trans (j.mono I big (sz_pos I _) l)

omit I big in
/-- numbers near one -/
theorem near_one {η w : ℝ} (w0 : 0 < w) (hw : w ≤ 1 - η / 2) (h0 : 0 ≤ η) :
    w ≤ (1 - η / 4) * (1 - η / 8) * (1 - η / 8) := by
  have : η < 2 := by linarith
  nlinarith [mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (by linarith : 0 ≤ 2 - η)]

/-- **around a triangle**: the way from `P` to `Q` through `R` compares with the direct one, at every size
    that is not too near to one. -/
theorem Sg.flat {k : ℕ} : ∀ {P Q R : V} {x y z : Point (Submodule Kᵐᵒᵖ V)} {A : H.excl.Seq x y}
    {B : H.excl.Seq x z} {C : H.excl.Seq z y} {δ : ℝ}, H.Al P P → H.Al Q Q → H.Al R R → H.Al P Q → H.Al P R →
    H.Al R Q → H.len (P - Q) ≤ δ → H.len (P - R) ≤ δ → H.len (R - Q) ≤ δ →
    H.Sg k P Q A → H.Sg k P R B → H.Sg k R Q C →
    ∀ w, 0 < w → w ≤ 1 - δ ^ 2 / 2 ^ k → H.Cm w A (B.app C) := by
  induction k with
  | zero =>
    rintro P Q R x y z A B C δ pp qq rr pq pr rq d1 d2 d3 ⟨hP, hQ, n1, rfl⟩ ⟨-, hR, n2, rfl⟩ ⟨-, -, n3, rfl⟩ w w0 hw
    obtain rfl := line_of_mem (ne_left H pq.ne) hP
    obtain rfl := line_of_mem (ne_right H pq.ne) hQ
    obtain rfl := line_of_mem (ne_right H pr.ne) hR
    have s1 := sz_step I pp qq pq pq.symm.ne
    have s2 := sz_step I pp rr pr pr.symm.ne
    have s3 := sz_step I rr qq rq rq.symm.ne
    have D : ∀ {a : ℝ}, 0 ≤ a → a ≤ δ → a ^ 2 ≤ δ ^ 2 := fun h1 h2 => pow_le_pow_left₀ h1 h2 2
    have D1 := D (len_nonneg _) d1
    have D2 := D (len_nonneg _) d2
    have D3 := D (len_nonneg _) d3
    rw [pow_zero, div_one] at hw
    obtain ⟨p, p1, e1⟩ := pp
    obtain ⟨q, q1, e2⟩ := qq
    obtain ⟨r, r1, e3⟩ := rr
    obtain ⟨a, a1, e4⟩ := pr.symm
    obtain ⟨b, b1, e5⟩ := rq.symm
    obtain ⟨c, c1, e6⟩ := pq.symm
    refine triangle I big e4 e5 e6 e1 e3 e2 (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) pr.symm.ne rq.symm.ne pq.symm.ne w0 (by linarith [sq_nonneg δ]) ?_
    rw [sz_app I]
    have t2 := sz_le_one I (stp pr.symm.ne)
    have t3 := sz_le_one I (stp rq.symm.ne)
    nlinarith [mul_nonneg (sub_nonneg.2 t2) (sub_nonneg.2 t3)]
  | succ k ih =>
    rintro P Q R x y z A B C δ pp qq rr pq pr rq d1 d2 d3 ⟨c, A1, A2, hA1, hA2, rfl⟩ ⟨b, B1, B2, hB1, hB2, rfl⟩
      ⟨a, C1, C2, hC1, hC2, rfl⟩ w w0 hw
    set Mc := Herm.md (K := K) P Q with hMc
    set Mb := Herm.md (K := K) P R with hMb
    set Ma := Herm.md (K := K) R Q with hMa
    -- inner products
    have cP : H.Al Mc P := pp.md pq.symm
    have cQ : H.Al Mc Q := pq.md qq
    have cR : H.Al Mc R := pr.md rq.symm
    have bP : H.Al Mb P := pp.md pr.symm
    have bQ : H.Al Mb Q := pq.md rq
    have bR : H.Al Mb R := pr.md rr
    have aP : H.Al Ma P := pr.symm.md pq.symm
    have aQ : H.Al Ma Q := rq.md qq
    have aR : H.Al Ma R := rr.md rq.symm
    have cc : H.Al Mc Mc := cP.symm.md cQ.symm
    have bb : H.Al Mb Mb := bP.symm.md bR.symm
    have aa : H.Al Ma Ma := aR.symm.md aQ.symm
    have cb' : H.Al Mc Mb := (bP.symm.md bQ.symm)
    have ca : H.Al Mc Ma := (aP.symm.md aQ.symm)
    have ba : H.Al Mb Ma := (aP.symm.md aR.symm)
    -- distances
    have e1 : H.len (P - Mc) = H.len (P - Q) / 2 := by rw [hMc, sub_md, len_half I]
    have e2 : H.len (P - Mb) = H.len (P - R) / 2 := by rw [hMb, sub_md, len_half I]
    have e3 : H.len (Mb - Mc) = H.len (R - Q) / 2 := by rw [hMc, hMb, md_sub_md, len_half I]
    have e4 : H.len (Mb - Ma) = H.len (P - Q) / 2 := by
      rw [hMa, hMb, md_comm P R, md_sub_md, len_half I]
    have e5 : H.len (Ma - Mc) = H.len (P - R) / 2 := by
      rw [hMa, hMc, md_comm R Q, md_comm P Q, md_sub_md, len_half I, len_sub_comm I]
    have e6 : H.len (Ma - Q) = H.len (R - Q) / 2 := by
      rw [len_sub_comm I, hMa, md_comm, sub_md, len_half I, len_sub_comm I]
    have e7 : H.len (Mc - Q) = H.len (P - Q) / 2 := by
      rw [len_sub_comm I, hMc, md_comm, sub_md, len_half I, len_sub_comm I]
    have e8 : H.len (Mb - R) = H.len (P - R) / 2 := by
      rw [len_sub_comm I, hMb, md_comm, sub_md, len_half I, len_sub_comm I]
    have e9 : H.len (R - Ma) = H.len (R - Q) / 2 := by rw [hMa, sub_md, len_half I]
    have δ0 : 0 ≤ δ := (len_nonneg _).trans d1
    set η := δ ^ 2 / 2 ^ k with hη
    have η0 : 0 ≤ η := by positivity
    have h4 : (δ / 2) ^ 2 / 2 ^ k = η / 4 := by rw [hη]; ring
    have h8 : (δ / 2) ^ 2 / 2 ^ (k + 1) = η / 8 := by rw [hη, pow_succ]; ring
    have h2 : δ ^ 2 / 2 ^ (k + 1) = η / 2 := by rw [hη, pow_succ]; ring
    rw [h2] at hw
    have lt : η < 2 := by linarith
    -- the sizes of the parts
    have part : ∀ {P Q : V} {x y : Point (Submodule Kᵐᵒᵖ V)} {U : H.excl.Seq x y}, H.Al P P → H.Al Q Q →
        H.Al P Q → H.len (P - Q) ≤ δ / 2 → H.Sg k P Q U → 1 - η / 8 ≤ H.sz U := by
      intro P Q x y U h1 h2 h l hU
      have s := hU.size I h1 h2 h
      have : H.len (P - Q) ^ 2 / 2 ^ (k + 1) ≤ (δ / 2) ^ 2 / 2 ^ (k + 1) := by
        have := pow_le_pow_left₀ (len_nonneg (H := H) (P - Q)) l 2
        gcongr
      linarith
    obtain ⟨S1, hS1⟩ := Sg.exists (k := k) hB1.mem.2 hA1.mem.2 bb cc cb'.symm
    obtain ⟨S2, hS2⟩ := Sg.exists (k := k) hB1.mem.2 hC1.mem.2 bb aa ba
    obtain ⟨S3, hS3⟩ := Sg.exists (k := k) hC1.mem.2 hA1.mem.2 aa cc ca.symm
    have l1 : H.len (P - Mc) ≤ δ / 2 := by linarith
    have l2 : H.len (P - Mb) ≤ δ / 2 := by linarith
    have l3 : H.len (Mb - Mc) ≤ δ / 2 := by linarith
    have l4 : H.len (Mb - Ma) ≤ δ / 2 := by linarith
    have l5 : H.len (Ma - Mc) ≤ δ / 2 := by linarith
    have l6 : H.len (Ma - Q) ≤ δ / 2 := by linarith
    have l7 : H.len (Mc - Q) ≤ δ / 2 := by linarith
    have l8 : H.len (Mb - R) ≤ δ / 2 := by linarith
    have l9 : H.len (R - Ma) ≤ δ / 2 := by linarith
    have w4 : 0 < 1 - η / 4 := by linarith
    have w8 : 0 < 1 - η / 8 := by linarith
    have le4 : 1 - η / 4 ≤ 1 - (δ / 2) ^ 2 / 2 ^ k := by rw [h4]
    have t1 := ih pp cc bb cP.symm bP.symm cb'.symm l1 l2 l3 hA1 hB1 hS1 _ w4 le4
    have t2 := ih bb cc aa cb'.symm ba ca.symm l3 l4 l5 hS1 hS2 hS3 _ w4 le4
    have t3 := ih aa qq cc aQ ca.symm cQ l6 l5 l7 hC2 hS3 hA2 _ w4 le4
    have t4 := ih bb aa rr ba bR aR.symm l4 l8 l9 hS2 hB2 hC1 _ w4 le4
    have rB1 : H.Cm (1 - η / 8) B1 B1 := Cm.refl (part pp bb bP.symm l2 hB1)
    have rA2 : H.Cm (1 - η / 8) A2 A2 := Cm.refl (part cc qq cQ l7 hA2)
    have rS2 : H.Cm (1 - η / 8) S2 S2 := Cm.refl (part bb aa ba l4 hS2)
    have rC2 : H.Cm (1 - η / 8) C2 C2 := Cm.refl (part aa qq aQ l6 hC2)
    have main := near_one w0 hw η0
    have u1 : (1 - η / 4) * (1 - η / 8) * (1 - η / 8) ≤ (1 - η / 4) * (1 - η / 8) :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    have p1 := (t1.app I big rA2 w4 w8).mono I big w0 (main.trans u1)
    have p2 := ((rB1.app I big (t2.app I big rA2 w4 w8) w8 (by positivity))).mono I big w0
      (main.trans (by apply le_of_eq; ring))
    have p3 := ((rB1.app I big (rS2.app I big t3 w8 w4) w8 (by positivity))).mono I big w0
      (main.trans (by apply le_of_eq; ring))
    have p4 := ((rB1.app I big (t4.app I big rC2 w4 w8) w8 (by positivity))).mono I big w0
      (main.trans (by apply le_of_eq; ring))
    simp only [Seq.app_assoc] at p1 p2 p3 p4 ⊢
    exact p1.trans (p2.trans (p3.symm.trans p4))

end ChainLaw.Herm
