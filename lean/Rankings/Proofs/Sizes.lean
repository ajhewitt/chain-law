import Rankings.Proofs.Detours
import Rankings.Proofs.Weight

/-!
# Detours of the same size

A part of `Rankings.detours`.  `fp x p` stands for a detour at `x` of
size `p`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open Excl

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V}

theorem back_eq_dt {v w : V} (h : H.form w v ≠ 0) : Seq.back (ne_perp h) = dt h := rfl

variable (I : H.Inner)

include I

omit [Scalars K] I in
/-- a step to `⟨e + d + c⟩` leads through `⟨e + d⟩`, there and back -/
theorem dt_split {x z y : V} {a : ℝ} (hzx : H.form z x = 1) (hyx : H.form y x = 1) (hyz : H.form y z = rk a)
    (hzz : H.form z z = rk a) (xz : H.form z x ≠ 0) (zy : H.form y z ≠ 0) (xy : H.form y x ≠ 0) :
    Seq.Eqv (dt xy) (((stp xz).app (dt zy)).app (stp fun k => xz (H.symm0 k))) := by
  have a0 : (rk a : K) ≠ 0 := by rw [← hyz]; exact zy
  have m1 : Seq.Eqv (stp xy) ((stp xz).app (stp zy)) := by
    refine stp_ins xy xz zy ?_
    rw [show H.q z = rk a from hzz, hyz, hzx, hyx, mul_inv_cancel₀ a0, one_mul]
  have hyx' : H.form x y = 1 := by rw [H.symm y x, hyx, star_one]
  have hzx' : H.form x z = 1 := by rw [H.symm z x, hzx, star_one]
  have zz : star (rk a : K) = rk a := by rw [← hzz]; exact H.q_star z
  have hzy : H.form z y = rk a := by rw [H.symm y z, hyz, zz]
  have m2 : Seq.Eqv (stp (H.symm_ne xy)) ((stp (H.symm_ne zy)).app (stp (H.symm_ne xz))) := by
    refine stp_ins (H.symm_ne xy) (H.symm_ne zy) (H.symm_ne xz) ?_
    rw [show H.q z = rk a from hzz, hzy, hzx', hyx', one_mul, inv_mul_cancel₀ a0]
  have := m1.app m2
  unfold dt
  simp only [Seq.app_assoc] at this ⊢
  exact this

variable (big : H.Big4)

include big

section frame

variable {e d : V} {D r E : ℝ} (ee : H.form e e = 1) (dd : H.form d d = 1) (ed : H.form e d = 0)
  (D0 : 0 < D) (r0 : 0 < r) (E0 : 0 < E) (hE : E ^ 2 = 1 + D ^ 2)

include ee dd ed D0 r0 E0 hE

/-- **a detour is two detours** -/
theorem dt_two {c c' : V} (cc : H.form c c = 1) (cc' : H.form c' c' = 1) (ec : H.form e c = 0)
    (ec' : H.form e c' = 0) (dc : H.form d c = 0) (dc' : H.form d c' = 0)
    (xy : H.form (e + (d <• (rk D : K) + c <• (rk (r * E) : K))) e ≠ 0)
    (xh : H.form (e + c' <• (rk r : K)) e ≠ 0) (xz : H.form (e + d <• (rk D : K)) e ≠ 0) :
    Seq.Eqv (dt xy) ((dt xh).app (dt xz)) := by
  have zz : H.form (e + d <• (rk D : K)) (e + d <• (rk D : K)) = rk (1 + D ^ 2) := by
    have := form_y I (D := D) ee dd ed ec dc 0
    rwa [rk_z, smul_zero', add_zero] at this
  have zy := form_y_ne I (D := D) ee dd ed ec dc (r * E)
  have ass : e + (d <• (rk D : K) + c <• (rk (r * E) : K)) = e + d <• (rk D : K) + c <• (rk (r * E) : K) :=
    (add_assoc _ _ _).symm
  have key : ∀ {y : V} (_ : y = e + d <• (rk D : K) + c <• (rk (r * E) : K)) (xy : H.form y e ≠ 0),
      Seq.Eqv (dt xy) ((dt xh).app (dt xz)) := by
    rintro y rfl xy
    have h1 := dt_split (from_e ee (by rw [H.smul_right, ed, zero_mul]))
      (by rw [add_assoc]; exact from_e ee (by rw [H.add_right, H.smul_right, H.smul_right, ed, ec, zero_mul,
        zero_mul, add_zero])) (form_y I (D := D) ee dd ed ec dc (r * E)) zz xz zy xy
    refine h1.trans ?_
    have h2 := (Mv.all I big ee dd ed D0 r0 E0 hE cc cc' ec ec' dc dc' xz zy xh).right (stp (H.symm_ne xz))
    refine h2.trans (.of_eq ?_)
    rw [Seq.app_assoc]; rfl
  exact key ass xy

end frame

/-- detours in orthogonal directions of the same length -/
theorem dt_orth {e w w' : V} (ee : H.form e e = 1) (ew : H.form e w = 0) (ew' : H.form e w' = 0)
    (ww : H.form w w' = 0) (w0 : w ≠ 0) (l : H.len w = H.len w')
    (xy : H.form (e + w) e ≠ 0) (xy' : H.form (e + w') e ≠ 0) : Seq.Eqv (dt xy) (dt xy') := by
  have w0' : w' ≠ 0 := fun k => (len_pos I w0).ne' (by rw [l]; exact (len_zero I).2 k)
  have ww' := H.symm0 ww
  -- half the sum and half the difference
  set s := w + w' with hs
  set t := w - w' with ht
  have ss : H.form w s = rk (H.len w ^ 2) := by rw [hs, H.add_right, ww, add_zero]; exact q_eq I w
  have wt : H.form w t = rk (H.len w ^ 2) := by rw [ht, H.sub_right, ww, sub_zero]; exact q_eq I w
  have n : (rk (H.len w ^ 2) : K) ≠ 0 := rk_ne (pow_ne_zero 2 (len_pos I w0).ne')
  have s0 : s ≠ 0 := fun k => n (by rw [← ss, k, H.zero_right])
  have t0 : t ≠ 0 := fun k => n (by rw [← wt, k, H.zero_right])
  have st : H.form s t = 0 := by
    rw [hs, H.add_left, wt, ht, H.sub_right, ww', zero_sub, show H.form w' w' = rk (H.len w' ^ 2) from q_eq I w', l,
      add_neg_cancel]
  obtain ⟨d, hd, es⟩ := exists_unit I s0
  obtain ⟨c, hc, et⟩ := exists_unit I t0
  have ns : (rk (H.len s) : K) ≠ 0 := rk_ne (len_pos I s0).ne'
  have nt : (rk (H.len t) : K) ≠ 0 := rk_ne (len_pos I t0).ne'
  have dd := unit_form I hd
  have cc := unit_form I hc
  have ed : H.form e d = 0 := by
    have : H.form e s = 0 := by rw [hs, H.add_right, ew, ew', add_zero]
    rw [es, H.smul_right] at this; exact (mul_eq_zero.1 this).resolve_right ns
  have ec : H.form e c = 0 := by
    have : H.form e t = 0 := by rw [ht, H.sub_right, ew, ew', sub_zero]
    rw [et, H.smul_right] at this; exact (mul_eq_zero.1 this).resolve_right nt
  have dc : H.form d c = 0 := by
    have h1 : H.form (d <• (rk (H.len s) : K)) (c <• (rk (H.len t) : K)) = 0 := by rw [← es, ← et]; exact st
    rw [H.smul_right, form_rk_smul] at h1
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right nt)).resolve_left ns
  -- the coordinates
  set D := H.len s / 2 with hD
  have D0 : 0 < D := half_pos (len_pos I s0)
  set E := √(1 + D ^ 2) with hE'
  have E0 : 0 < E := Real.sqrt_pos.2 (by positivity)
  have hE : E ^ 2 = 1 + D ^ 2 := Real.sq_sqrt (by positivity)
  set r := H.len t / 2 / E with hr
  have r0 : 0 < r := div_pos (half_pos (len_pos I t0)) E0
  have rE : r * E = H.len t / 2 := div_mul_cancel₀ _ E0.ne'
  have two : (rk (1 / 2) : K) + rk (1 / 2) = 1 := by
    show algebraMap ℝ K _ + algebraMap ℝ K _ = 1
    rw [← map_add, show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num, map_one]
  have halfv : ∀ v : V, v <• (rk (1 / 2) : K) + v <• (rk (1 / 2) : K) = v := fun v => by
    rw [← add_smul, ← MulOpposite.op_add, two, smul_one']
  have hds : d <• (rk D : K) = s <• (rk (1 / 2) : K) := by
    conv_rhs => rw [es, ← smul_mul, ← rk_mul]
    rw [hD]; congr 3; ring
  have hct : c <• (rk (r * E) : K) = t <• (rk (1 / 2) : K) := by
    conv_rhs => rw [et, ← smul_mul, ← rk_mul]
    rw [rE]; congr 3; ring
  have e1 : w = d <• (rk D : K) + c <• (rk (r * E) : K) := by
    rw [hds, hct, ← smul_add, show s + t = w + w by rw [hs, ht]; abel, smul_add, halfv]
  have e2 : w' = d <• (rk D : K) + (-c) <• (rk (r * E) : K) := by
    rw [smul_neg, hds, hct, ← smul_neg, ← smul_add, show s + -t = w' + w' by rw [hs, ht]; abel, smul_add, halfv]
  have cc' : H.form (-c) (-c) = 1 := by rw [H.neg_left, H.neg_right, neg_neg, cc]
  have xh := form_h I ee ec r
  have xz := form_h I ee ed D
  have key : ∀ {w : V} {c' : V} (_ : w = d <• (rk D : K) + c' <• (rk (r * E) : K)) (_ : H.form c' c' = 1)
      (_ : H.form e c' = 0) (_ : H.form d c' = 0) (xy : H.form (e + w) e ≠ 0),
      Seq.Eqv (dt xy) ((dt xh).app (dt xz)) := by
    rintro w c' rfl h1 h2 h3 xy
    exact dt_two I big ee dd ed D0 r0 E0 hE h1 cc h2 ec h3 dc xy xh xz
  exact (key e1 cc ec dc xy).trans (key e2 cc' (by rw [H.neg_right, ec, neg_zero])
    (by rw [H.neg_right, dc, neg_zero]) xy').symm

/-- **detours of the same length** -/
theorem dt_same {e w w' : V} (ee : H.form e e = 1) (ew : H.form e w = 0) (ew' : H.form e w' = 0)
    (l : H.len w = H.len w') (xy : H.form (e + w) e ≠ 0) (xy' : H.form (e + w') e ≠ 0) :
    Seq.Eqv (dt xy) (dt xy') := by
  by_cases w0 : w = 0
  · have w0' : w' = 0 := (len_zero I).1 (by rw [← l]; exact (len_zero I).2 w0)
    subst w0; subst w0'; exact .refl _
  obtain ⟨g, g0, g1, g2, g3⟩ := exists_unit3 I big e w w'
  have lp := len_pos I w0
  have lg : H.len (g <• (rk (H.len w) : K)) = H.len w := by
    rw [len_smul I, len_eq_one I g0, one_mul, rk_norm, abs_of_pos lp]
  have eg : H.form e (g <• (rk (H.len w) : K)) = 0 := by rw [H.smul_right, g1, zero_mul]
  have h1 := dt_orth I big ee ew eg (by rw [H.smul_right, g2, zero_mul]) w0 lg.symm xy (form_h I ee g1 _)
  have h2 := dt_orth I big ee ew' eg (by rw [H.smul_right, g3, zero_mul])
    (fun k => lp.ne' (by rw [l]; exact (len_zero I).2 k)) (by rw [lg, l]) xy' (form_h I ee g1 _)
  exact h1.trans h2.symm

omit big in
/-- the size of a detour in coordinates -/
theorem len_of_pr {e w w' : V} (ee : H.form e e = 1) (e0 : e ≠ 0) (ew : H.form e w = 0) (ew' : H.form e w' = 0)
    (n : e + w ≠ 0) (n' : e + w' ≠ 0)
    (h : H.pr (line K e e0) (line K (e + w) n) = H.pr (line K e e0) (line K (e + w') n')) :
    H.len w = H.len w' := by
  rw [pr_around I ee e0 ew, pr_around I ee e0 ew', inv_inj] at h
  exact (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).1 (by linarith)

/-- **Detours `(x, y, x)` and `(x, y', x)` of the same size are related.** -/
theorem back_same {x y y' : Point (Submodule Kᵐᵒᵖ V)} (h : ¬ H.excl.perp x y) (h' : ¬ H.excl.perp x y')
    (e : H.pr x y = H.pr x y') : Seq.Eqv (Seq.back h) (Seq.back h') := by
  obtain ⟨u, u0, uu, rfl⟩ := exists_uline I x
  obtain ⟨w, uw, xy, rfl⟩ := exists_around I uu u0 h
  obtain ⟨w', uw', xy', rfl⟩ := exists_around I uu u0 h'
  exact dt_same I big uu uw uw' (len_of_pr I uu u0 uw uw' _ _ e) xy xy'

omit big in
/-- a state in given distance and direction -/
theorem pr_dir {e c : V} (ee : H.form e e = 1) (cc : H.form c c = 1) (e0 : e ≠ 0) (ec : H.form e c = 0)
    {p : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) :
    H.pr (line K e e0) (line K (e + c <• (rk √(1 / p - 1) : K)) (ne_left H (form_h I ee ec _))) = p := by
  have i : 0 ≤ 1 / p - 1 := by rw [sub_nonneg, le_div_iff₀ p0]; linarith
  rw [pr_around I ee e0 (by rw [H.smul_right, ec, zero_mul]), len_smul I, len_eq_one I cc, one_mul, rk_norm,
    sq_abs, Real.sq_sqrt i, add_sub_cancel, one_div, inv_inv]

/-- there is a state in every distance -/
theorem exists_dist (x : Point (Submodule Kᵐᵒᵖ V)) {p : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) :
    ∃ (y : Point (Submodule Kᵐᵒᵖ V)) (_ : ¬ H.excl.perp x y), H.pr x y = p := by
  obtain ⟨u, u0, uu, rfl⟩ := exists_uline I x
  obtain ⟨c, cc, uc, -, -⟩ := exists_unit3 I big u u u
  exact ⟨_, ne_perp (form_h I uu uc √(1 / p - 1)), pr_dir I uu cc u0 uc p0 p1⟩

variable (H) in
omit I big [Scalars K] in
open Classical in
/-- **a detour at `x` of size `p`** -/
def fp (x : Point (Submodule Kᵐᵒᵖ V)) (p : ℝ) : H.excl.Seq x x :=
  if h : ∃ (y : Point (Submodule Kᵐᵒᵖ V)) (_ : ¬ H.excl.perp x y), H.pr x y = p then
    Seq.back h.choose_spec.choose else .nil x

theorem fp_spec (x : Point (Submodule Kᵐᵒᵖ V)) {p : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) :
    ∃ (y : Point (Submodule Kᵐᵒᵖ V)) (h : ¬ H.excl.perp x y), H.pr x y = p ∧ H.fp x p = Seq.back h := by
  have h := exists_dist I big x p0 p1
  refine ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, ?_⟩
  unfold fp; rw [dif_pos h]

theorem fp_back {x y : Point (Submodule Kᵐᵒᵖ V)} (h : ¬ H.excl.perp x y) :
    Seq.Eqv (H.fp x (H.pr x y)) (Seq.back h) := by
  obtain ⟨y', h', e, e'⟩ := fp_spec I big x (pr_pos I h) (pr_le_one I x y)
  rw [e']; exact back_same I big h' h e

omit big in
theorem pi_back {x y : Point (Submodule Kᵐᵒᵖ V)} (h : ¬ H.excl.perp x y) :
    H.pi (Seq.back h) = H.pr x y ^ 2 := by
  unfold Seq.back; rw [pi_app, pi_step I, pi_step I, pr_comm y x, pow_two]

theorem pi_fp (x : Point (Submodule Kᵐᵒᵖ V)) {p : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) : H.pi (H.fp x p) = p ^ 2 := by
  obtain ⟨y, h, e, e'⟩ := fp_spec I big x p0 p1
  rw [e', pi_back I, e]

theorem fp_one (x : Point (Submodule Kᵐᵒᵖ V)) : Seq.Eqv (H.fp x 1) (.nil x) := by
  have := fp_back I big (H.excl.irrefl x)
  rw [pr_self I] at this
  refine this.trans (.of_eq ?_)
  unfold Seq.back; rw [Seq.step_self]; rfl

/-- **sizes are multiplied** -/
theorem fp_mul (x : Point (Submodule Kᵐᵒᵖ V)) {p p' : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) (p0' : 0 < p') (p1' : p' ≤ 1) :
    Seq.Eqv ((H.fp x p).app (H.fp x p')) (H.fp x (p * p')) := by
  rcases p1.lt_or_eq with lt | rfl
  swap
  · rw [one_mul]; exact (fp_one I big x).right _
  rcases p1'.lt_or_eq with lt' | rfl
  swap
  · rw [mul_one]; exact ((fp_one I big x).left _).trans (.of_eq (Seq.app_nil _))
  obtain ⟨e, e0, ee, rfl⟩ := exists_uline I x
  obtain ⟨d, dd, ed, -, -⟩ := exists_unit3 I big e e e
  obtain ⟨c, cc, ec, dc, -⟩ := exists_unit3 I big e d d
  have i : 0 < 1 / p - 1 := by rw [sub_pos, lt_div_iff₀ p0]; linarith
  have i' : 0 < 1 / p' - 1 := by rw [sub_pos, lt_div_iff₀ p0']; linarith
  set r := √(1 / p - 1) with hr
  set D := √(1 / p' - 1) with hD
  have r0 : 0 < r := Real.sqrt_pos.2 i
  have D0 : 0 < D := Real.sqrt_pos.2 i'
  have r2 : r ^ 2 = 1 / p - 1 := Real.sq_sqrt i.le
  have D2 : D ^ 2 = 1 / p' - 1 := Real.sq_sqrt i'.le
  set E := √(1 + D ^ 2) with hE'
  have E0 : 0 < E := Real.sqrt_pos.2 (by positivity)
  have hE : E ^ 2 = 1 + D ^ 2 := Real.sq_sqrt (by positivity)
  have ev : H.form e (d <• (rk D : K) + c <• (rk (r * E) : K)) = 0 := by
    rw [H.add_right, H.smul_right, H.smul_right, ed, ec, zero_mul, zero_mul, add_zero]
  have xy : H.form (e + (d <• (rk D : K) + c <• (rk (r * E) : K))) e ≠ 0 := by
    rw [from_e ee ev]; exact one_ne_zero
  have xh := form_h I ee ec r
  have xz := form_h I ee ed D
  have h1 := dt_two I big ee dd ed D0 r0 E0 hE cc cc ec ec dc dc xy xh xz
  have s1 : H.pr (line K e e0) (line K (e + c <• (rk r : K)) (ne_left H xh)) = p := pr_dir I ee cc e0 ec p0 p1
  have s2 : H.pr (line K e e0) (line K (e + d <• (rk D : K)) (ne_left H xz)) = p' := pr_dir I ee dd e0 ed p0' p1'
  have s3 : H.pr (line K e e0) (line K (e + (d <• (rk D : K) + c <• (rk (r * E) : K))) (ne_left H xy)) = p * p' := by
    rw [pr_around I ee e0 ev]
    have h2 := cb_form dd cc dc D (r * E) D (r * E)
    have h3 : H.len (d <• (rk D : K) + c <• (rk (r * E) : K)) ^ 2 = D ^ 2 + (r * E) ^ 2 := by
      have := q_eq I (cb (K := K) d c D (r * E))
      rw [show H.q (cb (K := K) d c D (r * E)) = rk (D * D + r * E * (r * E)) from h2] at this
      have := rk_inj this
      show H.len (cb (K := K) d c D (r * E)) ^ 2 = _
      rw [← this]; ring
    rw [h3, mul_pow, hE, r2, D2]
    field_simp
    ring
  have b1 := fp_back I big (ne_perp xh)
  have b2 := fp_back I big (ne_perp xz)
  have b3 := fp_back I big (ne_perp xy)
  rw [s1] at b1; rw [s2] at b2; rw [s3] at b3
  exact (b1.app b2).trans (h1.symm.trans b3.symm)

/-- a detour can be moved along a step -/
theorem fp_step {x z : Point (Submodule Kᵐᵒᵖ V)} (xz : ¬ H.excl.perp x z) {p : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) :
    Seq.Eqv ((Seq.step xz).app (H.fp z p)) ((H.fp x p).app (Seq.step xz)) := by
  by_cases ne : x = z
  · subst ne; rw [Seq.step_self, Seq.app_nil]; exact .refl _
  rcases p1.lt_or_eq with lt | rfl
  swap
  · exact (((fp_one I big z).left _).trans (.of_eq (Seq.app_nil _))).trans ((fp_one I big x).right _).symm
  obtain ⟨e, e0, ee, rfl⟩ := exists_uline I x
  obtain ⟨w, ew, hz, rfl⟩ := exists_around I ee e0 xz
  have w0 : w ≠ 0 := by rintro rfl; apply ne; congr 1; exact (add_zero e).symm
  obtain ⟨d, hd, hw⟩ := exists_unit I w0
  obtain ⟨D, D0, hw⟩ : ∃ D : ℝ, 0 < D ∧ w = d <• (rk D : K) := ⟨_, len_pos I w0, hw⟩
  have dd := unit_form I hd
  have ed : H.form e d = 0 := by
    rw [hw, H.smul_right] at ew; exact (mul_eq_zero.1 ew).resolve_right (rk_ne D0.ne')
  subst hw
  obtain ⟨c, cc, ec, dc, -⟩ := exists_unit3 I big e d d
  have i : 0 < 1 / p - 1 := by rw [sub_pos, lt_div_iff₀ p0]; linarith
  set r := √(1 / p - 1) with hr
  have r0 : 0 < r := Real.sqrt_pos.2 i
  have r2 : r ^ 2 = 1 / p - 1 := Real.sq_sqrt i.le
  set E := √(1 + D ^ 2) with hE'
  have E0 : 0 < E := Real.sqrt_pos.2 (by positivity)
  have hE : E ^ 2 = 1 + D ^ 2 := Real.sq_sqrt (by positivity)
  have zy := form_y_ne I (D := D) ee dd ed ec dc (r * E)
  have xh := form_h I ee ec r
  have h1 := Mv.all I big ee dd ed D0 r0 E0 hE cc cc ec ec dc dc hz zy xh
  have s1 : H.pr (line K e e0) (line K (e + c <• (rk r : K)) (ne_left H xh)) = p := pr_dir I ee cc e0 ec p0 p1
  have s2 : H.pr (line K (e + d <• (rk D : K)) (ne_left H hz))
      (line K (e + d <• (rk D : K) + c <• (rk (r * E) : K)) (ne_left H zy)) = p := by
    rw [pr_comm, pr_line]
    have n1 := form_y I (D := D) ee dd ed ec dc (r * E)
    have n2 : H.q (e + d <• (rk D : K)) = rk (1 + D ^ 2) := by
      have := form_y I (D := D) ee dd ed ec dc 0
      rwa [rk_z, smul_zero', add_zero] at this
    have n3 : H.q (e + d <• (rk D : K) + c <• (rk (r * E) : K)) = rk ((1 + D ^ 2) * (1 + r ^ 2)) := by
      have o : H.form (e + d <• (rk D : K)) (c <• (rk (r * E) : K)) = 0 := by
        rw [H.smul_right, H.add_left, form_rk_smul, ec, dc, mul_zero, add_zero, zero_mul]
      rw [H.q_add o, n2, H.q_smul, show H.q c = 1 from cc, mul_one, star_rk, ← rk_mul]
      show algebraMap ℝ K _ + algebraMap ℝ K _ = algebraMap ℝ K _
      rw [← map_add]; congr 1; linear_combination r ^ 2 * hE
    unfold wt
    have q1 : 0 < 1 + D ^ 2 := by positivity
    have q2 : 1 + r ^ 2 = 1 / p := by rw [r2]; ring
    rw [n1, n2, n3, rk_norm, rk_norm, q2, abs_of_pos q1, abs_of_pos (by positivity)]
    field_simp
  have b1 := fp_back I big (ne_perp xh)
  have b2 := fp_back I big (ne_perp zy)
  rw [s1] at b1; rw [s2] at b2
  exact ((b2.left _).trans h1).trans (b1.symm.right _)

/-- **a detour can be moved along every sequence** -/
theorem fp_comm {x y : Point (Submodule Kᵐᵒᵖ V)} (A : H.excl.Seq x y) {p : ℝ} (p0 : 0 < p) (p1 : p ≤ 1) :
    Seq.Eqv (A.app (H.fp y p)) ((H.fp x p).app A) := by
  refine Seq.ind (P := fun {x y} (A : H.excl.Seq x y) =>
    Seq.Eqv (A.app (H.fp y p)) ((H.fp x p).app A)) ?_ ?_ A
  · intro x; rw [Seq.app_nil]; exact .refl _
  · intro x y z h S _ ih
    have h1 := ih.left (Seq.step h)
    have h2 := (fp_step I big h p0 p1).right S
    rw [Seq.app_assoc]
    rw [Seq.app_assoc, Seq.app_assoc] at h2
    exact h1.trans h2

end ChainLaw.Herm
