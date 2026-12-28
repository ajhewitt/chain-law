import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Answers.Proofs.Choice
import Answers.Proofs.Forward
import Answers.Proofs.SecondPremise
import Answers.Words.QuatWorld

/-!
# The latter half of (2) is needed: a quaternionic world

`Answers.needed_exchange` and `Answers.quaternions_occur`: for the space `ℍⁿ` with all its projections (1)
holds, the order of two noes can matter, and round trips cannot always be exchanged, for all states `a`, `b`,
`c` that exclude one another.

Mathlib has no Hilbert spaces over `ℍ`.  So `ℍⁿ` is taken as a real Hilbert space with the
multiplication from the right, and its projections are the real ones that commute with it.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace Quaternion

namespace ChainLaw.Quat

variable {ι : Type*} [Fintype ι]

/-- A vector with all its length along a unit vector is a multiple of it. -/
theorem along {u v : V ι} (hu : ‖u‖ = 1) (h : ‖hh u v‖ ^ 2 = ‖v‖ ^ 2) : v = rt (hh u v) u := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff, norm_sub_sq_real, ← re_hh, hh_rt, norm_rt, hu,
    one_mul, h, ← hh_star u v, Quaternion.star_mul_self, Quaternion.re_coe,
    Quaternion.normSq_eq_norm_mul_self, ← pow_two, h]
  ring

/-! ### The projections -/

/-- The projection on the line of a unit vector. -/
def lineMap (u : V ι) : V ι →L[ℝ] V ι := LinearMap.toContinuousLinearMap
  { toFun := fun v => rt (hh u v) u
    map_add' := fun v w => by rw [hh_add, add_rt]
    map_smul' := fun r v => by rw [hh_smul, smul_rt]; rfl }

theorem lineMap_apply (u v : V ι) : lineMap u v = rt (hh u v) u := rfl

theorem lineMap_proj {u : V ι} (hu : ‖u‖ = 1) : IsStarProjection (lineMap u) := by
  constructor
  · ext1 v
    show rt (hh u (rt (hh u v) u)) u = rt (hh u v) u
    rw [hh_rt, hh_self, hu]; simp
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro v w
    show ⟪rt (hh u v) u, w⟫_ℝ = ⟪v, rt (hh u w) u⟫_ℝ
    rw [← re_hh, ← re_hh, rt_hh, hh_rt, hh_star]

/-- The question for a line. -/
def line (u : V ι) (hu : ‖u‖ = 1) : QProj ι :=
  ⟨⟨lineMap u, lineMap_proj hu⟩, fun q v => by
    show rt (hh u (rt q v)) u = rt q (rt (hh u v) u)
    rw [hh_rt, rt_rt]⟩

/-! ### The world -/

variable (e : V ι) (he : ‖e‖ = 1)

/-- The projection of an answer. -/
def op (Q : QProj ι) : V ι →L[ℝ] V ι := Q.1.1

theorem op_rt (Q : QProj ι) (q : ℍ) (v : V ι) : op Q (rt q v) = rt q (op Q v) := Q.2 q v

theorem op_proj (Q : QProj ι) : IsStarProjection (op Q) := Q.1.2

theorem op_line (u : V ι) (hu : ‖u‖ = 1) (v : V ι) : op (line u hu) v = rt (hh u v) u := rfl

theorem op_no (Q : QProj ι) (v : V ι) : op ((world e he).no Q) v = v - op Q v := rfl

theorem apply_map (w : List (QProj ι)) (v : V ι) :
    World.apply (fun Q : Proj ℝ (V ι) => Q.1) (w.map Subtype.val) v = World.apply op w v := by
  induction w generalizing v with
  | nil => rfl
  | cons Q w ih => exact ih _

theorem born (w : List (QProj ι)) : (world e he).P w = ‖World.apply op w e‖ ^ 2 := by
  show ‖World.apply (fun Q : Proj ℝ (V ι) => Q.1) (w.map Subtype.val) e‖ ^ 2 = _
  rw [apply_map]

theorem apply_rt (w : List (QProj ι)) (q : ℍ) (v : V ι) :
    World.apply op w (rt q v) = rt q (World.apply op w v) := by
  induction w generalizing v with
  | nil => rfl
  | cons Q w ih => show World.apply op w (op Q (rt q v)) = _; rw [op_rt, ih]; rfl

theorem apply_real (w : List (QProj ι)) (r : ℝ) (v : V ι) :
    World.apply op w (r • v) = r • World.apply op w v := by
  have h : ∀ v : V ι, r • v = rt (r : ℍ) v := fun v => by
    ext1 i; simp [Algebra.smul_def, Quaternion.coe_commutes]
  rw [h, h, apply_rt]

variable {e he}

/-- The state `x` is that of the unit vector `v`. -/
def At (x : (world e he).State) (v : V ι) : Prop :=
  ‖v‖ = 1 ∧ ∀ u, x.prob u = ‖World.apply op u v‖ ^ 2

theorem At.rt {x : (world e he).State} {v : V ι} (h : At x v) {q : ℍ} (hq : ‖q‖ = 1) :
    At x (rt q v) := by
  refine ⟨by rw [norm_rt, h.1, hq, one_mul], fun u => ?_⟩
  rw [apply_rt, norm_rt, hq, mul_one, h.2]

theorem apply_app (w u : List (QProj ι)) (v : V ι) :
    World.apply op (w ++ u) v = World.apply op u (World.apply op w v) := World.apply_append op w u v

theorem scaled {r : ℝ} {n m : ℝ} (hn : n ≠ 0) : m ^ 2 / n ^ 2 = (n⁻¹ * m) ^ 2 := by
  field_simp

theorem lead_ne {x : (world e he).State} {v : V ι} (h : At x v) {L : List (QProj ι)}
    (p : 0 < x.prob L) : World.apply op L v ≠ 0 := by
  intro k
  rw [h.2 L, k, norm_zero] at p
  norm_num at p

theorem lead_prob {x : (world e he).State} {v : V ι} (h : At x v) {L : List (QProj ι)}
    {s : (world e he).State} (hs : World.Leads x L s) (u : List (QProj ι)) :
    s.prob u = (‖World.apply op L v‖⁻¹ * ‖World.apply op u (World.apply op L v)‖) ^ 2 := by
  have h1 := h.2 (L ++ u)
  have h2 := h.2 L
  rw [apply_app] at h1
  have h3 := hs.2 u
  rw [h1, h2] at h3
  rw [h3]
  exact scaled (r := 0) (norm_ne_zero_iff.2 (lead_ne h hs.1))

/-- Where a sequence leads, as a vector. -/
theorem lead_at {x : (world e he).State} {v : V ι} (h : At x v) {L : List (QProj ι)}
    {s : (world e he).State} (hs : World.Leads x L s) :
    At s (‖World.apply op L v‖⁻¹ • World.apply op L v) := by
  constructor
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (lead_ne h hs.1))]
  · intro u
    rw [apply_real, norm_smul, norm_inv, norm_norm, lead_prob h hs u]

theorem leads_of {x : (world e he).State} {v : V ι} (h : At x v) {L : List (QProj ι)}
    (n : World.apply op L v ≠ 0) : ∃ s, World.Leads x L s := by
  have p : 0 < x.prob L := by rw [h.2]; have := norm_pos_iff.2 n; positivity
  exact ⟨_, World.leads_iff.2 ⟨p, rfl⟩⟩

theorem own_at : At (World.own (world e he)) e := ⟨he, fun u => born e he u⟩

theorem exists_at (x : (world e he).State) : ∃ v, At x v := by
  obtain ⟨w, hw, h⟩ := x.2
  have hw' : 0 < (World.own (world e he)).prob w := hw
  have hx : x = (World.own (world e he)).run w hw' := World.State.ext h
  exact ⟨_, lead_at own_at (World.leads_iff.2 ⟨hw', hx⟩)⟩

/-- **Every line is the line of a state.** -/
theorem state_at {v : V ι} (hv : ‖v‖ = 1) : ∃ x : (world e he).State, At x v := by
  -- a sequence that takes `e` to a multiple of `v`
  have use : ∀ (L : List (QProj ι)) (q : ℍ), q ≠ 0 → World.apply op L e = rt q v →
      ∃ x : (world e he).State, At x v := by
    intro L q hq h
    have n : World.apply op L e ≠ 0 := by
      rw [h, ← norm_ne_zero_iff, norm_rt, hv, one_mul]; exact norm_ne_zero_iff.2 hq
    obtain ⟨s, hs⟩ := leads_of (own_at (e := e) (he := he)) n
    have hr := lead_at own_at hs
    rw [h, ← smul_rt] at hr
    set r := ‖rt q v‖⁻¹
    have n1 : ‖r • q‖ = 1 := by
      have := hr.1; rwa [norm_rt, hv, one_mul] at this
    have n0 : r • q ≠ 0 := by intro k; rw [k, norm_zero] at n1; exact zero_ne_one n1
    have := hr.rt (q := (r • q)⁻¹) (by rw [norm_inv, n1, inv_one])
    rw [rt_rt, mul_inv_cancel₀ n0, rt_one] at this
    exact ⟨s, this⟩
  by_cases h : hh v e = 0
  · -- by way of `v + e`
    have h' : hh e v = 0 := by rw [← hh_star, h, star_zero]
    have vv : hh v v = 1 := by rw [hh_self, hv]; simp
    have ee : hh e e = 1 := by rw [hh_self, he]; simp
    have ns : ‖v + e‖ ^ 2 = 2 := by
      rw [norm_add_sq_real, ← re_hh, h, hv, he]; norm_num
    have n0 : ‖v + e‖ ≠ 0 := by intro k; rw [k] at ns; norm_num at ns
    set r := ‖v + e‖⁻¹ with hr
    have rr : r * r = 1 / 2 := by
      rw [hr, ← mul_inv, ← pow_two, ns]; norm_num
    have hu : ‖r • (v + e)‖ = 1 := by
      rw [norm_smul, hr, norm_inv, norm_norm, inv_mul_cancel₀ n0]
    refine use [line _ hu, line v hv] ((1 / 2 : ℝ) : ℍ)
      (by rw [Ne, ← norm_eq_zero, Quaternion.norm_coe]; norm_num) ?_
    show op (line v hv) (op (line _ hu) e) = _
    rw [op_line, op_line]
    have e1 : hh (r • (v + e)) e = (r : ℍ) := by
      rw [smul_hh, add_hh, h, ee]; ext <;> simp
    rw [e1, rt_smul, hh_smul, hh_rt, hh_add, vv, h]
    congr 1
    have : r • ((1 + 0) * (r : ℍ)) = ((r * r : ℝ) : ℍ) := by ext <;> simp
    rw [this, rr]
  · exact use [line v hv] _ h rfl

/-- A unit vector of a state. -/
def vec (x : (world e he).State) : V ι := Classical.choose (exists_at x)

theorem vec_at (x : (world e he).State) : At x (vec x) := Classical.choose_spec (exists_at x)

/-- The answer that asks for a state. -/
def ans (x : (world e he).State) : QProj ι := line (vec x) (vec_at x).1

theorem prob_ans {x y : (world e he).State} {v : V ι} (hy : At y v) :
    y.prob [ans x] = ‖hh (vec x) v‖ ^ 2 := by
  rw [hy.2]
  show ‖op (ans x) v‖ ^ 2 = _
  rw [ans, op_line, norm_rt, (vec_at x).1, one_mul]

/-- The answer for a state, in terms of any of its unit vectors. -/
theorem op_ans {x : (world e he).State} {u : V ι} (hu : At x u) (v : V ι) :
    op (ans x) v = rt (hh u v) u := by
  have h1 : ‖hh (vec x) u‖ ^ 2 = 1 := by
    have a := prob_ans (x := x) (vec_at x)
    rw [hh_self, (vec_at x).1] at a
    rw [← prob_ans hu, a]; simp
  have h2 := along (vec_at x).1 (v := u) (by rw [h1, hu.1, one_pow])
  set q := hh (vec x) u
  have qq : q * star q = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← pow_two, h1]; simp
  rw [ans, op_line, h2, rt_rt, rt_hh, ← mul_assoc, qq, one_mul]

/-- **(1) holds.** -/
theorem one : (world e he).Premise1 ans where
  certain x y := by
    have hy := vec_at y
    rw [prob_ans hy]
    constructor
    · intro h
      have h2 := along (vec_at x).1 (v := vec y) (by rw [h, hy.1, one_pow])
      have n : ‖hh (vec x) (vec y)‖ = 1 := by
        have := norm_nonneg (hh (vec x) (vec y)); nlinarith
      refine World.State.ext fun u => ?_
      rw [hy.2, h2, apply_rt, norm_rt, n, mul_one, (vec_at x).2]
    · rintro rfl; rw [hh_self, hy.1]; simp
  chain x Q hQ w := by
    have hx := vec_at x
    have fix : op Q (vec x) = vec x := by
      have a := proj_sq (op_proj Q) (vec x)
      rw [hx.2] at hQ
      have hQ' : ‖op Q (vec x)‖ ^ 2 = 1 := hQ
      rw [hQ', hx.1] at a
      have : ‖(1 - op Q) (vec x)‖ ^ 2 = 0 := by linarith
      have : (1 - op Q) (vec x) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      have : vec x - op Q (vec x) = 0 := this
      exact (sub_eq_zero.1 this).symm
    -- the projection is symmetric for the quaternionic product, too
    have sa : ∀ v, hh (vec x) (op Q v) = hh (vec x) v := by
      intro v
      have re : ∀ q : ℍ, (hh (vec x) (op Q v) * q).re = (hh (vec x) v * q).re := by
        intro q
        rw [← hh_rt, ← hh_rt, re_hh, re_hh, ← op_rt, ← proj_symm (op_proj Q), fix]
      have h0 := re (star (hh (vec x) (op Q v) - hh (vec x) v))
      have : ((hh (vec x) (op Q v) - hh (vec x) v) *
          star (hh (vec x) (op Q v) - hh (vec x) v)).re = 0 := by
        rw [sub_mul, Quaternion.re_sub, h0, sub_self]
      rw [Quaternion.self_mul_star, Quaternion.re_coe, Quaternion.normSq_eq_zero] at this
      exact sub_eq_zero.1 this
    rw [born, born, World.apply_append, World.apply_append]
    show ‖op (ans x) (op Q _)‖ ^ 2 = ‖op (ans x) _‖ ^ 2
    rw [ans, op_line, op_line, sa]

/-! ### Excursions -/

theorem at_unique {x : (world e he).State} {u v : V ι} (hu : At x u) (hv : At x v) :
    v = rt (hh u v) u := by
  have h1 : op (ans x) v = v := by
    have a := proj_sq (op_proj (ans x)) v
    have b := (one (e := e) (he := he)).self x
    rw [hv.2] at b
    have b' : ‖op (ans x) v‖ ^ 2 = 1 := b
    rw [b', hv.1] at a
    have : ‖(1 - op (ans x)) v‖ ^ 2 = 0 := by linarith
    have : (1 - op (ans x)) v = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    have : v - op (ans x) v = 0 := this
    exact (sub_eq_zero.1 this).symm
  rw [← op_ans hu, h1]

theorem op_no_ans {x : (world e he).State} {u : V ι} (hu : At x u) (v : V ι) :
    op ((world e he).no (ans x)) v = v - rt (hh u v) u := by
  rw [op_no, op_ans hu]

/-- `√2⁻¹` -/
def half : ℝ := (Real.sqrt 2)⁻¹

theorem half_sq : half * half = 1 / 2 := by
  unfold half; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem half_ne : half ≠ 0 := by
  intro h; have := half_sq; rw [h] at this; norm_num at this

theorem smul_mul_coe (r s : ℝ) (p : ℍ) : r • p * (s : ℍ) = (r * s) • p := by
  ext <;> simp <;> ring

/-- The unit quaternions `i` and `j`. -/
def qi : ℍ := ⟨0, 1, 0, 0⟩
@[inherit_doc qi] def qj : ℍ := ⟨0, 0, 1, 0⟩

@[simp] theorem qi_re : qi.re = 0 := rfl
@[simp] theorem qi_imI : qi.imI = 1 := rfl
@[simp] theorem qi_imJ : qi.imJ = 0 := rfl
@[simp] theorem qi_imK : qi.imK = 0 := rfl
@[simp] theorem qj_re : qj.re = 0 := rfl
@[simp] theorem qj_imI : qj.imI = 0 := rfl
@[simp] theorem qj_imJ : qj.imJ = 1 := rfl
@[simp] theorem qj_imK : qj.imK = 0 := rfl

theorem norm_qi : ‖qi‖ = 1 := by
  have : ‖qi‖ * ‖qi‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simp
  have := norm_nonneg qi; nlinarith

theorem norm_qj : ‖qj‖ = 1 := by
  have : ‖qj‖ * ‖qj‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']; simp
  have := norm_nonneg qj; nlinarith

/-- Three states that exclude one another, with unit vectors. -/
structure Frame (a b c : (world e he).State) (α β γ : V ι) : Prop where
  a : At a α
  b : At b β
  c : At c γ
  ab : hh α β = 0
  ac : hh α γ = 0
  bc : hh β γ = 0

namespace Frame

variable {a b c : (world e he).State} {α β γ : V ι}

theorem ba (F : Frame a b c α β γ) : hh β α = 0 := by rw [← hh_star, F.ab, star_zero]
theorem ca (F : Frame a b c α β γ) : hh γ α = 0 := by rw [← hh_star, F.ac, star_zero]
theorem cb (F : Frame a b c α β γ) : hh γ β = 0 := by rw [← hh_star, F.bc, star_zero]
theorem aa (F : Frame a b c α β γ) : hh α α = 1 := by rw [hh_self, F.a.1]; simp
theorem bb (F : Frame a b c α β γ) : hh β β = 1 := by rw [hh_self, F.b.1]; simp
theorem cc (F : Frame a b c α β γ) : hh γ γ = 1 := by rw [hh_self, F.c.1]; simp

theorem swap (F : Frame a b c α β γ) : Frame a c b α γ β :=
  ⟨F.a, F.c, F.b, F.ac, F.ab, F.cb⟩

/-- The vector `α p + β r + γ t`. -/
def comb (_ : Frame a b c α β γ) (p r t : ℍ) : V ι := rt p α + rt r β + rt t γ

theorem hh_a (F : Frame a b c α β γ) (p r t : ℍ) : hh α (F.comb p r t) = p := by
  unfold comb; rw [hh_add, hh_add, hh_rt, hh_rt, hh_rt, F.aa, F.ab, F.ac]; simp
theorem hh_b (F : Frame a b c α β γ) (p r t : ℍ) : hh β (F.comb p r t) = r := by
  unfold comb; rw [hh_add, hh_add, hh_rt, hh_rt, hh_rt, F.ba, F.bb, F.bc]; simp
theorem hh_c (F : Frame a b c α β γ) (p r t : ℍ) : hh γ (F.comb p r t) = t := by
  unfold comb; rw [hh_add, hh_add, hh_rt, hh_rt, hh_rt, F.ca, F.cb, F.cc]; simp

/-- For every unit quaternion `q` there is a state between `a` and `b` with the vector
    `(α + β q)/√2`. -/
theorem state (F : Frame a b c α β γ) {q : ℍ} (hq : ‖q‖ = 1) :
    ∃ y : (world e he).State, At y (half • (α + rt q β)) ∧ World.Between ans a b y := by
  have n : ‖half • (α + rt q β)‖ = 1 := by
    have : ‖half • (α + rt q β)‖ ^ 2 = 1 := by
      rw [norm_smul, mul_pow, norm_add_sq_real, ← re_hh, hh_rt, F.ab, norm_rt, F.a.1, F.b.1, hq,
        Real.norm_eq_abs, sq_abs, pow_two, half_sq]
      simp; norm_num
    have := norm_nonneg (half • (α + rt q β)); nlinarith
  obtain ⟨y, hy⟩ := state_at (e := e) (he := he) n
  refine ⟨y, hy, fun z za zb => ?_⟩
  unfold World.Excludes at *
  have ex : ∀ {z x : (world e he).State} {v : V ι}, At x v → z.prob [ans x] = 0 →
      hh (vec z) v = 0 := by
    intro z x v hx h
    have h1 := at_unique (vec_at x) hx
    rw [prob_ans (vec_at z)] at h
    have h2 : hh (vec x) (vec z) = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    rw [h1, hh_rt, ← hh_star, h2]; simp
  rw [prob_ans hy, hh_smul, hh_add, hh_rt, ex F.a za, ex F.b zb]; simp

/-- What the no to such a state does. -/
theorem no_state (F : Frame a b c α β γ) {q : ℍ} {y : (world e he).State}
    (hy : At y (half • (α + rt q β))) (p r t : ℍ) :
    op ((world e he).no (ans y)) (F.comb p r t) =
      F.comb (p - (1 / 2 : ℝ) • (p + star q * r)) (r - (1 / 2 : ℝ) • (q * (p + star q * r))) t := by
  rw [op_no_ans hy, smul_hh, add_hh, rt_hh, F.hh_a, F.hh_b, smul_rt, rt_smul, smul_smul, half_sq,
    rt_add, rt_rt]
  unfold comb
  have sr : ∀ (p q : ℍ) (v : V ι), rt (p - q) v = rt p v - rt q v := fun p q v => by
    ext1 i; simp [mul_sub]
  rw [sr, sr, smul_rt, smul_rt, smul_add]
  abel

theorem no_b (F : Frame a b c α β γ) (p r t : ℍ) :
    op ((world e he).no (ans b)) (F.comb p r t) = F.comb p 0 t := by
  rw [op_no_ans F.b, F.hh_b]
  unfold comb; rw [rt_zero]; abel

/-- **The amplitude of an excursion with two noes before `b'`.** -/
theorem amplitude (F : Frame a b c α β γ) {q₁ q₂ : ℍ} (h1 : q₁ * star q₁ = 1)
    {y z : (world e he).State} (hy : At y (half • (α + rt q₁ β)))
    (hz : At z (half • (α + rt q₂ β))) (p t : ℍ) :
    World.apply op (World.noes ans [y, z] b) (F.comb p 0 t) =
      F.comb ((1 / 4 : ℝ) • ((1 + star q₂ * q₁) * p)) 0 t := by
  show op ((world e he).no (ans b)) (op ((world e he).no (ans z))
    (op ((world e he).no (ans y)) (F.comb p 0 t))) = _
  rw [F.no_state hy, F.no_state hz, F.no_b]
  congr 1
  simp only [mul_zero, add_zero, zero_sub, mul_neg, mul_smul_comm, add_mul, one_mul, mul_assoc]
  module

/-- Two sequences that lead `x` to one state have the same amplitude. -/
theorem same (F : Frame a b c α β γ) {x s : (world e he).State} {v : V ι} (hx : At x v)
    {L₁ L₂ : List (QProj ι)} {p₁ p₂ : ℍ} {t : ℝ} (ht : t ≠ 0)
    (h1 : World.apply op L₁ v = F.comb p₁ 0 (t : ℍ)) (h2 : World.apply op L₂ v = F.comb p₂ 0 (t : ℍ))
    (s1 : World.Leads x L₁ s) (s2 : World.Leads x L₂ s) : p₁ = p₂ := by
  have e1 := lead_at hx s1
  have e2 := lead_at hx s2
  have n1 : ‖World.apply op L₁ v‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (lead_ne hx s1.1))
  have n2 : ‖World.apply op L₂ v‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.2 (lead_ne hx s2.1))
  have e3 := at_unique e1 e2
  set r₁ := ‖World.apply op L₁ v‖⁻¹
  set r₂ := ‖World.apply op L₂ v‖⁻¹
  set k := hh (r₁ • World.apply op L₁ v) (r₂ • World.apply op L₂ v)
  rw [h1, h2] at e3
  have c1 := congrArg (hh γ) e3
  have c2 := congrArg (hh α) e3
  rw [hh_smul, hh_rt, hh_smul, F.hh_c, F.hh_c] at c1
  rw [hh_smul, hh_rt, hh_smul, F.hh_a, F.hh_a] at c2
  -- the factor is real
  have hk : k = ((r₂ / r₁ : ℝ) : ℍ) := by
    have h3 : ((r₁ * t : ℝ) : ℍ) * k = ((r₂ * t : ℝ) : ℍ) := by
      have : ∀ r t : ℝ, r • (t : ℍ) = ((r * t : ℝ) : ℍ) := fun r t => by ext <;> simp
      rw [← this, ← this]; exact c1.symm
    have n3 : ((r₁ * t : ℝ) : ℍ) ≠ 0 := by
      rw [Ne, ← norm_eq_zero, Quaternion.norm_coe, norm_eq_zero]; exact mul_ne_zero n1 ht
    apply mul_left_cancel₀ n3
    rw [h3, ← Quaternion.coe_mul]; congr 1; field_simp
  rw [hk] at c2
  have h4 : r₂ • p₂ = r₂ • p₁ := by
    rw [c2, smul_mul_coe]; congr 1; field_simp
  have := smul_right_injective ℍ n2 h4
  exact this.symm

end Frame

/-- **Over `ℍ`**: for all `a`, `b`, `c` that exclude one another the order of two noes can
    matter, and round trips cannot always be exchanged. -/
theorem quat_row {a b c : (world e he).State} (hab : World.Excludes ans a b)
    (hac : World.Excludes ans a c) (hbc : World.Excludes ans b c) :
    World.OrderCanMatter ans a b c ∧ ¬ World.RoundTripsExchange ans a b c := by
  have ex : ∀ {x y : (world e he).State}, World.Excludes ans x y → hh (vec x) (vec y) = 0 := by
    intro x y h
    unfold World.Excludes at h
    rw [prob_ans (vec_at x)] at h
    rw [← hh_star, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h), star_zero]
  have F : Frame a b c (vec a) (vec b) (vec c) :=
    ⟨vec_at a, vec_at b, vec_at c, ex hab, ex hac, ex hbc⟩
  have u1 : (1 : ℍ) * star 1 = 1 := by simp
  have ui : qi * star qi = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_qi]; simp
  have uj : qj * star qj = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_qj]; simp
  obtain ⟨y, hy, by'⟩ := F.state (q := 1) (by simp)
  obtain ⟨z, hz, bz⟩ := F.state norm_qi
  obtain ⟨w, hw, bw⟩ := F.state norm_qj
  obtain ⟨x, hx, bx⟩ := F.swap.state (q := 1) (by simp)
  -- the vector of `x`, and that of `a`
  have ex' : half • (vec a + rt 1 (vec c)) = F.comb (half : ℍ) 0 (half : ℍ) := by
    unfold Frame.comb
    have : ∀ (r : ℝ) (v : V ι), rt (r : ℍ) v = r • v := fun r v => by
      have h1 : (r : ℍ) = r • (1 : ℍ) := by ext <;> simp
      rw [h1, smul_rt, rt_one]
    rw [this, this, rt_zero, rt_one, smul_add]; abel
  rw [ex'] at hx
  have ea : vec a = F.comb 1 0 0 := by
    unfold Frame.comb; rw [rt_zero, rt_zero, rt_one]; abel
  have ha := F.a
  rw [ea] at ha
  have mem : ∀ {y z : (world e he).State}, World.Between ans a b y → World.Between ans a b z →
      ∀ s ∈ [y, z], World.Between ans a b s := by
    intro y z hy hz s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact hy
    · rwa [List.mem_singleton.1 hs]
  -- an excursion is possible if its amplitude has a real part
  have poss : ∀ {y z : (world e he).State} {q₁ q₂ : ℍ}, q₁ * star q₁ = 1 →
      At y (half • (vec a + rt q₁ (vec b))) → At z (half • (vec a + rt q₂ (vec b))) →
      (1 + star q₂ * q₁).re ≠ 0 → World.Between ans a b y → World.Between ans a b z →
      World.Excursion ans a b (World.noes ans [y, z] b) := by
    intro y z q₁ q₂ h1 hy hz re b1 b2
    refine ⟨[y, z], mem b1 b2, rfl, ?_⟩
    rw [ha.2, F.amplitude h1 hy hz]
    have : F.comb ((1 / 4 : ℝ) • ((1 + star q₂ * q₁) * 1)) 0 0 ≠ 0 := by
      intro k
      have := congrArg (hh (vec a)) k
      rw [F.hh_a] at this
      have h0 : hh (vec a) (0 : V ι) = 0 := by simp [hh]
      rw [h0, mul_one] at this
      have := congrArg (fun q : ℍ => q.re) this
      simp only [Quaternion.re_smul, smul_eq_mul, Quaternion.re_zero] at this
      exact re (by linarith)
    have := norm_pos_iff.2 this
    positivity
  have E1 := poss u1 hy hz (by simp) by' bz
  have E3 := poss u1 hy hw (by simp) by' bw
  have go : ∀ {L : List (QProj ι)} {p : ℍ}, World.apply op L (F.comb (half : ℍ) 0 (half : ℍ)) =
      F.comb p 0 (half : ℍ) → ∃ s, World.Leads x L s := by
    intro L p h
    refine leads_of hx ?_
    rw [h]; intro k
    have := congrArg (hh (vec c)) k
    rw [F.hh_c] at this
    have h0 : hh (vec c) (0 : V ι) = 0 := by simp [hh]
    rw [h0] at this
    rw [← norm_eq_zero, Quaternion.norm_coe, norm_eq_zero] at this
    exact half_ne this
  have hn : (half : ℍ) ≠ 0 := by
    rw [Ne, ← norm_eq_zero, Quaternion.norm_coe, norm_eq_zero]; exact half_ne
  constructor
  · have a1 := F.amplitude u1 hy hz (half : ℍ) (half : ℍ)
    have a2 := F.amplitude ui hz hy (half : ℍ) (half : ℍ)
    obtain ⟨s, hs⟩ := go a1
    obtain ⟨t, ht⟩ := go a2
    refine ⟨x, y, z, bx, by', bz, s, t, hs, ht, ?_⟩
    rintro rfl
    have := F.same hx half_ne a1 a2 hs ht
    have := mul_right_cancel₀ hn (smul_right_injective ℍ (by norm_num : (1 / 4 : ℝ) ≠ 0) this)
    have := congrArg (fun q : ℍ => q.imI) this
    simp at this
    norm_num at this
  · intro h
    obtain ⟨s, h1, h2⟩ := h _ _ E1 E3 x bx
    have b1 := (apply_app (World.noes ans [y, z] b) (World.noes ans [y, w] b) _).trans
      ((congrArg _ (F.amplitude u1 hy hz (half : ℍ) (half : ℍ))).trans
        (F.amplitude u1 hy hw _ (half : ℍ)))
    have b2 := (apply_app (World.noes ans [y, w] b) (World.noes ans [y, z] b) _).trans
      ((congrArg _ (F.amplitude u1 hy hw (half : ℍ) (half : ℍ))).trans
        (F.amplitude u1 hy hz _ (half : ℍ)))
    have := F.same hx half_ne b1 b2 h1 h2
    have e1 : ∀ p q : ℍ, (1 / 4 : ℝ) • (p * (1 / 4 : ℝ) • (q * (half : ℍ))) =
        (1 / 16 : ℝ) • ((p * q) * (half : ℍ)) := by
      intro p q; rw [mul_smul_comm, smul_smul, mul_assoc]; norm_num
    rw [e1, e1] at this
    have := mul_right_cancel₀ hn (smul_right_injective ℍ (by norm_num : (1 / 16 : ℝ) ≠ 0) this)
    have := congrArg (fun q : ℍ => q.imK) this
    simp at this
    norm_num at this

/-- The quaternionic world is not complex: there all round trips could be exchanged. -/
theorem not_complex (h : (world e he).ThreeStates ans) : ¬ (world e he).IsComplex := by
  rintro ⟨_, _, _, _, _, _, R, -⟩
  obtain ⟨a, b, c, ab, ac, bc⟩ := h
  have ex := fun {x y : (world e he).State} => (World.excludes_choice (x := x) (y := y) one R.one).1
  exact (quat_row ab ac bc).2 (World.exchange_choice R.one one (R.two_all (ex ab) (ex ac) (ex bc)).2)

/-- The quaternionic world does not have (2), whatever answers are taken for the states. -/
theorem not_two {ans' : (world e he).State → QProj ι} (H : (world e he).Premise1 ans') :
    ¬ (world e he).Premise2 ans' := by
  intro h
  have h1 := World.Premise2.choice H one h
  obtain ⟨a, b, c, -, -, -, h3, -⟩ := id h1
  exact not_complex ⟨a, b, c, h3⟩ (World.forward ⟨ans, one, h1⟩)

/-- In `ℍⁿ`, `n ≥ 3`, some three states exclude one another. -/
theorem three [DecidableEq ι] {i j k : ι} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (world e he).ThreeStates ans := by
  let f : ι → V ι := fun i => WithLp.toLp 2 (Pi.single i 1)
  have n : ∀ i, ‖f i‖ = 1 := fun i => by
    exact (PiLp.norm_single 2 (fun _ : ι => ℍ) i 1).trans (by simp)
  have o : ∀ {i j : ι}, i ≠ j → hh (f i) (f j) = 0 := by
    intro i j h
    unfold hh
    refine Finset.sum_eq_zero fun m _ => ?_
    show star ((Pi.single i 1 : ι → ℍ) m) * (Pi.single j 1 : ι → ℍ) m = 0
    by_cases hm : m = i
    · subst hm; rw [Pi.single_eq_of_ne h, mul_zero]
    · rw [Pi.single_eq_of_ne hm, star_zero, zero_mul]
  choose x hx using fun i => state_at (e := e) (he := he) (n i)
  have ex : ∀ {i j : ι}, i ≠ j → World.Excludes ans (x i) (x j) := by
    intro i j h
    unfold World.Excludes
    rw [prob_ans (hx i), at_unique (hx j) (vec_at (x j)), rt_hh, o h.symm]; simp
  exact ⟨x i, x j, x k, ex ij, ex ik, ex jk⟩

/-- **(1) and the former half of (2), without the latter**: the world of all projections of `ℍ³`. -/
theorem quat_world : ∃ (A : Type) (W : World A) (ans : W.State → A), W.Premise1 ans ∧
    W.ThreeStates ans ∧
    (∀ a b c, World.Excludes ans a b → World.Excludes ans a c → World.Excludes ans b c →
      World.OrderCanMatter ans a b c) ∧
    (∀ ans', W.Premise1 ans' → ¬ W.Premise2 ans') ∧ ¬ W.IsComplex := by
  let e : V (Fin 3) := WithLp.toLp 2 (Pi.single 0 1)
  have he : ‖e‖ = 1 := (PiLp.norm_single 2 (fun _ : Fin 3 => ℍ) 0 1).trans (by simp)
  have h3 := three (e := e) (he := he) (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
  exact ⟨_, world e he, ans, one, h3, fun a b c h1 h2 h3 => (quat_row h1 h2 h3).1, fun _ H => not_two H, not_complex h3⟩

end ChainLaw.Quat
