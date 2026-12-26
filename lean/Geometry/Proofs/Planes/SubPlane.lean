import Geometry.Proofs.Planes.Frame

/-!
# Subplanes with the unit point

A set of points of the plane of `H₃(C, Γ)` that contains `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)` and `(1, 1, 1)`
and with two points the point orthogonal to both consists of the points with coordinates in a subring `C₀` of
`C`.  The scalars in `C₀` are a subfield `F₀`, the quotients `γᵢ/γ₁` lie in it, `C₀` is a composition algebra
over `F₀`, and the set is the plane of `H₃(C₀, Γ/γ₁)`.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace ChainLaw

attribute [local instance] _root_.Classical.propDecidable

variable {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C]

/-- a set of points with the frame and the unit point that is closed under the pole of two points -/
structure JData.Closed (J : JData F C) (S : Set (JPt C)) : Prop where
  pole : ∀ {x y}, x ∈ S → y ∈ S → x ≠ y → J.plane.pole x y ∈ S
  e0 : .aff 0 0 ∈ S
  e1 : .mid 0 ∈ S
  e2 : .tip ∈ S
  unit : .aff J.one J.one ∈ S

namespace JData.Closed

variable {J : JData F C} {S : Set (JPt C)} (h : J.Closed S)

include h

/-- the line of two points of the set belongs to a point of the set -/
theorem line {x y : JPt C} (hx : x ∈ S) (hy : y ∈ S) (xy : x ≠ y) {l : JLn C} (h1 : J.on x l) (h2 : J.on y l) : J.pl l ∈ S := by
  rw [(J.on_join xy).2.2 l h1 h2]; exact h.pole hx hy xy

/-- the point where two lines of the set meet is in the set -/
theorem meet {l m : JLn C} (hl : J.pl l ∈ S) (hm : J.pl m ∈ S) (lm : l ≠ m) {x : JPt C} (h1 : J.on x l) (h2 : J.on x m) : x ∈ S := by
  have ne : J.pl l ≠ J.pl m := fun k => lm (by rw [← J.ln_pl l, k, J.ln_pl])
  have : x = J.plane.pole (J.pl l) (J.pl m) := J.plane.unique ne
    (by show J.E x (J.pl l) = 0; rw [J.E_symm, J.orth_iff, J.ln_pl]; exact h1)
    (by show J.E x (J.pl m) = 0; rw [J.E_symm, J.orth_iff, J.ln_pl]; exact h2)
  rw [this]; exact h.pole hl hm ne

/-- the line of a point of the set -/
theorem polar {x : JPt C} (hx : x ∈ S) : J.pl (J.ln x) ∈ S := by
  have : J.pl (J.ln x) = x := J.ln_inj (J.ln_pl _)
  rwa [this]

theorem inf_mem : J.pl .inf ∈ S := h.e0
theorem horiz0 : J.pl (.horiz 0) ∈ S := h.line h.e0 h.e1 (by simp) (l := .horiz 0) rfl rfl
theorem slope00 : J.pl (.slope 0 0) ∈ S := h.line h.e0 h.e2 (by simp) (l := .slope 0 0) (by show (0 : C) = 0 + J.mul 0 0; rw [J.zero_mul, add_zero]) rfl
theorem slope10 : J.pl (.slope J.one 0) ∈ S := h.line h.e0 h.unit (by simp [J.one_ne.symm]) (l := .slope J.one 0)
  (by show (0 : C) = 0 + J.mul J.one 0; rw [J.mul_zero, add_zero]) (by show J.one = 0 + J.mul J.one J.one; rw [J.one_mul, zero_add])

theorem mid1 : .mid J.one ∈ S := h.meet h.inf_mem h.slope10 (by simp) (x := .mid J.one) trivial (J.one_mul J.one).symm

/-- a vertical line -/
theorem slope0 {c : C} (hc : .aff c 0 ∈ S) : J.pl (.slope 0 c) ∈ S :=
  h.line hc h.e2 (by simp) (l := .slope 0 c) (by show c = c + J.mul 0 0; rw [J.zero_mul, add_zero]) rfl

theorem diag {c : C} (hc : .aff c 0 ∈ S) : .aff c c ∈ S :=
  h.meet (h.slope0 hc) h.slope10 (by simp [J.one_ne.symm]) (by show c = c + J.mul 0 c; rw [J.zero_mul, add_zero])
    (by show c = 0 + J.mul J.one c; rw [J.one_mul, zero_add])

theorem horiz {c : C} (hc : .aff c 0 ∈ S) : J.pl (.horiz c) ∈ S := h.line (h.diag hc) h.e1 (by simp) (l := .horiz c) rfl rfl

theorem aff_mem {c d : C} (hc : .aff c 0 ∈ S) (hd : .aff d 0 ∈ S) : .aff c d ∈ S :=
  h.meet (h.slope0 hc) (h.horiz hd) (by simp) (by show c = c + J.mul 0 d; rw [J.zero_mul, add_zero]) rfl

/-- a point on a horizontal line of the set -/
theorem of_horiz {d : C} (hd : J.pl (.horiz d) ∈ S) : .aff d 0 ∈ S := by
  have : .aff d d ∈ S := h.meet hd h.slope10 (by simp) (x := .aff d d) rfl (by show d = 0 + J.mul J.one d; rw [J.one_mul, zero_add])
  have : J.pl (.slope 0 d) ∈ S := h.line this h.e2 (by simp) (l := .slope 0 d) (by show d = d + J.mul 0 d; rw [J.zero_mul, add_zero]) rfl
  exact h.meet this h.horiz0 (by simp) (x := .aff d 0) (by show d = d + J.mul 0 0; rw [J.zero_mul, add_zero]) rfl

theorem fst {c d : C} (hx : .aff c d ∈ S) : .aff c 0 ∈ S := by
  have : J.pl (.slope 0 c) ∈ S := h.line hx h.e2 (by simp) (l := .slope 0 c) (by show c = c + J.mul 0 d; rw [J.zero_mul, add_zero]) rfl
  exact h.meet this h.horiz0 (by simp) (x := .aff c 0) (by show c = c + J.mul 0 0; rw [J.zero_mul, add_zero]) rfl

theorem snd {c d : C} (hx : .aff c d ∈ S) : .aff d 0 ∈ S := h.of_horiz (h.line hx h.e1 (by simp) (l := .horiz d) rfl rfl)

theorem one_mem : .aff J.one 0 ∈ S := h.fst h.unit

theorem add_mem {a b : C} (ha : .aff a 0 ∈ S) (hb : .aff b 0 ∈ S) : .aff (a + b) 0 ∈ S := by
  have l : J.pl (.slope J.one a) ∈ S := h.line ha h.mid1 (by simp) (l := .slope J.one a) (by show a = a + J.mul J.one 0; rw [J.mul_zero, add_zero])
    (J.one_mul J.one).symm
  exact h.fst (h.meet l (h.horiz hb) (by simp) (x := .aff (a + b) b) (by show a + b = a + J.mul J.one b; rw [J.one_mul]) rfl)

theorem neg_mem {a : C} (ha : .aff a 0 ∈ S) : .aff (-a) 0 ∈ S := by
  have l : J.pl (.slope J.one a) ∈ S := h.line ha h.mid1 (by simp) (l := .slope J.one a) (by show a = a + J.mul J.one 0; rw [J.mul_zero, add_zero])
    (J.one_mul J.one).symm
  exact h.snd (h.meet l h.slope00 (by simp [J.one_ne]) (x := .aff 0 (-a)) (by show (0 : C) = a + J.mul J.one (-a); rw [J.one_mul, add_neg_cancel])
    (by show (0 : C) = 0 + J.mul 0 (-a); rw [J.zero_mul, add_zero]))

/-- a line through the point `(1, 0, 0)` of the frame -/
theorem slope {a : C} (ha : .aff a 0 ∈ S) : J.pl (.slope a 0) ∈ S :=
  h.line h.e0 (h.aff_mem ha h.one_mem) (by simp [J.one_ne.symm]) (l := .slope a 0) (by show (0 : C) = 0 + J.mul a 0; rw [J.mul_zero, add_zero])
    (by show a = 0 + J.mul a J.one; rw [J.mul_one, zero_add])

theorem mul_mem {a b : C} (ha : .aff a 0 ∈ S) (hb : .aff b 0 ∈ S) : .aff (J.mul a b) 0 ∈ S :=
  h.fst (h.meet (h.slope ha) (h.horiz hb) (by simp) (x := .aff (J.mul a b) b) (by show J.mul a b = 0 + J.mul a b; rw [zero_add]) rfl)

theorem inv_mem {a : C} (ha : .aff a 0 ∈ S) : .aff (J.inv a) 0 ∈ S := by
  by_cases a0 : a = 0
  · rw [a0]; unfold CompAlg.inv; rw [J.conj_zero, smul_zero]; exact h.e0
  · exact h.snd (h.meet (h.slope ha) (h.slope0 h.one_mem) (by simp [J.one_ne.symm]) (x := .aff J.one (J.inv a))
      (by show J.one = 0 + J.mul a (J.inv a); rw [J.mul_inv a0, zero_add]) (by show J.one = J.one + J.mul 0 _; rw [J.zero_mul, add_zero]))

theorem mid_iff {d : C} : .mid d ∈ S ↔ .aff d 0 ∈ S := by
  by_cases d0 : d = 0
  · rw [d0]; exact iff_of_true h.e1 h.e0
  · have ii : J.inv (J.inv d) = d := J.mul_left_cancel (J.inv_ne d0) (by rw [J.mul_inv (J.inv_ne d0), J.inv_mul d0])
    constructor
    · intro hd
      have l : J.pl (.slope (J.inv d) 0) ∈ S := h.line h.e0 hd (by simp) (l := .slope (J.inv d) 0) (by show (0 : C) = 0 + J.mul _ 0; rw [J.mul_zero, add_zero])
        (J.inv_mul d0).symm
      have := h.fst (h.meet l (h.horiz h.one_mem) (by simp) (x := .aff (J.inv d) J.one) (by show J.inv d = 0 + J.mul _ J.one; rw [J.mul_one, zero_add]) rfl)
      rw [← ii]; exact h.inv_mem this
    · intro hd
      exact h.meet (h.slope (h.inv_mem hd)) h.inf_mem (by simp) (x := .mid d) (J.inv_mul d0).symm trivial

/-- **The points of the set are the points with coordinates in the subring.** -/
theorem mem_iff (x : JPt C) : x ∈ S ↔ .aff (J.a x) 0 ∈ S ∧ .aff (J.b x) 0 ∈ S := by
  cases x with
  | aff c d => exact ⟨fun k => ⟨h.fst k, h.snd k⟩, fun k => h.aff_mem k.1 k.2⟩
  | mid d => exact h.mid_iff.trans ⟨fun k => ⟨h.one_mem, k⟩, fun k => k.2⟩
  | tip => exact iff_of_true h.e2 ⟨h.e0, h.one_mem⟩

/-! ### The conjugate, the norm and the scalars -/

/-- the scalar `γ₁/γ₂`, and `a/n(a)` -/
theorem polar_mem {a : C} (ha : .aff a 0 ∈ S) (a0 : a ≠ 0) : .aff ((-(J.g 0 / J.g 1) * (J.n a)⁻¹) • a) 0 ∈ S := by
  have := h.polar ha
  have e : J.ln (.aff a 0) = .slope 0 ((-(J.g 0 / J.g 1) * (J.n a)⁻¹) • a) := by
    show (if a = 0 then _ else _) = _
    rw [if_neg a0, J.conj_zero, J.mul_zero, smul_zero]
  rw [e] at this
  exact h.meet this h.horiz0 (by simp) (by show _ = _ + J.mul 0 0; rw [J.zero_mul, add_zero]) rfl

theorem g01_mem : .aff ((J.g 0 / J.g 1) • J.one) 0 ∈ S := by
  have := h.neg_mem (h.polar_mem h.one_mem J.one_ne)
  rwa [J.n_one, inv_one, mul_one, neg_smul, neg_neg] at this

theorem scalar_inv {r : F} (hr : .aff (r • J.one) 0 ∈ S) : .aff (r⁻¹ • J.one) 0 ∈ S := by
  have := h.inv_mem hr
  by_cases r0 : r = 0
  · rw [r0, inv_zero, zero_smul]; exact h.e0
  · have e : J.inv (r • J.one) = r⁻¹ • J.one := by
      unfold CompAlg.inv; rw [J.n_smul, J.n_one, J.conj_smul, J.conj_one, smul_smul]; congr 1; field_simp
    rwa [e] at this

theorem scalar_mul {r : F} (hr : .aff (r • J.one) 0 ∈ S) {c : C} (hc : .aff c 0 ∈ S) : .aff (r • c) 0 ∈ S := by
  have := h.mul_mem hr hc
  rwa [J.smul_mul, J.one_mul] at this

theorem g10_mem : .aff ((J.g 1 / J.g 0) • J.one) 0 ∈ S := by
  have := h.scalar_inv h.g01_mem
  rwa [inv_div] at this

theorem conj_mem {a : C} (ha : .aff a 0 ∈ S) : .aff (J.conj a) 0 ∈ S := by
  by_cases a0 : a = 0
  · rw [a0, J.conj_zero]; exact h.e0
  · have n0 := J.n_ne a0
    have g0 := J.g_ne 0; have g1 := J.g_ne 1
    have h1 := h.neg_mem (h.scalar_mul h.g10_mem (h.polar_mem ha a0))
    have e : -((J.g 1 / J.g 0) • (-(J.g 0 / J.g 1) * (J.n a)⁻¹) • a) = (J.n a)⁻¹ • a := by
      rw [smul_smul, ← neg_smul]; congr 1; field_simp
    rw [e] at h1
    have h2 := h.inv_mem h1
    have e2 : J.inv ((J.n a)⁻¹ • a) = J.conj a := by
      unfold CompAlg.inv; rw [J.n_smul, J.conj_smul, smul_smul]
      have : ((J.n a)⁻¹ ^ 2 * J.n a)⁻¹ * (J.n a)⁻¹ = 1 := by field_simp
      rw [this, one_smul]
    rwa [e2] at h2

theorem n_mem {a : C} (ha : .aff a 0 ∈ S) : .aff (J.n a • J.one) 0 ∈ S := by
  rw [← J.mul_conj_self]; exact h.mul_mem ha (h.conj_mem ha)

theorem g20_mem : .aff ((J.g 2 / J.g 0) • J.one) 0 ∈ S := by
  have := h.polar (h.aff_mem h.e0 h.one_mem)
  have e : J.ln (.aff 0 J.one) = .horiz ((-(J.g 0 / J.g 2) * (J.n J.one)⁻¹) • J.one) := by
    show (if (0 : C) = 0 then (if J.one = 0 then _ else _) else _) = _
    rw [if_pos rfl, if_neg J.one_ne]
  rw [e] at this
  have := h.neg_mem (h.of_horiz this)
  rw [J.n_one, inv_one, mul_one, neg_smul, neg_neg] at this
  have := h.scalar_inv this
  rwa [inv_div] at this

theorem two_mem : .aff ((2 : F) • J.one) 0 ∈ S := by rw [two_smul]; exact h.add_mem h.one_mem h.one_mem

theorem B_mem {a b : C} (ha : .aff a 0 ∈ S) (hb : .aff b 0 ∈ S) : .aff (J.B a b • J.one) 0 ∈ S := by
  have h1 := h.add_mem (h.add_mem (h.n_mem (h.add_mem ha hb)) (h.neg_mem (h.n_mem ha))) (h.neg_mem (h.n_mem hb))
  have h2 := h.scalar_mul (h.scalar_inv h.two_mem) h1
  have e : (2 : F)⁻¹ • (J.n (a + b) • J.one + -(J.n a • J.one) + -(J.n b • J.one)) = J.B a b • J.one := by
    rw [J.n_add, ← neg_smul, ← neg_smul, ← add_smul, ← add_smul, smul_smul]
    congr 1
    have := J.two
    field_simp; ring
  rwa [e] at h2

/-! ### The subfield, the subring, and its plane -/

/-- **The scalars of the set**, a subfield of `F` -/
def scalars : Subfield F where
  carrier := {r | JPt.aff (r • J.one) 0 ∈ S}
  mul_mem' {r s} hr hs := by
    show .aff ((r * s) • J.one) 0 ∈ S
    rw [← smul_smul]; exact h.scalar_mul hr hs
  one_mem' := by show .aff ((1 : F) • J.one) 0 ∈ S; rw [one_smul]; exact h.one_mem
  add_mem' {r s} hr hs := by show .aff ((r + s) • J.one) 0 ∈ S; rw [add_smul]; exact h.add_mem hr hs
  zero_mem' := by show .aff ((0 : F) • J.one) 0 ∈ S; rw [zero_smul]; exact h.e0
  neg_mem' {r} hr := by show .aff ((-r) • J.one) 0 ∈ S; rw [neg_smul]; exact h.neg_mem hr
  inv_mem' r hr := h.scalar_inv hr

/-- **The coordinates of the set**, a subspace over the scalars of the set -/
def coord : Submodule h.scalars C where
  carrier := {c | JPt.aff c 0 ∈ S}
  add_mem' ha hb := h.add_mem ha hb
  zero_mem' := h.e0
  smul_mem' r _ hc := h.scalar_mul r.2 hc

theorem mem_coord {c : C} : c ∈ h.coord ↔ .aff c 0 ∈ S := Iff.rfl

/-- **The coordinates are a composition algebra over the scalars of the set.** -/
def alg : CompAlg h.scalars h.coord where
  mul := LinearMap.mk₂ h.scalars (fun a b => ⟨J.mul a.1 b.1, h.mul_mem a.2 b.2⟩)
    (fun x x' y => Subtype.ext (J.add_mul _ _ _)) (fun r x y => Subtype.ext (J.smul_mul r.1 _ _))
    (fun x y y' => Subtype.ext (J.mul_add _ _ _)) (fun r x y => Subtype.ext (J.mul_smul r.1 _ _))
  one := ⟨J.one, h.one_mem⟩
  B := LinearMap.mk₂ h.scalars (fun a b => ⟨J.B a.1 b.1, h.B_mem a.2 b.2⟩)
    (fun x x' y => Subtype.ext (J.B_add _ _ _)) (fun r x y => Subtype.ext (J.B_smul r.1 _ _))
    (fun x y y' => Subtype.ext (J.B_add' _ _ _)) (fun r x y => Subtype.ext (J.B_smul' r.1 _ _))
  symm x y := Subtype.ext (J.symm _ _)
  one_mul x := Subtype.ext (J.one_mul _)
  mul_one x := Subtype.ext (J.mul_one _)
  norm_mul x y := Subtype.ext (J.norm_mul _ _)
  aniso x hx := Subtype.ext (J.aniso _ (congrArg Subtype.val hx))
  one_ne k := J.one_ne (congrArg Subtype.val k)
  two k := J.two (congrArg Subtype.val k)

theorem alg_mul (a b : h.coord) : ((h.alg.mul a b : h.coord) : C) = J.mul a.1 b.1 := rfl
theorem alg_one : (h.alg.one : C) = J.one := rfl
theorem alg_B (a b : h.coord) : ((h.alg.B a b : h.scalars) : F) = J.B a.1 b.1 := rfl
theorem alg_n (a : h.coord) : ((h.alg.n a : h.scalars) : F) = J.n a.1 := rfl
theorem alg_conj (a : h.coord) : ((h.alg.conj a : h.coord) : C) = J.conj a.1 := rfl

/-- the coefficients `1`, `γ₂/γ₁`, `γ₃/γ₁` -/
def coeff : Fin 3 → h.scalars := ![1, ⟨J.g 1 / J.g 0, h.g10_mem⟩, ⟨J.g 2 / J.g 0, h.g20_mem⟩]

theorem coeff_val (i : Fin 3) : ((h.coeff i : h.scalars) : F) = J.g i / J.g 0 := by
  have := J.g_ne 0
  fin_cases i
  · show (1 : F) = J.g 0 / J.g 0; rw [div_self this]
  · rfl
  · rfl

/-- **The data of the set.** -/
def data : JData h.scalars h.coord where
  toCompAlg := h.alg
  g := h.coeff
  form v hv := by
    have g0 := J.g_ne 0
    have := J.form (fun i => (v i).1) (by
      have e := congrArg (Subtype.val : h.scalars → F) hv
      rw [Fin.sum_univ_three] at e ⊢
      have e : (h.coeff 0 : F) * J.B (v 0).1 (v 0).1 + (h.coeff 1 : F) * J.B (v 1).1 (v 1).1 + (h.coeff 2 : F) * J.B (v 2).1 (v 2).1 = 0 := e
      rw [coeff_val, coeff_val, coeff_val] at e
      field_simp at e
      rw [mul_zero] at e
      exact e)
    funext i
    exact Subtype.ext (congrFun this i)

/-- a point over the subring as a point -/
def incl : JPt h.coord → JPt C
  | .aff a b => .aff a.1 b.1
  | .mid b => .mid b.1
  | .tip => .tip

theorem incl_a (x : JPt h.coord) : ((h.data.a x : h.coord) : C) = J.a (h.incl x) := by cases x <;> rfl
theorem incl_b (x : JPt h.coord) : ((h.data.b x : h.coord) : C) = J.b (h.incl x) := by cases x <;> rfl
theorem incl_r (x : JPt h.coord) : ((JData.r x : h.scalars) : F) = JData.r (h.incl x) := by cases x <;> rfl

/-- **The numbers are the same.** -/
theorem incl_T (x y : JPt h.coord) : ((h.data.T x y : h.scalars) : F) = J.T (h.incl x) (h.incl y) := by
  have g0 := J.g_ne 0
  have G : ∀ i, ((h.data.g i : h.scalars) : F) = J.g i / J.g 0 := h.coeff_val
  have q : ∀ x, ((h.data.q x : h.scalars) : F) = J.q (h.incl x) / J.g 0 := by
    intro x
    have e : ((h.data.q x : h.scalars) : F) = (h.data.g 0 : F) * (JData.r x : h.scalars).1 ^ 2 + (h.data.g 1 : F) * J.n (h.data.a x).1 +
      (h.data.g 2 : F) * J.n (h.data.b x).1 := rfl
    rw [e, G, G, G, incl_a, incl_b, incl_r]
    unfold JData.q JData.q0
    field_simp
  have E : ((h.data.E x y : h.scalars) : F) = J.E (h.incl x) (h.incl y) / J.g 0 ^ 2 := by
    have e : ((h.data.E x y : h.scalars) : F) = ((h.data.g 0 : F) * (JData.r x : h.scalars).1 * (JData.r y : h.scalars).1) ^ 2 +
      (h.data.g 1 : F) ^ 2 * (J.n (h.data.a x).1 * J.n (h.data.a y).1) + (h.data.g 2 : F) ^ 2 * (J.n (h.data.b x).1 * J.n (h.data.b y).1) +
      2 * ((h.data.g 0 : F) * (h.data.g 1 : F) * ((JData.r x : h.scalars).1 * (JData.r y : h.scalars).1) * J.B (h.data.a x).1 (h.data.a y).1) +
      2 * ((h.data.g 0 : F) * (h.data.g 2 : F) * ((JData.r x : h.scalars).1 * (JData.r y : h.scalars).1) * J.B (h.data.b x).1 (h.data.b y).1) +
      2 * ((h.data.g 1 : F) * (h.data.g 2 : F) * J.B (J.mul (h.data.a x).1 (J.conj (h.data.b x).1)) (J.mul (h.data.a y).1 (J.conj (h.data.b y).1))) := rfl
    rw [e, G, G, G, incl_a, incl_b, incl_r, incl_a, incl_b, incl_r]
    unfold JData.E JData.E0
    field_simp
  have qx := J.q_ne (h.incl x)
  have qy := J.q_ne (h.incl y)
  have e : ((h.data.T x y : h.scalars) : F) = ((h.data.E x y : h.scalars) : F) / ((h.data.q x : h.scalars) * (h.data.q y : h.scalars)) := rfl
  rw [e, q, q, E]
  unfold JData.T
  field_simp

theorem incl_inj : Function.Injective h.incl := by
  intro x y e
  cases x <;> cases y <;> first
    | rfl
    | (have e1 := JPt.aff.inj e; rw [Subtype.ext e1.1, Subtype.ext e1.2])
    | (have e1 := JPt.mid.inj e; rw [Subtype.ext e1])
    | exact absurd e (by simp [incl])

theorem incl_mem (x : JPt h.coord) : h.incl x ∈ S := (h.mem_iff _).2 (by
  cases x with
  | aff a b => exact ⟨a.2, b.2⟩
  | mid b => exact ⟨h.one_mem, b.2⟩
  | tip => exact ⟨h.e0, h.one_mem⟩)

theorem incl_surj {x : JPt C} (hx : x ∈ S) : ∃ y, h.incl y = x := by
  obtain ⟨h1, h2⟩ := (h.mem_iff x).1 hx
  cases x with
  | aff a b => exact ⟨.aff ⟨a, h1⟩ ⟨b, h2⟩, rfl⟩
  | mid b => exact ⟨.mid ⟨b, h2⟩, rfl⟩
  | tip => exact ⟨.tip, rfl⟩

end JData.Closed

end ChainLaw
