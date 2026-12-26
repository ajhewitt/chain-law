import Mathlib.Tactic.Positivity
import Shared.Grade.Grade

/-!
# Charts of a line

Projectivities are transitive on triples of points, and the kernel
`q b x y = d(x, y)/(d(x, b) d(b, y))` on the points of a line other than `b` is symmetric and changes by
a constant factor under them.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

namespace PointPlane

variable {X : Type*} {G : PointPlane X}

theorem exists_off (l m : X) : ∃ c, ¬ G.orth c l ∧ ¬ G.orth c m := by
  obtain ⟨w, h1, h2⟩ := G.connect l m
  exact ⟨w, fun k => h1 (G.symm k), h2⟩

/-- two lines have one point in common -/
theorem meet_unique {l m x y : X} (lm : l ≠ m) (h1 : G.orth x l) (h2 : G.orth x m) (h3 : G.orth y l)
    (h4 : G.orth y m) : x = y := (G.unique lm h1 h2).trans (G.unique lm h3 h4).symm

/-- another line through a point -/
theorem exists_line' {b l : X} (hb : G.orth b l) : ∃ m, m ≠ l ∧ G.orth b m := by
  obtain ⟨t, h1, -⟩ := G.exists_off l l
  have bt : b ≠ t := fun e => h1 (e ▸ hb)
  refine ⟨G.pole b t, fun e => h1 ?_, G.symm (G.left bt)⟩
  rw [← e]; exact G.symm (G.right bt)

end PointPlane

namespace PGrade

open PointPlane

variable {X : Type*} {G : PointPlane X} (g : PGrade G)

/-- **Projectivities of a line that fix a point are transitive on the pairs of other points.** -/
theorem exists_fix {l b u v x y : X} (hb : G.orth b l) (hu : G.orth u l) (hv : G.orth v l)
    (hx : G.orth x l) (hy : G.orth y l) (ub : u ≠ b) (vb : v ≠ b) (xb : x ≠ b) (yb : y ≠ b)
    (uv : u ≠ v) (xy : x ≠ y) : ∃ T : g.Pty l l, T.f b = b ∧ T.f u = x ∧ T.f v = y := by
  obtain ⟨m, ml, bm⟩ := exists_line' hb
  obtain ⟨c₀, h0, h0'⟩ := G.exists_off l m
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Pty.persp g h0 h0' := ⟨_, rfl⟩
  have τb : τ.f b = b := by rw [hτ]; exact persp_self h0' bm
  have u1 : G.orth (τ.f u) m := τ.on hu
  have v1 : G.orth (τ.f v) m := τ.on hv
  have uv1 : τ.f u ≠ τ.f v := fun e => uv (τ.inj hu hv e)
  -- points of `m^⊥` other than `b` are not on `l^⊥`
  have off : ∀ z, G.orth z m → z ≠ b → ¬ G.orth z l := fun z hz zb k =>
    zb (meet_unique ml hz k bm hb)
  have u1b : τ.f u ≠ b := fun e => ub (τ.inj hu hb (e.trans τb.symm))
  have v1b : τ.f v ≠ b := fun e => vb (τ.inj hv hb (e.trans τb.symm))
  have ul : ¬ G.orth (τ.f u) l := off _ u1 u1b
  have vl : ¬ G.orth (τ.f v) l := off _ v1 v1b
  have xm : ¬ G.orth x m := fun k => xb (meet_unique ml k hx bm hb)
  have ym : ¬ G.orth y m := fun k => yb (meet_unique ml k hy bm hb)
  have ux : τ.f u ≠ x := fun e => ul (e ▸ hx)
  have vy : τ.f v ≠ y := fun e => vl (e ▸ hy)
  set A := G.pole (τ.f u) x with hA
  set B := G.pole (τ.f v) y with hB
  have Au : G.orth (τ.f u) A := G.symm (G.left ux)
  have Ax : G.orth x A := G.symm (G.right ux)
  have Bv : G.orth (τ.f v) B := G.symm (G.left vy)
  have By : G.orth y B := G.symm (G.right vy)
  have Al : A ≠ l := fun e => ul (e.subst (motive := fun t => G.orth (τ.f u) t) Au)
  have Am : A ≠ m := fun e => xm (by rw [← e]; exact Ax)
  have Bl : B ≠ l := fun e => vl (e.subst (motive := fun t => G.orth (τ.f v) t) Bv)
  have Bm : B ≠ m := fun e => ym (by rw [← e]; exact By)
  have AB : A ≠ B := fun e => by
    -- then the line would be `m^⊥`
    exact Am (G.unique uv1 (G.symm Au) (G.symm (by rw [e]; exact Bv)) |>.trans
      (G.unique uv1 (G.symm u1) (G.symm v1)).symm)
  set c := G.pole A B with hc
  have cA : G.orth c A := G.left AB
  have cB : G.orth c B := G.right AB
  have cl : ¬ G.orth c l := fun k => by
    have e1 := meet_unique Al cA k Ax hx
    have e2 := meet_unique Bl cB k By hy
    exact xy (e1.symm.trans e2)
  have cm : ¬ G.orth c m := fun k => by
    have e1 := meet_unique Am cA k Au u1
    have e2 := meet_unique Bm cB k Bv v1
    exact uv1 (e1.symm.trans e2)
  let σ := Pty.persp g cm cl
  have ucn : τ.f u ≠ c := fun e => cm (e ▸ u1)
  have vcn : τ.f v ≠ c := fun e => cm (e ▸ v1)
  refine ⟨τ.trans σ, ?_, ?_, ?_⟩
  · show σ.f (τ.f b) = b
    rw [τb]; exact persp_self cl hb
  · refine (persp_unique cl ucn hx ?_).symm
    rw [← G.unique ucn (G.symm Au) (G.symm cA)]; exact Ax
  · refine (persp_unique cl vcn hy ?_).symm
    rw [← G.unique vcn (G.symm Bv) (G.symm cB)]; exact By

/-- **Projectivities are transitive on triples of points.** -/
theorem exists_pty {l m b x y b' x' y' : X} (hb : G.orth b l) (hx : G.orth x l) (hy : G.orth y l)
    (hb' : G.orth b' m) (hx' : G.orth x' m) (hy' : G.orth y' m) (xb : x ≠ b) (yb : y ≠ b) (xy : x ≠ y)
    (xb' : x' ≠ b') (yb' : y' ≠ b') (xy' : x' ≠ y') :
    ∃ T : g.Pty l m, T.f b = b' ∧ T.f x = x' ∧ T.f y = y' := by
  obtain ⟨c₀, h0, h0'⟩ := G.exists_off l m
  let τ := Pty.persp g h0 h0'
  -- begin with the point `b`
  have : ∃ T : g.Pty m m, T.f (τ.f b) = b' := by
    by_cases e : τ.f b = b'
    · exact ⟨Pty.refl g m, e⟩
    obtain ⟨p, pm, p1, p2⟩ := G.third m (τ.f b) b'
    obtain ⟨z, zm, z1, z2⟩ := G.third m (τ.f b) p
    obtain ⟨z', zm', z1', z2'⟩ := G.third m b' p
    obtain ⟨T, -, h, -⟩ := g.exists_fix pm (τ.on hb) zm hb' zm' p1.symm z2 p2.symm z2' z1.symm z1'.symm
    exact ⟨T, h⟩
  obtain ⟨T, hT⟩ := this
  let S := τ.trans T
  have Sb : S.f b = b' := hT
  obtain ⟨R, r1, r2, r3⟩ := g.exists_fix hb' (S.on hx) (S.on hy) hx' hy'
    (fun e => xb (S.inj hx hb (e.trans Sb.symm))) (fun e => yb (S.inj hy hb (e.trans Sb.symm)))
    xb' yb' (fun e => xy (S.inj hx hy e)) xy'
  refine ⟨S.trans R, ?_, r2, r3⟩
  show R.f (S.f b) = b'
  rw [Sb, r1]

/-- **The kernel of a chart** -/
def q (l b x y : X) : ℝ := g.D l x y / (g.D l x b * g.D l b y)

variable {g}

theorem q_self {l b x : X} (hx : G.orth x l) : g.q l b x x = 0 := by
  unfold q; rw [(g.D_zero hx hx).2 rfl, zero_div]

theorem q_pos {l b x y : X} (hb : G.orth b l) (hx : G.orth x l) (hy : G.orth y l) (xb : x ≠ b)
    (yb : y ≠ b) (xy : x ≠ y) : 0 < g.q l b x y :=
  div_pos (g.D_pos hx hy xy) (mul_pos (g.D_pos hx hb xb) (g.D_pos hb hy yb.symm))

theorem q_nonneg (l b x y : X) : 0 ≤ g.q l b x y :=
  div_nonneg (g.nonneg _ _) (mul_nonneg (g.nonneg _ _) (g.nonneg _ _))

/-- **A projectivity changes the kernel by a constant.** -/
theorem Pty.sim {l m : X} (T : g.Pty l m) {b : X} (hb : G.orth b l) :
    ∃ κ, 0 < κ ∧ ∀ {x y}, G.orth x l → G.orth y l → x ≠ b → y ≠ b →
      g.q m (T.f b) (T.f x) (T.f y) = κ * g.q l b x y := by
  obtain ⟨r, s, pos, eq⟩ := T.conf
  refine ⟨(r b * s b)⁻¹, inv_pos.2 (mul_pos (pos b hb).1 (pos b hb).2), fun {x y} hx hy xb yb => ?_⟩
  unfold q
  rw [eq x y hx hy, eq x b hx hb, eq b y hb hy]
  have h1 := (pos x hx).1.ne'
  have h2 := (pos y hy).2.ne'
  have h3 := (pos b hb).1.ne'
  have h4 := (pos b hb).2.ne'
  have h5 := (g.D_pos hx hb xb).ne'
  have h6 := (g.D_pos hb hy yb.symm).ne'
  field_simp

/-- **The kernel is symmetric.** -/
theorem q_symm {l b x y : X} (hb : G.orth b l) (hx : G.orth x l) (hy : G.orth y l) (xb : x ≠ b)
    (yb : y ≠ b) : g.q l b x y = g.q l b y x := by
  by_cases xy : x = y
  · rw [xy]
  obtain ⟨T, h1, h2, h3⟩ := g.exists_fix hb hx hy hy hx xb yb yb xb xy (Ne.symm xy)
  obtain ⟨κ, κ0, e⟩ := T.sim hb
  have e1 := e hx hy xb yb
  have e2 := e hy hx yb xb
  rw [h1, h2, h3] at e1 e2
  have p1 := q_pos (g := g) hb hx hy xb yb xy
  have p2 := q_pos (g := g) hb hy hx yb xb (Ne.symm xy)
  -- `κ² = 1`
  have k : κ * κ = 1 := by
    have : g.q l b y x = κ * κ * g.q l b y x := by rw [mul_assoc, ← e2, ← e1]
    exact (mul_eq_right₀ p2.ne').1 this.symm
  have : κ = 1 := by nlinarith
  rw [e1, this, one_mul]

/-- **All charts are similar**, by a projectivity that carries a given pair to a given pair. -/
theorem exists_sim {l m b x y b' x' y' : X} (hb : G.orth b l) (hx : G.orth x l) (hy : G.orth y l)
    (hb' : G.orth b' m) (hx' : G.orth x' m) (hy' : G.orth y' m) (xb : x ≠ b) (yb : y ≠ b) (xy : x ≠ y)
    (xb' : x' ≠ b') (yb' : y' ≠ b') (xy' : x' ≠ y') :
    ∃ (T : g.Pty l m), T.f b = b' ∧ T.f x = x' ∧ T.f y = y' ∧ ∃ κ, 0 < κ ∧
      (∀ {u v}, G.orth u l → G.orth v l → u ≠ b → v ≠ b → g.q m b' (T.f u) (T.f v) = κ * g.q l b u v) ∧
      κ = g.q m b' x' y' / g.q l b x y := by
  obtain ⟨T, h1, h2, h3⟩ := g.exists_pty hb hx hy hb' hx' hy' xb yb xy xb' yb' xy'
  obtain ⟨κ, κ0, e⟩ := T.sim hb
  rw [h1] at e
  refine ⟨T, h1, h2, h3, κ, κ0, e, ?_⟩
  have := e hx hy xb yb
  rw [h2, h3] at this
  rw [this, mul_div_cancel_right₀ _ (q_pos hb hx hy xb yb xy).ne']

end PGrade

end ChainLaw
