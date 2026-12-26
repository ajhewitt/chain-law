import Shared.Grade.ChartKern

/-!
# Projective interpolation

A second line
`m^⊥` through `b`, a point `η` on it and a line `H^⊥` through `η` give affine coordinates.  The point at
the parameter `t` on the line through `(o, u)` and `(e, v)` is an interpolation between `u` and `v`.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

open PointPlane

variable {X : Type*} {G : PointPlane X}

/-- compositions of perspectivities between the lines `l^⊥` and `m^⊥` -/
inductive PointPlane.IsProj (G : PointPlane X) : X → X → (X → X) → Prop
  | persp {l m c : X} : ¬ G.orth c l → ¬ G.orth c m → G.IsProj l m (G.persp c m)
  | comp {l m n : X} {f f' : X → X} : G.IsProj l m f → G.IsProj m n f' → G.IsProj l n fun x => f' (f x)

theorem PointPlane.IsProj.on {l m : X} {f : X → X} (T : G.IsProj l m f) : ∀ {x}, G.orth x l → G.orth (f x) m := by
  induction T with
  | persp h h' => exact fun hx => persp_on h' (ne_of_not h hx)
  | comp _ _ i i' => exact fun hx => i' (i hx)

/-- the lines and points that are used -/
structure Frame (G : PointPlane X) (l b m η H o e : X) : Prop where
  bl : G.orth b l
  bm : G.orth b m
  ml : m ≠ l
  ηm : G.orth η m
  ηb : η ≠ b
  ηH : G.orth η H
  Hm : H ≠ m
  oH : G.orth o H
  ol : G.orth o l
  eH : G.orth e H
  eo : e ≠ o
  eη : e ≠ η

namespace Frame

variable {l b m η H o e : X} (F : Frame G l b m η H o e)

include F

theorem ηl : ¬ G.orth η l := fun k => F.ηb (meet_unique F.ml F.ηm k F.bm F.bl)
theorem bH : ¬ G.orth b H := fun k => F.ηb (meet_unique F.Hm F.ηH F.ηm k F.bm)
theorem Hl : H ≠ l := fun k => F.ηl (k ▸ F.ηH)
theorem ob : o ≠ b := fun k => F.bH (k ▸ F.oH)
theorem oη : o ≠ η := fun k => F.ηl (k ▸ F.ol)

/-- the points of `H^⊥` that are used as parameters -/
theorem not_l {z : X} (zH : G.orth z H) (zo : z ≠ o) : ¬ G.orth z l := fun k =>
  zo (meet_unique F.Hl zH k F.oH F.ol)
theorem not_m {z : X} (zH : G.orth z H) (zη : z ≠ η) : ¬ G.orth z m := fun k =>
  zη (meet_unique F.Hm zH k F.ηH F.ηm)
theorem zb {z : X} (zH : G.orth z H) : z ≠ b := fun k => F.bH (k ▸ zH)

/-- the vertical line through `z` -/
theorem z_on {z : X} (zH : G.orth z H) : G.orth z (G.pole z b) := G.symm (G.left (F.zb zH))
theorem b_on {z : X} (zH : G.orth z H) : G.orth b (G.pole z b) := G.symm (G.right (F.zb zH))

theorem V_ne {z : X} (zH : G.orth z H) (zo : z ≠ o) : G.pole z b ≠ l := fun k =>
  F.not_l zH zo (k.subst (motive := fun t => G.orth z t) (F.z_on zH))

theorem η_V {z : X} (zH : G.orth z H) (zη : z ≠ η) : ¬ G.orth η (G.pole z b) := fun k => by
  have : G.pole z b = m := (G.unique F.ηb (G.symm k) (G.symm (F.b_on zH))).trans
    (G.unique F.ηb (G.symm F.ηm) (G.symm F.bm)).symm
  exact F.not_m zH zη (this.subst (motive := fun t => G.orth z t) (F.z_on zH))

theorem u_V {z u : X} (zH : G.orth z H) (zo : z ≠ o) (hu : G.orth u l) (ub : u ≠ b) :
    ¬ G.orth u (G.pole z b) := fun k => ub (meet_unique (F.V_ne zH zo) k hu (F.b_on zH) F.bl)

theorem V_V {z t : X} (zH : G.orth z H) (tH : G.orth t H) (zt : z ≠ t) : G.pole z b ≠ G.pole t b :=
  fun k => zt (meet_unique (fun e => F.bH (e.subst (motive := fun s => G.orth b s) (F.b_on zH)))
    (F.z_on zH) zH (k ▸ F.z_on tH) tH)

/-- the point `(e, v)` -/
theorem E_on {v : X} (hv : G.orth v l) : G.orth (G.persp η (G.pole e b) v) (G.pole e b) :=
  persp_on (F.η_V F.eH F.eη) (ne_of_not F.ηl hv)

theorem E_b {v : X} (hv : G.orth v l) (vb : v ≠ b) : G.persp η (G.pole e b) v ≠ b := fun k => by
  have h1 := persp_persp (n := l) (F.η_V F.eH F.eη) (ne_of_not F.ηl hv)
  rw [k, persp_self F.ηl F.bl, persp_self F.ηl hv] at h1
  exact vb h1.symm

theorem E_l {v : X} (hv : G.orth v l) (vb : v ≠ b) : ¬ G.orth (G.persp η (G.pole e b) v) l := fun k =>
  F.E_b hv vb (meet_unique (F.V_ne F.eH F.eo) (F.E_on hv) k (F.b_on F.eH) F.bl)

theorem E_V {v t : X} (hv : G.orth v l) (vb : v ≠ b) (tH : G.orth t H) (te : t ≠ e) :
    ¬ G.orth (G.persp η (G.pole e b) v) (G.pole t b) := fun k =>
  F.E_b hv vb (meet_unique (F.V_V F.eH tH te.symm) (F.E_on hv) k (F.b_on F.eH) (F.b_on tH))

variable (g : PGrade G)

/-- the interpolation, with one point fixed -/
def right {t u : X} (tH : G.orth t H) (tO : t ≠ o) (tη : t ≠ η) (hu : G.orth u l)
    (ub : u ≠ b) : g.Pty l l :=
  (PGrade.Pty.persp g F.ηl (F.η_V F.eH F.eη)).trans
    ((PGrade.Pty.persp g (F.u_V F.eH F.eo hu ub) (F.u_V tH tO hu ub)).trans
      (PGrade.Pty.persp g (F.η_V tH tη) F.ηl))

/-- the interpolation, with the other point fixed -/
def left {t v : X} (tH : G.orth t H) (tη : t ≠ η) (te : t ≠ e) (hv : G.orth v l)
    (vb : v ≠ b) : g.Pty l l :=
  (PGrade.Pty.persp g (F.E_l hv vb) (F.E_V hv vb tH te)).trans (PGrade.Pty.persp g (F.η_V tH tη) F.ηl)

variable {g}

theorem right_b {t u : X} (tH : G.orth t H) (tO : t ≠ o) (tη : t ≠ η) (hu : G.orth u l)
    (ub : u ≠ b) : (F.right g tH tO tη hu ub).f b = b := by
  show G.persp η l (G.persp u (G.pole t b) (G.persp η (G.pole e b) b)) = b
  rw [persp_self (F.η_V F.eH F.eη) (F.b_on F.eH), persp_self (F.u_V tH tO hu ub) (F.b_on tH),
    persp_self F.ηl F.bl]

theorem left_b {t v : X} (tH : G.orth t H) (tη : t ≠ η) (te : t ≠ e) (hv : G.orth v l)
    (vb : v ≠ b) : (F.left g tH tη te hv vb).f b = b := by
  show G.persp η l (G.persp (G.persp η (G.pole e b) v) (G.pole t b) b) = b
  rw [persp_self (F.E_V hv vb tH te) (F.b_on tH), persp_self F.ηl F.bl]

theorem left_right {t u v : X} (tH : G.orth t H) (tO : t ≠ o) (tη : t ≠ η) (te : t ≠ e)
    (hu : G.orth u l) (ub : u ≠ b) (hv : G.orth v l) (vb : v ≠ b) :
    (F.left g tH tη te hv vb).f u = (F.right g tH tO tη hu ub).f v := by
  show G.persp η l (G.pole (G.pole u (G.persp η (G.pole e b) v)) (G.pole t b)) =
    G.persp η l (G.pole (G.pole (G.persp η (G.pole e b) v) u) (G.pole t b))
  have ne : u ≠ G.persp η (G.pole e b) v := fun k => F.E_l hv vb (by rw [← k]; exact hu)
  rw [G.pole_comm ne]

/-- the interpolation, with one point fixed, is a composition of perspectivities, and so is its inverse -/
theorem right_proj {t u : X} (tH : G.orth t H) (tO : t ≠ o) (tη : t ≠ η) (hu : G.orth u l) (ub : u ≠ b) :
    G.IsProj l l (F.right g tH tO tη hu ub).f ∧ G.IsProj l l (F.right g tH tO tη hu ub).i := by
  have h1 := IsProj.comp (IsProj.persp F.ηl (F.η_V F.eH F.eη)) (.comp (.persp (F.u_V F.eH F.eo hu ub) (F.u_V tH tO hu ub)) (.persp (F.η_V tH tη) F.ηl))
  have h2 := IsProj.comp (.comp (.persp F.ηl (F.η_V tH tη)) (.persp (F.u_V tH tO hu ub) (F.u_V F.eH F.eo hu ub))) (IsProj.persp (F.η_V F.eH F.eη) F.ηl)
  exact ⟨h1, h2⟩

theorem same {t u : X} (tH : G.orth t H) (tO : t ≠ o) (tη : t ≠ η) (hu : G.orth u l)
    (ub : u ≠ b) : (F.right g tH tO tη hu ub).f u = u := by
  set E := G.persp η (G.pole e b) u with hE
  have uη := ne_of_not F.ηl hu
  have Eη : E ≠ η := persp_ne (F.η_V F.eH F.eη) uη
  have Eu : E ≠ u := fun k => F.E_l hu ub (by rw [← hE, k]; exact hu)
  have E1 : G.orth E (G.pole u η) := persp_line (F.η_V F.eH F.eη) uη
  -- the line of `E` and `u` is the line of `u` and `η`
  have L : G.pole E u = G.pole u η := (G.unique Eu (G.symm E1) (G.left uη)).symm
  set w := G.persp u (G.pole t b) E with hw
  have w1 : G.orth w (G.pole t b) := persp_on (F.u_V tH tO hu ub) Eu
  have w2 : G.orth w (G.pole u η) := by rw [← L]; exact persp_line (F.u_V tH tO hu ub) Eu
  have wη : w ≠ η := fun k => F.η_V tH tη (k ▸ w1)
  show G.persp η l w = u
  refine (persp_unique F.ηl wη hu ?_).symm
  have : G.pole w η = G.pole u η := (G.unique wη (G.symm w2) (G.right uη)).symm
  rw [this]; exact G.symm (G.left uη)

/-- **The interpolation at `t` is the image of `t`** under a projectivity from `H^⊥` that takes `η`,
    `o`, `e` to `b`, `u`, `v`. -/
theorem exists_J {t u v : X} (tH : G.orth t H) (tO : t ≠ o) (tη : t ≠ η) (hu : G.orth u l)
    (ub : u ≠ b) (hv : G.orth v l) (vb : v ≠ b) (uv : u ≠ v) :
    ∃ J : g.Pty H l, J.f η = b ∧ J.f o = u ∧ J.f e = v ∧ J.f t = (F.right g tH tO tη hu ub).f v := by
  set E := G.persp η (G.pole e b) v with hE
  have vη := ne_of_not F.ηl hv
  have El : ¬ G.orth E l := F.E_l hv vb
  have uE : u ≠ E := fun k => El (k ▸ hu)
  have EV : G.orth E (G.pole e b) := F.E_on hv
  have Eη : E ≠ η := persp_ne (F.η_V F.eH F.eη) vη
  set N := G.pole u E with hN
  have uN : G.orth u N := G.symm (G.left uE)
  have EN : G.orth E N := G.symm (G.right uE)
  have Nl : N ≠ l := fun k => El (by rw [← k]; exact EN)
  have bN : ¬ G.orth b N := fun k => ub (meet_unique Nl uN hu k F.bl)
  have ηN : ¬ G.orth η N := fun k => by
    have e1 : N = G.pole v η := (G.unique Eη (G.symm EN) (G.symm k)).trans
      (G.unique Eη (G.symm (persp_line (F.η_V F.eH F.eη) vη)) (G.right vη)).symm
    have vN : G.orth v N := by rw [e1]; exact G.symm (G.left vη)
    exact uv (meet_unique Nl uN hu vN hv)
  refine ⟨(PGrade.Pty.persp g F.bH bN).trans (PGrade.Pty.persp g ηN F.ηl), ?_, ?_, ?_, ?_⟩
  · show G.persp η l (G.persp b N η) = b
    set w := G.persp b N η with hw
    have w1 : G.orth w N := persp_on bN F.ηb
    have wη : w ≠ η := fun k => ηN (k ▸ w1)
    have mp : G.pole η b = m := (G.unique F.ηb (G.symm F.ηm) (G.symm F.bm)).symm
    have w2 : G.orth w m := by rw [← mp]; exact persp_line bN F.ηb
    refine (persp_unique F.ηl wη F.bl ?_).symm
    rw [← G.unique wη (G.symm w2) (G.symm F.ηm)]; exact F.bm
  · show G.persp η l (G.persp b N o) = u
    have : G.persp b N o = u := (persp_unique bN F.ob uN (by
      rw [← G.unique F.ob (G.symm F.ol) (G.symm F.bl)]; exact hu)).symm
    rw [this, persp_self F.ηl hu]
  · show G.persp η l (G.persp b N e) = v
    have : G.persp b N e = E := (persp_unique bN (F.zb F.eH) EN EV).symm
    rw [this, hE, persp_persp (F.η_V F.eH F.eη) vη, persp_self F.ηl hv]
  · show G.persp η l (G.persp b N t) = G.persp η l (G.persp u (G.pole t b) E)
    congr 1
    refine (persp_unique bN (F.zb tH) ?_ (persp_on (F.u_V tH tO hu ub) uE.symm)).symm
    have := persp_line (F.u_V tH tO hu ub) uE.symm
    rwa [G.pole_comm uE.symm] at this

end Frame

namespace PGrade

variable {g : PGrade G}

/-- a projectivity multiplies the metric of a chart by a constant -/
theorem Pty.rho {l m b c : X} (T : g.Pty l m) (hb : G.orth b l) (hc : G.orth c m) (h : T.f b = c) :
    ∃ κ, 0 < κ ∧ ∀ {x y}, G.orth x l → G.orth y l → x ≠ b → y ≠ b →
      g.rho hc (T.f x) (T.f y) = κ * g.rho hb x y := by
  obtain ⟨κ, κ0, e⟩ := T.sim hb
  refine ⟨κ ^ g.ex hb, Real.rpow_pos_of_pos κ0 _, fun {x y} hx hy xb yb => ?_⟩
  have := e hx hy xb yb
  rw [h] at this
  unfold PGrade.rho
  rw [this, Real.mul_rpow κ0.le (q_nonneg _ _ _ _), ex_same hc hb]

/-- **The metric of a chart has interpolation maps**, which are onto in both variables. -/
theorem Mid.exists_interp (h : g.Mid) {l b : X} (hb : G.orth b l) (n : ℕ) (κ : ℝ) (hn : 2 ≤ n) (κ0 : 0 < κ) (κn : κ < n) :
    letI := h.metric hb
    ∃ (R S : ℝ) (T : Interp (g.Chart l b) R S), 0 < R ∧ (∀ v z, ∃ u, T.f u v = z) ∧ κ * S ≤ 1 ∧ κ * R ≤ n - 1 ∧
      ∀ u, ∃ P Q : X → X, G.IsProj l l P ∧ G.IsProj l l Q ∧ P b = b ∧ Q b = b ∧ (∀ v, (T.f u v).1 = P v.1) ∧
        ∀ v : g.Chart l b, G.orth (Q v.1) l ∧ Q v.1 ≠ b ∧ P (Q v.1) = v.1 := by
  let _ := h.metric hb
  -- the frame
  obtain ⟨m, ml, bm⟩ := exists_line' hb
  obtain ⟨η, ηm, ηb, -⟩ := G.third m b b
  obtain ⟨H, Hm, ηH⟩ := exists_line' ηm
  have Hl : H ≠ l := fun k => ηb (meet_unique ml ηm (k ▸ ηH) bm hb)
  obtain ⟨e, eH, eo, eη⟩ := G.third H (G.pole H l) η
  have F : Frame G l b m η H (G.pole H l) e :=
    ⟨hb, bm, ml, ηm, ηb, ηH, Hm, G.left Hl, G.right Hl, eH, eo, eη⟩
  set o := G.pole H l with ho
  -- a point at the right part of the way
  obtain ⟨K, K0, bd⟩ := h.fin
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set κ' := max κ (n - 1 / 2) with hκ'
  have k1 : κ ≤ κ' := le_max_left _ _
  have k2 : (n : ℝ) - 1 / 2 ≤ κ' := le_max_right _ _
  have k3 : κ' < n := max_lt κn (by linarith)
  have k0 : 0 < κ' := lt_of_lt_of_le κ0 k1
  let O : g.Chart H η := ⟨o, F.oH, F.oη⟩
  let E : g.Chart H η := ⟨e, eH, eη⟩
  have OE : O ≠ E := fun k => eo (congrArg Subtype.val k).symm
  obtain ⟨t, t1, t2⟩ := Kern.rho_part K0 (bd ηH) (kern_two ηH) (h.gt ηH) hn k0 k3 OE
  have t1 : κ' * g.rho ηH o t.1 ≤ g.rho ηH o e := t1
  have t2 : κ' * g.rho ηH t.1 e ≤ (n - 1) * g.rho ηH o e := t2
  have oe := rho_pos (g := g) ηH F.oH eH F.oη eη eo.symm
  have tO : t.1 ≠ o := fun k => by
    rw [k] at t2
    have := le_of_mul_le_mul_right t2 oe
    linarith
  have te : t.1 ≠ e := fun k => by
    rw [k] at t1
    have : κ' * g.rho ηH o e ≤ 1 * g.rho ηH o e := by rw [one_mul]; exact t1
    have := le_of_mul_le_mul_right this oe
    linarith
  have tH := t.2.1
  have tη := t.2.2
  -- the distances from the two ends
  have ends : ∀ u v : g.Chart l b, u ≠ v →
      g.rho hb ((F.right g tH tO tη u.2.1 u.2.2).f v.1) v.1 =
        g.rho ηH t.1 e / g.rho ηH o e * g.rho hb u.1 v.1 ∧
      g.rho hb u.1 ((F.right g tH tO tη u.2.1 u.2.2).f v.1) =
        g.rho ηH o t.1 / g.rho ηH o e * g.rho hb u.1 v.1 := by
    intro u v uv
    obtain ⟨J, j1, j2, j3, j4⟩ := F.exists_J (g := g) tH tO tη u.2.1 u.2.2 v.2.1 v.2.2
      fun k => uv (Subtype.ext k)
    obtain ⟨c, c0, hc⟩ := J.rho ηH hb j1
    have e1 := hc F.oH eH F.oη eη
    have e2 := hc tH eH tη eη
    have e3 := hc F.oH tH F.oη tη
    rw [j2, j3] at e1
    rw [j4, j3] at e2
    rw [j4, j2] at e3
    rw [e1, e2, e3]
    constructor <;> field_simp
  -- both partial maps are similarities
  have map : ∀ T : g.Pty l l, T.f b = b → ∀ x : g.Chart l b, G.orth (T.f x.1) l ∧ T.f x.1 ≠ b :=
    fun T hT x => ⟨T.on x.2.1, fun k => x.2.2 (T.inj x.2.1 hb (k.trans hT.symm))⟩
  refine ⟨g.rho ηH t.1 e / g.rho ηH o e, g.rho ηH o t.1 / g.rho ηH o e, {
    f := fun u v => ⟨(F.right g tH tO tη u.2.1 u.2.2).f v.1,
      map _ (F.right_b tH tO tη u.2.1 u.2.2) v⟩
    R0 := div_nonneg (Real.rpow_nonneg (q_nonneg _ _ _ _) _) oe.le
    S0 := div_pos (rho_pos ηH F.oH tH F.oη tη tO.symm) oe
    same := fun u => Subtype.ext (F.same tH tO tη u.2.1 u.2.2)
    left := fun u u' v => ?_
    right := fun u v v' => ?_
    sur := fun u z => ?_ }, div_pos (rho_pos ηH tH eH tη eη te) oe, fun v z => ?_, ?_, ?_, fun u => ?_⟩
  · -- for fixed `v`
    obtain ⟨c, c0, hc⟩ := (F.left g tH tη te v.2.1 v.2.2).rho hb hb (F.left_b tH tη te v.2.1 v.2.2)
    have lr : ∀ w : g.Chart l b, (F.left g tH tη te v.2.1 v.2.2).f w.1 =
        (F.right g tH tO tη w.2.1 w.2.2).f v.1 := fun w =>
      F.left_right tH tO tη te w.2.1 w.2.2 v.2.1 v.2.2
    have all : ∀ w w' : g.Chart l b, g.rho hb ((F.right g tH tO tη w.2.1 w.2.2).f v.1)
        ((F.right g tH tO tη w'.2.1 w'.2.2).f v.1) = c * g.rho hb w.1 w'.1 := fun w w' => by
      rw [← lr w, ← lr w']; exact hc w.2.1 w'.2.1 w.2.2 w'.2.2
    have cR : c = g.rho ηH t.1 e / g.rho ηH o e := by
      obtain ⟨w, hw, wb, wv⟩ := G.third l b v.1
      have ne : (⟨w, hw, wb⟩ : g.Chart l b) ≠ v := fun k => wv (congrArg Subtype.val k)
      have h1 := all ⟨w, hw, wb⟩ v
      rw [F.same tH tO tη v.2.1 v.2.2, (ends _ _ ne).1] at h1
      exact (mul_right_cancel₀ (rho_pos (g := g) hb hw v.2.1 wb v.2.2 wv).ne' h1).symm
    rw [← cR]
    exact all u u'
  · -- for fixed `u`
    obtain ⟨c, c0, hc⟩ := (F.right g tH tO tη u.2.1 u.2.2).rho hb hb (F.right_b tH tO tη u.2.1 u.2.2)
    have cS : c = g.rho ηH o t.1 / g.rho ηH o e := by
      obtain ⟨w, hw, wb, wu⟩ := G.third l b u.1
      have ne : u ≠ (⟨w, hw, wb⟩ : g.Chart l b) := fun k => wu (congrArg Subtype.val k).symm
      have h1 := hc u.2.1 hw u.2.2 wb
      rw [F.same tH tO tη u.2.1 u.2.2, (ends _ _ ne).2] at h1
      exact (mul_right_cancel₀ (rho_pos (g := g) hb u.2.1 hw u.2.2 wb wu.symm).ne' h1).symm
    rw [← cS]
    exact hc v.2.1 v'.2.1 v.2.2 v'.2.2
  · -- onto
    set T := F.right g tH tO tη u.2.1 u.2.2 with hT
    have Tb := F.right_b (g := g) tH tO tη u.2.1 u.2.2
    have ib : T.i b = b := by
      have := T.fi hb
      rwa [Tb] at this
    exact ⟨⟨T.i z.1, T.oi z.2.1, fun k => z.2.2 (by rw [← T.if' z.2.1, k]; exact Tb)⟩,
      Subtype.ext (T.if' z.2.1)⟩
  · -- onto in the variable on the left
    set T := F.left g tH tη te v.2.1 v.2.2 with hT
    have Tb := F.left_b (g := g) tH tη te v.2.1 v.2.2
    have w1 : G.orth (T.i z.1) l := T.oi z.2.1
    have w2 : T.i z.1 ≠ b := fun k => z.2.2 (by rw [← T.if' z.2.1, k]; exact Tb)
    refine ⟨⟨T.i z.1, w1, w2⟩, Subtype.ext ?_⟩
    show (F.right g tH tO tη w1 w2).f v.1 = z.1
    rw [← F.left_right tH tO tη te w1 w2 v.2.1 v.2.2]
    exact T.if' z.2.1
  · have : κ * g.rho ηH o t.1 ≤ g.rho ηH o e :=
      (mul_le_mul_of_nonneg_right k1 (Real.rpow_nonneg (q_nonneg _ _ _ _) _)).trans t1
    rw [mul_div_assoc', div_le_one oe]; exact this
  · have : κ * g.rho ηH t.1 e ≤ (n - 1) * g.rho ηH o e :=
      (mul_le_mul_of_nonneg_right k1 (Real.rpow_nonneg (q_nonneg _ _ _ _) _)).trans t2
    rw [mul_div_assoc', div_le_iff₀ oe]; exact this
  · -- compositions of perspectivities
    set T := F.right g tH tO tη u.2.1 u.2.2 with hT
    have Tb := F.right_b (g := g) tH tO tη u.2.1 u.2.2
    have ib : T.i b = b := by
      have := T.fi hb
      rwa [Tb] at this
    obtain ⟨p1, p2⟩ := F.right_proj (g := g) tH tO tη u.2.1 u.2.2
    exact ⟨T.f, T.i, p1, p2, Tb, ib, fun v => rfl, fun v => ⟨T.oi v.2.1, fun k => v.2.2 (by rw [← T.if' v.2.1, k]; exact Tb), T.if' v.2.1⟩⟩

/-- **The metric of a chart has interpolation maps.** -/
theorem Mid.hasInterp (h : g.Mid) {l b : X} (hb : G.orth b l) :
    @HasInterp _ (h.metric hb).toPseudoMetricSpace := by
  let _ := h.metric hb
  intro n κ hn κ0 κn
  obtain ⟨R, S, T, -, -, h1, h2, -⟩ := h.exists_interp hb n κ hn κ0 κn
  exact ⟨R, S, ⟨T⟩, h1, h2⟩

end PGrade

end ChainLaw
