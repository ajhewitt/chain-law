import Shared.Plane.TableOf

/-!
# Grades on the points of a plane, and the maps between lines

A grade is restricted to the points.  On a line, `D l x y = g(x, y')` with the partner `y'` of `y` is the number
`d(x, y)`.  Perspectivities change it by factors that depend on the two points separately (`Pty.persp`).
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

namespace PointPlane

variable {X : Type*} (G : PointPlane X)

/-- the point where the line through `x` and `c` meets the line `m^⊥` -/
def persp (c m x : X) : X := G.pole (G.pole x c) m

/-- the foot of the perpendicular from `x` to the line `m^⊥` -/
def foot (m x : X) : X := G.persp m m x

variable {G}

theorem ne_of_not {c l x : X} (h : ¬ G.orth c l) (hx : G.orth x l) : x ≠ c := fun e => h (e ▸ hx)

theorem pole_ne {c m x : X} (h : ¬ G.orth c m) (hx : x ≠ c) : G.pole x c ≠ m := fun e =>
  h (G.symm (e ▸ G.right hx))

theorem persp_on {c m x : X} (h : ¬ G.orth c m) (hx : x ≠ c) : G.orth (G.persp c m x) m :=
  G.right (pole_ne h hx)

theorem persp_line {c m x : X} (h : ¬ G.orth c m) (hx : x ≠ c) :
    G.orth (G.persp c m x) (G.pole x c) := G.left (pole_ne h hx)

theorem persp_ne {c m x : X} (h : ¬ G.orth c m) (hx : x ≠ c) : G.persp c m x ≠ c := fun e =>
  h (e ▸ persp_on h hx)

theorem persp_unique {c m x y : X} (h : ¬ G.orth c m) (hx : x ≠ c) (h1 : G.orth y m)
    (h2 : G.orth y (G.pole x c)) : y = G.persp c m x := G.unique (pole_ne h hx) h2 h1

/-- the line of a point and its image is the line of the point and the centre -/
theorem pole_persp {c m x : X} (h : ¬ G.orth c m) (hx : x ≠ c) :
    G.pole (G.persp c m x) c = G.pole x c :=
  (G.unique (persp_ne h hx) (G.symm (persp_line h hx)) (G.right hx)).symm

/-- two perspectivities with the same centre -/
theorem persp_persp {c m n x : X} (h : ¬ G.orth c m) (hx : x ≠ c) :
    G.persp c n (G.persp c m x) = G.persp c n x := by
  unfold persp
  rw [show G.pole (G.pole (G.pole x c) m) c = G.pole x c from pole_persp h hx]

theorem persp_self {c l x : X} (h : ¬ G.orth c l) (hx : G.orth x l) : G.persp c l x = x :=
  (persp_unique h (ne_of_not h hx) hx (G.symm (G.left (ne_of_not h hx)))).symm

/-- the partner of `x` on the line `l^⊥` is `pole x l` -/
theorem partner_on {l x : X} (hx : G.orth x l) : G.orth (G.pole x l) l := G.right (G.ne_of_orth hx)

theorem partner_orth {l x : X} (hx : G.orth x l) : G.orth (G.pole x l) x := G.left (G.ne_of_orth hx)

theorem partner_partner {l x : X} (hx : G.orth x l) : G.pole (G.pole x l) l = x :=
  (G.unique (G.ne_of_orth (partner_on hx)) (G.symm (partner_orth hx)) hx).symm

theorem partner_unique {l x y : X} (hx : G.orth x l) (h1 : G.orth y l) (h2 : G.orth y x) :
    y = G.pole x l := G.unique (G.ne_of_orth hx) h2 h1

/-- the pole of the line of two points of `l^⊥` -/
theorem pole_line {l x y : X} (hx : G.orth x l) (hy : G.orth y l) (xy : x ≠ y) : G.pole x y = l :=
  (G.unique xy (G.symm hx) (G.symm hy)).symm

theorem partner_ne {l x : X} (hx : G.orth x l) : G.pole x l ≠ x := G.ne_of_orth (partner_orth hx)

end PointPlane

/-- **A grade, on the points**: numbers in `[0, 1]` that are zero exactly for orthogonal points, with
    the chain law through every line. -/
structure PGrade {X : Type*} (G : PointPlane X) where
  g : X → X → ℝ
  nonneg : ∀ x y, 0 ≤ g x y
  le_one : ∀ x y, g x y ≤ 1
  zero : ∀ x y, g x y = 0 ↔ G.orth x y
  chain : ∀ {x c y}, x ≠ c → G.orth y c → g x y = g x (G.foot c x) * g (G.foot c x) y

namespace PGrade

open PointPlane

variable {X : Type*} {G : PointPlane X} (g : PGrade G)

theorem pos {x y : X} (h : ¬ G.orth x y) : 0 < g.g x y :=
  lt_of_le_of_ne (g.nonneg x y) fun e => h ((g.zero x y).1 e.symm)

theorem self (x : X) : g.g x x = 1 := by
  obtain ⟨c, hc⟩ := G.exists_orth x
  have xc := (G.ne_of_orth hc).symm
  have h := g.chain xc (G.symm hc)
  have f : G.foot c x = x := persp_self (G.irrefl c) (G.symm hc)
  rw [f] at h
  exact (mul_eq_left₀ (g.pos (G.irrefl x)).ne').1 h.symm

/-- `d(x, y)` on the line `l^⊥`: the reading of the partner of `y` -/
def D (l x y : X) : ℝ := g.g x (G.pole y l)

theorem D_zero {l x y : X} (hx : G.orth x l) (hy : G.orth y l) : g.D l x y = 0 ↔ x = y := by
  unfold D
  rw [g.zero]
  constructor
  · intro h
    rw [partner_unique (partner_on hy) hx h, partner_partner hy]
  · rintro rfl; exact G.symm (partner_orth hy)

theorem D_pos {l x y : X} (hx : G.orth x l) (hy : G.orth y l) (xy : x ≠ y) : 0 < g.D l x y :=
  lt_of_le_of_ne (g.nonneg _ _) fun e => xy ((g.D_zero hx hy).1 e.symm)

theorem D_le (l x y : X) : g.D l x y ≤ 1 := g.le_one _ _

/-- the reading of a partner -/
theorem D_partner {l x y : X} (hy : G.orth y l) : g.D l x (G.pole y l) = g.g x y := by
  unfold D; rw [partner_partner hy]

/-- **The transport identity** for the foot map from `l^⊥` to `m^⊥` -/
theorem transport {l m x y : X} (h : ¬ G.orth m l) (hx : G.orth x l) (hy : G.orth y l) :
    g.g x (G.foot m x) * g.D m (G.foot m x) (G.foot m y) =
      g.D l x y * g.g (G.pole y l) (G.pole (G.foot m y) m) := by
  have xm := ne_of_not h hx
  have ym := ne_of_not h hy
  have mm := G.irrefl m
  -- the partner of the foot of `y` is orthogonal to `y`
  set z := G.pole (G.foot m y) m with hz
  have fy : G.orth (G.foot m y) m := persp_on mm ym
  have zm : G.orth z m := partner_on fy
  have zy : G.orth z y := by
    have e : G.pole (G.foot m y) m = G.pole y m := pole_persp mm ym
    rw [hz, e]; exact G.left ym
  have h1 := g.chain xm zm
  show _ * g.g _ z = _
  rw [← h1]
  by_cases xy : x = y
  · subst xy
    rw [(g.zero x z).2 (G.symm zy), (g.D_zero hx hx).2 rfl, zero_mul]
  · have h2 := g.chain xy zy
    have f : G.foot y x = G.pole y l := by
      refine (persp_unique (G.irrefl y) xy (partner_orth hy) ?_).symm
      rw [pole_line hx hy xy]; exact partner_on hy
    rw [f] at h2
    exact h2

theorem foot_pos {l m x : X} (h : ¬ G.orth m l) (hx : G.orth x l) : 0 < g.g x (G.foot m x) := by
  have xm := ne_of_not h hx
  refine g.pos fun k => ?_
  have h1 : G.orth (G.foot m x) m := persp_on (G.irrefl m) xm
  have h2 := persp_line (G.irrefl m) xm
  have h3 : G.foot m x = G.pole x m := G.unique xm (G.symm k) h1
  exact G.irrefl _ (h3 ▸ h2)

theorem foot_pos' {l m y : X} (h : ¬ G.orth m l) (hy : G.orth y l) :
    0 < g.g (G.pole y l) (G.pole (G.foot m y) m) := by
  have ym := ne_of_not h hy
  have e : G.pole (G.foot m y) m = G.pole y m := pole_persp (G.irrefl m) ym
  rw [e]
  refine g.pos fun k => ?_
  have h1 := G.unique (G.ne_of_orth (partner_orth hy)) (G.symm k) (G.left ym)
  have h2 := G.unique (G.ne_of_orth (partner_orth hy)) (G.symm (partner_on hy)) (G.symm hy)
  exact h (G.symm ((h2.trans h1.symm) ▸ G.right ym))

/-- A map between two lines changes `d` by factors that depend on the points separately. -/
def Conf (l m : X) (f : X → X) : Prop :=
  ∃ r s : X → ℝ, (∀ x, G.orth x l → 0 < r x ∧ 0 < s x) ∧
    ∀ x y, G.orth x l → G.orth y l → g.D m (f x) (f y) = r x * s y * g.D l x y

theorem Conf.comp {l m n : X} {f f' : X → X} (h : g.Conf l m f) (h' : g.Conf m n f')
    (on : ∀ x, G.orth x l → G.orth (f x) m) : g.Conf l n fun x => f' (f x) := by
  obtain ⟨r, s, pos, eq⟩ := h
  obtain ⟨r', s', pos', eq'⟩ := h'
  refine ⟨fun x => r' (f x) * r x, fun x => s' (f x) * s x, fun x hx => ?_, fun x y hx hy => ?_⟩
  · have h1 := pos x hx
    have h2 := pos' _ (on x hx)
    exact ⟨mul_pos h2.1 h1.1, mul_pos h2.2 h1.2⟩
  · rw [eq' _ _ (on x hx) (on y hy), eq x y hx hy]; ring

theorem conf_foot {l m : X} (h : ¬ G.orth m l) : g.Conf l m (G.foot m) := by
  refine ⟨fun x => (g.g x (G.foot m x))⁻¹, fun y => g.g (G.pole y l) (G.pole (G.foot m y) m),
    fun x hx => ⟨inv_pos.2 (g.foot_pos h hx), g.foot_pos' h hx⟩, fun x y hx hy => ?_⟩
  have := g.transport h hx hy
  have p := (g.foot_pos h hx).ne'
  field_simp
  linarith

/-- **Perspectivities are conformal.** -/
theorem conf_persp {c l m : X} (h : ¬ G.orth c l) (h' : ¬ G.orth c m) : g.Conf l m (G.persp c m) := by
  obtain ⟨r, s, pos, eq⟩ := g.conf_foot h
  obtain ⟨r', s', pos', eq'⟩ := g.conf_foot h'
  have on : ∀ {x}, G.orth x l → G.orth (G.persp c m x) m := fun hx => persp_on h' (ne_of_not h hx)
  have ft : ∀ {x}, G.orth x l → G.foot c (G.persp c m x) = G.foot c x := fun hx =>
    persp_persp h' (ne_of_not h hx)
  refine ⟨fun x => r x / r' (G.persp c m x), fun x => s x / s' (G.persp c m x), fun x hx => ?_,
    fun x y hx hy => ?_⟩
  · have h1 := pos x hx
    have h2 := pos' _ (on hx)
    exact ⟨div_pos h1.1 h2.1, div_pos h1.2 h2.2⟩
  · have e1 := eq' _ _ (on hx) (on hy)
    rw [ft hx, ft hy, eq x y hx hy] at e1
    have p1 := (pos' _ (on hx)).1.ne'
    have p2 := (pos' _ (on hy)).2.ne'
    field_simp
    linarith

/-- **A projectivity** from the line `l^⊥` to the line `m^⊥`, with its inverse; it is conformal, and so
    is the map of the partners.  Compositions of perspectivities are of this kind. -/
structure Pty (l m : X) where
  f : X → X
  i : X → X
  on : ∀ {x}, G.orth x l → G.orth (f x) m
  oi : ∀ {x}, G.orth x m → G.orth (i x) l
  fi : ∀ {x}, G.orth x l → i (f x) = x
  if' : ∀ {x}, G.orth x m → f (i x) = x
  conf : g.Conf l m f
  conf' : g.Conf l m fun x => G.pole (f (G.pole x l)) m

namespace Pty

variable {g}

theorem inj {l m : X} (T : g.Pty l m) {x y : X} (hx : G.orth x l) (hy : G.orth y l)
    (h : T.f x = T.f y) : x = y := by rw [← T.fi hx, h, T.fi hy]

/-- the identity -/
def refl (g : PGrade G) (l : X) : g.Pty l l where
  f x := x
  i x := x
  on h := h
  oi h := h
  fi _ := rfl
  if' _ := rfl
  conf := ⟨fun _ => 1, fun _ => 1, fun _ _ => ⟨one_pos, one_pos⟩, fun x y _ _ => by ring⟩
  conf' := ⟨fun _ => 1, fun _ => 1, fun _ _ => ⟨one_pos, one_pos⟩, fun x y hx hy => by
    show g.D l (G.pole (G.pole x l) l) (G.pole (G.pole y l) l) = 1 * 1 * _
    rw [partner_partner hx, partner_partner hy]; ring⟩

/-- one after the other -/
def trans {l m n : X} (T : g.Pty l m) (T' : g.Pty m n) : g.Pty l n where
  f x := T'.f (T.f x)
  i x := T.i (T'.i x)
  on h := T'.on (T.on h)
  oi h := T.oi (T'.oi h)
  fi h := by rw [T'.fi (T.on h), T.fi h]
  if' h := by rw [T.if' (T'.oi h), T'.if' h]
  conf := Conf.comp g T.conf T'.conf fun _ h => T.on h
  conf' := by
    obtain ⟨r, s, pos, eq⟩ := Conf.comp g T.conf' T'.conf' fun x h => partner_on (T.on (partner_on h))
    refine ⟨r, s, pos, fun x y hx hy => ?_⟩
    have := eq x y hx hy
    beta_reduce at this
    rwa [partner_partner (T.on (partner_on hx)), partner_partner (T.on (partner_on hy))] at this

theorem conf_symm {l m : X} {f i : X → X} (on : ∀ {x}, G.orth x m → G.orth (i x) l)
    (h : ∀ {x}, G.orth x m → f (i x) = x) (c : g.Conf l m f) : g.Conf m l i := by
  obtain ⟨r, s, pos, eq⟩ := c
  refine ⟨fun x => (r (i x))⁻¹, fun x => (s (i x))⁻¹, fun x hx => ?_, fun x y hx hy => ?_⟩
  · have := pos _ (on hx); exact ⟨inv_pos.2 this.1, inv_pos.2 this.2⟩
  · have := eq _ _ (on hx) (on hy)
    rw [h hx, h hy] at this
    have p1 := (pos _ (on hx)).1.ne'
    have p2 := (pos _ (on hy)).2.ne'
    rw [this]; field_simp

/-- the inverse -/
def symm {l m : X} (T : g.Pty l m) : g.Pty m l where
  f := T.i
  i := T.f
  on := T.oi
  oi := T.on
  fi := T.if'
  if' := T.fi
  conf := conf_symm T.oi T.if' T.conf
  conf' := by
    refine conf_symm (f := fun x => G.pole (T.f (G.pole x l)) m) (fun h => partner_on (T.oi (partner_on h)))
      (fun {x} h => ?_) T.conf'
    rw [partner_partner (T.oi (partner_on h)), T.if' (partner_on h), partner_partner h]

/-- **Perspectivities**, with the centre `c` on neither line.  The map of the partners is a projection
    from `l` followed by one from `m`. -/
def persp (g : PGrade G) {c l m : X} (h : ¬ G.orth c l) (h' : ¬ G.orth c m) : g.Pty l m where
  f := G.persp c m
  i := G.persp c l
  on hx := persp_on h' (ne_of_not h hx)
  oi hx := persp_on h (ne_of_not h' hx)
  fi hx := by rw [persp_persp h' (ne_of_not h hx), persp_self h hx]
  if' hx := by rw [persp_persp h (ne_of_not h' hx), persp_self h' hx]
  conf := g.conf_persp h h'
  conf' := by
    have lc : ¬ G.orth l c := fun k => h (G.symm k)
    have mc : ¬ G.orth m c := fun k => h' (G.symm k)
    have := Conf.comp g (g.conf_persp (c := l) (l := l) (m := c) (G.irrefl l) lc)
      (g.conf_persp (c := m) (l := c) (m := m) mc (G.irrefl m))
      fun x hx => persp_on lc (G.ne_of_orth hx)
    obtain ⟨r, s, pos, eq⟩ := this
    have key : ∀ {x}, G.orth x l → G.persp m m (G.persp l c x) = G.pole (G.persp c m (G.pole x l)) m := by
      intro x hx
      have xl := G.ne_of_orth hx
      have px := partner_on hx
      have pc := ne_of_not h px
      set w := G.persp l c x with hw
      have wc : G.orth w c := persp_on lc xl
      -- `w` is orthogonal to the partner of `x`, as the line of `x` and `l` is
      have wp : G.orth w (G.pole x l) := persp_line lc xl
      have wm : w ≠ m := fun e => mc (e ▸ wc)
      set z := G.persp c m (G.pole x l) with hz
      have zm : G.orth z m := persp_on h' pc
      have zw : G.orth z w := by
        have e : w = G.pole (G.pole x l) c := G.unique pc wp wc
        rw [e]; exact persp_line h' pc
      refine partner_unique zm (persp_on (G.irrefl m) wm) ?_
      have e : z = G.pole w m := G.unique wm zw zm
      rw [e]; exact persp_line (G.irrefl m) wm
    refine ⟨r, s, pos, fun x y hx hy => ?_⟩
    have := eq x y hx hy
    beta_reduce at this
    rwa [key hx, key hy] at this

end Pty

end PGrade

end ChainLaw
