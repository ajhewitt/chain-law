import Shared.Grade.Geometry
import Shared.Grade.PlaneCases
import Shared.Grade.ToLat

/-!
# The three cases for tables

`Geometry.table_cases`, and a part of `Geometry.table_geometry`.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

namespace OSpace

variable {X : Type u} {S : OSpace X}

/-- what the exclusion of `a` leaves of `x` is unique -/
theorem ex_unique {a z z' : X} (hz : S.orth z a) (hz' : S.orth z' a)
    (e : ∀ y, S.orth y a → (S.orth y z ↔ S.orth y z')) : z = z' := by
  by_contra ne
  obtain ⟨w, w1, w2⟩ := S.ex ne
  have wa : S.orth w a := S.symm ((w2 a (S.symm hz')).1 (S.symm hz))
  exact S.irrefl w ((w2 w w1).1 ((e w wa).2 w1))

/-- two orthogonal points of a plane, and the pole of their line -/
theorem exists_frame2 {a b c x y : X} (T : S.Tri a b c) (hx : S.Span3 a b c x) (hy : S.Span3 a b c y)
    (xy : S.orth x y) : ∃ l, S.Span3 a b c l ∧ S.Tri l x y ∧ ∀ t, (S.orth t a ∧ S.orth t b ∧ S.orth t c) ↔
      (S.orth t l ∧ S.orth t x ∧ S.orth t y) := by
  obtain ⟨u, v, U, e⟩ := exists_frame T hx
  obtain ⟨l, V, e'⟩ := exists_partner U ((span_iff e y).1 hy) (S.symm xy)
  refine ⟨l, fun t h1 h2 h3 => ?_, V.rot.rot, fun t => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := (e t).1 ⟨h1, h2, h3⟩
    exact ((e' t this.1).1 this.2).2
  · have := (e t).1 h
    have h' := (e' t this.1).1 this.2
    exact ⟨h'.2, this.1, h'.1⟩
  · exact (e t).2 ⟨h.2.1, (e' t h.2.1).2 ⟨h.2.2, h.1⟩⟩

/-- the points of a line in a plane -/
theorem span2_iff {a b c : X} (T : S.Tri a b c) {x y : S.Pl a b c} (xy : S.orth x.1 y.1) (z : S.Pl a b c) :
    (plane T).orth z ((plane T).pole x y) ↔ S.Span2 x.1 y.1 z.1 := by
  obtain ⟨l, hl, L, e⟩ := exists_frame2 T x.2 y.2 xy
  have ne : x ≠ y := fun k => ne_of_orth xy (congrArg Subtype.val k)
  have pl : (⟨l, hl⟩ : S.Pl a b c) = (plane T).pole x y := (plane T).unique ne L.ab L.ac
  rw [← pl]
  constructor
  · intro h t t1 t2
    have h : S.orth z.1 l := h
    by_cases zx : z.1 = x.1
    · rw [zx]; exact t1
    · exact (in_line L ((span_iff e z.1).1 z.2) h zx t t1).2 t2
  · intro h
    exact S.symm (h l L.ab L.ac)

/-- a point of a line that is orthogonal to neither end -/
theorem exists_mid {a b : X} (ab : S.orth a b) : ∃ f, S.Span2 a b f ∧ ¬ S.orth f a ∧ ¬ S.orth f b := by
  obtain ⟨r, r1, r2⟩ := S.near a b
  obtain ⟨f, f1, f2, f3, -⟩ := third_on ab r1 r2
  exact ⟨f, fun t t1 t2 => (f3 t t2).2 t1, f1, f2⟩

end OSpace

/-- a power sum determines the exponent -/
theorem expo_unique {s t α β : ℝ} (s0 : 0 < s) (t0 : 0 < t) (s1 : s ≤ 1) (t1 : t ≤ 1)
    (h : s ^ α + t ^ α = 1) (h' : s ^ β + t ^ β = 1) : β = α := by
  have qa := Real.rpow_pos_of_pos s0 α
  have qb := Real.rpow_pos_of_pos t0 α
  have la : s < 1 := lt_of_le_of_ne s1 fun k => by rw [k, Real.one_rpow] at h; linarith
  have lb : t < 1 := lt_of_le_of_ne t1 fun k => by rw [k, Real.one_rpow] at h; linarith
  rcases lt_trichotomy α β with k | k | k
  · have h1 := Real.rpow_lt_rpow_of_exponent_gt s0 la k
    have h2 := Real.rpow_lt_rpow_of_exponent_gt t0 lb k
    linarith
  · exact k.symm
  · have h1 := Real.rpow_lt_rpow_of_exponent_gt s0 la k
    have h2 := Real.rpow_lt_rpow_of_exponent_gt t0 lb k
    linarith

/-- points at which the infimum `m` is almost attained -/
theorem Ortho.exists_mPair {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} {g : Point L → L → ℝ}
    (a b : Point L) {ε : ℝ} (hε : 0 < ε) :
    ∃ x : Point L, x.1 ≤ a.1 ⊔ b.1 ∧ max (g x a.1) (g x b.1) < O.mPair g a b + ε := by
  have : Nonempty {x : Point L // x.1 ≤ a.1 ⊔ b.1} := ⟨⟨a, le_sup_left⟩⟩
  obtain ⟨x, hx⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (O.mPair g a b) hε)
  exact ⟨x.1, x.2, hx⟩

namespace IsGTable

open OSpace

variable {X : Type u} {g : X → X → ℝ} (h : IsGTable g)

/-- the orthogonality of a table -/
def space : OSpace X where
  orth x y := g x y = 0
  symm k := h.symm0 _ _ k
  irrefl x := (h.self_pos x).ne'
  ex {x a} xa := by
    obtain ⟨z, z1, z2, z3⟩ := h.single x a xa
    refine ⟨z, z1, fun y hy => ⟨fun k => ?_, fun k => ?_⟩⟩
    · have := h.symm0 _ _ k
      rw [z3 y hy] at this
      exact h.symm0 _ _ ((mul_eq_zero.1 this).resolve_left z2.ne')
    · exact h.symm0 _ _ (by rw [z3 y hy, h.symm0 _ _ k, mul_zero])
  conn := h.conn

theorem orth_iff (x y : X) : h.space.orth x y ↔ g x y = 0 := Iff.rfl

theorem pos {x y : X} (k : ¬ h.space.orth x y) : 0 < g x y :=
  lt_of_le_of_ne (h.nonneg x y) fun e => k e.symm

theorem exists_tri : ∃ a b c, h.space.Tri a b c := by
  obtain ⟨a, b, c, ab, ac, bc⟩ := h.three
  exact ⟨a, b, c, ab, ac, bc⟩

/-- every element is one of three mutually orthogonal ones -/
theorem exists_tri' (x : X) : ∃ u v, h.space.Tri x u v := by
  obtain ⟨a, b, c, T⟩ := h.exists_tri
  obtain ⟨u, v, U, hx, -⟩ := exists_plane T (x := a) (fun _ k _ _ => k) x
  obtain ⟨u', v', U', -⟩ := exists_frame U hx
  exact ⟨u', v', U'⟩

/-- the condition (R) with the orthogonality -/
theorem single' {x a : X} (xa : x ≠ a) : ∃ z, h.space.orth z a ∧ 0 < g x z ∧
    (∀ y, h.space.orth y a → g x y = g x z * g z y) ∧
    ∀ y, h.space.orth y a → (h.space.orth y x ↔ h.space.orth y z) := by
  obtain ⟨z, z1, z2, z3⟩ := h.single x a xa
  refine ⟨z, z1, z2, z3, fun y hy => ⟨fun k => ?_, fun k => ?_⟩⟩
  · have := h.symm0 _ _ k
    rw [z3 y hy] at this
    exact h.symm0 _ _ ((mul_eq_zero.1 this).resolve_left z2.ne')
  · exact h.symm0 _ _ (by rw [z3 y hy, h.symm0 _ _ k, mul_zero])

include h in
/-- **`g(x, x) = 1`** -/
theorem self (x : X) : g x x = 1 := by
  obtain ⟨u, v, U⟩ := h.exists_tri' x
  obtain ⟨z, z1, z2, z3, z4⟩ := h.single' (ne_of_orth U.ab)
  have e : x = z := ex_unique U.ab z1 z4
  have := z3 x U.ab
  rw [← e] at this
  exact (mul_eq_left₀ (h.self_pos x).ne').1 this.symm

/-- **The table on a plane is a grade on its points.** -/
def onPlane {a b c : X} (T : h.space.Tri a b c) : PGrade (plane T) where
  g x y := g x.1 y.1
  nonneg x y := h.nonneg _ _
  le_one x y := h.le_one _ _
  zero x y := Iff.rfl
  chain {x p y} xp hy := by
    obtain ⟨z, z1, z2, z3, z4⟩ := h.single' (x := x.1) (a := p.1) fun e => xp (Subtype.ext e)
    have hz : h.space.Span3 a b c z := fun t t1 t2 t3 =>
      (z4 t (p.2 t t1 t2 t3)).1 (x.2 t t1 t2 t3)
    have e : (⟨z, hz⟩ : h.space.Pl a b c) = (plane T).foot p x := by
      refine PointPlane.persp_unique ((plane T).irrefl p) xp z1 ?_
      exact (plane T).symm ((z4 _ ((plane T).right xp)).1 ((plane T).left xp))
    rw [← e]
    exact z3 y.1 hy

/-- the lattice of a plane -/
abbrev PL {a b c : X} (T : h.space.Tri a b c) : Type u := (plane T).Lat

/-- **The grade on the lattice of a plane** -/
def ext {a b c : X} (T : h.space.Tri a b c) : Point (h.PL T) → h.PL T → ℝ := (h.onPlane T).toLat

/-- a point of the plane, in the lattice -/
def pt {a b c : X} (T : h.space.Tri a b c) (x : X) (hx : h.space.Span3 a b c x) : Point (h.PL T) :=
  ⟨.pt ⟨x, hx⟩, (plane T).isAtom_pt _⟩

theorem ext_grade {a b c : X} (T : h.space.Tri a b c) : (plane T).lat.IsGrade (h.ext T) := PGrade.toLat_grade

theorem ext_pt {a b c : X} (T : h.space.Tri a b c) {x y : X} (hx : h.space.Span3 a b c x)
    (hy : h.space.Span3 a b c y) : h.ext T (h.pt T x hx) (h.pt T y hy).1 = g x y := by
  unfold ext pt
  exact PGrade.toLat_pt _ _

/-- the points below the join of two orthogonal ones -/
theorem le_iff {a b c : X} (T : h.space.Tri a b c) {x y z : X} (hx : h.space.Span3 a b c x)
    (hy : h.space.Span3 a b c y) (hz : h.space.Span3 a b c z) (xy : h.space.orth x y) :
    (h.pt T z hz).1 ≤ (h.pt T x hx).1 ⊔ (h.pt T y hy).1 ↔ h.space.Span2 x y z := by
  have ne : (⟨x, hx⟩ : h.space.Pl a b c) ≠ ⟨y, hy⟩ := fun k => ne_of_orth xy (congrArg Subtype.val k)
  unfold pt
  rw [(plane T).sup_pt ne]
  exact span2_iff T (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) xy ⟨z, hz⟩

/-! ### Lines -/

/-- the three cases on a line -/
def LMax (x y : X) : Prop := ∀ z, h.space.Span2 x y z → max (g z x) (g z y) = 1
def LSum (α : ℝ) (x y : X) : Prop := ∀ z, h.space.Span2 x y z → g z x ^ α + g z y ^ α = 1
def LNear (v : ℝ) (x y : X) : Prop := ∀ ε > 0, ∃ z, h.space.Span2 x y z ∧ max (g z x) (g z y) < v + ε

variable {h}

/-- every point of the lattice is given by a point of the plane -/
theorem exists_pt {a b c : X} (T : h.space.Tri a b c) (p : Point (h.PL T)) :
    ∃ x hx, p = h.pt T x hx := by
  obtain ⟨q, rfl⟩ := PointPlane.exists_pt p
  exact ⟨q.1, q.2, rfl⟩

theorem orth_pt {a b c : X} (T : h.space.Tri a b c) {x y : X} (hx : h.space.Span3 a b c x)
    (hy : h.space.Span3 a b c y) (xy : h.space.orth x y) :
    (h.pt T x hx).1 ≤ (plane T).lat.perp (h.pt T y hy).1 := xy

section pair

variable {a b c x y : X} {T : h.space.Tri a b c} (hx : h.space.Span3 a b c x)
  (hy : h.space.Span3 a b c y) (xy : h.space.orth x y)

include hx hy xy

theorem line_max (k : (plane T).lat.CaseM (h.ext T)) : h.LMax x y := by
  intro z hz
  have hz' : h.space.Span3 a b c z := fun t t1 t2 t3 => hz t (hx t t1 t2 t3) (hy t t1 t2 t3)
  have := k.max (h.pt T z hz') _ _ (orth_pt T hx hy xy)
  rw [(h.ext_grade T).of_le (plane T).isPlane.modular ((h.le_iff T hx hy hz' xy).2 hz), h.ext_pt,
    h.ext_pt] at this
  exact this.symm

theorem line_sum {α : ℝ} (k : (plane T).lat.CaseA (h.ext T) α) : h.LSum α x y := by
  intro z hz
  have hz' : h.space.Span3 a b c z := fun t t1 t2 t3 => hz t (hx t t1 t2 t3) (hy t t1 t2 t3)
  have := k.sum (h.pt T z hz') _ _ (orth_pt T hx hy xy)
  rw [(h.ext_grade T).of_le (plane T).isPlane.modular ((h.le_iff T hx hy hz' xy).2 hz), h.ext_pt,
    h.ext_pt, Real.one_rpow] at this
  exact this.symm

theorem line_near {v : ℝ} (k : (plane T).lat.mPair (h.ext T) (h.pt T x hx) (h.pt T y hy) = v) :
    h.LNear v x y := by
  intro ε hε
  obtain ⟨p, p1, p2⟩ := Ortho.exists_mPair (O := (plane T).lat) (g := h.ext T) (h.pt T x hx)
    (h.pt T y hy) hε
  obtain ⟨z, hz, rfl⟩ := exists_pt T p
  rw [k, h.ext_pt, h.ext_pt] at p2
  exact ⟨z, (h.le_iff T hx hy hz xy).1 p1, p2⟩

/-- readings from one end that are almost as small as the infimum `h` -/
theorem line_row {v : ℝ} (k : (plane T).lat.hRow (h.ext T) (h.pt T x hx)
    ((h.pt T x hx).1 ⊔ (h.pt T y hy).1) = v) :
    ∀ ε > 0, ∃ z z', h.space.Span2 x y z ∧ h.space.Span2 x y z' ∧ h.space.orth z' z ∧
      max (g x z) (g x z') < v + ε := by
  intro ε hε
  set l := (h.pt T x hx).1 ⊔ (h.pt T y hy).1 with hl
  have : Nonempty {p : Point (h.PL T) // p.1 ≤ l} := ⟨⟨h.pt T x hx, le_sup_left⟩⟩
  obtain ⟨⟨p, p1⟩, p2⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right
    ((plane T).lat.hRow (h.ext T) (h.pt T x hx) l) hε)
  obtain ⟨z, hz, rfl⟩ := exists_pt T p
  have ne : (⟨x, hx⟩ : h.space.Pl a b c) ≠ ⟨y, hy⟩ := fun k => ne_of_orth xy (congrArg Subtype.val k)
  have l_eq : l = .ln ((plane T).pole ⟨x, hx⟩ ⟨y, hy⟩) := (plane T).sup_pt ne
  have zl : (plane T).orth ⟨z, hz⟩ ((plane T).pole ⟨x, hx⟩ ⟨y, hy⟩) := by
    rw [l_eq] at p1; exact p1
  -- the partner
  set w := (plane T).pole ((plane T).pole ⟨x, hx⟩ ⟨y, hy⟩) ⟨z, hz⟩ with hw
  have nz : (plane T).pole ⟨x, hx⟩ ⟨y, hy⟩ ≠ ⟨z, hz⟩ := ((plane T).ne_of_orth zl).symm
  have e : l ⊓ (plane T).lat.perp (h.pt T z hz).1 = (h.pt T w.1 w.2).1 := by
    rw [l_eq]; exact (plane T).inf_ln nz
  rw [k] at p2
  have p2 : max (h.ext T (h.pt T x hx) (h.pt T z hz).1) (h.ext T (h.pt T x hx)
    (l ⊓ (plane T).lat.perp (h.pt T z hz).1)) < v + ε := p2
  rw [e, h.ext_pt, h.ext_pt] at p2
  exact ⟨z, w.1, (h.le_iff T hx hy hz xy).1 p1,
    (span2_iff T (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) xy w).1 ((plane T).left nz), (plane T).right nz, p2⟩

end pair

/-- **the cases exclude each other on every line** -/
theorem not_max_sum {x y : X} (xy : h.space.orth x y) {α : ℝ} (α0 : 0 < α) (k : h.LMax x y)
    (k' : h.LSum α x y) : False := by
  obtain ⟨f, hf, f1, f2⟩ := exists_mid xy
  have p1 := Real.rpow_pos_of_pos (h.pos f1) α
  have p2 := Real.rpow_pos_of_pos (h.pos f2) α
  have e := k' f hf
  rcases max_choice (g f x) (g f y) with m | m
  · rw [← m, k f hf, Real.one_rpow] at p1
    have := k f hf
    rw [m] at this
    rw [this, Real.one_rpow] at e; linarith
  · have := k f hf
    rw [m] at this
    rw [this, Real.one_rpow] at e; linarith

theorem not_max_near {x y : X} (k : h.LMax x y) (k' : h.LNear 0 x y) : False := by
  obtain ⟨z, hz, lt⟩ := k' 1 one_pos
  rw [k z hz] at lt; linarith

theorem not_sum_near {x y : X} {α : ℝ} (α0 : 0 < α) (k : h.LSum α x y) (k' : h.LNear 0 x y) : False := by
  obtain ⟨z, hz, lt⟩ := k' _ (Ortho.two_rpow_lt α0).1
  have := Ortho.half_le α0 (h.nonneg z x) (h.nonneg z y) (k z hz)
  linarith

theorem sum_unique {x y : X} (xy : h.space.orth x y) {α β : ℝ} (k : h.LSum α x y) (k' : h.LSum β x y) :
    β = α := by
  obtain ⟨f, hf, f1, f2⟩ := exists_mid xy
  exact expo_unique (h.pos f1) (h.pos f2) (h.le_one _ _) (h.le_one _ _) (k f hf) (k' f hf)

/-! ### One case for all planes -/

variable (h) in
/-- the same case holds in two planes -/
def Same {a b c a' b' c' : X} (T : h.space.Tri a b c) (T' : h.space.Tri a' b' c') : Prop :=
  ((plane T).lat.CaseM (h.ext T) → (plane T').lat.CaseM (h.ext T')) ∧
    (∀ α, (plane T).lat.CaseA (h.ext T) α → (plane T').lat.CaseA (h.ext T') α) ∧
    ((plane T).lat.CaseV (h.ext T) → (plane T').lat.CaseV (h.ext T'))

theorem Same.trans {a b c a' b' c' a'' b'' c'' : X} {T : h.space.Tri a b c} {T' : h.space.Tri a' b' c'}
    {T'' : h.space.Tri a'' b'' c''} (k : h.Same T T') (k' : h.Same T' T'') : h.Same T T'' :=
  ⟨fun j => k'.1 (k.1 j), fun α j => k'.2.1 α (k.2.1 α j), fun j => k'.2.2 (k.2.2 j)⟩

/-- two planes with a common line -/
theorem same_pair {a b c a' b' c' x y : X} (T : h.space.Tri a b c) (T' : h.space.Tri a' b' c')
    (hx : h.space.Span3 a b c x) (hy : h.space.Span3 a b c y) (hx' : h.space.Span3 a' b' c' x)
    (hy' : h.space.Span3 a' b' c' y) (xy : h.space.orth x y) : h.Same T T' := by
  have tri := (plane T').isPlane.trichotomy (h.ext_grade T')
  refine ⟨fun k => ?_, fun α k => ?_, fun k => ?_⟩
  · have l := line_max hx hy xy k
    rcases tri with k' | ⟨β, k'⟩ | k'
    · exact k'
    · exact (not_max_sum xy k'.pos l (line_sum hx' hy' xy k')).elim
    · exact (not_max_near l (line_near hx' hy' xy (k'.m _ _ (orth_pt T' hx' hy' xy)))).elim
  · have l := line_sum hx hy xy k
    rcases tri with k' | ⟨β, k'⟩ | k'
    · exact (not_max_sum xy k.pos (line_max hx' hy' xy k') l).elim
    · rw [← sum_unique xy l (line_sum hx' hy' xy k')]; exact k'
    · exact (not_sum_near k.pos l (line_near hx' hy' xy (k'.m _ _ (orth_pt T' hx' hy' xy)))).elim
  · have l := line_near hx hy xy (k.m _ _ (orth_pt T hx hy xy))
    rcases tri with k' | ⟨β, k'⟩ | k'
    · exact (not_max_near (line_max hx' hy' xy k') l).elim
    · exact (not_sum_near k'.pos (line_sum hx' hy' xy k') l).elim
    · exact k'

/-- two planes with a common point -/
theorem same_point {a b c a' b' c' x : X} (T : h.space.Tri a b c) (T' : h.space.Tri a' b' c')
    (hx : h.space.Span3 a b c x) (hx' : h.space.Span3 a' b' c' x) : h.Same T T' := by
  obtain ⟨u, v, U, e⟩ := exists_frame T hx
  obtain ⟨u', v', U', e'⟩ := exists_frame T' hx'
  have hu : h.space.Span3 a b c u := (span_iff e u).2 fun _ _ k _ => k
  have hu' : h.space.Span3 a' b' c' u' := (span_iff e' u').2 fun _ _ k _ => k
  by_cases uu : u' = u
  · subst uu; exact same_pair T T' hx hu hx' hu' U.ab
  · -- the plane of the two lines
    obtain ⟨w, w1, w2⟩ := h.space.ex uu
    have W : h.space.Tri x u w := ⟨U.ab, (w2 x U.ab).1 U'.ab, h.space.symm w1⟩
    have k1 : h.space.Span3 x u w x := fun _ k _ _ => k
    have k2 : h.space.Span3 x u w u := fun _ _ k _ => k
    have k3 : h.space.Span3 x u w u' := fun t _ t2 t3 => (w2 t t2).2 t3
    exact (same_pair T W hx hu k1 k2 U.ab).trans (same_pair W T' k1 k3 hx' hu' U'.ab)

/-- **any two planes** -/
theorem same {a b c a' b' c' : X} (T : h.space.Tri a b c) (T' : h.space.Tri a' b' c') : h.Same T T' := by
  obtain ⟨u, v, U, hy, -⟩ := exists_plane T (x := a) (fun _ k _ _ => k) a'
  exact (same_point T U (x := a) (fun _ k _ _ => k) fun _ k _ _ => k).trans
    (same_point U T' hy fun _ k _ _ => k)

variable (h) in
/-- **`Geometry.table_cases`**: one case holds for all planes at once. -/
theorem cases : (∀ {a b c : X} (T : h.space.Tri a b c), (plane T).lat.CaseM (h.ext T)) ∨
    (∃ α, ∀ {a b c : X} (T : h.space.Tri a b c), (plane T).lat.CaseA (h.ext T) α) ∨
    ∀ {a b c : X} (T : h.space.Tri a b c), (plane T).lat.CaseV (h.ext T) := by
  obtain ⟨a, b, c, T⟩ := h.exists_tri
  rcases (plane T).isPlane.trichotomy (h.ext_grade T) with k | ⟨α, k⟩ | k
  · exact Or.inl fun T' => (same T T').1 k
  · exact Or.inr (Or.inl ⟨α, fun T' => (same T T').2.1 α k⟩)
  · exact Or.inr (Or.inr fun T' => (same T T').2.2 k)

/-! ### The case of the sum -/

section sum

variable {α : ℝ} (k : ∀ {a b c : X} (T : h.space.Tri a b c), (plane T).lat.CaseA (h.ext T) α)

include k

/-- the table is symmetric -/
theorem symm (x y : X) : g x y = g y x := by
  obtain ⟨u, v, U⟩ := h.exists_tri' x
  obtain ⟨u', v', U', hy, -⟩ := exists_plane U (x := x) (fun _ k _ _ => k) y
  have hx : h.space.Span3 x u' v' x := fun _ k _ _ => k
  have := ((plane U').isPlane.caseA_full (h.ext_grade U') (k U')).2.2.1 (h.pt U' x hx) (h.pt U' y hy)
  rwa [h.ext_pt, h.ext_pt] at this

/-- `g(x, y) = 1` only for `x = y` -/
theorem strict {x y : X} (e : g x y = 1) : x = y := by
  obtain ⟨u, v, U⟩ := h.exists_tri' x
  obtain ⟨u', v', U', hy, -⟩ := exists_plane U (x := x) (fun _ k _ _ => k) y
  have hx : h.space.Span3 x u' v' x := fun _ k _ _ => k
  have := (k U').strict (h.pt U' x hx) (h.pt U' y hy).1 (by rw [h.ext_pt]; exact e)
  have := point_le this
  have := PointPlane.Lat.pt.inj (congrArg Subtype.val this)
  exact congrArg Subtype.val this

/-- **single exclusion with the sum rule** -/
theorem single_sum {x a z : X} (xa : x ≠ a) (hz : g z a = 0) (xz : 0 < g x z)
    (e : ∀ y, g y a = 0 → g x y = g x z * g z y) {y : X} (hy : g y a = 0) :
    g x y ^ α = (1 - g x a ^ α) * g z y ^ α := by
  -- `z` is the point of the line of `a` and `x` that is orthogonal to `a`
  have e' : ∀ y, h.space.orth y a → (h.space.orth y x ↔ h.space.orth y z) := fun y hy =>
    ⟨fun k => by
      have := h.symm0 _ _ k
      rw [e y hy] at this
      exact h.symm0 _ _ ((mul_eq_zero.1 this).resolve_left xz.ne'),
    fun k => h.symm0 _ _ (by rw [e y hy, h.symm0 _ _ k, mul_zero])⟩
  have az : h.space.orth a z := h.space.symm hz
  obtain ⟨u, v, U⟩ := h.exists_tri' a
  have key : ∃ w, h.space.Tri a z w := by
    by_cases k : u = z
    · subst k; exact ⟨v, U⟩
    · obtain ⟨w, w1, w2⟩ := h.space.ex k
      exact ⟨w, az, (w2 a az).1 U.ab, h.space.symm w1⟩
  obtain ⟨w, W⟩ := key
  have s := line_sum (T := W) (x := a) (y := z) (fun _ k _ _ => k) (fun _ _ k _ => k) az (k W) x
    fun t t1 t2 => (e' t t1).2 t2
  rw [e y hy, Real.mul_rpow (h.nonneg _ _) (h.nonneg _ _)]
  congr 1; linarith

end sum

end IsGTable

end ChainLaw
