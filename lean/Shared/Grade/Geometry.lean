import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Shared.Words.Planes

/-!
# Orthogonality with single exclusion, and its planes

The geometric part of `Geometry.three_cases_high` and `Geometry.table_geometry`.  Paseka and Vetterlein have
more general results on orthogeometries.  Here the planes are built directly: three mutually orthogonal elements
`a`, `b`, `c` span the plane `{a, b, c}^⊥⊥`.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

/-- An orthogonality relation such that for `x ≠ a` some `z ⊥ a` is orthogonal to the same elements of
    `a^⊥` as `x`.  Any two elements are joined by steps between elements that are not orthogonal, and
    there are three mutually orthogonal elements. -/
structure OSpace (X : Type*) where
  orth : X → X → Prop
  symm : ∀ {x y}, orth x y → orth y x
  irrefl : ∀ x, ¬ orth x x
  ex : ∀ {x a}, x ≠ a → ∃ z, orth z a ∧ ∀ y, orth y a → (orth y x ↔ orth y z)
  conn : ∀ x y, Relation.ReflTransGen (fun x y => ¬ orth x y) x y

namespace OSpace

variable {X : Type*} (S : OSpace X)

/-- `x` is in `{a, b, c}^⊥⊥` -/
def Span3 (a b c x : X) : Prop := ∀ t, S.orth t a → S.orth t b → S.orth t c → S.orth t x

/-- `x` is in `{a, b}^⊥⊥` -/
def Span2 (a b x : X) : Prop := ∀ t, S.orth t a → S.orth t b → S.orth t x

/-- three mutually orthogonal elements -/
structure Tri (a b c : X) : Prop where
  ab : S.orth a b
  ac : S.orth a c
  bc : S.orth b c

variable {S}

theorem Tri.rot {a b c : X} (h : S.Tri a b c) : S.Tri b c a := ⟨h.bc, S.symm h.ab, S.symm h.ac⟩
theorem Tri.swap {a b c : X} (h : S.Tri a b c) : S.Tri a c b := ⟨h.ac, h.ab, S.symm h.bc⟩

theorem Span3.rot {a b c x : X} (h : S.Span3 a b c x) : S.Span3 b c a x := fun t h1 h2 h3 => h t h3 h1 h2
theorem Span3.swap {a b c x : X} (h : S.Span3 a b c x) : S.Span3 a c b x := fun t h1 h2 h3 => h t h1 h3 h2

theorem ne_of_orth {x y : X} (h : S.orth x y) : x ≠ y := fun e => S.irrefl y (e ▸ h)

/-- **Exchange**: an element of the plane that is orthogonal to `a` lies on the line of `b` and `c`. -/
theorem in_line {a b c x : X} (T : S.Tri a b c) (hx : S.Span3 a b c x) (xa : S.orth x a) (xb : x ≠ b) :
    ∀ t, S.orth t b → (S.orth t x ↔ S.orth t c) := by
  obtain ⟨x', h1, h2⟩ := S.ex xb
  have e : x' = c := by
    by_contra ne
    obtain ⟨w, w1, w2⟩ := S.ex ne
    have ax : S.orth a x' := (h2 a T.ab).1 (S.symm xa)
    have wa : S.orth w a := S.symm ((w2 a T.ac).1 ax)
    have wb : S.orth w b := S.symm ((w2 b T.bc).1 (S.symm h1))
    exact S.irrefl w ((w2 w w1).1 ((h2 w wb).1 (hx w wa wb w1)))
  rw [← e]; exact h2

/-- the partner of `x` on the line of `b` and `c` -/
theorem exists_partner {a b c x : X} (T : S.Tri a b c) (hx : S.Span3 a b c x) (xa : S.orth x a) :
    ∃ v, S.Tri a x v ∧ ∀ t, S.orth t a → ((S.orth t b ∧ S.orth t c) ↔ (S.orth t x ∧ S.orth t v)) := by
  by_cases xb : x = b
  · subst xb; exact ⟨c, T, fun t _ => Iff.rfl⟩
  obtain ⟨v, v1, v2⟩ := S.ex (Ne.symm xb)
  refine ⟨v, ⟨S.symm xa, (v2 a (S.symm xa)).1 T.ab, S.symm v1⟩, fun t ta => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have tx := hx t ta h.1 h.2
    exact ⟨tx, (v2 t tx).1 h.1⟩
  · have tb := (v2 t h.1).2 h.2
    exact ⟨tb, (in_line T hx xa xb t tb).1 h.1⟩

/-- **Every element of the plane belongs to three mutually orthogonal ones that span it.** -/
theorem exists_frame {a b c x : X} (T : S.Tri a b c) (hx : S.Span3 a b c x) :
    ∃ u v, S.Tri x u v ∧ ∀ t, (S.orth t a ∧ S.orth t b ∧ S.orth t c) ↔
      (S.orth t x ∧ S.orth t u ∧ S.orth t v) := by
  by_cases xa : x = a
  · subst xa; exact ⟨b, c, T, fun t => Iff.rfl⟩
  obtain ⟨x', h1, h2⟩ := S.ex xa
  have hx' : S.Span3 a b c x' := fun t ta tb tc => (h2 t ta).1 (hx t ta tb tc)
  obtain ⟨v, V, e⟩ := exists_partner T hx' h1
  have vx : S.orth v x := (h2 v (S.symm V.ac)).2 (S.symm V.bc)
  obtain ⟨u, u1, u2⟩ := S.ex (Ne.symm xa)
  refine ⟨u, v, ⟨S.symm u1, S.symm vx, S.symm ((u2 v vx).1 (S.symm V.ac))⟩, fun t => ⟨fun h => ?_,
    fun h => ?_⟩⟩
  · have tx := hx t h.1 h.2.1 h.2.2
    exact ⟨tx, (u2 t tx).1 h.1, ((e t h.1).1 h.2).2⟩
  · have ta := (u2 t h.1).2 h.2.1
    exact ⟨ta, (e t ta).2 ⟨(h2 t ta).1 h.1, h.2.2⟩⟩

theorem span_iff {a b c x u v : X} (h : ∀ t, (S.orth t a ∧ S.orth t b ∧ S.orth t c) ↔
    (S.orth t x ∧ S.orth t u ∧ S.orth t v)) (y : X) : S.Span3 a b c y ↔ S.Span3 x u v y :=
  ⟨fun k t h1 h2 h3 => (fun k' => k t k'.1 k'.2.1 k'.2.2) ((h t).2 ⟨h1, h2, h3⟩),
    fun k t h1 h2 h3 => (fun k' => k t k'.1 k'.2.1 k'.2.2) ((h t).1 ⟨h1, h2, h3⟩)⟩

/-- **The pole of a line in a plane** -/
theorem exists_pole {a b c x y : X} (T : S.Tri a b c) (hx : S.Span3 a b c x) (hy : S.Span3 a b c y)
    (xy : x ≠ y) : ∃ z, S.Span3 a b c z ∧ S.orth z x ∧ S.orth z y ∧
      ∀ z', S.Span3 a b c z' → S.orth z' x → S.orth z' y → z' = z := by
  obtain ⟨u, v, U, e⟩ := exists_frame T hx
  obtain ⟨y', y1, y2⟩ := S.ex (Ne.symm xy)
  have hy' : S.Span3 x u v y' := fun t h1 h2 h3 => (y2 t h1).1 ((span_iff e y).1 hy t h1 h2 h3)
  obtain ⟨z, Z, ez⟩ := exists_partner U hy' y1
  refine ⟨z, fun t ta tb tc => ?_, S.symm Z.ac, (y2 z (S.symm Z.ac)).2 (S.symm Z.bc), fun z' h h1 h2 => ?_⟩
  · have := (e t).1 ⟨ta, tb, tc⟩
    exact ((ez t this.1).1 this.2).2
  · by_contra ne
    obtain ⟨w, w1, w2⟩ := S.ex ne
    have wx : S.orth w x := S.symm ((w2 x Z.ac).1 (S.symm h1))
    have wy : S.orth w y' := S.symm ((w2 y' Z.bc).1 (S.symm ((y2 z' h1).1 h2)))
    have := (e w).2 ⟨wx, (ez w wx).2 ⟨wy, w1⟩⟩
    exact S.irrefl w ((w2 w w1).1 (h w this.1 this.2.1 this.2.2))

/-- **A third point on the line of two orthogonal elements** -/
theorem third_on {a b r : X} (ab : S.orth a b) (ra : ¬ S.orth r a) (rb : ¬ S.orth r b) :
    ∃ f, ¬ S.orth f a ∧ ¬ S.orth f b ∧ (∀ t, S.orth t b → (S.orth t f ↔ S.orth t a)) ∧
      ∀ t, S.orth t a → (S.orth t f ↔ S.orth t b) := by
  have r_a : r ≠ a := fun e => rb (e ▸ ab)
  have r_b : r ≠ b := fun e => ra (e ▸ S.symm ab)
  obtain ⟨r1, h1, h2⟩ := S.ex r_a
  by_cases e : r1 = b
  · -- `r` itself
    subst e
    refine ⟨r, ra, rb, ?_, h2⟩
    obtain ⟨r2, k1, k2⟩ := S.ex r_b
    have : r2 = a := by
      by_contra ne
      obtain ⟨w, w1, w2⟩ := S.ex ne
      have wb : S.orth w r1 := S.symm ((w2 r1 h1).1 (S.symm k1))
      exact S.irrefl w ((w2 w w1).1 ((k2 w wb).1 ((h2 w w1).2 wb)))
    rw [← this]; exact k2
  · obtain ⟨r2, k1, k2⟩ := S.ex e
    have ar2 : S.orth a r2 := (k2 a ab).1 (S.symm h1)
    have T : S.Tri r2 b a := ⟨k1, S.symm ar2, S.symm ab⟩
    have hr : S.Span3 r2 b a r := fun t t1 t2 t3 => (h2 t t3).2 ((k2 t t2).2 t1)
    have ne : r ≠ r2 := fun e => ra (e ▸ S.symm ar2)
    obtain ⟨f, f1, f2⟩ := S.ex ne
    have fa : ¬ S.orth f a := fun k => ra (S.symm ((f2 a ar2).2 (S.symm k)))
    have fb : ¬ S.orth f b := fun k => rb (S.symm ((f2 b (S.symm k1)).2 (S.symm k)))
    have hf : S.Span3 r2 b a f := fun t t1 t2 t3 => (f2 t t1).1 (hr t t1 t2 t3)
    exact ⟨f, fa, fb, in_line T hf f1 fun e => fa (e ▸ S.symm ab),
      in_line T.swap hf.swap f1 fun e => fb (e ▸ ab)⟩

variable (S) in
/-- **Two elements have a common element that is orthogonal to neither.** -/
theorem near (p q : X) : ∃ r, ¬ S.orth r p ∧ ¬ S.orth r q := by
  induction S.conn p q with
  | refl => exact ⟨p, S.irrefl p, S.irrefl p⟩
  | @tail s t _ st ih =>
    obtain ⟨r, rp, rs⟩ := ih
    by_cases rt : S.orth r t
    · obtain ⟨f, f1, f2, f3, -⟩ := third_on rt (fun k => rs (S.symm k)) st
      by_cases fp : S.orth f p
      · by_cases tp : S.orth t p
        · exact absurd (S.symm ((f3 p (S.symm tp)).1 (S.symm fp))) rp
        · exact ⟨t, tp, S.irrefl t⟩
      · exact ⟨f, fp, f2⟩
    · exact ⟨r, rp, rt⟩

/-- a point of the plane that is orthogonal to none of the three -/
theorem exists_fourth {a b c : X} (T : S.Tri a b c) : ∃ w, S.Span3 a b c w ∧ ¬ S.orth w a ∧
    ¬ S.orth w b ∧ ¬ S.orth w c := by
  obtain ⟨r, r1, r2⟩ := S.near a b
  obtain ⟨f, f1, f2, f3, f4⟩ := third_on T.ab r1 r2
  have cf : S.orth c f := (f3 c (S.symm T.bc)).2 (S.symm T.ac)
  obtain ⟨r', r1', r2'⟩ := S.near f c
  obtain ⟨w, w1, w2, w3, w4⟩ := third_on (S.symm cf) r1' r2'
  refine ⟨w, fun t ta tb tc => (w3 t tc).2 ((f3 t tb).2 ta), fun k => ?_, fun k => ?_, w2⟩
  · exact f1 (S.symm ((w3 a T.ac).1 (S.symm k)))
  · exact f2 (S.symm ((w3 b T.bc).1 (S.symm k)))

/-! ### The planes -/

/-- the points of the plane of three mutually orthogonal elements -/
def Pl (S : OSpace X) (a b c : X) : Type _ := {x : X // S.Span3 a b c x}

open Classical in
/-- **Three mutually orthogonal elements span an orthocomplemented projective plane.** -/
def plane {a b c : X} (T : S.Tri a b c) : PointPlane (S.Pl a b c) :=
  have pole : ∀ x y : S.Pl a b c, ∃ z : S.Pl a b c, x ≠ y → S.orth z.1 x.1 ∧ S.orth z.1 y.1 ∧
      ∀ z' : S.Pl a b c, S.orth z'.1 x.1 → S.orth z'.1 y.1 → z' = z := fun x y => by
    by_cases xy : x = y
    · exact ⟨x, fun k => absurd xy k⟩
    · obtain ⟨z, h1, h2, h3, h4⟩ := exists_pole T x.2 y.2 fun e => xy (Subtype.ext e)
      exact ⟨⟨z, h1⟩, fun _ => ⟨h2, h3, fun z' k1 k2 => Subtype.ext (h4 z'.1 z'.2 k1 k2)⟩⟩
  { orth := fun x y => S.orth x.1 y.1
    symm := fun h => S.symm h
    irrefl := fun x => S.irrefl x.1
    pole := fun x y => (pole x y).choose
    left := fun {x y} xy => ((pole x y).choose_spec xy).1
    right := fun {x y} xy => ((pole x y).choose_spec xy).2.1
    unique := fun {x y z} xy h1 h2 => ((pole x y).choose_spec xy).2.2 z h1 h2
    quad := by
      obtain ⟨w, hw, wa, wb, wc⟩ := exists_fourth T
      let A : S.Pl a b c := ⟨a, fun _ h _ _ => h⟩
      let B : S.Pl a b c := ⟨b, fun _ _ h _ => h⟩
      let C : S.Pl a b c := ⟨c, fun _ _ _ h => h⟩
      have AB : A ≠ B := fun e => ne_of_orth T.ab (congrArg Subtype.val e)
      have AC : A ≠ C := fun e => ne_of_orth T.ac (congrArg Subtype.val e)
      have BC : B ≠ C := fun e => ne_of_orth T.bc (congrArg Subtype.val e)
      have pAB : (pole A B).choose = C :=
        (((pole A B).choose_spec AB).2.2 C (S.symm T.ac) (S.symm T.bc)).symm
      have pAC : (pole A C).choose = B :=
        (((pole A C).choose_spec AC).2.2 B (S.symm T.ab) T.bc).symm
      have pBC : (pole B C).choose = A :=
        (((pole B C).choose_spec BC).2.2 A T.ab T.ac).symm
      refine ⟨A, B, C, ⟨w, hw⟩, AB, AC, BC, ?_, ?_, ?_, ?_⟩
      · rw [pAB]; exact S.irrefl c
      · rw [pAB]; exact wc
      · rw [pAC]; exact wb
      · rw [pBC]; exact wa }

theorem plane_orth {a b c : X} (T : S.Tri a b c) (x y : S.Pl a b c) :
    (plane T).orth x y ↔ S.orth x.1 y.1 := Iff.rfl

/-- **Two elements lie in a common plane**, as soon as one of them lies in one. -/
theorem exists_plane {a b c x : X} (T : S.Tri a b c) (hx : S.Span3 a b c x) (y : X) :
    ∃ u v, S.Tri x u v ∧ S.Span3 x u v y ∧ (y ≠ x → S.Span2 x u y) := by
  obtain ⟨u, v, U, -⟩ := exists_frame T hx
  by_cases yx : y = x
  · subst yx; exact ⟨u, v, U, fun _ h _ _ => h, fun k => absurd rfl k⟩
  obtain ⟨y', h1, h2⟩ := S.ex yx
  have key : ∃ w, S.Tri x y' w := by
    by_cases e : u = y'
    · subst e; exact ⟨v, U⟩
    · obtain ⟨w, w1, w2⟩ := S.ex e
      exact ⟨w, S.symm h1, (w2 x (S.symm h1)).1 U.ab, S.symm w1⟩
  obtain ⟨w, W⟩ := key
  exact ⟨y', w, W, fun t t1 t2 _ => (h2 t t1).2 t2, fun _ t t1 t2 => (h2 t t1).2 t2⟩

end OSpace

end ChainLaw
