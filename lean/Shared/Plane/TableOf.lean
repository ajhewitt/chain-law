import Shared.Plane.Emb
import Shared.Table.Table

/-!
# The table of a transition probability

A transition probability on an orthocomplemented projective plane, restricted to the points, is a table
with single exclusion in the sense of `Shared/Table/Table.lean`.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

namespace PointPlane

variable {X : Type*} (G : PointPlane X)

/-- three points on a line -/
def Col (x y z : X) : Prop := ∃ t, G.orth t x ∧ G.orth t y ∧ G.orth t z

theorem exists_orth (x : X) : ∃ t, G.orth t x := by
  obtain ⟨a, b, -, -, ab, -⟩ := G.quad
  by_cases h : x = a
  · exact ⟨_, h ▸ G.left ab⟩
  · exact ⟨_, G.left h⟩

theorem col_self (x y : X) : G.Col x x y := by
  by_cases h : x = y
  · obtain ⟨t, ht⟩ := G.exists_orth x
    exact ⟨t, ht, ht, h ▸ ht⟩
  · exact ⟨_, G.left h, G.left h, G.right h⟩

variable {G} in
theorem Col.swap {x y z : X} (h : G.Col x y z) : G.Col y x z := by
  obtain ⟨t, h1, h2, h3⟩ := h; exact ⟨t, h2, h1, h3⟩

variable {G} in
theorem Col.rot {x y z : X} (h : G.Col x y z) : G.Col y z x := by
  obtain ⟨t, h1, h2, h3⟩ := h; exact ⟨t, h2, h3, h1⟩

theorem quad' : ∃ a b c d, ¬ G.Col a b c ∧ ¬ G.Col a b d ∧ ¬ G.Col a c d ∧ ¬ G.Col b c d := by
  obtain ⟨a, b, c, d, ab, ac, bc, h1, h2, h3, h4⟩ := G.quad
  have key : ∀ {x y z}, x ≠ y → ¬ G.orth z (G.pole x y) → ¬ G.Col x y z := by
    rintro x y z xy h ⟨t, t1, t2, t3⟩
    exact h (G.symm (G.unique xy t1 t2 ▸ t3))
  exact ⟨a, b, c, d, key ab h1, key ab h2, key ac h3, key bc h4⟩

/-- Every line has three points. -/
theorem three_on (c : X) : ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.orth x c ∧ G.orth y c ∧ G.orth z c := by
  -- the lines from a point off the line to three others
  have key : ∀ {o u v w}, ¬ G.orth o c → ¬ G.Col o u v → ¬ G.Col o u w → ¬ G.Col o v w →
      ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ G.orth x c ∧ G.orth y c ∧ G.orth z c := by
    intro o u v w oc h1 h2 h3
    have ne : ∀ {u v}, ¬ G.Col o u v → o ≠ u := fun h e => h (e ▸ G.col_self _ _)
    have pc : ∀ {u}, o ≠ u → G.pole o u ≠ c := fun ou e => oc (G.symm (e ▸ G.left ou))
    have dis : ∀ {u v}, o ≠ u → o ≠ v → ¬ G.Col o u v →
        G.pole (G.pole o u) c ≠ G.pole (G.pole o v) c := by
      intro u v ou ov nc e
      set x := G.pole (G.pole o u) c with hx
      have x1 : G.orth x (G.pole o u) := G.left (pc ou)
      have x2 : G.orth x (G.pole o v) := e ▸ G.left (pc ov)
      have xo : x ≠ o := fun e => oc (e ▸ G.right (pc ou))
      have e1 := G.unique xo (G.symm x1) (G.left ou)
      have e2 := G.unique xo (G.symm x2) (G.left ov)
      exact nc ⟨G.pole o u, G.left ou, G.right ou, by rw [e1, ← e2]; exact G.right ov⟩
    have ou := ne h1
    have ov : o ≠ v := fun e => h1 (by subst e; exact (G.col_self _ u).rot)
    have ow : o ≠ w := fun e => h2 (by subst e; exact (G.col_self _ u).rot)
    exact ⟨_, _, _, dis ou ov h1, dis ou ow h2, dis ov ow h3, G.right (pc ou), G.right (pc ov),
      G.right (pc ow)⟩
  obtain ⟨a, b, c', d, h1, h2, h3, h4⟩ := G.quad'
  by_cases ha : G.orth a c
  · by_cases hb : G.orth b c
    · by_cases hc : G.orth c' c
      · exact absurd ⟨c, G.symm ha, G.symm hb, G.symm hc⟩ h1
      · -- from `c'`
        refine key hc (u := a) (v := b) (w := d) ?_ ?_ ?_
        · exact fun h => h1 h.rot
        · exact fun h => h3 h.swap
        · exact fun h => h4 h.swap
    · refine key hb (u := a) (v := c') (w := d) ?_ ?_ ?_
      · exact fun h => h1 h.swap
      · exact fun h => h2 h.swap
      · exact h4
  · exact key ha h1 h2 h3

theorem third (c a b : X) : ∃ x, G.orth x c ∧ x ≠ a ∧ x ≠ b := by
  obtain ⟨x, y, z, xy, xz, yz, hx, hy, hz⟩ := G.three_on c
  by_cases h1 : x = a
  · by_cases h2 : y = b
    · exact ⟨z, hz, fun e => xz (h1.trans e.symm), fun e => yz (h2.trans e.symm)⟩
    · exact ⟨y, hy, fun e => xy (h1.trans e.symm), h2⟩
  · by_cases h2 : x = b
    · by_cases h3 : y = a
      · exact ⟨z, hz, fun e => yz (h3.trans e.symm), fun e => xz (h2.trans e.symm)⟩
      · exact ⟨y, hy, h3, fun e => xy (h2.trans e.symm)⟩
    · exact ⟨x, hx, h1, h2⟩

/-- Any two points are joined by two steps between points that are not orthogonal. -/
theorem connect (x y : X) : ∃ w, ¬ G.orth x w ∧ ¬ G.orth w y := by
  by_cases h : G.orth x y
  · have xy := G.ne_of_orth h
    have px : G.pole x y ≠ x := G.ne_of_orth (G.left xy)
    have py : G.pole x y ≠ y := G.ne_of_orth (G.right xy)
    obtain ⟨w, hw, wx, wy⟩ := G.third (G.pole x y) x y
    refine ⟨w, fun k => wy ?_, fun k => wx ?_⟩
    · -- both `w` and `y` are orthogonal to `x` and to the pole
      exact (G.unique px hw (G.symm k)).trans (G.unique px (G.symm (G.right xy)) (G.symm h)).symm
    · exact (G.unique py hw k).trans (G.unique py (G.symm (G.left xy)) h).symm
  · exact ⟨y, h, G.irrefl y⟩

theorem triple : ∃ a b c, G.orth a b ∧ G.orth a c ∧ G.orth b c := by
  obtain ⟨a, -⟩ := G.quad
  obtain ⟨b, hb⟩ := G.exists_orth a
  have ab := G.ne_of_orth hb
  exact ⟨b, a, G.pole b a, hb, G.symm (G.left ab), G.symm (G.right ab)⟩

end PointPlane

namespace Ortho

variable {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} {p : Point L → L → ℝ}

theorem foot_self {x : Point L} {P : L} (h : x.1 ≤ P) (hf : IsAtom (O.foot x.1 P)) :
    O.foot x.1 P = x.1 := by
  have : x.1 ≤ O.foot x.1 P := le_inf le_sup_left h
  exact (((hf.le_iff).1 this).resolve_left x.2.1).symm

open Classical in
/-- **The table of a transition probability**, when the Sasaki projections on the elements `b^⊥` are
    points and any two points are joined by steps between points that are not orthogonal -/
def tableOf (hp : O.IsTransition p)
    (foot : ∀ x b : Point L, x ≠ b → IsAtom (O.foot x.1 (O.perp b.1))) (own : Point L)
    (conn : ∀ x : Point L, Relation.ReflTransGen (fun x y => ¬ x.1 ≤ O.perp y.1) own x) :
    Table (Point L) :=
  have np : ∀ {x b : Point L}, x ≠ b → ¬ x.1 ≤ O.perp (O.perp b.1) := fun h k => by
    rw [O.invol] at k; exact h (point_le k)
  have lvb : ∀ {x b : Point L} (h : x ≠ b), O.foot x.1 (O.perp b.1) ≤ O.perp b.1 := fun _ => inf_le_right
  { p := fun x y => p x y.1
    nonneg := fun x y => hp.nonneg x y.1
    le_one := fun x y => hp.le_one x y.1
    self := fun x => (hp.one_iff x x.1).2 le_rfl
    eq_of_one := fun h => point_le ((hp.one_iff _ _).1 h)
    symm0 := fun h => (hp.zero_iff _ _).2 (O.perp_le.1 ((hp.zero_iff _ _).1 h))
    lv := fun b x => if h : x = b then b else ⟨_, foot x b h⟩
    lv_self := fun b => dif_pos rfl
    lv_perp := fun {b x} h => by
      rw [dif_neg h]; exact (hp.zero_iff _ _).2 (lvb h)
    p_lv := fun {b x} h => by
      rw [dif_neg h]
      have c := hp.chain x (O.perp b.1) _ (lvb h) (np h) ⟨_, foot x b h⟩ rfl
      have := hp.add x b.1
      rw [c, (hp.one_iff ⟨_, foot x b h⟩ _).2 le_rfl, mul_one]; linarith
    single := fun {b x y} h k => by
      rw [dif_neg h]
      have c := hp.chain x (O.perp b.1) y.1 ((hp.zero_iff _ _).1 k) (np h) ⟨_, foot x b h⟩ rfl
      have := hp.add x b.1
      rw [c]; congr 1; linarith
    own := own
    reach := fun x => by
      induction conn x with
      | refl => exact .refl
      | tail _ h ih => exact ih.tail fun k => h ((hp.zero_iff _ _).1 k) }

theorem tableOf_p (hp : O.IsTransition p) (foot) (own) (conn) (x y : Point L) :
    (tableOf hp foot own conn).p x y = p x y.1 := rfl

namespace IsPlane

variable (h : O.IsPlane)

include h

/-- the Sasaki projection on a line is a point -/
theorem foot_atom (x b : Point L) (xb : x ≠ b) : IsAtom (O.foot x.1 (O.perp b.1)) := by
  unfold Ortho.foot
  rw [O.invol]
  refine h.meet _ _ (h.join _ _ x.2 b.2 fun e => xb (Subtype.ext e)) (O.perp_atom b.2) fun e => ?_
  exact O.point_ne (x := b) (by rw [← e]; exact le_sup_right)

theorem exists_table (hp : O.IsTransition p) :
    ∃ T : Table (Point L), (∀ x y, T.p x y = p x y.1) := by
  obtain ⟨a, b, c, hab, -⟩ := h.points.triple
  refine ⟨tableOf hp h.foot_atom a fun x => ?_, fun x y => rfl⟩
  obtain ⟨w, h1, h2⟩ := h.points.connect a x
  exact (Relation.ReflTransGen.single h1).tail h2

/-- the value at a line -/
theorem line_eq (hp : O.IsTransition p) (x y : Point L) : p x (O.perp y.1) = 1 - p x y.1 := by
  have := hp.add x y.1; linarith

end IsPlane

end Ortho

end ChainLaw
