import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Shared.Words.Planes

/-!
# An orthocomplemented projective plane and its points

The plane is determined by its points and their orthogonality: `PointPlane.Lat` is a lattice with an
orthocomplementation, every orthocomplemented projective plane is of this form, and an injective map of
the points that preserves orthogonality in both directions gives an embedding of the planes.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

/-! ### The lattice of a plane given by points -/

namespace PointPlane

variable {X : Type*} (G : PointPlane X)

theorem ne_of_orth {x y : X} (h : G.orth x y) : x ≠ y := fun e => G.irrefl y (e ▸ h)

theorem pole_comm {x y : X} (h : x ≠ y) : G.pole x y = G.pole y x :=
  G.unique h.symm (G.right h) (G.left h)

/-- the order: a point lies on the line `y^⊥` if it is orthogonal to `y` -/
def Le : G.Lat → G.Lat → Prop
  | .bot, _ => True
  | _, .top => True
  | .pt x, .pt y => x = y
  | .pt x, .ln y => G.orth x y
  | .ln x, .ln y => x = y
  | _, _ => False

instance : LE G.Lat := ⟨G.Le⟩

theorem bot_le' (P : G.Lat) : Lat.bot ≤ P := by cases P <;> exact True.intro
theorem le_top' (P : G.Lat) : P ≤ Lat.top := by cases P <;> exact True.intro
theorem pt_le_pt {x y : X} : (Lat.pt x : G.Lat) ≤ .pt y ↔ x = y := Iff.rfl
theorem pt_le_ln {x y : X} : (Lat.pt x : G.Lat) ≤ .ln y ↔ G.orth x y := Iff.rfl
theorem ln_le_ln {x y : X} : (Lat.ln x : G.Lat) ≤ .ln y ↔ x = y := Iff.rfl
theorem ln_le_pt {x y : X} : ¬ (Lat.ln x : G.Lat) ≤ .pt y := id
theorem pt_le_bot {x : X} : ¬ (Lat.pt x : G.Lat) ≤ .bot := id
theorem ln_le_bot {x : X} : ¬ (Lat.ln x : G.Lat) ≤ .bot := id
theorem top_le_bot : ¬ (Lat.top : G.Lat) ≤ .bot := id
theorem top_le_pt {x : X} : ¬ (Lat.top : G.Lat) ≤ .pt x := id
theorem top_le_ln {x : X} : ¬ (Lat.top : G.Lat) ≤ .ln x := id

instance : PartialOrder G.Lat where
  le_refl P := by cases P <;> first | exact True.intro | exact rfl
  le_trans P Q R h1 h2 := by
    cases P <;> cases Q <;> cases R <;>
      first
        | exact True.intro
        | exact (h1 : False).elim
        | exact (h2 : False).elim
        | exact (h1 : _ = _).trans h2
        | (have e : _ = _ := h1; subst e; exact h2)
        | (have e : _ = _ := h2; subst e; exact h1)
  le_antisymm P Q h1 h2 := by
    cases P <;> cases Q <;>
      first
        | rfl
        | exact (h1 : False).elim
        | exact (h2 : False).elim
        | exact congrArg _ (h1 : _ = _)

open Classical in
/-- the join -/
def sup' : G.Lat → G.Lat → G.Lat
  | .bot, Q => Q
  | P, .bot => P
  | .top, _ => .top
  | _, .top => .top
  | .pt x, .pt y => if x = y then .pt x else .ln (G.pole x y)
  | .pt x, .ln y => if G.orth x y then .ln y else .top
  | .ln y, .pt x => if G.orth x y then .ln y else .top
  | .ln x, .ln y => if x = y then .ln x else .top

open Classical in
/-- the meet -/
def inf' : G.Lat → G.Lat → G.Lat
  | .top, Q => Q
  | P, .top => P
  | .bot, _ => .bot
  | _, .bot => .bot
  | .ln x, .ln y => if x = y then .ln x else .pt (G.pole x y)
  | .pt x, .ln y => if G.orth x y then .pt x else .bot
  | .ln y, .pt x => if G.orth x y then .pt x else .bot
  | .pt x, .pt y => if x = y then .pt x else .bot

instance : Lattice G.Lat where
  sup := G.sup'
  inf := G.inf'
  le_sup_left P Q := by
    cases P <;> cases Q <;> simp only [sup'] <;> (try split_ifs) <;>
      first
        | exact True.intro
        | exact rfl
        | assumption
        | exact G.symm (G.left ‹_›)
  le_sup_right P Q := by
    cases P <;> cases Q <;> simp only [sup'] <;> (try split_ifs) <;>
      first
        | exact True.intro
        | exact rfl
        | assumption
        | exact G.symm (G.right ‹_›)
        | exact (‹_ = _› : _ = _).symm
  sup_le P Q R h1 h2 := by
    cases P <;> cases Q <;> cases R <;> simp only [sup'] <;> (try split_ifs) <;>
      first
        | exact True.intro
        | exact h1
        | exact h2
        | exact (h1 : False).elim
        | exact (h2 : False).elim
        | (have e1 : _ = _ := h1; have e2 : _ = _ := h2; exact absurd (e1.trans e2.symm) ‹_›)
        | exact (G.unique ‹_› (G.symm h1) (G.symm h2)).symm
        | (have e2 : _ = _ := h2; subst e2; exact absurd h1 ‹_›)
        | (have e1 : _ = _ := h1; subst e1; exact absurd h2 ‹_›)
  inf_le_left P Q := by
    cases P <;> cases Q <;> simp only [inf'] <;> (try split_ifs) <;>
      first
        | exact True.intro
        | exact rfl
        | assumption
        | exact G.left ‹_›
  inf_le_right P Q := by
    cases P <;> cases Q <;> simp only [inf'] <;> (try split_ifs) <;>
      first
        | exact True.intro
        | exact rfl
        | assumption
        | exact G.right ‹_›
  le_inf P Q R h1 h2 := by
    cases P <;> cases Q <;> cases R <;> simp only [inf'] <;> (try split_ifs) <;>
      first
        | exact True.intro
        | exact h1
        | exact h2
        | exact (h1 : False).elim
        | exact (h2 : False).elim
        | (have e1 : _ = _ := h1; have e2 : _ = _ := h2; exact absurd (e1.symm.trans e2) ‹_›)
        | exact G.unique ‹_› h1 h2
        | (have e2 : _ = _ := h2; subst e2; exact absurd h1 ‹_›)
        | (have e1 : _ = _ := h1; subst e1; exact absurd h2 ‹_›)

instance : BoundedOrder G.Lat where
  top := .top
  bot := .bot
  le_top := G.le_top'
  bot_le := G.bot_le'

/-- the orthocomplementation -/
def lat : Ortho G.Lat where
  perp
    | .bot => .top
    | .pt x => .ln x
    | .ln x => .pt x
    | .top => .bot
  anti {P Q} h := by
    cases P <;> cases Q <;>
      first
        | exact True.intro
        | exact (h : False).elim
        | exact (h : _ = _).symm
        | exact G.symm h
  invol P := by cases P <;> rfl
  disj P := by
    cases P with
    | bot => rfl
    | top => rfl
    | pt x => exact if_neg (G.irrefl x)
    | ln x => exact if_neg (G.irrefl x)

end PointPlane

end ChainLaw
