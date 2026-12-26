import Rankings.Premises

/-!
# Working with sequences

Putting sequences together, reading them backwards, and inserting implied states.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Excl

variable {X : Type*} {E : Excl X}

namespace Seq

theorem app_nil {x y : X} (P : E.Seq x y) : P.app (nil y) = P := by
  induction P with
  | nil => rfl
  | cons x ne h P ih => show cons x ne h _ = _; rw [ih]

theorem nil_app {x y : X} (P : E.Seq x y) : (nil x).app P = P := rfl

theorem app_assoc {x y z w : X} (P : E.Seq x y) (Q : E.Seq y z) (R : E.Seq z w) :
    (P.app Q).app R = P.app (Q.app R) := by
  induction P with
  | nil => rfl
  | cons x ne h P ih => show cons x ne h _ = cons x ne h _; rw [ih]

theorem step_self {x : X} (h : ¬ E.perp x x) : step h = nil x := by
  unfold step; rw [dif_pos rfl]

theorem step_ne {x y : X} (h : ¬ E.perp x y) (ne : x ≠ y) : step h = cons x ne h (nil y) := by
  unfold step; rw [dif_neg ne]

theorem cons_eq {x y z : X} (ne : x ≠ y) (h : ¬ E.perp x y) (S : E.Seq y z) :
    cons x ne h S = (step h).app S := by rw [step_ne h ne]; rfl

/-- induction with steps -/
theorem ind {P : ∀ {x y : X}, E.Seq x y → Prop} (h0 : ∀ x, P (nil x))
    (h1 : ∀ {x y z : X} (h : ¬ E.perp x y) (S : E.Seq y z), x ≠ y → P S → P ((step h).app S)) :
    ∀ {x y : X} (U : E.Seq x y), P U := by
  intro x y U
  induction U with
  | nil x => exact h0 x
  | cons x ne h S ih => rw [cons_eq]; exact h1 h S ne ih

/-! ### Values -/

section val

variable {M : Type*} [Monoid M] (c : X → X → M)

theorem val_nil (x : X) : (nil x : E.Seq x x).val c = 1 := rfl

theorem val_app {x y z : X} (P : E.Seq x y) (S : E.Seq y z) : (P.app S).val c = S.val c * P.val c := by
  induction P with
  | nil => exact (mul_one _).symm
  | cons x ne h P ih => show (P.app S).val c * _ = _; rw [ih, mul_assoc]; rfl

theorem val_step {x y : X} (h : ¬ E.perp x y) (self : ∀ x, c x x = 1) : (step h).val c = c x y := by
  by_cases e : x = y
  · subst e; rw [step_self, val_nil, self]
  · rw [step_ne h e]; exact one_mul _

/-- a value that is multiplicative along implied states does not change -/
theorem Eqv.val {x y : X} {U V : E.Seq x y} (h : Eqv U V) (self : ∀ x, c x x = 1)
    (imp : ∀ {x z y : X}, ¬ E.perp x y → ¬ E.perp x z → ¬ E.perp z y → E.Implied x z y →
      c z y * c x z = c x y) : U.val c = V.val c := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | ins P S xy xz zy i =>
    simp only [val_app, val_step c _ self, ← imp xy xz zy i, mul_assoc]

end val

/-! ### The equivalence -/

theorem Eqv.of_eq {x y : X} {U V : E.Seq x y} (h : U = V) : Eqv U V := h ▸ Eqv.refl U

theorem Eqv.left {x y z : X} (P : E.Seq x y) {U V : E.Seq y z} (h : Eqv U V) :
    Eqv (P.app U) (P.app V) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | ins Q S xy xz zy i =>
    have := Eqv.ins (P.app Q) S xy xz zy i
    rwa [app_assoc, app_assoc] at this

theorem Eqv.right {x y z : X} {U V : E.Seq x y} (h : Eqv U V) (S : E.Seq y z) :
    Eqv (U.app S) (V.app S) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | ins P Q xy xz zy i =>
    simp only [app_assoc]; exact .ins P _ xy xz zy i

theorem Eqv.app {x y z : X} {U V : E.Seq x y} {U' V' : E.Seq y z} (h : Eqv U V) (h' : Eqv U' V') :
    Eqv (U.app U') (V.app V') := (h.right U').trans (h'.left V)

/-- one implied state -/
theorem Eqv.one {x y z : X} (xy : ¬ E.perp x y) (xz : ¬ E.perp x z) (zy : ¬ E.perp z y)
    (i : E.Implied x z y) : Eqv (step xy) ((step xz).app (step zy)) := by
  have := Eqv.ins (nil x) (nil y) xy xz zy i
  rwa [app_nil, app_nil] at this

/-! ### Backwards -/

theorem rev_app {x y z : X} (P : E.Seq x y) (S : E.Seq y z) : (P.app S).rev = S.rev.app P.rev := by
  induction P with
  | nil => exact (app_nil _).symm
  | cons x ne h P ih =>
    show (P.app S).rev.app _ = S.rev.app (P.rev.app _)
    rw [ih, app_assoc]

theorem rev_step {x y : X} (h : ¬ E.perp x y) : (step h).rev = step fun k => h (E.symm k) := by
  by_cases e : x = y
  · subst e
    have h1 : (nil x : E.Seq x x).rev = nil x := rfl
    rw [step_self h, h1]
  · rw [step_ne h e, step_ne _ (Ne.symm e)]; rfl

theorem rev_rev {x y : X} (P : E.Seq x y) : P.rev.rev = P := by
  induction P with
  | nil => rfl
  | cons x ne h P ih =>
    show (P.rev.app _).rev = _
    rw [rev_app, ih]; rfl

/-- if implied states are implied in the other direction too, sequences can be read backwards -/
theorem Eqv.rev {x y : X} {U V : E.Seq x y} (h : Eqv U V)
    (sym : ∀ {x z y : X}, ¬ E.perp x y → ¬ E.perp x z → ¬ E.perp z y → E.Implied x z y → E.Implied y z x) :
    Eqv U.rev V.rev := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | ins P S xy xz zy i =>
    simp only [rev_app, rev_step, app_assoc]
    exact .ins S.rev P.rev _ _ _ (sym xy xz zy i)

theorem length_app {x y z : X} (P : E.Seq x y) (S : E.Seq y z) :
    (P.app S).length = P.length + S.length := by
  induction P with
  | nil => exact (Nat.zero_add _).symm
  | cons x ne h P ih => show (P.app S).length + 1 = P.length + 1 + _; rw [ih]; omega

theorem length_step {x y : X} (h : ¬ E.perp x y) (ne : x ≠ y) : (step h).length = 1 := by
  rw [step_ne h ne]; rfl

/-- a sequence without steps -/
theorem eq_nil {x : X} (U : E.Seq x x) (h : U.length = 0) : U = nil x := by
  cases U with
  | nil => rfl
  | cons _ _ _ S => exact absurd h (Nat.succ_ne_zero _)

end Seq

end ChainLaw.Excl
