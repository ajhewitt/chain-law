import Rankings.Proofs.Sequences

/-!
# A group for the returns, and values for the steps

`Rankings.returns_as_numbers`.  An equivalence relation between returns that allows
implied states to be inserted and common parts to be cancelled comes from a homomorphism to a group, by
Ore's theorem, and the value of a return is the product of values of its steps.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw.Excl

variable {X : Type u} {E : Excl X} {a : X}

/-- **The conditions (i) and (ii) of `Rankings.returns_as_numbers`** for an equivalence relation between the
    returns at `a` -/
structure Rel (E : Excl X) (a : X) (r : E.Seq a a → E.Seq a a → Prop) : Prop where
  refl : ∀ U, r U U
  symm : ∀ {U V}, r U V → r V U
  trans : ∀ {U V W}, r U V → r V W → r U W
  ins : ∀ {x y z : X} (P : E.Seq a x) (S : E.Seq y a) (xy : ¬ E.perp x y) (xz : ¬ E.perp x z)
    (zy : ¬ E.perp z y), E.Implied x z y →
      r (P.app ((Seq.step xy).app S)) (P.app ((Seq.step xz).app ((Seq.step zy).app S)))
  right : ∀ U V W : E.Seq a a, r U V ↔ r (U.app W) (V.app W)
  left : ∀ U V W : E.Seq a a, r U V ↔ r (W.app U) (W.app V)

variable {r : E.Seq a a → E.Seq a a → Prop} (h : E.Rel a r)

namespace Rel

include h

/-- related sequences are related in every context -/
theorem eqv {x y : X} {U V : E.Seq x y} (k : Seq.Eqv U V) :
    ∀ (P : E.Seq a x) (S : E.Seq y a), r (P.app (U.app S)) (P.app (V.app S)) := by
  induction k with
  | refl U => exact fun _ _ => h.refl _
  | symm _ ih => exact fun P S => h.symm (ih P S)
  | trans _ _ ih ih' => exact fun P S => h.trans (ih P S) (ih' P S)
  | ins Q R xy xz zy i =>
    intro P S
    have := h.ins (P.app Q) (R.app S) xy xz zy i
    simpa only [Seq.app_assoc] using this

theorem of_eqv {U V : E.Seq a a} (k : Seq.Eqv U V) : r U V := by
  have := h.eqv k (.nil a) (.nil a)
  rwa [Seq.app_nil, Seq.app_nil] at this

theorem app {U V U' V' : E.Seq a a} (k : r U V) (k' : r U' V') : r (U.app U') (V.app V') :=
  h.trans ((h.right _ _ _).1 k) ((h.left _ _ _).1 k')

omit h in
/-- the equivalence relation -/
def setoid (h : E.Rel a r) : Setoid (E.Seq a a) := ⟨r, h.refl, h.symm, h.trans⟩

omit h in
/-- **the classes of returns** -/
def Cls (h : E.Rel a r) : Type _ := Quotient h.setoid

omit h in
/-- the class of a return -/
def cls (h : E.Rel a r) (U : E.Seq a a) : h.Cls := Quotient.mk h.setoid U

omit h in
theorem cls_eq (h : E.Rel a r) {U V : E.Seq a a} : h.cls U = h.cls V ↔ r U V :=
  ⟨fun k => Quotient.exact (s := h.setoid) k, fun k => Quotient.sound (s := h.setoid) k⟩

omit h in
/-- `[U] [V] = [V U]` -/
instance (h : E.Rel a r) : Monoid h.Cls where
  mul := Quotient.map₂ (sa := h.setoid) (sb := h.setoid) (sc := h.setoid) (fun U V => V.app U)
    fun _ _ k _ _ k' => h.app k' k
  one := h.cls (.nil a)
  mul_assoc := by
    rintro ⟨U⟩ ⟨V⟩ ⟨W⟩
    exact congrArg h.cls (Seq.app_assoc W V U).symm
  one_mul := by rintro ⟨U⟩; exact congrArg h.cls (Seq.app_nil U)
  mul_one := by rintro ⟨U⟩; rfl

omit h in
theorem cls_app (h : E.Rel a r) (U V : E.Seq a a) : h.cls (U.app V) = h.cls V * h.cls U := rfl

variable (ore : ∀ U V : E.Seq a a, ∃ A B : E.Seq a a, Seq.Eqv (U.app A) (V.app B))

omit h in
include ore in
theorem exists_ore (h : E.Rel a r) (x y : h.Cls) : ∃ A B : h.Cls, A * x = B * y := by
  obtain ⟨U⟩ := x
  obtain ⟨V⟩ := y
  obtain ⟨A, B, k⟩ := ore U V
  exact ⟨h.cls A, h.cls B, h.cls_eq.2 (h.of_eqv k)⟩

omit h in
/-- **Ore's condition** -/
@[instance_reducible]
def oreSet (h : E.Rel a r) : OreLocalization.OreSet (⊤ : Submonoid h.Cls) where
  ore_right_cancel := by
    rintro ⟨U⟩ ⟨V⟩ ⟨⟨W⟩, _⟩ k
    refine ⟨1, congrArg _ ?_⟩
    exact h.cls_eq.2 ((h.left U V W).2 (h.cls_eq.1 k))
  oreNum x y := (h.exists_ore ore x y).choose_spec.choose
  oreDenom x y := ⟨(h.exists_ore ore x y).choose, trivial⟩
  ore_eq x y := (h.exists_ore ore x y).choose_spec.choose_spec

omit h in
include ore in
/-- **Ore's theorem for the returns**: a homomorphism to a group that separates the classes -/
theorem exists_group (h : E.Rel a r) : ∃ (Γ : Type u) (_ : Group Γ) (φ : E.Seq a a → Γ),
    (∀ U V, φ (U.app V) = φ V * φ U) ∧ ∀ U V, φ U = φ V ↔ r U V := by
  let := h.oreSet ore
  refine ⟨(OreLocalization (⊤ : Submonoid h.Cls) h.Cls)ˣ, inferInstance,
    fun U => OreLocalization.numeratorUnit (⟨h.cls U, trivial⟩ : (⊤ : Submonoid h.Cls)), ?_, ?_⟩
  · intro U V
    apply Units.ext
    exact (OreLocalization.numeratorHom (S := (⊤ : Submonoid h.Cls))).map_mul (h.cls V) (h.cls U)
  · intro U V
    constructor
    · intro k
      have k := congrArg Units.val k
      obtain ⟨u, v, h1, h2⟩ := OreLocalization.oreDiv_eq_iff.1 k
      have h2 : (u : h.Cls) = v := by
        have := h2
        rwa [Submonoid.coe_one, mul_one, mul_one] at this
      have h1 : (u : h.Cls) * h.cls V = v * h.cls U := h1
      rw [← h2] at h1
      obtain ⟨⟨W⟩, _⟩ := u
      exact h.symm ((h.right V U W).2 (h.cls_eq.1 h1))
    · intro k
      have := h.cls_eq.2 k
      apply Units.ext
      show OreLocalization.oreDiv (h.cls U) 1 = OreLocalization.oreDiv (h.cls V) 1
      rw [this]

end Rel

/-- the value of a return as a product of values of its steps, if two ways to `a` differ by a factor that
    does not depend on the past -/
theorem exists_values' {Γ : Type*} [Group Γ] (φ : E.Seq a a → Γ) (mul : ∀ U V, φ (U.app V) = φ V * φ U)
    (eqv : ∀ {U V : E.Seq a a}, Seq.Eqv U V → φ U = φ V) (conn : ∀ x y, Nonempty (E.Seq x y))
    (fac : ∀ {x : X} (A B : E.Seq x a) (P P' : E.Seq a x),
      φ (P.app A) * (φ (P.app B))⁻¹ = φ (P'.app A) * (φ (P'.app B))⁻¹) :
    ∃ ω : X → X → Γ, (∀ x, ω x x = 1) ∧
      (∀ {x z y : X}, ¬ E.perp x y → ¬ E.perp x z → ¬ E.perp z y → E.Implied x z y →
        ω z y * ω x z = ω x y) ∧ ∀ U : E.Seq a a, φ U = U.val ω := by
  classical
  -- a way to `a` and a way from `a`, for every state
  let G : ∀ x, E.Seq x a := fun x => if e : x = a then e ▸ .nil x else (conn x a).some
  let F : ∀ x, E.Seq a x := fun x => (conn a x).some
  have Ga : G a = .nil a := by show dite _ _ _ = _; rw [dif_pos rfl]
  let ω : X → X → Γ := fun x y =>
    if h : ¬ E.perp x y then φ ((F x).app ((Seq.step h).app (G y))) * (φ ((F x).app (G x)))⁻¹ else 1
  have ωP : ∀ {x y : X} (h : ¬ E.perp x y) (P : E.Seq a x),
      ω x y = φ (P.app ((Seq.step h).app (G y))) * (φ (P.app (G x)))⁻¹ := by
    intro x y h P
    show dite _ _ _ = _
    rw [dif_pos h]
    exact fac _ _ _ _
  have self : ∀ x, ω x x = 1 := by
    intro x
    rw [ωP (E.irrefl x) (F x), Seq.step_self]
    exact mul_inv_cancel _
  -- along a sequence
  have along : ∀ {x y : X} (U : E.Seq x y) (P : E.Seq a x),
      U.val ω = φ (P.app (U.app (G y))) * (φ (P.app (G x)))⁻¹ := by
    intro x y U
    refine Seq.ind (P := fun {x y} (U : E.Seq x y) => ∀ P : E.Seq a x,
      U.val ω = φ (P.app (U.app (G y))) * (φ (P.app (G x)))⁻¹) ?_ ?_ U
    · intro x P; exact (mul_inv_cancel _).symm
    · intro x y z h S _ ih P
      rw [Seq.val_app, Seq.val_step _ _ self, ih (P.app (Seq.step h)), ωP h P]
      simp only [Seq.app_assoc]
      group
  refine ⟨ω, self, fun {x z y} xy xz zy i => ?_, fun U => ?_⟩
  · have h1 := along (Seq.step xy) (F x)
    have h2 := along ((Seq.step xz).app (Seq.step zy)) (F x)
    rw [Seq.val_step _ _ self] at h1
    rw [Seq.val_app, Seq.val_step _ _ self, Seq.val_step _ _ self] at h2
    rw [h1, h2, eqv (((Seq.Eqv.one xy xz zy i).right (G y)).left (F x))]
  · have h1 := along U (.nil a)
    have one : φ (.nil a) = 1 := by
      have := mul (.nil a) (.nil a)
      exact left_eq_mul.1 this
    rw [h1, Ga, Seq.app_nil]
    show φ U = φ U * (φ (.nil a))⁻¹
    rw [one, inv_one, mul_one]

/-- **`Rankings.returns_as_numbers`**: a homomorphism of the returns that does not see implied states is a
    product of values of the steps, and the values obey the chain law along implied states. -/
theorem exists_values {Γ : Type*} [Group Γ] (φ : E.Seq a a → Γ) (mul : ∀ U V, φ (U.app V) = φ V * φ U)
    (eqv : ∀ {U V : E.Seq a a}, Seq.Eqv U V → φ U = φ V) (conn : ∀ x y, Nonempty (E.Seq x y))
    (ore : ∀ {x y z : X} (A : E.Seq x y) (B : E.Seq x z), ∃ (t : X) (A' : E.Seq y t) (B' : E.Seq z t),
      Seq.Eqv (A.app A') (B.app B')) :
    ∃ ω : X → X → Γ, (∀ x, ω x x = 1) ∧
      (∀ {x z y : X}, ¬ E.perp x y → ¬ E.perp x z → ¬ E.perp z y → E.Implied x z y →
        ω z y * ω x z = ω x y) ∧ ∀ U : E.Seq a a, φ U = U.val ω := by
  refine exists_values' φ mul eqv conn fun {x} A B P P' => ?_
  -- continuations to `a`
  obtain ⟨A', B', h⟩ : ∃ (A' : E.Seq a a) (B' : E.Seq a a), Seq.Eqv (A.app A') (B.app B') := by
    obtain ⟨t, A', B', h⟩ := ore A B
    obtain ⟨G⟩ := conn t a
    refine ⟨A'.app G, B'.app G, ?_⟩
    rw [← Seq.app_assoc, ← Seq.app_assoc]; exact h.right _
  have key : ∀ P : E.Seq a x, φ (P.app A) * (φ (P.app B))⁻¹ = (φ A')⁻¹ * φ B' := by
    intro P
    have h1 := eqv (h.left P)
    rw [← Seq.app_assoc, ← Seq.app_assoc, mul, mul] at h1
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, ← h1, inv_mul_cancel_left]
  rw [key, key]

end ChainLaw.Excl
