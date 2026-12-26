import Geometry.Premises

/-!
# Lattices of height two

For a set `X` with a map `σ` without fixed points and `σ(σ(x)) = x`, the lattice with `0`, `1` and the elements
of `X` as atoms, any two of them with the join `1` and the meet `0`, and `x^⊥ = σ(x)`.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

/-! ### The lattice of height two over a set with partners -/

/-- the elements of `MO` over a set of atoms -/
inductive MOLat (X : Type u) (σ : X → X) : Type u
  | bot
  | pt (x : X)
  | top

namespace MOLat

variable {X : Type u} {σ : X → X}

/-- the order -/
def Le : MOLat X σ → MOLat X σ → Prop
  | bot, _ => True
  | pt _, bot => False
  | pt x, pt y => x = y
  | pt _, top => True
  | top, bot => False
  | top, pt _ => False
  | top, top => True

instance : PartialOrder (MOLat X σ) where
  le := Le
  le_refl P := by cases P <;> first | exact True.intro | exact rfl
  le_trans P Q R h1 h2 := by
    cases P <;> cases Q <;> cases R <;>
      first | exact True.intro | exact (h1 : False).elim | exact (h2 : False).elim | exact Eq.trans h1 h2
  le_antisymm P Q h1 h2 := by
    cases P <;> cases Q <;>
      first | rfl | exact (h1 : False).elim | exact (h2 : False).elim | exact congrArg pt h1

theorem pt_le {x y : X} : (pt x : MOLat X σ) ≤ pt y ↔ x = y := Iff.rfl
theorem bot_le' (P : MOLat X σ) : bot ≤ P := by cases P <;> exact True.intro
theorem le_top' (P : MOLat X σ) : P ≤ top := by cases P <;> exact True.intro

open Classical in
/-- the join -/
def sup' : MOLat X σ → MOLat X σ → MOLat X σ
  | bot, P => P
  | pt x, bot => pt x
  | pt x, pt y => if x = y then pt x else top
  | pt _, top => top
  | top, _ => top

open Classical in
/-- the meet -/
def inf' : MOLat X σ → MOLat X σ → MOLat X σ
  | bot, _ => bot
  | pt _, bot => bot
  | pt x, pt y => if x = y then pt x else bot
  | pt x, top => pt x
  | top, P => P

theorem sup_pt {x y : X} (h : x ≠ y) : sup' (pt x : MOLat X σ) (pt y) = top := if_neg h
theorem sup_self' (x : X) : sup' (pt x : MOLat X σ) (pt x) = pt x := if_pos rfl
theorem inf_pt {x y : X} (h : x ≠ y) : inf' (pt x : MOLat X σ) (pt y) = bot := if_neg h
theorem inf_self' (x : X) : inf' (pt x : MOLat X σ) (pt x) = pt x := if_pos rfl

instance : Lattice (MOLat X σ) where
  sup := sup'
  inf := inf'
  le_sup_left P Q := by
    cases P with
    | bot => exact bot_le' _
    | pt x => cases Q with
      | bot => exact le_rfl
      | pt y =>
        by_cases h : x = y
        · subst h; rw [sup_self']
        · rw [sup_pt h]; exact le_top' _
      | top => exact le_top' _
    | top => exact le_rfl
  le_sup_right P Q := by
    cases P with
    | bot => exact le_rfl
    | pt x => cases Q with
      | bot => exact bot_le' _
      | pt y =>
        by_cases h : x = y
        · subst h; rw [sup_self']
        · rw [sup_pt h]; exact le_top' _
      | top => exact le_rfl
    | top => exact le_top' _
  sup_le P Q R h1 h2 := by
    cases P with
    | bot => exact h2
    | pt x => cases Q with
      | bot => exact h1
      | pt y =>
        by_cases h : x = y
        · subst h; rw [sup_self']; exact h1
        · rw [sup_pt h]
          cases R with
          | bot => exact (h1 : False).elim
          | pt z => exact absurd (Eq.trans h1 (Eq.symm h2)) h
          | top => exact le_rfl
      | top => exact h2
    | top => exact h1
  inf_le_left P Q := by
    cases P with
    | bot => exact le_rfl
    | pt x => cases Q with
      | bot => exact bot_le' _
      | pt y =>
        by_cases h : x = y
        · subst h; rw [inf_self']
        · rw [inf_pt h]; exact bot_le' _
      | top => exact le_rfl
    | top => exact le_top' _
  inf_le_right P Q := by
    cases P with
    | bot => exact bot_le' _
    | pt x => cases Q with
      | bot => exact le_rfl
      | pt y =>
        by_cases h : x = y
        · subst h; rw [inf_self']
        · rw [inf_pt h]; exact bot_le' _
      | top => exact le_top' _
    | top => exact le_rfl
  le_inf P Q R h1 h2 := by
    cases Q with
    | bot => exact h1
    | pt x => cases R with
      | bot => exact h2
      | pt y =>
        by_cases h : x = y
        · subst h; rw [inf_self']; exact h1
        · rw [inf_pt h]
          cases P with
          | bot => exact le_rfl
          | pt z => exact absurd (Eq.trans (Eq.symm h1) h2) h
          | top => exact (h1 : False).elim
      | top => exact h1
    | top => exact h2

instance : BoundedOrder (MOLat X σ) where
  top := top
  bot := bot
  le_top := le_top'
  bot_le := bot_le'

theorem isAtom_pt (x : X) : IsAtom (pt x : MOLat X σ) := by
  refine ⟨fun k => (k.le : False), fun Q hQ => ?_⟩
  cases Q with
  | bot => rfl
  | pt y => exact absurd (congrArg pt (pt_le.1 hQ.le)) hQ.ne
  | top => exact (hQ.le : False).elim

theorem isAtom_iff [Nonempty X] {P : MOLat X σ} : IsAtom P ↔ ∃ x, P = pt x := by
  constructor
  · intro h
    cases P with
    | bot => exact absurd rfl h.1
    | pt x => exact ⟨x, rfl⟩
    | top =>
      obtain ⟨x⟩ := ‹Nonempty X›
      have lt : (pt x : MOLat X σ) < top := ⟨le_top' _, id⟩
      exact ((h.2 _ lt).le : False).elim
  · rintro ⟨x, rfl⟩; exact isAtom_pt x

/-- the orthocomplementation for a fixed-point-free involution -/
def ortho (σ : X → X) (inv : ∀ x, σ (σ x) = x) (ne : ∀ x, x ≠ σ x) : Ortho (MOLat X σ) where
  perp
    | bot => top
    | pt x => pt (σ x)
    | top => bot
  anti {P Q} h := by
    cases P <;> cases Q <;>
      first | exact True.intro | exact (h : False).elim | exact congrArg σ (Eq.symm h)
  invol P := by
    cases P with
    | bot => rfl
    | pt x => exact congrArg pt (inv x)
    | top => rfl
  disj P := by
    cases P with
    | bot => rfl
    | pt x => exact inf_pt (ne x)
    | top => rfl

theorem ortho_perp_pt (σ : X → X) (inv : ∀ x, σ (σ x) = x) (ne : ∀ x, x ≠ σ x) (x : X) : (ortho σ inv ne).perp (pt x) = pt (σ x) := rfl

theorem sup_eq_top {x y : X} (h : x ≠ y) : (pt x : MOLat X σ) ⊔ pt y = ⊤ := sup_pt h
theorem inf_eq_bot {x y : X} (h : x ≠ y) : (pt x : MOLat X σ) ⊓ pt y = ⊥ := inf_pt h

theorem modular (inv : ∀ x, σ (σ x) = x) (ne : ∀ x, x ≠ σ x) : (ortho σ inv ne).Modular := by
  intro P Q hQ
  cases P with
  | bot =>
    show (⊥ ⊔ Q) ⊓ ⊤ = Q
    rw [bot_sup_eq, inf_top_eq]
  | pt x =>
    cases Q with
    | bot =>
      show (pt x ⊔ ⊥) ⊓ pt (σ x) = (⊥ : MOLat X σ)
      rw [sup_bot_eq]; exact inf_eq_bot (ne x)
    | pt y =>
      have hy : y = σ x := hQ
      show (pt x ⊔ pt y) ⊓ pt (σ x) = (pt y : MOLat X σ)
      rw [hy, sup_eq_top (ne x), top_inf_eq]
    | top => exact (hQ : False).elim
  | top =>
    have : Q = ⊥ := le_bot_iff.1 hQ
    show (⊤ ⊔ Q) ⊓ ⊥ = Q
    rw [this, inf_bot_eq]

/-- the atoms are the points -/
def ptEquiv (σ : X → X) [Nonempty X] : X ≃ Point (MOLat X σ) :=
  Equiv.ofBijective (fun x => ⟨pt x, isAtom_pt x⟩) ⟨fun x y h => pt.inj (congrArg Subtype.val h), fun P => by
    obtain ⟨x, hx⟩ := isAtom_iff.1 P.2; exact ⟨x, Subtype.ext hx.symm⟩⟩

section

variable [Nonempty X] {σ : X → X} (inv : ∀ x, σ (σ x) = x) (ne : ∀ x, x ≠ σ x)

theorem atomistic : (ortho σ inv ne).IsAtomistic := by
  intro P Q h
  cases P with
  | bot => exact bot_le' _
  | pt x => exact h ⟨pt x, isAtom_pt x⟩ le_rfl
  | top =>
    obtain ⟨x⟩ := ‹Nonempty X›
    have h1 := h ⟨pt x, isAtom_pt x⟩ (le_top' _)
    have h2 := h ⟨pt (σ x), isAtom_pt _⟩ (le_top' _)
    have := sup_le h1 h2
    rwa [sup_eq_top (ne x)] at this

/-- **it is irreducible if there is a second pair of atoms** -/
theorem irred (two : ∀ x, ∃ y, y ≠ x ∧ y ≠ σ x) : (ortho σ inv ne).IsIrred := by
  refine ⟨fun k => ?_, fun c h => ?_⟩
  · exact (k.symm.le : False).elim
  · cases c with
    | bot => exact .inl rfl
    | top => exact .inr rfl
    | pt x =>
      obtain ⟨y, h1, h2⟩ := two x
      have := h (pt y)
      have e : (pt y ⊓ pt x) ⊔ (pt y ⊓ pt (σ x)) = (pt y : MOLat X σ) := this
      rw [inf_eq_bot h1, inf_eq_bot h2, sup_bot_eq] at e
      exact absurd e.symm (isAtom_pt y).1

omit [Nonempty X] in
/-- the only element that covers an atom is `1` -/
theorem covers_iff (x : X) (T : MOLat X σ) : pt x ⋖ T ↔ T = ⊤ := by
  constructor
  · intro h
    cases T with
    | bot => exact (h.1.le : False).elim
    | pt y => exact absurd (congrArg pt (pt_le.1 h.1.le)) h.1.ne
    | top => rfl
  · rintro rfl
    refine ⟨⟨le_top' _, id⟩, fun Q h1 h2 => ?_⟩
    cases Q with
    | bot => exact (h1.le : False).elim
    | pt y => exact absurd (congrArg pt (pt_le.1 h1.le)) h1.ne
    | top => exact lt_irrefl _ h2

/-- numbers for pairs of points, extended to the lattice -/
def ext (g : X → X → ℝ) (x : Point (MOLat X σ)) : MOLat X σ → ℝ
  | bot => 0
  | pt y => g ((ptEquiv σ).symm x) y
  | top => 1

theorem ext_pt (g : X → X → ℝ) (x y : X) : ext g (ptEquiv σ x) (pt y) = g x y := by
  show g ((ptEquiv σ).symm (ptEquiv σ x)) y = _; rw [Equiv.symm_apply_apply]

/-- **any numbers with `g x y = 1` only for `y = x` and `g x y + g x y^⊥ = 1` are a transition probability** -/
theorem isTransition {g : X → X → ℝ} (g0 : ∀ x y, 0 ≤ g x y) (g1 : ∀ x y, g x y = 1 ↔ x = y) (g2 : ∀ x y, g x y + g x (σ y) = 1) :
    (ortho σ inv ne).IsTransition (ext g) := by
  have add : ∀ x P, ext g x P + ext g x ((ortho σ inv ne).perp P) = 1 := by
    intro x P
    cases P with
    | bot => exact zero_add _
    | pt y => exact g2 _ _
    | top => exact add_zero _
  have non : ∀ x P, 0 ≤ ext (σ := σ) g x P := by
    intro x P
    cases P with
    | bot => exact le_rfl
    | pt y => exact g0 _ _
    | top => exact zero_le_one
  have one : ∀ x P, ext (σ := σ) g x P = 1 ↔ x.1 ≤ P := by
    intro x P
    obtain ⟨x, rfl⟩ := (ptEquiv σ).surjective x
    cases P with
    | bot => exact iff_of_false zero_ne_one id
    | pt y => rw [ext_pt, g1]; exact Iff.rfl
    | top => exact iff_of_true rfl (le_top' _)
  refine ⟨non, fun x P => ?_, one, fun x P => ?_, add, ?_⟩
  · have := add x P; have := non x ((ortho σ inv ne).perp P); linarith
  · rw [← one]
    have := add x P
    constructor <;> intro k <;> linarith
  · intro x P Q hQ hx y hy
    obtain ⟨x, rfl⟩ := (ptEquiv σ).surjective x
    cases P with
    | bot => exact absurd (le_top' _) hx
    | pt b =>
      -- the foot is the point itself
      have xb : x ≠ σ b := fun e => hx e
      have yb : y.1 = pt b := by
        rw [hy]
        show (pt x ⊔ pt (σ b)) ⊓ pt b = (pt b : MOLat X σ)
        rw [sup_eq_top xb, top_inf_eq]
      cases Q with
      | bot => exact (mul_zero _).symm
      | pt c =>
        have hc : c = b := hQ
        rw [hc, (one y (pt b)).2 yb.le, mul_one]
      | top => exact (hQ : False).elim
    | top =>
      have : y = ptEquiv σ x := Subtype.ext (by
        rw [hy]
        show (pt x ⊔ ⊥) ⊓ ⊤ = (pt x : MOLat X σ)
        rw [sup_bot_eq, inf_top_eq])
      rw [this]; exact (one_mul _).symm

end

end MOLat

end ChainLaw
