import Geometry.Proofs.Planes.FactorHigh
import Geometry.Proofs.Planes.OctModel

/-!
# The factors of the logic of a test space

A table in which the probabilities of finitely many outcomes that exclude one another add up to one is the set
of the points of a two-element lattice, of an `MO_κ`, of a classical plane, or of the lattice of subspaces of a
Hermitian space of finite dimension at least four.  In all four cases the numbers are a transition
probability.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

variable {F : Type u} [Lattice F] [BoundedOrder F]

/-- **the kinds of factors** in `Geometry.test_spaces` -/
def Ortho.IsFactor (O : Ortho F) : Prop := O.IsTwo ∨ O.IsMO ∨ (O.IsPlane ∧ O.Classical) ∨ O.IsHermitian

/-- what all of them have in common -/
structure Ortho.Regular (O : Ortho F) : Prop where
  feet : O.Feet
  atomistic : ∀ P Q : F, (∀ x : Point F, x.1 ≤ P → x.1 ≤ Q) → P ≤ Q
  wf : WellFoundedGT F

/-! ### Two elements -/

namespace Ortho.IsTwo

variable {O : Ortho F} (h : O.IsTwo)

include h

theorem pt (x : Point F) : x.1 = ⊤ := (h.2 x.1).resolve_left x.2.1

theorem top_atom : IsAtom (⊤ : F) := ⟨h.1.symm, fun b hb => (h.2 b).resolve_right hb.ne⟩

theorem regular : O.Regular where
  feet :=
    { mod := fun P Q hQ => by
        rcases h.2 P with rfl | rfl
        · rw [bot_sup_eq, O.perp_bot, inf_top_eq]
        · rw [O.perp_top] at hQ ⊢; rw [inf_bot_eq, le_bot_iff.1 hQ]
      atom := fun x P hx => by
        rcases h.2 P with rfl | rfl
        · rw [O.perp_bot] at hx; exact absurd le_top hx
        · have : O.foot x.1 ⊤ = ⊤ := by unfold Ortho.foot; rw [h.pt x, top_sup_eq, inf_top_eq]
          rw [this]; exact h.top_atom }
  atomistic P Q k := by
    rcases h.2 P with rfl | rfl
    · exact bot_le
    · exact k ⟨⊤, h.top_atom⟩ le_rfl
  wf := by
    have : Finite F := Finite.of_surjective (fun b : Bool => if b then (⊤ : F) else ⊥) fun P => by
      rcases h.2 P with rfl | rfl
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    exact Finite.to_wellFoundedGT

open _root_.Classical in
/-- the only probability -/
theorem trans : O.IsTransition fun _ P => if P = ⊤ then 1 else 0 where
  nonneg _ P := by split_ifs <;> norm_num
  le_one _ P := by split_ifs <;> norm_num
  one_iff x P := by
    rcases h.2 P with rfl | rfl
    · rw [if_neg h.1]; exact iff_of_false zero_ne_one fun k => x.2.1 (le_bot_iff.1 k)
    · rw [if_pos rfl]; exact iff_of_true rfl le_top
  zero_iff x P := by
    rcases h.2 P with rfl | rfl
    · rw [if_neg h.1, O.perp_bot]; exact iff_of_true rfl le_top
    · rw [if_pos rfl, O.perp_top]; exact iff_of_false one_ne_zero fun k => x.2.1 (le_bot_iff.1 k)
  add x P := by
    rcases h.2 P with rfl | rfl
    · rw [if_neg h.1, O.perp_bot, if_pos rfl]; norm_num
    · rw [if_pos rfl, O.perp_top, if_neg h.1]; norm_num
  chain x P Q hQ hx y hy := by
    beta_reduce
    rcases h.2 P with rfl | rfl
    · rw [O.perp_bot] at hx; exact absurd le_top hx
    · rw [if_pos rfl, one_mul]

end Ortho.IsTwo

/-! ### Height two -/

namespace Ortho.IsMO

variable {O : Ortho F} (h : O.IsMO)

include h

theorem bot_ne_top : (⊥ : F) ≠ ⊤ := by
  obtain ⟨x, -, hx, -⟩ := h.pairs
  exact fun e => hx.1 (le_bot_iff.1 (le_top.trans e.symm.le))

theorem not_top {x : F} (hx : IsAtom x) : x ≠ ⊤ := fun e => by
  have := h.atom x hx
  rw [e, O.perp_top] at this; exact this.1 rfl

theorem lt_atom {x y : F} (hx : IsAtom x) (hy : IsAtom y) (k : x ≤ y) : x = y := (hy.le_iff.1 k).resolve_left hx.1

theorem inf_atom {x y : F} (hx : IsAtom x) (hy : IsAtom y) (k : x ≠ y) : x ⊓ y = ⊥ := by
  rcases hx.le_iff.1 (inf_le_left (a := x) (b := y)) with j | j
  · exact j
  · exact absurd (h.lt_atom hx hy (inf_eq_left.1 j)) k

theorem regular : O.Regular where
  feet :=
    { mod := fun P Q hQ => by
        rcases h.rank P with rfl | hP | rfl
        · rw [bot_sup_eq, O.perp_bot, inf_top_eq]
        · rcases h.rank Q with rfl | hQ' | rfl
          · rw [sup_bot_eq, O.disj]
          · have e := h.lt_atom hQ' (h.atom P hP) hQ
            have ne : P ≠ Q := fun k => by
              have := O.disj P
              rw [← e, ← k, inf_idem] at this; exact hP.1 this
            rw [h.join P Q hP hQ' ne, top_inf_eq, ← e]
          · exact absurd (top_le_iff.1 hQ) (h.not_top (h.atom P hP))
        · rw [O.perp_top] at hQ ⊢; rw [inf_bot_eq, le_bot_iff.1 hQ]
      atom := fun x P hx => by
        rcases h.rank P with rfl | hP | rfl
        · rw [O.perp_bot] at hx; exact absurd le_top hx
        · have ne : x.1 ≠ O.perp P := fun e => hx e.le
          have : O.foot x.1 P = P := by unfold Ortho.foot; rw [h.join _ _ x.2 (h.atom P hP) ne, top_inf_eq]
          rw [this]; exact hP
        · have : O.foot x.1 ⊤ = x.1 := by unfold Ortho.foot; rw [O.perp_top, sup_bot_eq, inf_top_eq]
          rw [this]; exact x.2 }
  atomistic P Q k := by
    rcases h.rank P with rfl | hP | rfl
    · exact bot_le
    · exact k ⟨P, hP⟩ le_rfl
    · obtain ⟨x, y, hx, hy, ne, -⟩ := h.pairs
      rw [← h.join x y hx hy ne.symm]
      exact sup_le (k ⟨x, hx⟩ le_top) (k ⟨y, hy⟩ le_top)
  wf := by
    -- a chain has at most three elements
    refine ⟨wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ => ?_⟩⟩
    have h0 : f 0 < f 1 := hf 0
    have h1 : f 1 < f 2 := hf 1
    have h2 : f 2 < f 3 := hf 2
    rcases h.rank (f 2) with k | k | k
    · exact absurd (k ▸ h1) not_lt_bot
    · have := k.2 _ h1
      exact absurd (this ▸ h0) not_lt_bot
    · exact absurd (k ▸ h2) not_top_lt

open _root_.Classical in
/-- numbers on the atoms, extended to the lattice -/
def ext (_ : O.IsMO) (g : Point F → Point F → ℝ) (x : Point F) (P : F) : ℝ :=
  if h : IsAtom P then g x ⟨P, h⟩ else if P = ⊥ then 0 else 1

omit h in
theorem ext_atom (h : O.IsMO) (g : Point F → Point F → ℝ) (x y : Point F) : h.ext g x y.1 = g x y := dif_pos y.2
omit h in
theorem ext_bot (h : O.IsMO) (g : Point F → Point F → ℝ) (x : Point F) : h.ext g x ⊥ = 0 := by
  unfold ext; rw [dif_neg fun k => k.1 rfl, if_pos rfl]
omit h in
theorem ext_top (h : O.IsMO) (g : Point F → Point F → ℝ) (x : Point F) : h.ext g x ⊤ = 1 := by
  unfold ext; rw [dif_neg fun k => h.not_top k rfl, if_neg h.bot_ne_top.symm]

omit h in
/-- **any numbers with `g x y = 1` only for `y = x` and `g x y + g x y^⊥ = 1` are a transition probability** -/
theorem trans (h : O.IsMO) {g : Point F → Point F → ℝ} (g0 : ∀ x y, 0 ≤ g x y) (g1 : ∀ x y, g x y = 1 ↔ x = y)
    (g2 : ∀ x y : Point F, g x y + g x ⟨O.perp y.1, h.atom y.1 y.2⟩ = 1) : O.IsTransition (h.ext g) := by
  have add : ∀ x P, h.ext g x P + h.ext g x (O.perp P) = 1 := by
    intro x P
    rcases h.rank P with rfl | hP | rfl
    · rw [O.perp_bot, h.ext_bot, h.ext_top]; norm_num
    · rw [h.ext_atom g x ⟨P, hP⟩, h.ext_atom g x ⟨O.perp P, h.atom P hP⟩]; exact g2 x ⟨P, hP⟩
    · rw [O.perp_top, h.ext_bot, h.ext_top]; norm_num
  have non : ∀ x P, 0 ≤ h.ext g x P := by
    intro x P
    rcases h.rank P with rfl | hP | rfl
    · rw [h.ext_bot]
    · rw [h.ext_atom g x ⟨P, hP⟩]; exact g0 _ _
    · rw [h.ext_top]; exact zero_le_one
  have one : ∀ x P, h.ext g x P = 1 ↔ x.1 ≤ P := by
    intro x P
    rcases h.rank P with rfl | hP | rfl
    · rw [h.ext_bot]; exact iff_of_false zero_ne_one fun k => x.2.1 (le_bot_iff.1 k)
    · rw [h.ext_atom g x ⟨P, hP⟩, g1]
      exact ⟨fun k => by rw [k], fun k => Subtype.ext (h.lt_atom x.2 hP k)⟩
    · rw [h.ext_top]; exact iff_of_true rfl le_top
  refine ⟨non, fun x P => by linarith [add x P, non x (O.perp P)], one, fun x P => ?_, add, ?_⟩
  · rw [← one]
    have := add x P
    constructor <;> intro k <;> linarith
  · intro x P Q hQ hx y hy
    rcases h.rank P with rfl | hP | rfl
    · rw [O.perp_bot] at hx; exact absurd le_top hx
    · rcases h.rank Q with rfl | hQ' | rfl
      · rw [h.ext_bot, h.ext_bot, mul_zero]
      · have e := h.lt_atom hQ' hP hQ
        have ne : x.1 ≠ O.perp P := fun e => hx e.le
        have yP : y.1 = P := by rw [hy]; unfold Ortho.foot; rw [h.join _ _ x.2 (h.atom P hP) ne, top_inf_eq]
        rw [e, (one y P).2 (by rw [yP]), mul_one]
      · exact absurd (top_le_iff.1 hQ) (h.not_top hP)
    · have yx : y = x := Subtype.ext (by rw [hy]; unfold Ortho.foot; rw [O.perp_top, sup_bot_eq, inf_top_eq])
      rw [h.ext_top, one_mul, yx]

end Ortho.IsMO

/-! ### Planes and Hermitian spaces -/

theorem Ortho.IsPlane.regular {O : Ortho F} (h : O.IsPlane) : O.Regular where
  feet := h.feet
  atomistic := h.atomistic
  wf := by
    refine ⟨wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ => ?_⟩⟩
    have h0 : f 0 < f 1 := hf 0
    have h1 : f 1 < f 2 := hf 1
    have h2 : f 2 < f 3 := hf 2
    have h3 : f 3 < f 4 := hf 3
    rcases h.rank (f 2) with k | k | k | k
    · exact absurd (k ▸ h1) not_lt_bot
    · have := k.2 _ h1
      exact absurd (this ▸ h0) not_lt_bot
    · have := k.2 _ h2
      exact absurd (this ▸ h3) not_top_lt
    · exact absurd (k ▸ h2) not_top_lt

section transport

variable {F' : Type*} [Lattice F'] [BoundedOrder F'] {O : Ortho F} {O' : Ortho F'}

theorem Ortho.Regular.of_iso (e : F ≃o F') (he : ∀ P, e (O.perp P) = O'.perp (e P)) (h : O'.Regular) : O.Regular where
  feet :=
    { mod := fun P Q hQ => e.injective (by
        rw [map_inf, map_sup, he]; exact h.feet.mod _ _ (by rw [← he]; exact e.monotone hQ))
      atom := fun x P hx => by
        rw [← e.isAtom_iff]
        have : e (O.foot x.1 P) = O'.foot (e x.1) (e P) := by unfold Ortho.foot; rw [map_inf, map_sup, he]
        rw [this]
        exact h.feet.atom ⟨e x.1, (e.isAtom_iff _).2 x.2⟩ (e P) fun k => hx (e.le_iff_le.1 (by rw [he]; exact k)) }
  atomistic P Q k := by
    rw [← e.le_iff_le]
    refine h.atomistic _ _ fun y hy => ?_
    have := k ⟨e.symm y.1, (e.symm.isAtom_iff _).2 y.2⟩ (by rw [← e.le_iff_le]; show e (e.symm y.1) ≤ _; rw [e.apply_symm_apply]; exact hy)
    have := e.monotone this
    rwa [e.apply_symm_apply] at this
  wf := by
    have := h.wf
    exact e.toOrderEmbedding.wellFoundedGT

/-- a transition probability is carried by an isomorphism -/
theorem Ortho.IsTransition.of_iso (e : F ≃o F') (he : ∀ P, e (O.perp P) = O'.perp (e P)) {p : Point F' → F' → ℝ} (hp : O'.IsTransition p) :
    O.IsTransition fun x P => p ⟨e x.1, (e.isAtom_iff _).2 x.2⟩ (e P) where
  nonneg x P := hp.nonneg _ _
  le_one x P := hp.le_one _ _
  one_iff x P := (hp.one_iff _ _).trans e.le_iff_le
  zero_iff x P := (hp.zero_iff _ _).trans (by rw [← he]; exact e.le_iff_le)
  add x P := by rw [he]; exact hp.add _ _
  chain x P Q hQ hx y hy := by
    refine hp.chain _ _ _ (e.monotone hQ) (fun k => hx (e.le_iff_le.1 (by rw [he]; exact k))) _ ?_
    show e y.1 = _
    rw [hy]; unfold Ortho.foot; rw [map_inf, map_sup, he]

end transport

/-- **every factor is regular and carries a transition probability** -/
theorem Ortho.IsFactor.regular {O : Ortho F} (h : O.IsFactor) : O.Regular ∧ ∃ p, O.IsTransition p := by
  classical
  rcases h with h | h | ⟨h, c⟩ | ⟨D, V, _, _, _, _, _, H, -, ⟨p, hp⟩, e, he⟩
  · exact ⟨h.regular, _, h.trans⟩
  · refine ⟨h.regular, _, h.trans (g := fun x y => if x = y then 1 else if x.1 = O.perp y.1 then 0 else 1 / 2) ?_ ?_ ?_⟩
    · intro x y; split_ifs <;> norm_num
    · intro x y
      split_ifs with h1 h2
      · exact iff_of_true rfl h1
      · exact iff_of_false (by norm_num) h1
      · exact iff_of_false (by norm_num) h1
    · intro x y
      have yy : y.1 ≠ O.perp y.1 := fun e => y.2.1 (by have := O.disj y.1; rwa [← e, inf_idem] at this)
      by_cases h1 : x = y
      · have h2 : ¬ x = ⟨O.perp y.1, h.atom y.1 y.2⟩ := fun e => yy (by rw [← h1]; exact (congrArg Subtype.val e).trans (by rw [h1]))
        have h3 : x.1 = O.perp (O.perp y.1) := by rw [O.invol, h1]
        rw [if_pos h1, if_neg h2, if_pos h3]; norm_num
      · by_cases h2 : x.1 = O.perp y.1
        · have h3 : x = ⟨O.perp y.1, h.atom y.1 y.2⟩ := Subtype.ext h2
          rw [if_neg h1, if_pos h2, if_pos h3]; norm_num
        · have h3 : ¬ x = ⟨O.perp y.1, h.atom y.1 y.2⟩ := fun e => h2 (congrArg Subtype.val e)
          have h4 : ¬ x.1 = O.perp (O.perp y.1) := by rw [O.invol]; exact fun e => h1 (Subtype.ext e)
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; norm_num
  · exact ⟨h.regular, c.exists_transition h⟩
  · have : WellFoundedGT (Submodule Dᵐᵒᵖ V) := inferInstance
    exact ⟨Ortho.Regular.of_iso e he ⟨H.feet, Herm.atomistic, this⟩, _, hp.of_iso e he⟩

end ChainLaw
