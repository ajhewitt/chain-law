import Mathlib.Algebra.Field.ZMod
import Geometry.Proofs.Grades.Support
import Geometry.Proofs.Spaces.Diag

/-!
# Dimension two

`Geometry.dimension_two`: in dimension two every map with (T1) obeys the chain law.  So there are transition
probabilities on `𝔽₃²`, and some that are not symmetric.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

section lattice

variable {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L}

theorem Ortho.not_both {x : Point L} {P : L} (h : x.1 ≤ P) (h' : x.1 ≤ O.perp P) : False :=
  x.2.1 (le_bot_iff.1 ((le_inf h h').trans (O.disj P).le))

variable (O)

open Classical in
/-- **`1` for `x ≤ P`, `0` for `x ⊥ P`, and `1/2` otherwise** -/
noncomputable def Ortho.half (x : Point L) (P : L) : ℝ := if x.1 ≤ P then 1 else if x.1 ≤ O.perp P then 0 else 1 / 2

variable {O}

theorem Ortho.half_one {x : Point L} {P : L} (h : x.1 ≤ P) : O.half x P = 1 := by unfold Ortho.half; rw [if_pos h]
theorem Ortho.half_zero {x : Point L} {P : L} (h : x.1 ≤ O.perp P) : O.half x P = 0 := by
  unfold Ortho.half; rw [if_neg fun k => Ortho.not_both k h, if_pos h]
theorem Ortho.half_half {x : Point L} {P : L} (h : ¬ x.1 ≤ P) (h' : ¬ x.1 ≤ O.perp P) : O.half x P = 1 / 2 := by
  unfold Ortho.half; rw [if_neg h, if_neg h']

/-- it has (T1) and (T2) on every orthocomplemented lattice -/
theorem Ortho.half_props : (∀ x P, 0 ≤ O.half x P ∧ O.half x P ≤ 1) ∧ (∀ x P, O.half x P = 1 ↔ x.1 ≤ P) ∧
    (∀ x P, O.half x P = 0 ↔ x.1 ≤ O.perp P) ∧ ∀ x P, O.half x P + O.half x (O.perp P) = 1 := by
  have tri : ∀ x P, (x.1 ≤ P ∧ O.half x P = 1) ∨ (x.1 ≤ O.perp P ∧ O.half x P = 0) ∨
      (¬ x.1 ≤ P ∧ ¬ x.1 ≤ O.perp P ∧ O.half x P = 1 / 2) := by
    intro x P
    by_cases h : x.1 ≤ P
    · exact Or.inl ⟨h, half_one h⟩
    by_cases h' : x.1 ≤ O.perp P
    · exact Or.inr (Or.inl ⟨h', half_zero h'⟩)
    · exact Or.inr (Or.inr ⟨h, h', half_half h h'⟩)
  refine ⟨fun x P => ?_, fun x P => ?_, fun x P => ?_, fun x P => ?_⟩ <;>
    rcases tri x P with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, h', e⟩
  · rw [e]; norm_num
  · rw [e]; norm_num
  · rw [e]; norm_num
  · rw [e]; exact iff_of_true rfl h
  · rw [e]; exact iff_of_false (by norm_num) fun k => not_both k h
  · rw [e]; exact iff_of_false (by norm_num) h
  · rw [e]; exact iff_of_false (by norm_num) fun k => not_both h k
  · rw [e]; exact iff_of_true rfl h
  · rw [e]; exact iff_of_false (by norm_num) h'
  · rw [e, half_zero (by rw [O.invol]; exact h)]; norm_num
  · rw [e, half_one h]; norm_num
  · rw [e, half_half h' (by rw [O.invol]; exact h)]; norm_num

/-- **In rank two, (T1) and (T2) are enough.** -/
theorem Ortho.RankTwo.transition (r : O.RankTwo) {p : Point L → L → ℝ} (b : ∀ x P, 0 ≤ p x P ∧ p x P ≤ 1)
    (one : ∀ x P, p x P = 1 ↔ x.1 ≤ P) (zero : ∀ x P, p x P = 0 ↔ x.1 ≤ O.perp P) (add : ∀ x P, p x P + p x (O.perp P) = 1) :
    O.IsTransition p where
  nonneg x P := (b x P).1
  le_one x P := (b x P).2
  one_iff := one
  zero_iff := zero
  add := add
  chain := (Ortho.rankTwo_grade r (fun x P => (b x P).1) (fun x P => (b x P).2) zero (fun x => (one x _).2 le_rfl)
    fun x => (one x _).2 le_top).chain

variable (O)

open Classical in
/-- the map with `1/3` and `2/3` at one pair -/
noncomputable def Ortho.bent (x₀ y₀ : Point L) (x : Point L) (P : L) : ℝ :=
  if x = x₀ ∧ P = y₀.1 then 1 / 3 else if x = x₀ ∧ P = O.perp y₀.1 then 2 / 3 else O.half x P

variable {O}

/-- **a transition probability on a plane that is not symmetric** -/
theorem Ortho.RankTwo.bent (r : O.RankTwo) {x₀ y₀ : Point L} (h1 : ¬ x₀.1 ≤ y₀.1) (h2 : ¬ x₀.1 ≤ O.perp y₀.1) :
    O.IsTransition (O.bent x₀ y₀) ∧ O.bent x₀ y₀ x₀ y₀.1 = 1 / 3 ∧ O.bent x₀ y₀ y₀ x₀.1 = 1 / 2 := by
  obtain ⟨b, one, zero, add⟩ := O.half_props
  have ne : y₀.1 ≠ O.perp y₀.1 := fun k => y₀.2.1 (le_bot_iff.1 ((le_inf le_rfl k.le).trans (O.disj _).le))
  have ne' : y₀ ≠ x₀ := fun k => h1 (by rw [k])
  have v1 : O.bent x₀ y₀ x₀ y₀.1 = 1 / 3 := by unfold Ortho.bent; rw [if_pos ⟨rfl, rfl⟩]
  have v2 : O.bent x₀ y₀ x₀ (O.perp y₀.1) = 2 / 3 := by
    unfold Ortho.bent; rw [if_neg fun k => ne k.2.symm, if_pos ⟨rfl, rfl⟩]
  have v3 : ∀ x P, ¬ (x = x₀ ∧ P = y₀.1) → ¬ (x = x₀ ∧ P = O.perp y₀.1) → O.bent x₀ y₀ x P = O.half x P := by
    intro x P k k'; unfold Ortho.bent; rw [if_neg k, if_neg k']
  refine ⟨r.transition (fun x P => ?_) (fun x P => ?_) (fun x P => ?_) (fun x P => ?_), v1, ?_⟩
  · by_cases k : x = x₀ ∧ P = y₀.1
    · rw [k.1, k.2, v1]; norm_num
    by_cases k' : x = x₀ ∧ P = O.perp y₀.1
    · rw [k'.1, k'.2, v2]; norm_num
    rw [v3 x P k k']; exact b x P
  · by_cases k : x = x₀ ∧ P = y₀.1
    · rw [k.1, k.2, v1]; exact iff_of_false (by norm_num) h1
    by_cases k' : x = x₀ ∧ P = O.perp y₀.1
    · rw [k'.1, k'.2, v2]; exact iff_of_false (by norm_num) h2
    rw [v3 x P k k']; exact one x P
  · by_cases k : x = x₀ ∧ P = y₀.1
    · rw [k.1, k.2, v1]; exact iff_of_false (by norm_num) h2
    by_cases k' : x = x₀ ∧ P = O.perp y₀.1
    · rw [k'.1, k'.2, v2, O.invol]; exact iff_of_false (by norm_num) h1
    rw [v3 x P k k']; exact zero x P
  · by_cases k : x = x₀ ∧ P = y₀.1
    · rw [k.1, k.2, v1, v2]; norm_num
    by_cases k' : x = x₀ ∧ P = O.perp y₀.1
    · rw [k'.1, k'.2, v2, O.invol, v1]; norm_num
    rw [v3 x P k k', v3 x _ (fun m => k' ⟨m.1, by rw [← O.invol P, m.2]⟩) fun m => k ⟨m.1, by rw [← O.invol P, m.2, O.invol]⟩]
    exact add x P
  · rw [v3 _ _ (fun k => ne' k.1) fun k => ne' k.1]
    refine half_half (fun k => h1 ?_) fun k => h2 ?_
    · have := (x₀.2.le_iff.1 k).resolve_left y₀.2.1
      rw [this]
    · have := O.anti k; rwa [O.invol] at this

end lattice

namespace Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V]
variable {H : Herm D V}

/-- the lattice of a space of dimension two has rank two -/
theorem rankTwo (dim : Module.finrank Dᵐᵒᵖ V = 2) : H.ortho.RankTwo := by
  intro P
  by_cases h0 : P = ⊥
  · exact Or.inl h0
  by_cases h1 : P = ⊤
  · exact Or.inr (Or.inl h1)
  refine Or.inr (Or.inr ?_)
  obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff P).1 h0
  have l1 : Module.finrank Dᵐᵒᵖ (Submodule.span Dᵐᵒᵖ {v}) = 1 := finrank_span_singleton v0
  have l2 : Module.finrank Dᵐᵒᵖ P < 2 := by rw [← dim]; exact Submodule.finrank_lt h1
  have le : (line D v v0).1 ≤ P := (line_le v0).2 hv
  have : (line D v v0).1 = P := Submodule.eq_of_le_of_finrank_le le (by show _ ≤ Module.finrank Dᵐᵒᵖ (Submodule.span Dᵐᵒᵖ {v}); omega)
  rw [← this]; exact (line D v v0).2

/-- **In dimension two (T1) and (T2) are enough**, so every anisotropic plane carries a transition probability. -/
theorem dim_two (dim : Module.finrank Dᵐᵒᵖ V = 2) : H.ortho.IsTransition H.ortho.half :=
  have h := H.ortho.half_props
  (rankTwo dim).transition h.1 h.2.1 h.2.2.1 h.2.2.2

/-! ### The field with three elements -/

/-- the field with three elements -/
def F3 : Type := ZMod 3

instance : Field F3 := inferInstanceAs (Field (ZMod 3))
instance : DecidableEq F3 := inferInstanceAs (DecidableEq (ZMod 3))
instance : Fintype F3 := inferInstanceAs (Fintype (ZMod 3))
instance : StarRing F3 := starRingOfComm
instance : TrivialStar F3 := ⟨fun _ => rfl⟩

/-- `u₁w₁ + u₂w₂` on `𝔽₃²` -/
def three : Herm F3 (Fin 2 → F3) := diag ![1, 1] fun v h => by
  have key : ∀ a b : ZMod 3, a * a + b * b = 0 → a = 0 ∧ b = 0 := by decide
  rw [Fin.sum_univ_two] at h
  simp only [Matrix.cons_val, one_mul] at h
  have := key (v 0) (v 1) h
  funext i; fin_cases i
  · exact this.1
  · exact this.2

theorem u10 : (![1, 0] : Fin 2 → F3) ≠ 0 := fun k => one_ne_zero (congrFun k 0)
theorem u11 : (![1, 1] : Fin 2 → F3) ≠ 0 := fun k => one_ne_zero (congrFun k 0)

theorem three_form (u w : Fin 2 → F3) : three.form u w = u 0 * w 0 + u 1 * w 1 := by
  show ∑ i, (![1, 1] : Fin 2 → F3) i * (u i * w i) = _; rw [Fin.sum_univ_two]; simp

/-- **`Geometry.spaces` fails in dimension two, even in its claim on the characteristic**: `𝔽₃²` carries a transition
    probability, and one that is not symmetric. -/
theorem three_example : Module.finrank F3ᵐᵒᵖ (Fin 2 → F3) = 2 ∧ ¬ CharZero F3 ∧ three.ortho.IsTransition three.ortho.half ∧
    ∃ p, three.ortho.IsTransition p ∧ p (line F3 _ u10) (line F3 _ u11).1 = 1 / 3 ∧ p (line F3 _ u11) (line F3 _ u10).1 = 1 / 2 := by
  have dim : Module.finrank F3ᵐᵒᵖ (Fin 2 → F3) = 2 := diag_dim 2
  refine ⟨dim, fun h => ?_, dim_two dim, _, (rankTwo dim).bent (x₀ := line F3 _ u10) (y₀ := line F3 _ u11) (fun k => ?_) fun k => ?_⟩
  · have : ((3 : ℕ) : F3) = 0 := by show ((3 : ℕ) : ZMod 3) = 0; decide
    exact absurd (Nat.cast_eq_zero.1 this) (by norm_num)
  · obtain ⟨a, e⟩ := Submodule.mem_span_singleton.1 ((line_le u10).1 k)
    have e0 : (1 : F3) * a.unop = 1 := congrFun e 0
    have e1 : (1 : F3) * a.unop = 0 := congrFun e 1
    rw [e0] at e1; exact one_ne_zero e1
  · have := three.mem_perp_span.1 ((line_le u10).1 k)
    rw [three_form] at this
    simp at this

end Herm

end ChainLaw
