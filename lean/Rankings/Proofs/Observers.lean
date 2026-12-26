import Rankings.Proofs.Gaps
import Rankings.Proofs.Rule
import Rankings.Proofs.Transport
import Shared.Space.Many

/-!
# Two observers

`Rankings.two_observers`: if the ranking at `a` has no gaps, then at every state
`b` the Born ranking, for the same Born weight, is the only one that satisfies (R1)–(R3) and in which any two
sequences can be compared.
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped RightActions

namespace ChainLaw.Excl

open Herm RightMul

variable {X : Type u} {E : Excl X} {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} {C : Subfield K} {H₀ : AddSubgroup V} {φ : X → V}
  (M : E.IsSpace H C H₀ φ)

include M

omit [Scalars K] in
/-- if `C = K`, the states are the points of an inner-product space over `K` -/
theorem IsSpace.points (top : ∀ z : K, z ∈ C) : ∃ (S : Submodule Kᵐᵒᵖ V) (m : ∀ x, φ x ∈ S)
    (g : Point (Submodule Kᵐᵒᵖ S) → X), (S : Set V) = H₀ ∧
      Same E (H.sub S).excl (fun x => line K (⟨φ x, m x⟩ : S) fun k => (M.mem x).2 (congrArg Subtype.val k)) g := by
  let S : Submodule Kᵐᵒᵖ V :=
    { carrier := H₀
      add_mem' := fun h h' => add_mem h h'
      zero_mem' := zero_mem H₀
      smul_mem' := fun q x hx => by
        have := M.smul_mem x hx q.unop (top _)
        rwa [MulOpposite.op_unop] at this }
  have ne : ∀ x, (⟨φ x, (M.mem x).1⟩ : S) ≠ 0 := fun x k => (M.mem x).2 (congrArg Subtype.val k)
  have ex : ∀ p : Point (Submodule Kᵐᵒᵖ S), ∃ x, line K (⟨φ x, (M.mem x).1⟩ : S) (ne x) = p := by
    intro p
    obtain ⟨u, hu, rfl⟩ := exists_line p
    obtain ⟨x, c, -, e⟩ := M.ray u.1 u.2 fun k => hu (Subtype.ext k)
    have c0 : c ≠ 0 := fun k => hu (Subtype.ext (by rw [e, k, smul_zero']; rfl))
    refine ⟨x, ?_⟩
    have : u = (⟨φ x, (M.mem x).1⟩ : S) <• c := Subtype.ext e
    subst this
    exact (line_smul (ne x) c0).symm
  choose g hg using ex
  have inj : ∀ {x y}, line K (⟨φ x, (M.mem x).1⟩ : S) (ne x) = line K (⟨φ y, (M.mem y).1⟩ : S) (ne y) → x = y := by
    intro x y h
    obtain ⟨a, -, e⟩ := line_eq _ _ h.symm
    exact (M.inj y x a (congrArg Subtype.val e)).symm
  refine ⟨S, fun x => (M.mem x).1, g, rfl, ⟨fun x => inj (hg _), hg, fun x y => ?_⟩⟩
  rw [M.perp]
  exact (perp_line (H := H.sub S) (ne x) (ne y)).symm

/-- **`Rankings.two_observers`** -/
theorem two_observers [FiniteDimensional ℝ K] (rich : E.Rich) {a : X} {R : E.Ranking a} (B : R.IsBornBy H φ) (no : R.NoGaps)
    {b : X} (R' : E.Ranking b) (t : R'.Total) : (R'.R1 ∧ R'.R2 ∧ R'.R3) ↔ R'.IsBornBy H φ := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨S, m, g, -, sm⟩ := M.points (NoGaps.top M rich no B)
    have I : (H.sub S).Inner := fun v v0 => M.inner v.1 fun k => v0 (Subtype.ext k)
    have big : (H.sub S).Big := by
      obtain ⟨x, y, z, _, xy, xz, -, yz, -⟩ := rich.four
      have ne : ∀ x, (⟨φ x, m x⟩ : S) ≠ 0 := fun x k => (M.mem x).2 (congrArg Subtype.val k)
      exact (H.sub S).big_of_three (ne x) (ne y) (ne z) ((M.perp x y).1 xy) ((M.perp x z).1 xz) ((M.perp y z).1 yz)
    have hb := (born_b I big (R := sm.rank R') (sm.rank_total t)).1 ⟨sm.rank_R1 h1, sm.rank_R2 h2, sm.rank_R3 h3⟩
    have hc : ∀ x y, (H.sub S).pr (line K (⟨φ x, m x⟩ : S) fun k => (M.mem x).2 (congrArg Subtype.val k))
        (line K (⟨φ y, m y⟩ : S) fun k => (M.mem y).2 (congrArg Subtype.val k)) = bw H φ x y := fun x y => pr_line _ _
    intro U W
    rw [← sm.rank_ge (R := R') (U := U) (V := W), hb]
    unfold Herm.pi
    rw [sm.map_val hc W.2 rfl rfl, sm.map_val hc U.2 rfl rfl]
  · intro h
    obtain ⟨-, h1, h2, h3, -⟩ := rules_of_space rich M h
    exact ⟨h1, h2, h3⟩

end ChainLaw.Excl
