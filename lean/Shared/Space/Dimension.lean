import Mathlib.Algebra.Order.Positive.Field
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Shared.Space.Basic

/-!
# The dimension

The proofs use that any two (or three) vectors are orthogonal to another one.  Here this is derived from the
dimension, which may be infinite.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] (H : Herm D V)

/-- a vector orthogonal to fewer vectors than the dimension -/
theorem exists_orth_of_rank {n : ℕ} (s : Finset V) (hs : s.card ≤ n) (h : ((n + 1 : ℕ) : Cardinal) ≤ Module.rank Dᵐᵒᵖ V) : ∃ t : V, t ≠ 0 ∧ ∀ x ∈ s, H.form x t = 0 := by
  set P := Submodule.span Dᵐᵒᵖ (s : Set V) with hP
  have fg : P.FG := ⟨s, rfl⟩
  have ne : P ≠ ⊤ := by
    intro k
    have h1 : Module.rank Dᵐᵒᵖ P ≤ s.card := by
      have := rank_span_finset_le (R := Dᵐᵒᵖ) s
      exact this
    rw [k, rank_top] at h1
    have h2 := h.trans h1
    have h3 : n + 1 ≤ s.card := by exact_mod_cast h2
    omega
  obtain ⟨v, -, hv⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 ne)
  obtain ⟨u, hu, hp⟩ := H.exists_proj fg v
  exact ⟨v - u, fun k => hv (by rw [sub_eq_zero.1 k]; exact hu), fun x hx => hp x (Submodule.subset_span hx)⟩

/-- **dimension at least three** -/
theorem big_of_rank (h : 3 ≤ Module.rank Dᵐᵒᵖ V) : H.Big := by
  classical
  intro u v
  obtain ⟨t, t0, k⟩ := H.exists_orth_of_rank (n := 2) {u, v} (Finset.card_le_two) (by exact_mod_cast h)
  exact ⟨t, t0, k u (by simp), k v (by simp)⟩

end ChainLaw.Herm
