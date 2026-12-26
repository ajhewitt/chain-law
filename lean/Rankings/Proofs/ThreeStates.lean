import Rankings.Proofs.Order

/-!
# Three states

`Rankings.three_states`.  Condition (X3) serves only to put
coordinates on the states.  If there are three states that exclude one another, and perhaps not four, a
ranking that satisfies the six rules is still the ranking by the weights of a space over `ℝ`, `ℂ` or `ℍ`, or
of the octonion plane.
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped Quaternion

namespace ChainLaw.Excl

variable {X : Type u} {E : Excl X} {a : X} {R : E.Ranking a}

/-- **Three states**: the states are unit vectors of a Hilbert space over `ℝ`, `ℂ` or `ℍ`, or points of the
    octonion plane, and if they are not vectors, there are no four states that exclude one another; exclusion
    is orthogonality, and the ranking is the one by the weights. -/
theorem three_states (rich : E.Rich3) (t : R.Total) (h1 : R.R1) (h2 : R.R2) (h3 : R.R3) (h4 : R.R4) (h5 : R.R5) (h6 : R.R6) :
    ∃ T : Table X, (∀ x y, T.p x y = 0 ↔ E.perp x y) ∧ (∀ U V : E.From a, R.ge U V ↔ V.2.val T.p ≤ U.2.val T.p) ∧
      (T.Rays ℝ ∨ T.Rays ℂ ∨ T.Rays ℍ ∨ ((∃ Φ : X → OP2, ∀ x y, T.p x y = (Φ x).p (Φ y)) ∧
        ¬ ∃ a b c d, E.perp a b ∧ E.perp a c ∧ E.perp a d ∧ E.perp b c ∧ E.perp b d ∧ E.perp c d)) := by
  obtain ⟨T, zero, -, sym, ord⟩ := exists_table rich t h1 h2 h3 h4 h5 h6
  refine ⟨T, zero, ord, ?_⟩
  obtain ⟨b, c, d, bc, bd, cd⟩ := rich.three
  rcases T.kinds ((zero b c).2 bc) ((zero b d).2 bd) ((zero c d).2 cd) with k | k | k | ⟨k, -⟩
  · exact Or.inl k
  · exact Or.inr (Or.inl k)
  · exact Or.inr (Or.inr (Or.inl k))
  · by_cases four : ∃ a b c d, E.perp a b ∧ E.perp a c ∧ E.perp a d ∧ E.perp b c ∧ E.perp b d ∧ E.perp c d
    · obtain ⟨p, q, r, s, pq, pr, ps, qr, qs, rs⟩ := four
      rcases T.kinds ((zero p q).2 pq) ((zero p r).2 pr) ((zero q r).2 qr) with k | k | k | ⟨-, k⟩
      · exact Or.inl k
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr (Or.inl k))
      · exact absurd ((zero s r).2 (E.symm rs)) (k s ((zero p s).2 ps) ((zero q s).2 qs))
    · exact Or.inr (Or.inr (Or.inr ⟨k, four⟩))

end ChainLaw.Excl
