import Answers.Proofs.Forward
import Answers.Proofs.SecondPremise

/-! # The two premises and the space

`Answers.hilbert_space`: both directions, put together. -/

set_option autoImplicit false

universe u

namespace ChainLaw.World

variable {A : Type u} {W : World A}

/-- **`Answers.hilbert_space`**: (1) and (2) hold if and only if the answers are projections of a complex Hilbert
space of dimension at least three with (i) and (ii). -/
theorem premises_iff : (∃ ans, W.Premise1 ans ∧ W.Premise2 ans) ↔
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (e : H) (Qh : A → H →L[ℂ] H), Rep W e Qh ∧ 3 ≤ Module.rank ℂ H := by
  constructor
  · exact forward
  · rintro ⟨H, _, _, _, e, Qh, R, hr⟩
    exact ⟨R.ans, R.one, R.two hr⟩

end ChainLaw.World
