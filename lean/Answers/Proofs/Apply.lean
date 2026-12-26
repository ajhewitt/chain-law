import Answers.Results

/-!
# Products of projections

The map `apply Qh w`, that is `Q̂ₙ ⋯ Q̂₁`, is linear, and it takes `wv` to the product.
-/

set_option autoImplicit false

namespace ChainLaw.World

variable {𝕜 : Type*} [RCLike 𝕜]
variable {A : Type*} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

theorem apply_smul (Qh : A → H →L[𝕜] H) (w : List A) (z : 𝕜) (v : H) :
    apply Qh w (z • v) = z • apply Qh w v := by
  induction w generalizing v with
  | nil => rfl
  | cons Q w ih => show apply Qh w (Qh Q (z • v)) = _; rw [map_smul, ih]; rfl

theorem apply_zero (Qh : A → H →L[𝕜] H) (w : List A) : apply Qh w 0 = 0 := by
  have := apply_smul Qh w 0 0
  rwa [zero_smul, zero_smul] at this

theorem apply_add (Qh : A → H →L[𝕜] H) (w : List A) (u v : H) :
    apply Qh w (u + v) = apply Qh w u + apply Qh w v := by
  induction w generalizing u v with
  | nil => rfl
  | cons Q w ih => show apply Qh w (Qh Q (u + v)) = _; rw [map_add, ih]; rfl

theorem apply_append (Qh : A → H →L[𝕜] H) (w v : List A) (u : H) :
    apply Qh (w ++ v) u = apply Qh v (apply Qh w u) := by
  induction w generalizing u with
  | nil => rfl
  | cons Q w ih => exact ih _

end ChainLaw.World
