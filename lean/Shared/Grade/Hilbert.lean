import Shared.Grade.Linear
import Shared.Grade.Schoenberg

/-!
# The metric of a chart is that of a Hilbert space

For any metric space: with the inequality of Ptolemy and interpolation maps it is a dense part of a real Hilbert
space.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

open UniformSpace

/-- **A metric space with interpolation maps and the inequality of Ptolemy is a dense part of a real
    Hilbert space**, and any point can be taken as the origin. -/
theorem exists_hilbert {Y : Type u} [MetricSpace Y] (pt : Ptolemy Y) (int : HasInterp Y) (o : Y) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (ι : Y → E), (∀ x y, ‖ι x - ι y‖ = dist x y) ∧ DenseRange ι ∧ ι o = 0 := by
  obtain ⟨F⟩ := exists_flat pt.completion int.completion
  let Z := Completion Y
  let O : Z := (o : Completion Y)
  let _ : NormedAddCommGroup Z := F.normed O
  have cs : CompleteSpace Z := inferInstanceAs (CompleteSpace (Completion Y))
  have addE : ∀ x y : Z, x + y = F.dbl O (F.M x y) := fun _ _ => rfl
  have nE : ∀ x : Z, ‖x‖ = dist O x := fun _ => rfl
  obtain ⟨nsp⟩ := exists_normedSpace (V := Z) (F.M O) (fun x => by rw [addE, F.same, F.dbl_M])
    fun x => by
      rw [addE, nE, nE, F.same]
      have := F.dist_dbl O O x
      rwa [F.dbl_self] at this
  have pt' : Ptolemy Z := pt.completion
  let ips : InnerProductSpace ℝ Z := InnerProductSpace.ofNorm ℝ fun x y => by
    have := schoenberg pt' x y
    linarith [pow_two ‖x + y‖, pow_two ‖x - y‖, pow_two ‖x‖, pow_two ‖y‖]
  refine ⟨Z, _, ips, cs, fun y => (y : Completion Y), fun x y => ?_, Completion.denseRange_coe, rfl⟩
  rw [← dist_eq_norm]
  exact Completion.dist_eq x y

end ChainLaw
