import Answers.Proofs.Quat
import Answers.Words.Cases

/-!
# `ℍⁿ` is a Hilbert space over the quaternions

The definition of a Hilbert space over `ℍ` in `Shared/Words/RightMul.lean` covers `ℍⁿ`, and the world of
all projections of `ℍⁿ`, `n ≥ 3`, is one of the quaternionic worlds of `Answers.from_premise1`.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion

namespace ChainLaw.Quat

variable {ι : Type*} [Fintype ι]

/-- The multiplication of `ℍⁿ` from the right. -/
def right : RightMul ℍ (V ι) where
  rt :=
    { toFun := fun q =>
        { toFun := rt q
          map_add' := rt_add q
          map_smul' := fun r v => rt_smul q r v }
      map_add' := fun p q => LinearMap.ext (add_rt p q)
      map_smul' := fun r q => LinearMap.ext (smul_rt r q) }
  one := rt_one
  mul p q v := (rt_rt q p v).symm
  norm := norm_rt

theorem right_rt (q : ℍ) (v : V ι) : right.rt q v = rt q v := rfl

/-- The world of all projections of `ℍⁿ` in the sense of `Answers.from_premise1`. -/
theorem rep (e : V ι) (he : ‖e‖ = 1) : (world e he).RightRep right e op where
  unit := he
  proj := op_proj
  lin := op_rt
  no Q := ContinuousLinearMap.ext fun v => op_no e he Q v
  born := born e he
  dense := by
    have all : {v : V ι | ∃ (w : List (QProj ι)) (q : ℍ), v = right.rt q (World.apply op w e)} =
        Set.univ := by
      refine Set.eq_univ_of_forall fun v => ?_
      by_cases hv : v = 0
      · exact ⟨[], 0, by rw [hv, map_zero]; rfl⟩
      have n : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      have hu : ‖‖v‖⁻¹ • v‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n]
      obtain ⟨x, hx⟩ := state_at (e := e) (he := he) hu
      obtain ⟨w, hw, h⟩ := x.2
      have hw' : 0 < (World.own (world e he)).prob w := hw
      have ex : x = (World.own (world e he)).run w hw' := World.State.ext h
      have h1 := lead_at own_at (World.leads_iff.2 ⟨hw', ex⟩)
      have h2 := at_unique h1 hx
      set y := World.apply op w e
      refine ⟨w, (‖v‖ * ‖y‖⁻¹) • hh (‖y‖⁻¹ • y) (‖v‖⁻¹ • v), ?_⟩
      show v = rt _ y
      calc v = ‖v‖ • (‖v‖⁻¹ • v) := by rw [smul_smul, mul_inv_cancel₀ n, one_smul]
        _ = ‖v‖ • rt (hh (‖y‖⁻¹ • y) (‖v‖⁻¹ • v)) (‖y‖⁻¹ • y) := by rw [← h2]
        _ = _ := by rw [rt_smul, smul_smul, ← smul_rt]
    rw [all]; exact dense_univ
  ray w hw := by
    set y := World.apply op w e
    have n : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hw
    have hu : ‖‖y‖⁻¹ • y‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n]
    refine ⟨line _ hu, fun v => ?_⟩
    rw [op_line]
    constructor
    · intro h
      refine ⟨‖y‖⁻¹ • hh (‖y‖⁻¹ • y) v, ?_⟩
      rw [right_rt, smul_rt, ← rt_smul, h]
    · rintro ⟨q, rfl⟩
      have e1 : right.rt q y = rt (‖y‖ • q) (‖y‖⁻¹ • y) := by
        rw [right_rt, smul_rt, rt_smul, smul_smul, mul_inv_cancel₀ n, one_smul]
      rw [e1, hh_rt, hh_self, hu]; simp

/-- So this world is quaternionic, if there are three coordinates. -/
theorem isQuaternionic {ι : Type} [Fintype ι] [DecidableEq ι] {i j k : ι} (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) (e : V ι) (he : ‖e‖ = 1) : (world e he).IsQuaternionic := by
  let f : ι → V ι := fun i => WithLp.toLp 2 (Pi.single i 1)
  have n : ∀ i, f i ≠ 0 := fun i h => by
    have := congrArg (fun v : V ι => v i) h
    simp [f] at this
  have o : ∀ {i j : ι}, i ≠ j → ∀ q, ⟪rt q (f i), f j⟫_ℝ = 0 := by
    intro i j h q
    have : hh (f i) (f j) = 0 := by
      unfold hh
      refine Finset.sum_eq_zero fun m _ => ?_
      show star ((Pi.single i 1 : ι → ℍ) m) * (Pi.single j 1 : ι → ℍ) m = 0
      by_cases hm : m = i
      · subst hm; rw [Pi.single_eq_of_ne h, mul_zero]
      · rw [Pi.single_eq_of_ne hm, star_zero, zero_mul]
    rw [← re_hh, rt_hh, this, mul_zero]; rfl
  exact ⟨V ι, _, _, inferInstance, right, e, op, rep e he,
    ⟨f i, f j, f k, n i, n j, n k, fun q => ⟨o ij q, o ik q, o jk q⟩⟩⟩

end ChainLaw.Quat
