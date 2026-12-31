import Answers.Proofs.Commute
import Answers.Proofs.Projections
import Reconstruction.Proofs.Backward
import Reconstruction.Proofs.Limits.Numbers
import Reconstruction.Proofs.Unique

/-!
# Three dimensions

The world of all projections of a complex space of three dimensions.  At the start, three states that exclude one another are equally
probable.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.Plausibility.Three

abbrev V := EuclideanSpace ℂ (Fin 3)

/-- the vector at the start: `(1, 1, 1) / √3` -/
def e : V := WithLp.toLp 2 fun _ => (((√3)⁻¹ : ℝ) : ℂ)

theorem norm_e : ‖e‖ = 1 := by
  have h : ‖e‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [e, Complex.norm_real, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3), inv_pow]
    rw [Real.sq_sqrt (by norm_num)]; simp
  nlinarith [norm_nonneg e]

/-- **the world of all projections** -/
def W : World (Proj ℂ V) := allProj (𝕜 := ℂ) e norm_e

theorem r : World.Rep W e (fun Q : Proj ℂ V => Q.1) := allProj_rep e norm_e

/-- the answers that ask for the states -/
def ans : W.State → Proj ℂ V := r.ans

theorem one : W.Premise1 ans := r.one

theorem rank3 : 3 ≤ Module.rank ℂ V := by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num

theorem gapless : World.Gapless (fun Q : Proj ℂ V => Q.1) := fun P hP => ⟨⟨P, hP⟩, rfl⟩

theorem exists_s (i : Fin 3) : ∃ (x : W.State) (z : ℂ), ‖z‖ = 1 ∧ (EuclideanSpace.single i 1 : V) = z • r.vec x :=
  r.state_ray gapless (by simp)

/-- the three states -/
def s (i : Fin 3) : W.State := Classical.choose (exists_s i)

theorem s_spec (i : Fin 3) : ∃ z : ℂ, ‖z‖ = 1 ∧ (EuclideanSpace.single i 1 : V) = z • r.vec (s i) := Classical.choose_spec (exists_s i)

theorem prob_s (x : W.State) (i : Fin 3) : x.prob [ans (s i)] = ‖⟪(EuclideanSpace.single i 1 : V), r.vec x⟫_ℂ‖ ^ 2 := by
  obtain ⟨z, h1, h2⟩ := s_spec i
  rw [h2, inner_smul_left, norm_mul, RCLike.norm_conj, h1, one_mul]
  exact r.prob_ans x (s i)

theorem excl {i j : Fin 3} (h : i ≠ j) : World.Excludes ans (s i) (s j) := by
  show (s i).prob [ans (s j)] = 0
  obtain ⟨z, h1, h2⟩ := s_spec i
  have z0 : z ≠ 0 := fun k => by rw [k, norm_zero] at h1; exact zero_ne_one h1
  have e : ⟪(EuclideanSpace.single j 1 : V), (EuclideanSpace.single i 1 : V)⟫_ℂ = 0 := by
    rw [EuclideanSpace.inner_single_left]; simp [Ne.symm h]
  rw [h2, inner_smul_right] at e
  rw [prob_s, (mul_eq_zero.1 e).resolve_left z0]; simp

/-- at the start the three states are equally probable -/
theorem third (i : Fin 3) : (World.own W).prob [ans (s i)] = 1 / 3 := by
  obtain ⟨z, h1, h2⟩ := s_spec i
  have h : (World.own W).prob [ans (s i)] = ‖⟪r.vec (s i), e⟫_ℂ‖ ^ 2 := by
    show W.P [ans (s i)] = _
    rw [r.born]
    show ‖(ans (s i)).1 e‖ ^ 2 = _
    have := r.op_ans (s i) e
    rw [show (ans (s i)).1 e = _ from this, norm_smul, r.norm_vec, mul_one]
  have h3 : ⟪(EuclideanSpace.single i 1 : V), e⟫_ℂ = (((√3)⁻¹ : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_single_left]; simp [e]
  have h4 : ‖⟪(EuclideanSpace.single i 1 : V), e⟫_ℂ‖ = ‖⟪r.vec (s i), e⟫_ℂ‖ := by
    rw [h2, inner_smul_left, norm_mul, RCLike.norm_conj, h1, one_mul]
  rw [h, ← h4, h3, Complex.norm_real, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 3), inv_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

theorem exists_trip : ∃ q : Fin 3 → W.State, World.OneRoundTrip ans (s 0) (s 1) (q 0) (q 1) (q 2) := by
  obtain ⟨x, y, z, -, h, -⟩ := r.two_at (excl (i := 0) (j := 1) (by decide)) (excl (i := 0) (j := 2) (by decide)) (excl (by decide))
  exact ⟨![x, y, z], h⟩

/-- the states `x`, `y` and `z` of Premise (2) -/
def q (i : Fin 3) : W.State := Classical.choose exists_trip i

theorem two : World.OneRoundTrip ans (s 0) (s 1) (q 0) (q 1) (q 2) := Classical.choose_spec exists_trip

/-- the machine, and the start -/
abbrev M : Machine (Proj ℂ V) W.State := W.machine
abbrev o : W.State := World.own W

theorem ne_s {i j : Fin 3} (h : i ≠ j) : s i ≠ s j := fun k => by
  have h1 : (s i).prob [ans (s j)] = 0 := excl h
  rw [k, one.self] at h1; exact one_ne_zero h1

end ChainLaw.Plausibility.Three

namespace ChainLaw.Plausibility.Base

variable {A : Type*} {W : World A} {ans : W.State → A} (H : W.Premise1 ans)
include H

/-- the ranking of the probabilities, and the probabilities, have the same states -/
theorem fit : Fit W.machine.ranking W := by
  refine fit_of_order (ask := ans) rfl (fun w v => ?_) H
  show W.machine.val (World.own W) v ≤ W.machine.val (World.own W) w ↔ _
  rw [val, val]; exact Iff.rfl

theorem states_eq (x : W.State) : (fit H).states ((frame H).states x) = x := by
  refine (H.certain x _).1 (((fit H).certain_iff _ _).1 ?_)
  exact ((good H).rel_iff x x).2 rfl

theorem ask_eq : (fit H).ask ((frame H).ask ans) = ans := by
  funext x
  obtain ⟨y, rfl⟩ := (fit H).states.surjective x
  rw [(fit H).ask_states]
  obtain ⟨z, rfl⟩ := (frame H).states.surjective y
  rw [(frame H).ask_states, states_eq H]

/-- premise (2) of a world, said of its machine -/
theorem order {a b x y z : W.State} (h : World.TripMatters ans a b x y z) :
    OrderM ((frame H).Yes ans) ((frame H).Nay ans) a b x y z := by
  refine ((frame H).order_iff ans _ _ _ _ _).1 (((fit H).order_iff _ _ _ _ _ _).2 ?_)
  simp only [ask_eq H, states_eq H]; exact h

theorem exchange {a b x y z : W.State} (h : World.TripExchanges ans a b x y z) :
    ExchangeM ((frame H).Yes ans) ((frame H).Nay ans) a b x y z := by
  refine ((frame H).exchange_iff ans _ _ _ _ _).1 (((fit H).exchange_iff _ _ _ _ _ _).2 ?_)
  simp only [ask_eq H, states_eq H]; exact h

theorem run_self {x y : W.State} (h : 0 < x.prob [ans y]) : W.machine.next x (ans y) = some y := by
  rw [next_pos h]
  have : x.run [ans y] h = y := end_eq H (v := []) (World.leads_iff.2 ⟨h, rfl⟩)
  rw [this]

end ChainLaw.Plausibility.Base
