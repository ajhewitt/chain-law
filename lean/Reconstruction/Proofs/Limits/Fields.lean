import Answers.Proofs.Quat
import Answers.Proofs.RealRow
import Reconstruction.Limits
import Reconstruction.Proofs.Forward
import Reconstruction.Proofs.Limits.Three

/-!
# Other numbers: `orderMatters` and `roundTripsExchange`

All projections of a real space of three dimensions, and of a quaternionic one.  In the real space the order of two noes never
matters; in the quaternionic space round trips cannot be exchanged.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Plausibility.Base

open Reconstruction

variable {A : Type} {W : World A} {ans : W.State → A} (H : W.Premise1 ans) (no2 : ∀ ans', W.Premise1 ans' → ¬ W.Premise2 ans')
include H no2

/-- if a world has Premise (1) and not Premise (2), then its ranking lacks one of the two parts of Premise (2) -/
theorem limit {a b c : W.State} (ab : World.Excludes ans a b) (ac : World.Excludes ans a c) (bc : World.Excludes ans b c) (k : Clause)
    (hk : k = .orderMatters ∧ World.RoundTripsExchange ans a b c ∨ k = .roundTripsExchange ∧ World.OrderMatters ans a b c) :
    ∃ (A : Type) (R : Plausibility A),
      (∃ (ans : R.State → A) (a b c : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
        ∀ j : Clause, j ≠ k → j.Holds R ans a b c) ∧
      ¬ ∃ (ans : R.State → A) (a b c : R.State), ∀ j : Clause, j.Holds R ans a b c := by
  have F := frame H
  have ex : ∀ {x y : W.State}, World.Excludes ans x y → Excludes (F.ask ans) (F.states x) (F.states y) := fun {x y} h => by
    refine (F.excludes_iff ans _ _).2 ?_
    rintro ⟨s, hs⟩
    rw [(W.machine.none_iff _ _).2 h] at hs; cases hs
  have K := W.machine.ranks again (ans (World.own W))
  have ad : W.machine.ranking.AddsUp := F.addsUp (fun x v v' h => h.le) fun x u v _ _ h => h
  refine ⟨A, W.machine.ranking, ⟨F.ask ans, F.states a, F.states b, F.states c, ex ab, ex ac, ex bc, fun j hj => ?_⟩, ?_⟩
  · cases j with
    | total => exact K.total
    | transitive => exact K.transitive
    | start => exact K.start
    | again => exact K.again
    | reverse => exact K.reverse
    | addsUp => exact ad
    | asks => exact F.asks ans (good H).rel_iff
    | chain => exact W.machine.ranking_chain (good H) F
    | orderMatters =>
      rcases hk with ⟨rfl, -⟩ | ⟨rfl, h⟩
      · exact absurd rfl hj
      · exact F.order_of ans (order H h)
    | roundTripsExchange =>
      rcases hk with ⟨rfl, h⟩ | ⟨rfl, -⟩
      · exact F.exchange_of ans (exchange H h)
      · exact absurd rfl hj
  · intro h
    obtain ⟨K, ad, ans', H1, H2⟩ := (all_iff _).1 h
    have := H1.ranked K
    have tie : ∀ w v, W.machine.ranking.ge w v → W.machine.ranking.ge v w → W.P w = W.P v := fun w v h1 h2 => by
      have h1' : W.machine.val (World.own W) v ≤ W.machine.val (World.own W) w := h1
      have h2' : W.machine.val (World.own W) w ≤ W.machine.val (World.own W) v := h2
      rw [val, val] at h1' h2'; exact le_antisymm h2' h1'
    exact no2 _ ((fit H).one_of ans' tie H1) (((fit H).two_iff ans').1 (H1.exclusive ad H2))

end ChainLaw.Plausibility.Base

namespace ChainLaw.Plausibility

open Reconstruction

theorem minimalReal : ∃ (A : Type) (R : Plausibility A),
    (∃ (ans : R.State → A) (a b c : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
      ∀ j : Clause, j ≠ .orderMatters → j.Holds R ans a b c) ∧
    ¬ ∃ (ans : R.State → A) (a b c : R.State), ∀ j : Clause, j.Holds R ans a b c := by
  let H := EuclideanSpace ℝ (Fin 3)
  have he : ‖(EuclideanSpace.single 0 1 : H)‖ = 1 := by simp
  have hr : 3 ≤ Module.rank ℝ H := by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have r := allProj_rep (𝕜 := ℝ) (EuclideanSpace.single 0 1 : H) he
  obtain ⟨a, b, c, ab, ac, bc⟩ := r.three hr
  exact Base.limit r.one (fun _ h => r.real_not_two h) ab ac bc _ (Or.inl ⟨rfl, (r.real_row ab ac bc).2⟩)

theorem minimalQuat : ∃ (A : Type) (R : Plausibility A),
    (∃ (ans : R.State → A) (a b c : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
      ∀ j : Clause, j ≠ .roundTripsExchange → j.Holds R ans a b c) ∧
    ¬ ∃ (ans : R.State → A) (a b c : R.State), ∀ j : Clause, j.Holds R ans a b c := by
  obtain ⟨A, W, ans, H, ⟨a, b, c, ab, ac, bc⟩, h, no2⟩ := Quat.quat_world
  exact Base.limit H no2 ab ac bc _ (Or.inr ⟨rfl, (h a b c ab ac bc).1⟩)

end ChainLaw.Plausibility
