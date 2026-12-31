import Answers.Proofs.Quat
import Answers.Proofs.RealRow
import Reconstruction.Limits
import Reconstruction.Proofs.Forward
import Reconstruction.Proofs.Limits.Three

/-!
# Other numbers: `orderMatters` and `exchanges`

All projections of a real space of three dimensions, and of a quaternionic one.  In the real space the order of two noes never
matters; in the quaternionic space no round trip in which it matters can be exchanged with every other.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Plausibility.Base

open Reconstruction

variable {A : Type} {W : World A} {ans : W.State → A} (H : W.Premise1 ans) (no : ¬ W.IsComplex)
include H no

/-- if a world has Premise (1) and is not complex, then its ranking lacks one of the two parts of Premise (2) -/
theorem limit {a b c x y z : W.State} (ab : World.Excludes ans a b) (ac : World.Excludes ans a c) (bc : World.Excludes ans b c)
    (k : Clause) (hk : k = .orderMatters ∧ World.TripExchanges ans a b x y z ∨ k = .exchanges ∧ World.TripMatters ans a b x y z) :
    ∃ (A : Type) (R : Plausibility A),
      (∃ (ans : R.State → A) (a b c x y z : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
        ∀ j : Clause, j ≠ k → j.Holds R ans a b x y z) ∧
      ¬ ∃ (ans : R.State → A) (a b x y z : R.State), ∀ j : Clause, j.Holds R ans a b x y z := by
  have F := frame H
  have ex : ∀ {x y : W.State}, World.Excludes ans x y → Excludes (F.ask ans) (F.states x) (F.states y) := fun {x y} h => by
    refine (F.excludes_iff ans _ _).2 ?_
    rintro ⟨s, hs⟩
    rw [(W.machine.none_iff _ _).2 h] at hs; cases hs
  have K := W.machine.ranks again (ans (World.own W))
  have ad : W.machine.ranking.AddsUp := F.addsUp (fun x v v' h => h.le) fun x u v _ _ h => h
  refine ⟨A, W.machine.ranking, ⟨F.ask ans, F.states a, F.states b, F.states c, F.states x, F.states y,
    F.states z, ex ab, ex ac, ex bc, fun j hj => ?_⟩, ?_⟩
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
      · exact (F.order_iff ans _ _ _ _ _).2 (order H h)
    | exchanges =>
      rcases hk with ⟨rfl, h⟩ | ⟨rfl, -⟩
      · exact (F.exchange_iff ans _ _ _ _ _).2 (exchange H h)
      · exact absurd rfl hj
  · intro h
    obtain ⟨ans', a, b, x, y, z, h⟩ := h
    have H1 : W.machine.ranking.Premise1 ans' := ⟨h .asks, h .chain⟩
    have := (fit H).ranked
    have tie : ∀ w v, W.machine.ranking.ge w v → W.machine.ranking.ge v w → W.P w = W.P v := fun w v h1 h2 => by
      have h1' : W.machine.val (World.own W) v ≤ W.machine.val (World.own W) w := h1
      have h2' : W.machine.val (World.own W) w ≤ W.machine.val (World.own W) v := h2
      rw [val, val] at h1' h2'; exact le_antisymm h2' h1'
    exact no ((fit H).complex_of H1 (H1.openTrips ⟨a, b, x, y, z, h .orderMatters, h .exchanges⟩) ((fit H).one_of ans' tie H1))

end ChainLaw.Plausibility.Base

namespace ChainLaw.Plausibility

open Reconstruction

theorem minimalReal : ∃ (A : Type) (R : Plausibility A),
    (∃ (ans : R.State → A) (a b c x y z : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
      ∀ j : Clause, j ≠ .orderMatters → j.Holds R ans a b x y z) ∧
    ¬ ∃ (ans : R.State → A) (a b x y z : R.State), ∀ j : Clause, j.Holds R ans a b x y z := by
  let H := EuclideanSpace ℝ (Fin 3)
  have he : ‖(EuclideanSpace.single 0 1 : H)‖ = 1 := by simp
  have hr : 3 ≤ Module.rank ℝ H := by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have r := allProj_rep (𝕜 := ℝ) (EuclideanSpace.single 0 1 : H) he
  obtain ⟨a, b, c, ab, ac, bc⟩ := r.three hr
  -- any round trip will do, such as the no to `b`, put three times
  have ba : r.one.table.p a b = 0 := ab
  have E : World.Excursion r.ans a b (World.noes r.ans [b, b] b) := by
    refine ⟨[b, b], fun y hy => ?_, rfl, ?_⟩
    · have : y = b := by simpa using hy
      rw [this]; exact fun t _ h => r.one.table.symm0 h
    · have n : a ≠ b := fun k => by rw [k, r.one.table.self] at ba; exact one_ne_zero ba
      exact (r.one.leads_noes.2 ⟨n, by rw [r.one.table.lv_of_perp ba]; exact n, by simp only [r.one.table.lv_of_perp ba]; exact n, rfl⟩).1
  exact Base.limit r.one (r.real_not_complex ⟨a, b, c, ab, ac, bc⟩) ab ac bc (x := a) _
    (Or.inl ⟨rfl, fun u v ⟨hu, hv, l⟩ => (r.real_row ab ac bc).2 _ _ E ⟨[u, v], by simp [hu, hv], rfl, l.1⟩ a fun t h _ => r.one.table.symm0 h⟩)

theorem minimalQuat : ∃ (A : Type) (R : Plausibility A),
    (∃ (ans : R.State → A) (a b c x y z : R.State), Excludes ans a b ∧ Excludes ans a c ∧ Excludes ans b c ∧
      ∀ j : Clause, j ≠ .exchanges → j.Holds R ans a b x y z) ∧
    ¬ ∃ (ans : R.State → A) (a b x y z : R.State), ∀ j : Clause, j.Holds R ans a b x y z := by
  obtain ⟨A, W, ans, H, ⟨a, b, c, ab, ac, bc⟩, h, -, no⟩ := Quat.quat_world
  obtain ⟨x, y, z, hx, hy, hz, om⟩ := h a b c ab ac bc
  obtain ⟨E1, E2⟩ := H.round_trips ab ac bc hx hy hz om
  exact Base.limit H no ab ac bc _ (Or.inr ⟨rfl, H.returns ab hy hz E1, H.returns ab hz hy E2, om⟩)

end ChainLaw.Plausibility
