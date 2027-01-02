import Answers.Proofs.Quat
import Answers.Proofs.RealRow
import Reconstruction.Limits
import Reconstruction.Proofs.Forward
import Reconstruction.Proofs.Limits.Three

/-!
# Other numbers: `premise2`

All projections of a real space of three dimensions, and of a quaternionic one.  In the real space the order of two noes never matters, so
no state favors one of the two orders in Premise (2).  In the quaternionic space it matters, but the states disagree.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Plausibility.Base

open Reconstruction

variable {A : Type} {W : World A} {ans : W.State → A} (H : W.Premise1 ans) (no : ¬ W.IsComplex)
include H no

/-- if a world has Premise (1) and is not complex, then its ranking has all clauses but Premise (2) -/
theorem limit {a b c : W.State} (ab : World.Excludes ans a b) (ac : World.Excludes ans a c) (bc : World.Excludes ans b c) :
    Clause.Alone .premise2 W.machine.ranking := by
  have F := frame H
  have ex : ∀ {x y : W.State}, World.Excludes ans x y → Excludes (F.ask ans) (F.states x) (F.states y) := fun {x y} h => by
    refine (F.excludes_iff ans _ _).2 ?_
    rintro ⟨s, hs⟩
    rw [(W.machine.none_iff _ _).2 h] at hs; cases hs
  have K := W.machine.ranks again (ans (World.own W))
  refine ⟨⟨F.ask ans, ⟨_, _, _, ex ab, ex ac, ex bc⟩, fun j hj => ?_⟩, ?_⟩
  · cases j with
    | sameEnd => exact K.same_end
    | transitive => exact K.transitive
    | start => exact K.start
    | again => exact K.again
    | reverse => exact K.reverse
    | addsUp => exact F.addsUp (fun x v v' h => h.le) fun x u v _ _ h => h
    | asks => exact F.asks ans (good H).rel_iff
    | premise1 => exact W.machine.ranking_chain (good H) F
    | premise2 => exact absurd rfl hj
  · rintro ⟨ans', h⟩
    have H1 : W.machine.ranking.Own ans' := ⟨h .asks, h .premise1⟩
    have := (fit H).ranked
    have H1' := (fit H).one_of ans' (fun w v h1 h2 => le_antisymm ((ord _ _).1 h2) ((ord _ _).1 h1)) H1
    exact no (World.premises_iff.1 ⟨_, H1', (fit H).two_of H1 (fun w v => (ord w v).1) (h .addsUp) H1' (h .premise2)⟩)

omit no

theorem ask_fit : (fit H).ask (fun x => ans ((fit H).states x)) = ans := funext fun s => by
  show ans ((fit H).states ((fit H).states.symm s)) = _; rw [Equiv.apply_symm_apply]

theorem one_fit : W.machine.ranking.Own fun x => ans ((fit H).states x) := (fit H).of_one (fun w v h => (ord w v).2 h.ge) H

theorem between_fit {a b y : W.machine.ranking.State} : Between (fun x => ans ((fit H).states x)) a b y ↔
    World.StrictlyBetween ans ((fit H).states a) ((fit H).states b) ((fit H).states y) := by
  rw [(fit H).between_iff, ask_fit H]

theorem seven_fit {a b c y z s t : W.machine.ranking.State} : Seven (fun x => ans ((fit H).states x)) a b c y z s t ↔
    World.Seven ans ((fit H).states a) ((fit H).states b) ((fit H).states c) ((fit H).states y) ((fit H).states z) ((fit H).states s)
      ((fit H).states t) := by
  rw [(fit H).seven_iff, ask_fit H]

theorem favors_fit {y z b s t x : W.machine.ranking.State} : Favors (fun x => ans ((fit H).states x)) y z b s t x ↔
    World.found ans ((fit H).states z) ((fit H).states y) ((fit H).states b) ((fit H).states s) ((fit H).states t) ((fit H).states x) <
      World.found ans ((fit H).states y) ((fit H).states z) ((fit H).states b) ((fit H).states s) ((fit H).states t) ((fit H).states x) := by
  unfold Favors
  rw [(fit H).order ord, (fit H).prob_row, (fit H).prob_row, ask_fit H, not_le]

end ChainLaw.Plausibility.Base

namespace ChainLaw.Plausibility

open Reconstruction

/-- **All projections of a real space of three dimensions** -/
theorem real_world : ∃ (A : Type) (W : World A) (ans : W.State → A), W.Premise1 ans ∧
    (∃ a b c, World.Excludes ans a b ∧ World.Excludes ans a c ∧ World.Excludes ans b c) ∧
    (∀ a b c, World.Excludes ans a b → World.Excludes ans a c → World.Excludes ans b c → ¬ World.OrderCanMatter ans a b c) ∧ ¬ W.IsComplex := by
  let H := EuclideanSpace ℝ (Fin 3)
  have he : ‖(EuclideanSpace.single 0 1 : H)‖ = 1 := by simp
  have hr : 3 ≤ Module.rank ℝ H := by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  have r := allProj_rep (𝕜 := ℝ) (EuclideanSpace.single 0 1 : H) he
  have h3 := r.three hr
  exact ⟨_, _, _, r.one, h3, fun a b c ab ac bc => (r.real_row ab ac bc).1, r.real_not_complex h3⟩

theorem minimalReal : ∃ (A : Type) (R : Plausibility A), Clause.Alone .premise2 R := by
  obtain ⟨A, W, ans, H, ⟨a, b, c, ab, ac, bc⟩, -, no⟩ := real_world
  exact ⟨_, _, Base.limit H no ab ac bc⟩

theorem other_numbers_proved : other_numbers := by
  constructor
  · obtain ⟨A, W, ans, H, ⟨a, b, c, ab, ac, bc⟩, h, no⟩ := real_world
    refine ⟨_, _, _, Base.limit H no ab ac bc, (Base.one_fit H).certain, (Base.one_fit H).chain, fun a b c y z s t x S hx => ?_⟩
    have S' := (Base.seven_fit H).1 S
    rw [Base.favors_fit H, not_lt]
    exact (H.no_gain S' (h _ _ _ S'.1.1 S'.1.2.1 S'.1.2.2) ((Base.between_fit H).1 hx)).le
  · obtain ⟨A, W, ans, H, ⟨a, b, c, ab, ac, bc⟩, h, -, no⟩ := Quat.quat_world
    have F := Base.fit H
    refine ⟨_, _, _, Base.limit H no ab ac bc, (Base.one_fit H).certain, (Base.one_fit H).chain, ?_, fun a b c y z s t x S hx lt => ?_⟩
    · obtain ⟨y, z, s, t, x, S, hx, lt⟩ := H.some_state ab ac bc (h a b c ab ac bc)
        (h c b a (H.excludes_symm bc) (H.excludes_symm ac) (H.excludes_symm ab))
      obtain ⟨a, rfl⟩ := F.states.surjective a
      obtain ⟨b, rfl⟩ := F.states.surjective b
      obtain ⟨c, rfl⟩ := F.states.surjective c
      obtain ⟨y, rfl⟩ := F.states.surjective y
      obtain ⟨z, rfl⟩ := F.states.surjective z
      obtain ⟨s, rfl⟩ := F.states.surjective s
      obtain ⟨t, rfl⟩ := F.states.surjective t
      obtain ⟨x, rfl⟩ := F.states.surjective x
      exact ⟨a, b, c, y, z, s, t, x, (Base.seven_fit H).2 S, (Base.between_fit H).2 hx, (Base.favors_fit H).2 lt⟩
    · by_contra none
      push Not at none
      refine no (World.premises_iff.1 ⟨ans, H, H.two_of_agree ((Base.seven_fit H).1 S) ((Base.between_fit H).1 hx) ((Base.favors_fit H).1 lt)
        fun x' hx' => ?_⟩)
      obtain ⟨x', rfl⟩ := F.states.surjective x'
      have := none x' ((Base.between_fit H).2 hx')
      rwa [Base.favors_fit H, not_lt] at this

end ChainLaw.Plausibility
