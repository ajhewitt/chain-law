import Answers.Further
import Answers.Limits
import Answers.Proofs.Ball
import Answers.Proofs.BallThree
import Answers.Proofs.CoinAndSource
import Answers.Proofs.Consequences
import Answers.Proofs.Densities
import Answers.Proofs.Entangled
import Answers.Proofs.Equator
import Answers.Proofs.HilbertSpace
import Answers.Proofs.Interference
import Answers.Proofs.Mixture
import Answers.Proofs.Noise
import Answers.Proofs.QuatForm
import Answers.Proofs.QuatRep
import Answers.Proofs.Qubit
import Answers.Proofs.QubitAlone
import Answers.Proofs.RationalWorld
import Answers.Proofs.Register
import Answers.Proofs.SaysMore
import Answers.Proofs.SideBySide
import Answers.Proofs.Source
import Answers.Proofs.SystemsMore
import Answers.Proofs.WhichWay

/-!
# Answers: the proofs

For every statement `foo` of `Results.lean`, `Further.lean` and `Limits.lean` the theorem `foo_proved` proves
it.  The work is done in the folder `Answers/Proofs/` and in `Shared/Table/`.  At the end Lean prints the axioms
that each proof uses.
-/

set_option autoImplicit false

universe u

open scoped InnerProductSpace Quaternion

namespace Answers

open ChainLaw ChainLaw.World

theorem hilbert_space_proved : hilbert_space.{u} := fun _ _ => World.premises_iff

theorem unique_proved : unique.{u} := by
  intro A W H _ _ _ H₁ _ _ _ e e₁ Qh Qh₁ R R₁
  exact Rep.unique R R₁

theorem born_luders_proved : born_luders.{u} := by
  intro A W H _ _ _ e Qh R
  exact R.born_luders

theorem consistent_proved : consistent.{u} := fun _ _ _ _ e he hr => allProj_has e he hr

theorem rational_numbers_proved : rational_numbers := ⟨_, _, Rational.rational_world⟩

theorem from_premise1_proved : from_premise1.{u} := by
  intro A W ans H h
  rcases H.space h with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))

theorem four_states_proved : four_states.{u} := fun _ _ _ H _ _ _ _ ab ac bc ad bd cd =>
  H.four ab ac bc ad bd cd

theorem quaternionic_spaces_proved : quaternionic_spaces.{u} := fun _ _ _ rt one mul =>
  quat_form rt one mul

theorem all_round_trips_proved : all_round_trips.{u} := fun _ _ _ H H2 _ _ _ ab ac bc => H.all_round_trips H2 ab ac bc

theorem all_agree_proved : all_agree.{u} := fun _ _ _ H => by
  have all := fun H2 => H.exists_agree H2
  refine ⟨⟨all, fun ⟨a, b, c, y, z, s, t, S, h⟩ => ?_⟩, ⟨fun H2 => ?_, fun ⟨_, _, _, _, _, _, _, S, ⟨x, hx, lt⟩, le⟩ => H.two_of_agree S hx lt le⟩⟩
  · obtain ⟨x, hx⟩ := H.exists_third S
    exact H.two_of_agree S hx (h x hx) fun x hx => (h x hx).le
  · obtain ⟨a, b, c, y, z, s, t, S, h⟩ := all H2
    obtain ⟨x, hx⟩ := H.exists_third S
    exact ⟨a, b, c, y, z, s, t, S, ⟨x, hx, h x hx⟩, fun x hx => (h x hx).le⟩

theorem what_order_tells_proved : what_order_tells.{u} := fun _ _ _ H _ _ _ ab ac bc => H.rows ab ac bc

theorem quaternions_occur_proved : quaternions_occur := by
  intro n hn e he
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h => by simp at h
  have h02 : (⟨0, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun h => by simp at h
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := fun h => by simp at h
  exact ⟨Quat.isQuaternionic h01 h02 h12 e he, _, Quat.one, Quat.three h01 h02 h12⟩

theorem octonions_occur_proved : octonions_occur := by
  obtain ⟨A, W, ans, h1, h3, hΦ, -⟩ := octonion_world
  exact ⟨A, W, ans, h1, h3, hΦ⟩

theorem no_three_states_proved : no_three_states.{u} := fun _ _ _ H h => H.pairs h

theorem pairs_are_arbitrary_proved : pairs_are_arbitrary.{u} := fun _ D _ _ h1 h2 =>
  D.exists_world h1 h2

theorem nothing_alone_proved : nothing_alone.{u} := fun _ _ _ H => H.nothing_alone_tfae

theorem qubit_law_proved : qubit_law.{u} := fun _ _ _ H _ _ hS => H.qubit_has_law hS

theorem qubit_of_dimension_five_proved : qubit_of_dimension_five := fun e he => Ball.ball e he

theorem qubit_of_dimension_three_proved : qubit_of_dimension_three.{u} := by
  intro A W H _ _ _ e Qh R g here elsewhere S q hq
  exact R.ball_three g S hq

theorem qubit_of_dimension_three_example_proved : qubit_of_dimension_three_example :=
  fun e he => World.qubit_alone e he

theorem one_way_closed_proved : one_way_closed.{u} := by
  intro A W ans H T u v Q h
  obtain ⟨_, _, _, _, _, _, R, -⟩ := World.premises_iff.1 ⟨ans, H, T⟩
  exact R.one_way u v Q h

theorem table_of_states_proved : table_of_states.{u} := by
  intro A W ans H Q R x y
  have run : ∀ {Q : A} {s : W.State}, Leads x [Q] s → ∃ h, s = x.run [Q] h := fun h =>
    leads_iff.1 h
  refine ⟨fun hy => ⟨fun s hs => ?_, H.prob_of_certain_zero hy x⟩, fun s hs => ?_, fun s hs => ?_,
    ⟨H.excludes_symm, H.excludes_symm⟩, H.no_certain_iff x Q, H.same_of_certain⟩
  · obtain ⟨h, rfl⟩ := run hs
    exact ⟨Premise1.run_certain x h, H.prob_of_certain hy x h⟩
  · obtain ⟨h, rfl⟩ := run hs
    exact ⟨H.prob_run x h, H.run_of_certain x⟩
  · obtain ⟨h, rfl⟩ := run hs
    exact (H.certain y _).1 (Premise1.run_certain x h)

theorem symmetric_proved : symmetric.{u} := by
  intro A W ans H h x y
  have h' : H.table.Three := h
  exact h'.sym x y

theorem three_ways_proved : three_ways.{u} := fun _ _ _ H _ _ _ _ y cu ct ut hx =>
  H.three_ways cu ct ut hx y

theorem law_of_sequences_proved : law_of_sequences.{u} := fun _ _ _ h => World.premise1_iff h

theorem no_order_proved : no_order.{u} := fun _ _ _ H Q R => ⟨H.noOrder_iff_unspoilt Q R, H.noOrder_of_certain⟩

theorem hurwitz_proved : hurwitz.{u} := by
  intro K _ _ C
  rcases C.hurwitz with ⟨F, s⟩ | ⟨F, s⟩ | ⟨F, s⟩ | ⟨F, s⟩
  · exact Or.inl ⟨LinearIsometryEquiv.ofSurjective F.f s, F.map_one, F.map_mul⟩
  · exact Or.inr (Or.inl ⟨LinearIsometryEquiv.ofSurjective F.f s, F.map_one, F.map_mul⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨LinearIsometryEquiv.ofSurjective F.f s, F.map_one, F.map_mul⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨LinearIsometryEquiv.ofSurjective F.f s, F.map_one, F.map_mul⟩))

theorem know_or_change_proved : know_or_change.{u} := by
  intro A W ans H x Q h
  rw [H.know_or_change x h, leads_iff]
  exact ⟨fun k => ⟨h, k.symm⟩, fun ⟨_, k⟩ => k.symm⟩

theorem cost_proved : cost.{u} := fun _ _ _ H _ _ _ _ hQ h hs => H.cost hQ h hs

theorem how_much_changes_proved : how_much_changes.{u} := by
  intro A W ans H h3 x t s Q ht hs
  obtain ⟨h, rfl⟩ := leads_iff.1 ht
  obtain ⟨h', rfl⟩ := leads_iff.1 hs
  intro p a b
  have sym : ∀ x y, p x y = p y x := Table.Three.sym (T := H.table) h3
  have e0 : a + b = 1 := x.prob_one Q
  have e1 : p x (x.run [Q] h) = a := H.prob_run x h
  have e2 : p x (x.run [W.no Q] h') = b := H.prob_run x h'
  have e3 : ∀ z, p z z = 1 := H.self
  have e4 : p (x.run [W.no Q] h') (x.run [Q] h) = 0 :=
    (H.no_certain_iff _ Q).1 (Premise1.run_certain x h') _ (Premise1.run_certain x h)
  rw [sym (x.run [Q] h) x, sym (x.run [W.no Q] h') x, sym (x.run [Q] h) (x.run [W.no Q] h'), e1, e2,
    e4, e3, e3, e3]
  have : b = 1 - a := by linarith
  rw [this]; ring

theorem interference_proved : interference.{u} := by
  intro A W ans H T u v Q
  obtain ⟨_, _, _, _, _, _, R, -⟩ := World.premises_iff.1 ⟨ans, H, T⟩
  exact R.interference u v Q

theorem mixtures_proved : mixtures.{u} := by
  intro A W H _ _ _ _ e Qh R u Q
  exact R.mixtures u Q

theorem noisy_source_proved : noisy_source.{u} := fun _ _ c h0 h => World.after c h0 h

theorem noise_proved : noise.{u} := by
  intro H₁ _ _ _ H₂ _ _ _ N h0 h1 f g hf hg fg
  exact ChainLaw.noise N h0 h1 f g hf hg fg

theorem two_systems_proved : two_systems.{u} := by
  intro A W H _ _ _ e Qh R g here elsewhere S
  exact R.two_systems_iff g S

theorem two_systems_finite_proved : two_systems_finite.{u} := by
  intro A W H _ _ _ _ e Qh R g here elsewhere S
  have h := R.fixes_of_finite g S
  exact ⟨R.tensor_of_fixes g S h, h⟩

theorem tensor_products_proved : tensor_products.{u} := by
  intro A W H _ _ _ e Qh R g here elsewhere h
  exact R.tensor_split g h

theorem two_systems_density_proved : two_systems_density.{u} := by
  intro A W H₁ _ _ _ H₂ _ _ _ H _ _ _ e Qh R U here M hM
  exact R.density U here M hM

theorem source_in_a_state_proved : source_in_a_state.{u} :=
  fun _ _ S here elsewhere closed free twin c W' pos no after ans certain same =>
    source_premise1 S here elsewhere closed free twin c pos W' no after ans certain same

theorem source_of_the_chain_law_proved : source_of_the_chain_law.{u} := fun _ _ S here elsewhere closed free twin =>
  source_chainLaw S here elsewhere closed free twin

theorem entangled_pair_proved : entangled_pair := fun _ hn => entangled hn

theorem symmetries_proved : symmetries.{u} := by
  intro A W H _ _ _ e Qh R g hno f hp
  exact R.symmetry g hno f hp

theorem one_kinematics_proved : one_kinematics.{u} := by
  intro A W H _ _ _ e Qh R g A' W' H' _ _ _ e' Qh' R' g' ⟨U⟩
  exact R.one_kinematics g R' g' U

theorem questions_taken_apart_proved : questions_taken_apart.{u} := by
  intro A W
  constructor
  · rintro ⟨ans, h⟩
    have a : ∀ x y : W.State, (∀ Q, x.prob [Q] = 1 → y.prob [Q] = 1) → x = y := fun x y k =>
      ((h x y).1 (k _ ((h x x).2 rfl))).symm
    exact ⟨a, fun x => ⟨ans x, fun y => ⟨fun k Q hQ => by rw [(h x y).1 k]; exact hQ, fun k =>
      k _ ((h x x).2 rfl)⟩⟩⟩
  · rintro ⟨a, b⟩
    choose ans h using b
    exact ⟨ans, fun x y => ⟨fun k => (a x y ((h x y).1 k)).symm, fun k => (h x y).2 fun Q hQ => by
      rw [k]; exact hQ⟩⟩

theorem needed_free_proved : needed_free.{u} := fun _ D _ _ h1 h2 =>
  ⟨_, D.register _, Pairs.ask, Pairs.look, D.register_works h1 h2⟩

theorem needed_together_proved : needed_together.{u} := by
  intro X D e z h1 h2
  obtain ⟨a, b, c, d, f, g⟩ := SideBySide.qubits D h1 h2
  exact ⟨_, _, Sum.inl, Sum.inr, a, b, c, f, d, g⟩

theorem needed_chain_proved : needed_chain := by
  let H := EuclideanSpace ℂ (Fin 3)
  let f : Fin 3 → H := fun i => EuclideanSpace.single i 1
  have n : ∀ i, ‖f i‖ = 1 := fun i => by
    show ‖EuclideanSpace.single i (1 : ℂ)‖ = 1
    rw [PiLp.norm_single]; simp
  have o : ∀ {i j}, i ≠ j → ⟪f i, f j⟫_ℂ = 0 := by
    intro i j h
    show ⟪EuclideanSpace.single i (1 : ℂ), EuclideanSpace.single j (1 : ℂ)⟫_ℂ = 0
    rw [EuclideanSpace.inner_single_left]; simp [h]
  have F : SaysMore.Frame (f 0) (f 1) (f 2) :=
    ⟨n 0, n 1, n 2, o (by decide), o (by decide), o (by decide)⟩
  have c1 := SaysMore.not_settled F (f 0) (n 0)
  obtain ⟨ans, own, two⟩ := SaysMore.exists_two F (f 0) (n 0)
  refine ⟨_, SaysMore.world F (f 0) (n 0), ans, fun x y => own x y, two, fun cl => c1 ?_⟩
  have O := (World.premise1_iff fun x y => own x y).2 cl
  exact fun x Q hQ => leads_iff.2 ⟨by rw [hQ]; exact one_pos, (O.run_of_certain x hQ).symm⟩

theorem needed_questions_proved : needed_questions.{u} := fun _ _ _ _ e f he hf ef =>
  mixture e f he hf ef

theorem needed_order_proved : needed_order.{u} := fun _ _ _ _ e he hr => real_world e he hr

theorem needed_exchange_proved : needed_exchange := by
  obtain ⟨A, W, ans, H, h3, h, no2, -⟩ := Quat.quat_world
  exact ⟨A, W, ans, H, h3, h, no2⟩

theorem needed_again_proved : needed_again.{u} := fun _ W _ H => ⟨W.withCoin, World.coin H⟩

theorem no_law_alone_proved : no_law_alone := by
  obtain ⟨ans, h⟩ := odd_world
  exact ⟨_, _, ans, h⟩

end Answers

/-! ### The axioms on which the proofs rest -/

#print axioms Answers.hilbert_space_proved
#print axioms Answers.unique_proved
#print axioms Answers.born_luders_proved
#print axioms Answers.consistent_proved
#print axioms Answers.rational_numbers_proved
#print axioms Answers.from_premise1_proved
#print axioms Answers.four_states_proved
#print axioms Answers.quaternionic_spaces_proved
#print axioms Answers.all_round_trips_proved
#print axioms Answers.all_agree_proved
#print axioms Answers.what_order_tells_proved
#print axioms Answers.quaternions_occur_proved
#print axioms Answers.octonions_occur_proved
#print axioms Answers.no_three_states_proved
#print axioms Answers.pairs_are_arbitrary_proved
#print axioms Answers.nothing_alone_proved
#print axioms Answers.qubit_law_proved
#print axioms Answers.qubit_of_dimension_five_proved
#print axioms Answers.qubit_of_dimension_three_proved
#print axioms Answers.qubit_of_dimension_three_example_proved
#print axioms Answers.one_way_closed_proved
#print axioms Answers.table_of_states_proved
#print axioms Answers.symmetric_proved
#print axioms Answers.three_ways_proved
#print axioms Answers.law_of_sequences_proved
#print axioms Answers.no_order_proved
#print axioms Answers.hurwitz_proved
#print axioms Answers.know_or_change_proved
#print axioms Answers.cost_proved
#print axioms Answers.how_much_changes_proved
#print axioms Answers.interference_proved
#print axioms Answers.mixtures_proved
#print axioms Answers.noisy_source_proved
#print axioms Answers.noise_proved
#print axioms Answers.two_systems_proved
#print axioms Answers.two_systems_finite_proved
#print axioms Answers.tensor_products_proved
#print axioms Answers.two_systems_density_proved
#print axioms Answers.source_of_the_chain_law_proved
#print axioms Answers.source_in_a_state_proved
#print axioms Answers.entangled_pair_proved
#print axioms Answers.symmetries_proved
#print axioms Answers.one_kinematics_proved
#print axioms Answers.questions_taken_apart_proved
#print axioms Answers.needed_free_proved
#print axioms Answers.needed_together_proved
#print axioms Answers.needed_chain_proved
#print axioms Answers.needed_questions_proved
#print axioms Answers.needed_order_proved
#print axioms Answers.needed_exchange_proved
#print axioms Answers.needed_again_proved
#print axioms Answers.no_law_alone_proved
