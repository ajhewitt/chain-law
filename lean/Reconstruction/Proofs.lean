import Answers.Proofs.Consequences
import Answers.Proofs.Equator
import Answers.Proofs.Projections
import Answers.Proofs.Register
import Answers.Proofs.Unique
import Answers.Words.AllProjections
import Reconstruction.Proofs.Backward
import Reconstruction.Further
import Reconstruction.Limits
import Reconstruction.Proofs.Forward
import Reconstruction.Proofs.Limits.Almost
import Reconstruction.Proofs.Limits.Fields
import Reconstruction.Proofs.Limits.Machines
import Reconstruction.Proofs.Unique
import Reconstruction.Proofs.WhichWay
import Reconstruction.Results

/-!
# The reconstruction: the proofs

A proof for every statement of `Reconstruction/Results.lean`, `Reconstruction/Limits.lean` and `Reconstruction/Further.lean`, and the axioms
on which it rests: those of Lean and Mathlib.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw.Plausibility

variable {A : Type u} {R : Plausibility A} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem apply_eq (Qh : A → H →L[ℂ] H) (w : List A) (v : H) : World.apply Qh w v = apply Qh w v := by
  induction w generalizing v with
  | nil => rfl
  | cons Q w ih => exact ih _

variable [CompleteSpace H] {e : H} {Qh : A → H →L[ℂ] H}

/-- the probabilities of the projections -/
def Kinematics.world (K : R.Kinematics e Qh) : World A :=
  (allProj e K.unit).pull (fun Q => (⟨Qh Q, K.proj Q⟩ : Proj ℂ H)) R.no R.no_no fun Q => Subtype.ext (K.no Q)

theorem Kinematics.world_P (K : R.Kinematics e Qh) (w : List A) : K.world.P w = ‖apply Qh w e‖ ^ 2 := by
  have h : ∀ (w : List A) (v : H), World.apply (fun Q : Proj ℂ H => Q.1) (w.map fun Q => (⟨Qh Q, K.proj Q⟩ : Proj ℂ H)) v = apply Qh w v := by
    intro w
    induction w with
    | nil => intro v; rfl
    | cons Q w ih => intro v; exact ih _
  show ‖World.apply (fun Q : Proj ℂ H => Q.1) _ e‖ ^ 2 = _
  rw [h]

theorem Kinematics.order (K : R.Kinematics e Qh) (w v : List A) : R.ge w v ↔ K.world.P v ≤ K.world.P w := by
  rw [K.world_P, K.world_P]; exact K.born w v

theorem Kinematics.rep (K : R.Kinematics e Qh) {W : World A} (no : W.no = R.no) (h : ∀ w, W.P w = ‖apply Qh w e‖ ^ 2) :
    World.Rep W e Qh where
  unit := K.unit
  proj := K.proj
  no Q := by rw [no]; exact K.no Q
  born w := by rw [h, apply_eq]
  dense := by simp only [apply_eq]; exact K.dense
  ray w hw := by rw [apply_eq] at hw ⊢; exact K.ray w hw

theorem Kinematics.fit (K : R.Kinematics e Qh) : Fit R K.world :=
  fit_of_order rfl K.order (K.rep (W := K.world) rfl K.world_P).one

/-- the premises hold for projections -/
theorem Kinematics.premises (K : R.Kinematics e Qh) : R.Ranks ∧ R.AddsUp ∧ ∃ ans, Asks ans ∧ R.Premise1 ans ∧ R.Premise2 ans := by
  have r := K.rep (W := K.world) rfl K.world_P
  have F := K.fit
  have e : F.ask (fun x => r.ans (F.states x)) = r.ans := funext fun s => by
    show r.ans (F.states (F.states.symm s)) = _; rw [Equiv.apply_symm_apply]
  have one := F.of_one (fun w v h => (K.order w v).2 h.ge) r.one
  refine ⟨ranks_of_order rfl K.order (r.ans (World.own _)), addsUp_of_order F K.order, fun x => r.ans (F.states x), one.certain, one.chain,
    F.agree_of_two K.order ?_ ?_⟩
  · rw [e]; exact r.one
  · rw [e]; exact r.two K.three

omit [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- the space comes out -/
theorem Own.kinematics [R.Ranked] {ans : R.State → A} (H1 : R.Own ans) (ad : R.AddsUp) {a b c y z s t : R.State}
    (S : Seven ans a b c y z s t) (agree : (∃ x, Between ans a c x) →
      (∃ x, Between ans a c x ∧ ¬ x.1 (row ans z y b s t x) (row ans y z b s t x)) ∧
        ∀ x, Between ans a c x → x.1 (row ans y z b s t x) (row ans z y b s t x)) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (e : H) (Qh : A → H →L[ℂ] H),
      R.Kinematics e Qh := by
  obtain ⟨W, F, ord, one, two⟩ := H1.exists_numbers ad S agree
  obtain ⟨H, _, _, _, e, Qh, r, hr⟩ := World.premises_iff.1 ⟨_, one, two⟩
  have no := F.no
  refine ⟨H, _, _, _, e, Qh, ⟨hr, r.unit, r.proj, fun Q => by rw [← no]; exact r.no Q, fun w v => ?_, ?_, fun w hw => ?_⟩⟩
  · rw [ord, r.born, r.born, apply_eq, apply_eq]
  · have := r.dense; simp only [apply_eq] at this; exact this
  · rw [← apply_eq] at hw ⊢; exact r.ray w hw

/-- the probabilities of a ranking -/
theorem Kinematics.probabilities_iff (K : R.Kinematics e Qh) (P : List A → ℝ) :
    R.Probabilities P ↔ ∀ w, P w = ‖apply Qh w e‖ ^ 2 := by
  constructor
  · intro h w
    rw [← K.world_P]
    exact (K.rep (W := K.world) rfl K.world_P).probabilities_unique h.nonneg h.nil h.split
      (fun w v k => (h.order w v).1 ((K.order w v).2 k)) K.three w
  · intro h
    refine ⟨fun w => by rw [h]; positivity, by rw [h]; show ‖e‖ ^ 2 = 1; rw [K.unit, one_pow], fun w Q => ?_, fun w v => ?_⟩
    · simp only [h, ← K.world_P]; exact K.world.split w Q
    · rw [h, h]; exact K.born w v

end ChainLaw.Plausibility

namespace Reconstruction

open ChainLaw ChainLaw.Plausibility

theorem space_proved : space.{u} := by
  intro A R
  constructor
  · rintro ⟨K, ad, ans, asks, H1, H2⟩
    have H : R.Own ans := ⟨asks, H1⟩
    have := H.ranked K H2
    obtain ⟨a, b, c, y, z, s, t, S, h⟩ := H2
    exact H.kinematics ad S (agree_of_all h)
  · rintro ⟨H, _, _, _, e, Qh, K⟩
    exact K.premises

theorem born_proved : born.{u} := fun _ _ _ _ _ _ _ _ K => K.probabilities_iff

theorem states_proved : states.{u} := by
  intro A R H _ _ _ e Qh K
  have r := K.rep (W := K.world) rfl K.world_P
  have F := K.fit
  obtain ⟨ψ, h1, h2, h3, h4⟩ := r.born_luders
  refine ⟨fun x => ψ (F.states x), fun x => h1 _, fun x y h => F.states.injective (h4 _ _ h), fun x v v' => ?_, fun x v y => ?_⟩
  · rw [F.order K.order, h2, h2, apply_eq, apply_eq]
  · rw [F.leads_iff, h3]; simp only [apply_eq]

theorem unique_proved : unique.{u} := by
  intro A R H _ _ _ H₁ _ _ _ e e₁ Qh Qh₁ K K₁
  have h : ∀ w, K.world.P w = ‖apply Qh₁ w e₁‖ ^ 2 := by
    refine (K₁.probabilities_iff _).1 ((K.probabilities_iff _).2 K.world_P)
  exact World.Rep.unique (K.rep (W := K.world) rfl K.world_P) (K₁.rep (W := K.world) rfl h)

theorem occurs_proved : occurs.{u} := by
  intro H _ _ _ e he hr
  have r := allProj_rep (𝕜 := ℂ) e he
  refine ⟨Proj ℂ H, (allProj (𝕜 := ℂ) e he).ranking, Subtype.val, ⟨hr, he, fun Q => Q.2, fun _ => rfl, fun w v => ?_, ?_, fun w hw => ?_⟩,
    fun P hP => ⟨⟨P, hP⟩, rfl⟩⟩
  · show (allProj (𝕜 := ℂ) e he).P v ≤ (allProj (𝕜 := ℂ) e he).P w ↔ _
    rw [r.born, r.born, apply_eq, apply_eq]
  · have := r.dense; simp only [apply_eq] at this; exact this
  · have h : World.apply (fun Q : Proj ℂ H => Q.1) w e = apply (fun Q : Proj ℂ H => Q.1) w e := apply_eq _ w e
    have k := r.ray w (by rw [h]; exact hw)
    rwa [h] at k

theorem minimal_proved : minimal := by
  intro k
  cases k with
  | sameEnd => exact ⟨_, _, Three.minimalT⟩
  | transitive => exact ⟨_, _, Three.minimalL⟩
  | start => exact ⟨_, _, Three.minimalS⟩
  | again => exact ⟨_, _, Three.minimalCoin⟩
  | reverse => exact ⟨_, _, Three.minimalR⟩
  | addsUp => exact ⟨_, _, Three.minimalPower⟩
  | asks => exact ⟨_, _, Three.minimalLeft⟩
  | premise1 => exact ⟨_, _, Three.minimalAnew⟩
  | premise2 => exact minimalReal

theorem other_numbers_proved : other_numbers := ChainLaw.Plausibility.other_numbers_proved

theorem all_compared_proved : all_compared.{u} := fun _ _ _ K asks H1 H2 => by
  have := (Own.mk asks H1).ranked K H2
  exact Plausibility.total

theorem further_answers_proved : further_answers.{u} := fun _ _ _ K asks H1 H2 w Q => by
  have := (Own.mk asks H1).ranked K H2
  exact Plausibility.cost w Q

theorem exclusion_mutual_proved : exclusion_mutual.{u} := fun _ _ _ K asks H1 H2 _ _ h => by
  have H := Own.mk asks H1
  have := H.ranked K H2
  exact H.symm h

theorem round_trips_proved : round_trips.{u} := fun _ _ _ K asks H1 H2 _ _ y z ab hy hz p => by
  have H := Own.mk asks H1
  have := H.ranked K H2
  exact H.returns ab (ys := [y, z]) (by simp [(H.between_iff.1 hy).2.2, (H.between_iff.1 hz).2.2]) p

theorem makes_up_proved : makes_up.{u} := fun _ _ _ K ad asks H1 H2 _ _ _ _ hu hv k ht => by
  have H := Own.mk asks H1
  have := H.ranked K H2
  exact H.makes_up ad hu hv k ht

theorem what_follows_proved : what_follows.{u} := by
  intro A R ans K ad asks H1 H2 x y u v w hu hv hw
  have H := Own.mk asks H1
  have := H.ranked K H2
  obtain ⟨a, b, c, _, _, _, _, S, -⟩ := H2
  exact H.continues ad hv hu (y.leads_after w hw) (H.costly (H.two_of_three ⟨a, b, c, S.1⟩))

theorem all_round_trips_proved : all_round_trips.{u} := by
  intro A R ans K ad asks H1 H2 a b c ab ac bc L₁ L₂ T1 T2 x hx
  have H := Own.mk asks H1
  have := H.ranked K H2
  obtain ⟨a', b', c', y, z, s, t, S, h⟩ := H2
  obtain ⟨W, F, -, one, two⟩ := H.exists_numbers ad S (agree_of_all h)
  have row := (one.complex_row (World.premises_iff.1 ⟨_, one, two⟩) ((F.excludes_iff ans _ _).1 ab) ((F.excludes_iff ans _ _).1 ac)
    ((F.excludes_iff ans _ _).1 bc)).2
  have ex : ∀ {L₁ L₂}, World.Excursion (F.ask ans) (F.states a) (F.states b) L₁ → World.Excursion (F.ask ans) (F.states a) (F.states b) L₂ →
      ∃ s, Leads x (L₁ ++ L₂) s ∧ Leads x (L₂ ++ L₁) s := fun E1 E2 =>
    (F.same_iff _ _ _).2 (row _ _ E1 E2 _ ((F.between_iff ans _ _ _).1 hx).1)
  rcases F.long_trip H ab T1 with rfl | E1 <;> rcases F.long_trip H ab T2 with rfl | E2
  · exact ⟨x, .nil x, .nil x⟩
  · obtain ⟨s, h, -⟩ := ex E2 E2
    exact ⟨_, x.leads_after _ (State.Possible.left h.1), by simpa using x.leads_after _ (State.Possible.left h.1)⟩
  · obtain ⟨s, h, -⟩ := ex E1 E1
    exact ⟨_, by simpa using x.leads_after _ (State.Possible.left h.1), x.leads_after _ (State.Possible.left h.1)⟩
  · exact ex E1 E2

theorem none_disagrees_proved : none_disagrees.{u} := by
  intro A R ans K ad asks H1
  have H := Own.mk asks H1
  constructor
  · intro H2
    have := H.ranked K H2
    obtain ⟨a, b, c, y, z, s, t, S, h⟩ := H2
    obtain ⟨W, F, -, one, -⟩ := H.exists_numbers ad S (agree_of_all h)
    exact ⟨a, b, c, y, z, s, t, S, agree_of_all h (F.exists_third one S)⟩
  · rintro ⟨a, b, c, y, z, s, t, S, h⟩
    have := H.ranked_of K S
    obtain ⟨W, F, ord, one, two⟩ := H.exists_numbers ad S fun _ => h
    exact F.agree_of_two ord one two

end Reconstruction

#print axioms Reconstruction.space_proved
#print axioms Reconstruction.born_proved
#print axioms Reconstruction.states_proved
#print axioms Reconstruction.unique_proved
#print axioms Reconstruction.occurs_proved
#print axioms Reconstruction.minimal_proved
#print axioms Reconstruction.other_numbers_proved
#print axioms Reconstruction.all_compared_proved
#print axioms Reconstruction.further_answers_proved
#print axioms Reconstruction.exclusion_mutual_proved
#print axioms Reconstruction.round_trips_proved
#print axioms Reconstruction.makes_up_proved
#print axioms Reconstruction.what_follows_proved
#print axioms Reconstruction.all_round_trips_proved
#print axioms Reconstruction.none_disagrees_proved
