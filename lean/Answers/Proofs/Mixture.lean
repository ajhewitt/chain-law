import Answers.Proofs.Answers
import Answers.Proofs.Projections
import Answers.Words.Notions
import Shared.Table.Changes

/-!
# A question for every state is needed, and what a question changes

* `Answers.needed_questions`: with all projections as answers, and a mixture of two states at the
  start, the chain law holds in the form of `Answers.law_of_sequences`, but no answer belongs to the own state.
* `Answers.know_or_change`: an answer changes nothing exactly if it was certain.  The square of the length of what a question changes is the product of the probabilities of its two answers.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw

namespace World

variable {A : Type*} {W : World A} {ans : W.State → A}

/-- **To know or to change**: a possible answer is certain if and only if it leaves the state as it
    was. -/
theorem Premise1.know_or_change (H : W.Premise1 ans) (x : W.State) {Q : A} (h : 0 < x.prob [Q]) :
    x.prob [Q] = 1 ↔ x.run [Q] h = x := by
  constructor
  · exact H.run_of_certain x
  · intro k; have := run_certain x h; rwa [k] at this

/-- **What the question changes**, as a vector of the space `F` spanned by the functions
    `y ↦ p(x, y)`, has the squared length `p(x, Q) p(x, Q')`. -/
theorem Premise1.change_sq (H : W.Premise1 ans) (h3 : W.ThreeStates ans) (x : W.State) {Q : A}
    (h : 0 < x.prob [Q]) (h' : 0 < x.prob [W.no Q]) :
    let T := H.table
    let g := T.f x - x.prob [Q] • T.f (x.run [Q] h) - x.prob [W.no Q] • T.f (x.run [W.no Q] h')
    (show T.Three from h3).pair g g = x.prob [Q] * x.prob [W.no Q] := by
  intro T g
  have k : T.Three := h3
  have a := x.prob_one Q
  have e1 : T.p x (x.run [Q] h) = x.prob [Q] := H.prob_run x h
  have e2 : T.p x (x.run [W.no Q] h') = x.prob [W.no Q] := H.prob_run x h'
  have e3 : T.p (x.run [Q] h) (x.run [W.no Q] h') = 0 :=
    T.symm0 ((H.no_certain_iff _ Q).1 (run_certain x h') _ (run_certain x h))
  show k.pair g g = _
  simp only [g, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, k.pair_f, smul_eq_mul]
  show _ = _
  simp only [Table.f_apply, T.self, e1, e2, e3, k.sym (x.run [Q] h) x, k.sym (x.run [W.no Q] h') x,
    k.sym (x.run [W.no Q] h') (x.run [Q] h)]
  have : x.prob [W.no Q] = 1 - x.prob [Q] := by linarith
  rw [this]; ring

end World

variable {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **(1) needs a question for every state.**  Let all projections be answers, and let the own state
    be a mixture of two states that exclude one another.  Then the chain law holds without a word
    about states, but there is no choice of answers for the states with (1). -/
theorem mixture (e f : H) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (ef : ⟪e, f⟫_𝕜 = 0) :
    (World.mix (allProj (𝕜 := 𝕜) e he) (allProj f hf) rfl).ChainLaw ∧
      ¬ ∃ ans, (World.mix (allProj (𝕜 := 𝕜) e he) (allProj f hf) rfl).Premise1 ans := by
  let op : Proj 𝕜 H → H →L[𝕜] H := fun Q => Q.1
  let P : H → List (Proj 𝕜 H) → ℝ := fun v w => ‖World.apply op w v‖ ^ 2
  have hP : ∀ w, (World.mix (allProj (𝕜 := 𝕜) e he) (allProj f hf) rfl).P w = (P e w + P f w) / 2 :=
    fun w => rfl
  have pos : ∀ v w, 0 ≤ P v w := fun v w => by positivity
  constructor
  · intro Q R h w
    -- `R (1 - Q) = 0`
    have z : ∀ v : H, R.1 ((1 - Q.1) v) = 0 := by
      intro v
      obtain ⟨w, c, hv⟩ := reached (𝕜 := 𝕜) e he v
      have h1 := h w
      rw [hP] at h1
      have h2 : P e (w ++ [(World.mix (allProj (𝕜 := 𝕜) e he) (allProj f hf) rfl).no Q, R]) = 0 := by
        have := pos e (w ++ [(World.mix (allProj (𝕜 := 𝕜) e he) (allProj f hf) rfl).no Q, R])
        have := pos f (w ++ [(World.mix (allProj (𝕜 := 𝕜) e he) (allProj f hf) rfl).no Q, R])
        linarith
      simp only [P] at h2
      rw [World.apply_append] at h2
      have h3 : R.1 ((1 - Q.1) (World.apply op w e)) = 0 :=
        norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h2)
      rw [hv, map_smul, map_smul]
      show c • R.1 ((1 - Q.1) (World.apply op w e)) = 0
      rw [h3, smul_zero]
    have z' : ∀ v : H, R.1 (Q.1 v) = R.1 v := by
      intro v
      have := z v
      have e1 : (1 - Q.1) v = v - Q.1 v := rfl
      rw [e1, map_sub, sub_eq_zero] at this; exact this.symm
    have same : ∀ v, P v (w ++ [Q, R]) = P v (w ++ [R]) := by
      intro v
      simp only [P]
      rw [World.apply_append, World.apply_append]
      show ‖R.1 (Q.1 _)‖ ^ 2 = ‖R.1 _‖ ^ 2
      rw [z']
    rw [hP, hP, same, same]
  · -- for any world with these probabilities
    suffices key : ∀ M : World (Proj 𝕜 H), (∀ w, M.P w = (P e w + P f w) / 2) → ¬ ∃ ans, M.Premise1 ans from
      key _ hP
    rintro M hM ⟨ans, O⟩
    let Q := ans (World.own M)
    have c : M.P [Q] = 1 := O.self (World.own M)
    have n1 : ∀ v : H, ‖v‖ = 1 → ‖Q.1 v‖ ^ 2 ≤ 1 := by
      intro v hv
      have := proj_sq Q.2 v; have := sq_nonneg ‖(1 - Q.1) v‖
      rw [hv] at *; linarith
    have fix : ∀ v : H, ‖v‖ = 1 → ‖Q.1 v‖ ^ 2 = 1 → Q.1 v = v := by
      intro v hv h
      have a := proj_sq Q.2 v
      rw [h, hv] at a
      have : ‖(1 - Q.1) v‖ ^ 2 = 0 := by linarith
      have h0 : (1 - Q.1) v = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
      have : v - Q.1 v = 0 := h0
      exact (sub_eq_zero.1 this).symm
    have c' : (‖Q.1 e‖ ^ 2 + ‖Q.1 f‖ ^ 2) / 2 = 1 := (hM [Q]).symm.trans c
    have a1 := n1 e he
    have a2 := n1 f hf
    have fe := fix e he (by linarith)
    have ff := fix f hf (by linarith)
    -- the question for the state `e + f`
    have ee : ⟪e, e⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; simp
    have ff1 : ⟪f, f⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, hf]; simp
    have fe0 : ⟪f, e⟫_𝕜 = 0 := by rw [← inner_conj_symm, ef, map_zero]
    let u := e + f
    have nu : ‖u‖ ^ 2 = 2 := by
      show ‖e + f‖ ^ 2 = 2
      rw [norm_add_sq (𝕜 := 𝕜), ef, he, hf]; simp; norm_num
    let B : Proj 𝕜 H := onRay u
    have hB : ∀ w : H, B.1 w = (⟪u, w⟫_𝕜 / ((‖u‖ ^ 2 : ℝ) : 𝕜)) • u :=
      fun w => Submodule.starProjection_singleton 𝕜 w
    have two : ((2 : ℝ) : 𝕜) = 2 := by norm_cast
    have Be : B.1 e = (2 : 𝕜)⁻¹ • u := by
      rw [hB, nu, two]; congr 1
      show ⟪e + f, e⟫_𝕜 / 2 = _
      rw [inner_add_left, ee, fe0, add_zero, one_div]
    have Bf : B.1 f = (2 : 𝕜)⁻¹ • u := by
      rw [hB, nu, two]; congr 1
      show ⟪e + f, f⟫_𝕜 / 2 = _
      rw [inner_add_left, ef, ff1, zero_add, one_div]
    have n2 : ‖(2 : 𝕜)⁻¹ • u‖ ^ 2 = 1 / 2 := by
      rw [norm_smul, mul_pow, nu, norm_inv, RCLike.norm_ofNat]; norm_num
    have PB : M.P [B] = 1 / 2 := by
      rw [hM]
      show (‖B.1 e‖ ^ 2 + ‖B.1 f‖ ^ 2) / 2 = 1 / 2
      rw [Be, Bf, n2]; norm_num
    have Qu : Q.1 u = u := by show Q.1 (e + f) = e + f; rw [map_add, fe, ff]
    have PBQ : M.P [B, Q] = 1 / 2 := by
      rw [hM]
      show (‖Q.1 (B.1 e)‖ ^ 2 + ‖Q.1 (B.1 f)‖ ^ 2) / 2 = 1 / 2
      rw [Be, Bf, map_smul, Qu, n2]; norm_num
    have pB : 0 < (World.own M).prob [B] := by show 0 < M.P [B]; rw [PB]; norm_num
    have cy : ((World.own M).run [B] pB).prob [Q] = 1 := by
      rw [World.State.run_prob]
      show M.P [B, Q] / M.P [B] = 1
      rw [PBQ, PB]; norm_num
    have eq := (O.certain (World.own M) _).1 cy
    have k := World.Premise1.run_certain (World.own M) pB
    rw [eq] at k
    have : M.P [B] = 1 := k
    rw [PB] at this; norm_num at this

end ChainLaw
