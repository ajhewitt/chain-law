import Answers.Proofs.Commute
import Answers.Proofs.Partners

/-!
# A qubit and nothing else

`Answers.qubit_of_dimension_three_example`: all projections of a space of dimension two, with only
the trivial questions elsewhere.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw.World

variable {A : Type*} {W : World A} {ans : W.State → A}

/-- An answer that is not trivial is certain in some state, and so is its no. -/
theorem sides_of (O : W.Premise1 ans) {Q : A} (h : ¬ W.Trivial Q) :
    (∃ x : W.State, x.prob [Q] = 1) ∧ ∃ y : W.State, y.prob [W.no Q] = 1 := by
  unfold Trivial at h
  push Not at h
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  constructor
  · have p : 0 < y.prob [Q] := lt_of_le_of_ne (y.prob_nonneg _) (Ne.symm hy)
    exact ⟨_, Premise1.run_certain y p⟩
  · have p : 0 < x.prob [W.no Q] := by
      have a := x.prob_one Q
      have b := lt_of_le_of_ne (x.prob_le_one [Q]) hx
      linarith
    exact ⟨_, Premise1.run_certain x p⟩

/-- An answer that is not trivial is open in some state. -/
theorem open_of (O : W.Premise1 ans) {Q : A} (h : ¬ W.Trivial Q) : ∃ v : W.State, OpenIn v Q := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := sides_of O h
  have xy : O.table.p x y = 0 := O.prob_of_certain_zero hy x ((x.no_iff Q).2 hx)
  obtain ⟨v, -, vx, vy⟩ := O.table.third xy
  refine ⟨v, lt_of_le_of_ne (v.prob_nonneg _) fun k => vx (O.prob_of_certain_zero hx v k.symm),
    lt_of_le_of_ne (v.prob_nonneg _) fun k => vy (O.prob_of_certain_zero hy v k.symm)⟩

open Classical in
/-- **If no three states exclude one another, all questions that are not trivial form a qubit.** -/
theorem all_qubit (O : W.Premise1 ans) (h3 : ¬ W.ThreeStates ans) {Q₀ : A} (h0 : ¬ W.Trivial Q₀) :
    ∃ q, W.Qubit {Y | Y ∈ Set.univ ∧ ¬ W.Trivial Y} q := by
  have single : ∀ {Y : A}, ¬ W.Trivial Y → ∀ x x' : W.State, x.prob [Y] = 1 → x'.prob [Y] = 1 → x = x' := by
    intro Y hY x x' hx hx'
    by_contra ne
    obtain ⟨-, y, hy⟩ := sides_of O hY
    exact h3 (O.three_of hx hx' ne hy)
  refine ⟨fun Y Z => if h : ∃ x : W.State, x.prob [Y] = 1 then (Classical.choose h).prob [Z] else 0,
    ⟨fun Y hY => ⟨trivial, fun k => hY.2 ?_⟩, fun Y hY => open_of O hY.2, ?_, ?_⟩⟩
  · rcases k with k | k
    · exact Or.inr fun x => (x.iff_no Y).1 (k x)
    · exact Or.inl fun x => (x.no_iff Y).1 (k x)
  · obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := sides_of O h0
    have xy : O.table.p x y = 0 := O.prob_of_certain_zero hy x ((x.no_iff Q₀).2 hx)
    obtain ⟨v, -, vx, vy⟩ := O.table.third xy
    have nx : ¬ W.Trivial (ans x) := by
      rintro (k | k)
      · have := k y; rw [show y.prob [ans x] = 0 from O.table.symm0 xy] at this; norm_num at this
      · have := k x; rw [O.self] at this; norm_num at this
    have nv : ¬ W.Trivial (ans v) := by
      rintro (k | k)
      · have e1 := (O.certain v x).1 (k x)
        have e2 := (O.certain v y).1 (k y)
        rw [← e1] at e2
        have := O.self x
        rw [e2] at xy
        rw [show x.prob [ans x] = 0 from xy] at this; norm_num at this
      · have := k v; rw [O.self] at this; norm_num at this
    refine ⟨ans x, ⟨trivial, nx⟩, ans v, ⟨trivial, nv⟩, ?_⟩
    rintro (⟨k, -⟩ | ⟨k, -⟩)
    · have e : x.prob [ans v] = 1 := by rw [← k.prob, O.self]
      have := (O.certain v x).1 e
      rw [← this] at vy; exact vy xy
    · have e : x.prob [W.no (ans v)] = 1 := by rw [← k.prob, O.self]
      exact vx (O.table.symm0 ((x.iff_no _).1 e))
  · rintro Y ⟨-, hY⟩ Z - x hx
    have h : ∃ x : W.State, x.prob [Y] = 1 := ⟨x, hx⟩
    show _ = dite _ _ _
    rw [dif_pos h, single hY _ x (Classical.choose_spec h) hx]

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {e : H} {Qh : A → H →L[ℂ] H} (R : Rep W e Qh)
include R

/-- If there are no gaps, everything here and only the trivial questions elsewhere are as in
    `Answers.two_systems`. -/
theorem Rep.split_all (g : Gapless Qh) : W.Split Set.univ {Q | W.Trivial Q} := by
  have free : ∀ Q Q', W.Trivial Q' → W.NoOrder Q Q' := by
    intro Q Q' t
    rw [R.noOrder_iff]
    rcases (R.trivial_iff Q').1 t with h | h <;> rw [h] <;> simp
  refine ⟨fun Q => ⟨fun _ Q' t => free Q Q' t, fun _ => trivial⟩, fun Q' => ⟨fun t Q _ => free Q Q' t,
    fun k => ?_⟩, fun Q _ t => t⟩
  -- a question that has no order with any is open nowhere
  by_contra t
  obtain ⟨v, h1, h2⟩ := open_of R.one t
  obtain ⟨Q, hQ⟩ := g _ (onRay (𝕜 := ℂ) (R.vec v)).2
  have c := (R.noOrder_iff Q Q').1 (k Q trivial)
  have c' := congrArg (fun B : H →L[ℂ] H => B (R.vec v)) c
  have e1 : Qh Q (Qh Q' (R.vec v)) = Qh Q' (Qh Q (R.vec v)) := c'
  rw [hQ, onRay_apply (R.norm_vec v), onRay_apply (R.norm_vec v), R.vec_self, one_smul] at e1
  set z := ⟪R.vec v, Qh Q' (R.vec v)⟫_ℂ
  have zz : z * z = z := by
    have := proj_twice (R.proj Q') (R.vec v)
    rw [← e1, map_smul, ← e1, smul_smul] at this
    have h0 : (z * z - z) • R.vec v = 0 := by rw [sub_smul, this, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right
      (norm_ne_zero_iff.1 (by rw [R.norm_vec]; exact one_ne_zero)))
  have p : v.prob [Q'] = ‖z‖ ^ 2 := by
    rw [R.prob_vec]
    show ‖Qh Q' (R.vec v)‖ ^ 2 = _
    rw [← e1, norm_smul, R.norm_vec, mul_one]
  have hz : z * (z - 1) = 0 := by linear_combination zz
  have h3 := v.prob_one Q'
  rcases mul_eq_zero.1 hz with h | h
  · rw [p, h] at h1; norm_num at h1
  · rw [p, sub_eq_zero.1 h] at h3; norm_num at h3; exact h2.ne' h3

end

/-- **All projections of `ℂ²`** are an example for `Answers.qubit_of_dimension_three`. -/
theorem qubit_alone (e : EuclideanSpace ℂ (Fin 2)) (he : ‖e‖ = 1) :
    (allProj (𝕜 := ℂ) e he).Split Set.univ {Q | (allProj (𝕜 := ℂ) e he).Trivial Q} ∧
      ∃ q, (allProj (𝕜 := ℂ) e he).Qubit
        {Y | Y ∈ Set.univ ∧ ¬ (allProj (𝕜 := ℂ) e he).Trivial Y} q := by
  have R := allProj_rep (𝕜 := ℂ) e he
  refine ⟨R.split_all fun P hP => ⟨⟨P, hP⟩, rfl⟩, ?_⟩
  have h3 : ¬ (allProj (𝕜 := ℂ) e he).ThreeStates R.ans := by
    rintro ⟨a, b, c, ab, ac, bc⟩
    have o : ∀ {x y}, Excludes R.ans x y → ⟪R.vec x, R.vec y⟫_ℂ = 0 := fun h => by
      rw [← inner_conj_symm, (R.excludes _ _).1 h, map_zero]
    have o' : ∀ {x y}, Excludes R.ans x y → ⟪R.vec y, R.vec x⟫_ℂ = 0 := fun h => (R.excludes _ _).1 h
    have on : Orthonormal ℂ ![R.vec a, R.vec b, R.vec c] := by
      constructor
      · intro i; fin_cases i <;> exact R.norm_vec _
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij
          | exact o ab
          | exact o ac
          | exact o bc
          | exact o' ab
          | exact o' ac
          | exact o' bc
    have := on.linearIndependent.fintype_card_le_finrank
    rw [finrank_euclideanSpace_fin] at this
    simp at this
  -- the question for the ray of `f 0` is not trivial
  let f : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun i => EuclideanSpace.single i 1
  have n : ∀ i, ‖f i‖ = 1 := fun i => by
    show ‖EuclideanSpace.single i (1 : ℂ)‖ = 1
    rw [PiLp.norm_single]; simp
  refine all_qubit R.one h3 (Q₀ := onRay (f 0)) fun t => ?_
  rcases (R.trivial_iff _).1 t with h | h
  · have := congrArg (fun B : EuclideanSpace ℂ (Fin 2) →L[ℂ] _ => B (f 0)) h
    have k : (onRay (𝕜 := ℂ) (f 0)).1 (f 0) = 0 := this
    rw [onRay_apply (n 0), inner_self_eq_norm_sq_to_K, n 0] at k
    have := congrArg norm k
    rw [norm_smul, n 0] at this; norm_num at this
  · have := congrArg (fun B : EuclideanSpace ℂ (Fin 2) →L[ℂ] _ => B (f 1)) h
    have k : (onRay (𝕜 := ℂ) (f 0)).1 (f 1) = f 1 := this
    have o : ⟪f 0, f 1⟫_ℂ = 0 := by
      show ⟪EuclideanSpace.single 0 (1 : ℂ), EuclideanSpace.single 1 (1 : ℂ)⟫_ℂ = 0
      rw [EuclideanSpace.inner_single_left]; simp
    rw [onRay_apply (n 0), o, zero_smul] at k
    have := n 1
    rw [← k, norm_zero] at this; exact zero_ne_one this

end ChainLaw.World
