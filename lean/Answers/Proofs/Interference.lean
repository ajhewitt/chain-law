import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Answers.Proofs.Answers
import Answers.Proofs.Unique

/-!
# What follows in the space: one way closed, interference, symmetries

`Answers.one_way_closed`, `Answers.interference` and `Answers.symmetries`.  Here (1) and (2) hold, and the space
is that of `Answers.hilbert_space`.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw.World.Rep

variable {A : Type*} {W : World A}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : H} {Qh : A → H →L[ℂ] H} (R : Rep W e Qh)
include R

/-- The vector of `uv` is the sum of those of `uQv` and `uQ'v`. -/
theorem ways (u v : List A) (Q : A) :
    apply Qh (u ++ v) e = apply Qh (u ++ Q :: v) e + apply Qh (u ++ W.no Q :: v) e := by
  rw [apply_append, apply_append, apply_append]
  show _ = apply Qh v (Qh Q (apply Qh u e)) + apply Qh v (Qh (W.no Q) (apply Qh u e))
  rw [← apply_add, R.no]
  congr 1
  show _ = Qh Q (apply Qh u e) + (apply Qh u e - Qh Q (apply Qh u e))
  abel

/-- **`Answers.one_way_closed`**: an answer makes no difference if, given what comes before and after it, it could
    not have been otherwise. -/
theorem one_way (u v : List A) (Q : A) (h : W.P (u ++ W.no Q :: v) = 0) :
    W.P (u ++ Q :: v) = W.P (u ++ v) := by
  rw [R.born] at h
  have h0 : apply Qh (u ++ W.no Q :: v) e = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
  rw [R.born, R.born, R.ways u v Q, h0, add_zero]

/-- **Interference**: asking changes the probability by at most `2 √(P(uQv) P(uQ'v))`. -/
theorem interference (u v : List A) (Q : A) :
    |W.P (u ++ v) - (W.P (u ++ Q :: v) + W.P (u ++ W.no Q :: v))| ≤
      2 * Real.sqrt (W.P (u ++ Q :: v) * W.P (u ++ W.no Q :: v)) := by
  rw [R.born (u ++ v), R.ways u v Q, R.born, R.born, norm_add_sq (𝕜 := ℂ)]
  set a := apply Qh (u ++ Q :: v) e
  set b := apply Qh (u ++ W.no Q :: v) e
  have e1 : Real.sqrt (‖a‖ ^ 2 * ‖b‖ ^ 2) = ‖a‖ * ‖b‖ := by
    rw [← mul_pow, Real.sqrt_sq (by positivity)]
  rw [e1]
  have e2 : |RCLike.re ⟪a, b⟫_ℂ| ≤ ‖a‖ * ‖b‖ := (RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have e3 : ‖a‖ ^ 2 + 2 * RCLike.re ⟪a, b⟫_ℂ + ‖b‖ ^ 2 - (‖a‖ ^ 2 + ‖b‖ ^ 2) =
      2 * RCLike.re ⟪a, b⟫_ℂ := by ring
  rw [e3, abs_mul, abs_two]
  linarith

/-- **Symmetries.**  A permutation of the answers that takes noes to noes and states to states, and
    keeps all probabilities `p(x, Q)`, comes from a unitary or antiunitary map. -/
theorem symmetry (g : A ≃ A) (hno : ∀ Q, g (W.no Q) = W.no (g Q)) (f : W.State ≃ W.State)
    (hp : ∀ x Q, (f x).prob [g Q] = x.prob [Q]) :
    (∃ U : H ≃ₗᵢ[ℂ] H, ∀ Q v, Qh (g Q) (U v) = U (Qh Q v)) ∨
      (∃ U : H ≃ₗᵢ⋆[ℂ] H, ∀ Q v, Qh (g Q) (U v) = U (Qh Q v)) := by
  have O := R.one
  -- the states after an answer go to the states after its image
  have step : ∀ (x : W.State) (Q : A) (h : 0 < x.prob [Q]) (h' : 0 < (f x).prob [g Q]),
      (f x).run [g Q] h' = f (x.run [Q] h) := by
    intro x Q h h'
    set y := x.run [Q] h
    have cy : (f y).prob [g Q] = 1 := by rw [hp]; exact Premise1.run_certain x h
    -- the image of the answer for `y` serves as the answer for `f y`
    have same : W.Same (g (R.ans y)) (R.ans (f y)) := by
      refine O.same_of_certain fun z => ?_
      obtain ⟨z, rfl⟩ := f.surjective z
      rw [hp, O.certain, O.certain, f.apply_eq_iff_eq]
    have e1 : (f x).prob [R.ans (f y)] = x.prob [Q] := by
      rw [← same.prob, hp, O.prob_run]
    have e2 := O.prob_of_certain cy (f x) h'
    rw [e1, hp] at e2
    have : ((f x).run [g Q] h').prob [R.ans (f y)] = 1 := by
      have : x.prob [Q] * (((f x).run [g Q] h').prob [R.ans (f y)] - 1) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left h.ne'; linarith
    exact (O.certain _ _).1 this
  -- so all sequences keep their probabilities
  have all : ∀ (w : List A) (x : W.State), (f x).prob (w.map g) = x.prob w := by
    intro w
    induction w with
    | nil => intro x; rw [List.map_nil, State.prob_nil, State.prob_nil]
    | cons Q w ih =>
      intro x
      rw [List.map_cons]
      rcases (x.prob_nonneg [Q]).lt_or_eq with p | p
      · have p' : 0 < (f x).prob [g Q] := by rw [hp]; exact p
        rw [State.prob_cons _ _ _ p', x.prob_cons Q w p, step x Q p p', ih, hp]
      · rw [x.prob_cons_zero _ _ p.symm, State.prob_cons_zero _ _ _ (by rw [hp, ← p])]
  -- the same world, seen from the image of the own state
  have map : ∀ (w : List A) (v : H), apply Qh (w.map g) v = apply (fun Q => Qh (g Q)) w v := by
    intro w; induction w with
    | nil => intro v; rfl
    | cons Q w ih => intro v; exact ih _
  have born : ∀ w, W.P w = ‖apply (fun Q => Qh (g Q)) w (R.vec (f (own W)))‖ ^ 2 := by
    intro w
    rw [← map, ← R.prob_vec, all]; rfl
  have ne : ∀ w, apply (fun Q => Qh (g Q)) w (R.vec (f (own W))) ≠ 0 → 0 < (own W).prob w := by
    intro w h
    show 0 < W.P w
    rw [born]; have := norm_pos_iff.2 h; positivity
  -- where the sequence `w` leads
  have goes : ∀ (w : List A) (x : W.State) (h : 0 < x.prob w), Leads (f x) (w.map g) (f (x.run w h)) := by
    intro w
    induction w with
    | nil =>
      intro x h
      rw [List.map_nil, leads_nil]
      congr 1
      exact leads_nil.1 (leads_iff.2 ⟨h, rfl⟩)
    | cons Q w ih =>
      intro x h
      obtain ⟨p, h2⟩ := leads_cons.1 (leads_iff.2 ⟨h, rfl⟩)
      have p' : 0 < (f x).prob [g Q] := by rw [hp]; exact p
      rw [List.map_cons, leads_cons]
      refine ⟨p', ?_⟩
      rw [step x Q p p']
      obtain ⟨p2, e2⟩ := leads_iff.1 h2
      rw [e2]; exact ih _ p2
  have ray : ∀ w, ∀ h : apply (fun Q => Qh (g Q)) w (R.vec (f (own W))) ≠ 0,
      ∃ z : ℂ, z ≠ 0 ∧ apply (fun Q => Qh (g Q)) w (R.vec (f (own W))) =
        z • R.vec (f ((own W).run w (ne w h))) := by
    intro w h
    obtain ⟨z, z0, hz⟩ := R.leads (goes w (own W) (ne w h))
    exact ⟨z, z0, by rw [← map, hz]⟩
  have R' : Rep W (R.vec (f (own W))) (fun Q => Qh (g Q)) := {
    unit := R.norm_vec _
    proj := fun Q => R.proj _
    no := fun Q => by show Qh (g (W.no Q)) = _; rw [hno, R.no]
    born := born
    dense := by
      refine R.dense_vec.mono ?_
      rintro _ ⟨x, z, rfl⟩
      obtain ⟨y, rfl⟩ := f.surjective x
      obtain ⟨w, hw, h⟩ := y.2
      have hw' : 0 < (own W).prob w := hw
      have e1 : y = (own W).run w hw' := State.ext h
      have n : apply (fun Q => Qh (g Q)) w (R.vec (f (own W))) ≠ 0 := by
        intro k; have := born w; rw [k] at this; rw [this] at hw; simp at hw
      obtain ⟨c, c0, hc⟩ := ray w n
      refine ⟨w, z * c⁻¹, ?_⟩
      rw [hc, smul_smul, mul_assoc, inv_mul_cancel₀ c0, mul_one, ← e1]
    ray := by
      intro w h
      obtain ⟨c, c0, hc⟩ := ray w h
      set y := (own W).run w (ne w h)
      have same : W.Same (g (R.ans y)) (R.ans (f y)) := by
        refine O.same_of_certain fun z => ?_
        obtain ⟨z, rfl⟩ := f.surjective z
        rw [hp, O.certain, O.certain, f.apply_eq_iff_eq]
      refine ⟨R.ans y, ?_⟩
      have s : Submodule.span ℂ {apply (fun Q => Qh (g Q)) w (R.vec (f (own W)))} =
          Submodule.span ℂ {R.vec (f y)} := by
        rw [hc, Submodule.span_singleton_smul_eq (IsUnit.mk0 c c0)]
      ext v
      simp only [s]
      rw [Submodule.starProjection_unit_singleton ℂ (R.norm_vec _) v, ← R.op_ans]
      -- answers that are the same have the same projections
      have norms : ∀ v, ‖Qh (g (R.ans y)) v‖ = ‖Qh (R.ans (f y)) v‖ := by
        refine fun v => R.dense.induction (P := fun v => ‖Qh (g (R.ans y)) v‖ = ‖Qh (R.ans (f y)) v‖)
          ?_ (isClosed_eq (by fun_prop) (by fun_prop)) v
        rintro _ ⟨w, z, rfl⟩
        rw [map_smul, map_smul, norm_smul, norm_smul]
        congr 1
        have h := same w []
        rw [R.born, R.born, apply_append, apply_append] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h
      exact inter (LinearIsometryEquiv.refl ℝ H) (R.proj _) (R.proj _) norms v }
  rcases unique R R' with ⟨U, _, h⟩ | ⟨U, _, h⟩
  · exact Or.inl ⟨U, h⟩
  · exact Or.inr ⟨U, h⟩

end ChainLaw.World.Rep
