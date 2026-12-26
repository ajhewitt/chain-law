import Geometry.Proofs.Spaces.ModelEffects

/-!
# The projection postulate implies the chain law

`Geometry.postulate`: the chain law follows from Axioms 2, 4 and 7.  The condition (H), that the pure states
span a dense subspace and that the faces of the planes are weakly compact, is not needed.  For `b ≤ a` the
effect `b ∘ Φ(a)`, that is, to filter by `a` and then to test `b`, is certain where `b` is certain, and
impossible where `b^⊥` is certain.  By `Geometry.effects_are_determined` there is only one such effect, namely
`b`.  So `b ∘ Φ(a) = b`, and this is the chain law.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

namespace PostulateRest

open StateSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L]
variable {O : Ortho L} {E : Set (W →L[ℝ] ℝ)} (A : PostulateRest M O E)

/-- `b ∘ Φ(a)` is an effect -/
theorem after_effect (a b : L) : (A.eff b).comp (A.π a) ∈ M.effects := fun w hw => by
  have h1 := A.eff_effect b _ (A.π_cone a hw)
  exact ⟨h1.1, h1.2.trans ((A.filter a).le w hw)⟩

/-- **`b ∘ Φ(a) = b` for `b ≤ a`**, if this effect belongs to `E` -/
theorem undisturbed {a b : L} (hb : b ≤ a) (mem : (A.eff b).comp (A.π a) ∈ E) (w : W) : A.eff b (A.π a w) = A.eff b w := by
  by_cases b0 : b = ⊥
  · rw [b0, A.eff_bot]; rfl
  have key := A.unique_of_ne (a := b) b0 mem (fun α hα h1 => by
    -- where `b` is certain
    obtain ⟨x, rfl⟩ := A.exists_st hα
    show A.eff b (A.π a (A.st x)) = 1
    rw [A.π_of_le a (((A.p_one x b).1 h1).trans hb)]; exact h1) fun α hα h0 => by
    -- where `b^⊥` is certain
    obtain ⟨x, rfl⟩ := A.exists_st hα
    have xb : x.1 ≤ O.perp b := (A.p_one x _).1 h0
    show A.eff b (A.π a (A.st x)) = 0
    by_cases k : x.1 ≤ O.perp a
    · rw [A.π_zero a k, map_zero]
    · obtain ⟨y, hy, -, e⟩ := A.π_proj a k
      have yb : y.1 ≤ O.perp b := by rw [hy]; exact inf_le_left.trans (sup_le xb (O.anti hb))
      rw [e, map_smul, show A.eff b (A.st y) = 0 from (A.p_zero y b).2 yb, smul_zero]
  exact congrArg (fun f : W →L[ℝ] ℝ => f w) key

/-- **The chain law** for `b ≤ a`, if `b ∘ Φ(a)` belongs to `E` -/
theorem chain_free {a b : L} (hb : b ≤ a) (mem : (A.eff b).comp (A.π a) ∈ E) : A.ChainAt a b := by
  intro x hx y hy
  obtain ⟨y', hy', -, e⟩ := A.π_proj a hx
  have : y' = y := Subtype.ext (hy'.trans hy.symm)
  subst this
  show A.eff b (A.st x) = _
  rw [← A.undisturbed hb mem, e, map_smul]; rfl

/-- **`p` is a transition probability**, if to filter by `a` and then to test `b ≤ a` is a test -/
theorem transition_free (mem : ∀ a b, b ≤ a → (A.eff b).comp (A.π a) ∈ E) : O.IsTransition A.p where
  nonneg x P := (A.p_bounds x P).1
  le_one x P := (A.p_bounds x P).2
  one_iff := A.p_one
  zero_iff := A.p_zero
  add x P := by rw [A.p_perp]; ring
  chain x P Q hQ hx y hy := A.chain_free hQ (mem P Q hQ) x hx y hy

end PostulateRest

namespace Postulate

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L}

/-- **Axioms 2, 4 and 7 make `p` a transition probability.** -/
theorem transition (A : Postulate M O) : O.IsTransition A.p := A.transition_free fun a b _ => A.after_effect a b

end Postulate

end ChainLaw
