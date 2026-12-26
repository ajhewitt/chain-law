import Rankings.Proofs.Rule

/-!
# Looking back

`Rankings.looking_back`: `Rankings.born_ranking` can be read in reverse.  It then ranks the sequences that end
in a state `a`, and the second rule says that an earlier yes costs.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

namespace Excl

variable {X : Type*} (E : Excl X)

/-- the sequences that end in `a`, wherever they begin -/
abbrev To (a : X) : Type _ := Σ y, E.Seq y a

/-- **A ranking of the sequences that end in `a`**: a reflexive and transitive relation; `ge U V` reads "`U` is
    at least as plausible as `V`". -/
structure BackRanking (a : X) where
  ge : E.To a → E.To a → Prop
  refl : ∀ U, ge U U
  trans : ∀ {U V W}, ge U V → ge V W → ge U W

namespace BackRanking

variable {E} {a : X} (R : E.BackRanking a)

/-- more plausible -/
def gt (U V : E.To a) : Prop := R.ge U V ∧ ¬ R.ge V U
/-- any two sequences can be compared -/
def Total : Prop := ∀ U V, R.ge U V ∨ R.ge V U
/-- **(R1) in reverse**: implied states make no difference. -/
def R1 : Prop := ∀ {x y z b : X} (P : E.Seq b x) (S : E.Seq y a) (xy : ¬ E.perp x y) (xz : ¬ E.perp x z) (zy : ¬ E.perp z y), E.Implied x z y →
  R.ge ⟨b, P.app ((Seq.step xy).app S)⟩ ⟨b, P.app ((Seq.step xz).app ((Seq.step zy).app S))⟩ ∧
    R.ge ⟨b, P.app ((Seq.step xz).app ((Seq.step zy).app S))⟩ ⟨b, P.app ((Seq.step xy).app S)⟩
/-- **(R2) in reverse**: an earlier yes costs. -/
def R2 : Prop := ∀ {x y : X} (S : E.Seq x a) (h : ¬ E.perp y x), y ≠ x → R.gt ⟨x, S⟩ ⟨y, (Seq.step h).app S⟩
/-- **(R3) in reverse**: an advantage makes up for some detour at the beginning. -/
def R3 : Prop := ∀ {x : X} (U : E.Seq x a) (V : E.To a), R.gt ⟨x, U⟩ V → ∃ L : E.Seq x x, L.length ≠ 0 ∧ R.ge ⟨x, L.app U⟩ V

/-- the same ranking, for the sequences read backwards -/
def flip : E.Ranking a where
  ge U V := R.ge ⟨U.1, U.2.rev⟩ ⟨V.1, V.2.rev⟩
  refl _ := R.refl _
  trans h h' := R.trans h h'

theorem length_rev {x y : X} (U : E.Seq x y) : U.rev.length = U.length := by
  induction U with
  | nil => rfl
  | cons x ne h S ih => show (S.rev.app _).length = S.length + 1; rw [Seq.length_app, ih]; rfl

theorem flip_total : R.flip.Total ↔ R.Total := by
  constructor
  · intro h U V
    have := h ⟨U.1, U.2.rev⟩ ⟨V.1, V.2.rev⟩
    have e : ∀ W : E.To a, (⟨W.1, W.2.rev.rev⟩ : E.To a) = W := fun W => by rw [Seq.rev_rev]
    change R.ge ⟨_, U.2.rev.rev⟩ ⟨_, V.2.rev.rev⟩ ∨ R.ge ⟨_, V.2.rev.rev⟩ ⟨_, U.2.rev.rev⟩ at this
    rwa [e, e] at this
  · intro h U V; exact h _ _

theorem flip_r1 (sym : ∀ {x z y : X}, E.Implied x z y → E.Implied y z x) (h : R.R1) : R.flip.R1 := by
  intro x y z b P S xy xz zy i
  have := h S.rev P.rev (fun l => xy (E.symm l)) (fun l => zy (E.symm l)) (fun l => xz (E.symm l)) (sym i)
  refine ⟨?_, ?_⟩
  · show R.ge ⟨b, (P.app ((Seq.step xy).app S)).rev⟩ ⟨b, (P.app ((Seq.step xz).app ((Seq.step zy).app S))).rev⟩
    simp only [Seq.rev_app, Seq.rev_step, Seq.app_assoc]; exact this.1
  · show R.ge ⟨b, (P.app ((Seq.step xz).app ((Seq.step zy).app S))).rev⟩ ⟨b, (P.app ((Seq.step xy).app S)).rev⟩
    simp only [Seq.rev_app, Seq.rev_step, Seq.app_assoc]; exact this.2

theorem flip_r2 (h : R.R2) : R.flip.R2 := by
  intro x y P k ne
  have := h P.rev (fun l => k (E.symm l)) ne.symm
  show R.ge ⟨x, P.rev⟩ ⟨y, (P.app (Seq.step k)).rev⟩ ∧ ¬ R.ge ⟨y, (P.app (Seq.step k)).rev⟩ ⟨x, P.rev⟩
  rw [Seq.rev_app, Seq.rev_step]; exact this

theorem flip_r3 (h : R.R3) : R.flip.R3 := by
  intro x U V g
  obtain ⟨L, n, k⟩ := h U.rev ⟨V.1, V.2.rev⟩ g
  refine ⟨L.rev, by rwa [length_rev], ?_⟩
  show R.ge ⟨x, (U.app L.rev).rev⟩ ⟨V.1, V.2.rev⟩
  rw [Seq.rev_app, Seq.rev_rev]; exact k

end BackRanking

end Excl

namespace Herm

open Excl

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} (I : H.Inner) (big : H.Big)

/-- the weight of a sequence read backwards -/
theorem pi_rev {x y : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) : H.pi U.rev = H.pi U := by
  induction U with
  | nil => rfl
  | cons x ne k S ih =>
    show (S.rev.app (Seq.cons _ ne.symm _ (Seq.nil x))).val H.pr = S.val H.pr * H.pr _ _
    rw [Seq.val_app]
    show (1 * H.pr _ _) * S.rev.val H.pr = _
    rw [show S.rev.val H.pr = S.val H.pr from ih, one_mul, mul_comm, pr_comm]

include I big

variable {a : Point (Submodule Kᵐᵒᵖ V)} {R : H.excl.BackRanking a}

/-- **`Rankings.born_order`, looking back** -/
theorem back_a (h1 : R.R1) (h2 : R.R2) {U W : H.excl.To a} (h : H.pi W.2 < H.pi U.2) : R.gt U W := by
  have := born_a I big (R := R.flip) (R.flip_r1 implied_symm h1) (R.flip_r2 h2) (U := ⟨U.1, U.2.rev⟩) (W := ⟨W.1, W.2.rev⟩) (by rw [pi_rev, pi_rev]; exact h)
  have e : ∀ W : H.excl.To a, (⟨W.1, W.2.rev.rev⟩ : H.excl.To a) = W := fun W => by rw [Seq.rev_rev]
  change R.ge ⟨_, U.2.rev.rev⟩ ⟨_, W.2.rev.rev⟩ ∧ ¬ R.ge ⟨_, W.2.rev.rev⟩ ⟨_, U.2.rev.rev⟩ at this
  rwa [e, e] at this

/-- **`Rankings.born_ranking`, looking back** -/
theorem back_b (t : R.Total) : (R.R1 ∧ R.R2 ∧ R.R3) ↔ ∀ U W : H.excl.To a, R.ge U W ↔ H.pi W.2 ≤ H.pi U.2 := by
  constructor
  · rintro ⟨h1, h2, h3⟩ U W
    have B := (born_b I big (R := R.flip) (R.flip_total.2 t)).1 ⟨R.flip_r1 implied_symm h1, R.flip_r2 h2, R.flip_r3 h3⟩ ⟨U.1, U.2.rev⟩ ⟨W.1, W.2.rev⟩
    rw [pi_rev, pi_rev] at B
    have e : ∀ W : H.excl.To a, (⟨W.1, W.2.rev.rev⟩ : H.excl.To a) = W := fun W => by rw [Seq.rev_rev]
    change R.ge ⟨_, U.2.rev.rev⟩ ⟨_, W.2.rev.rev⟩ ↔ _ at B
    rwa [e, e] at B
  · intro B
    refine ⟨fun P S xy xz zy i => ?_, fun S h ne => ?_, fun U W g => ?_⟩
    · have := pi_eqv I (Seq.Eqv.ins P S xy xz zy i)
      exact ⟨(B _ _).2 this.ge, (B _ _).2 this.le⟩
    · have : H.pi ((Seq.step h).app S) < H.pi S := by
        rw [pi_app, pi_step I]
        exact mul_lt_of_lt_one_left (pi_pos I _) (pr_lt_one I ne)
      exact ⟨(B _ _).2 this.le, fun k => absurd ((B _ _).1 k) (not_le.2 this)⟩
    · have lt : H.pi W.2 < H.pi U := by by_contra k; push Not at k; exact g.2 ((B _ _).2 k)
      have p0 := pi_pos I U
      have w0 := pi_pos I W.2
      obtain ⟨L, n, e⟩ := exists_detour I big _ (μ := H.pi W.2 / H.pi U) (by positivity) (by rwa [div_lt_one p0])
      refine ⟨L, n, (B _ _).2 ?_⟩
      show H.pi W.2 ≤ H.pi (L.app U)
      rw [pi_app, e, div_mul_cancel₀ _ p0.ne']

end Herm

end ChainLaw
