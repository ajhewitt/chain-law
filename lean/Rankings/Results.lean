import Rankings.Premises

/-!
# Rankings: the results

* **With a space.**  On the rays of a real, complex or quaternionic inner-product space of dimension at least three,
  the rules (R1) and (R2) give the order by the products of the Born weights (`born_order`), and (R3) leaves no other
  ranking (`born_ranking`).  Numbers with the chain law are powers of the Born weight (`powers`).  From dimension four
  on, implied states know the amplitudes as well (`amplitudes`).
* **Without a space.**  The six rules hold if and only if the states are the rays of a dense part of a Hilbert space
  over `ℝ`, `ℂ` or `ℍ`, with its Born ranking (`hilbert_space`).  The space is unique (`unique`).

This file imports `Rankings/Premises.lean`, the definition of a space and Mathlib, and nothing else.  It holds
statements: `Rankings/Proofs.lean` has a proof for each, and prints the axioms on which it rests.  More results are in
`Rankings/Further.lean`, and `Rankings/Limits.lean` shows why each rule is there.
-/

set_option autoImplicit false

noncomputable section

universe u v w

open scoped RightActions Quaternion

namespace ChainLaw

namespace Herm

variable {V : Type*} [AddCommGroup V]

/-! ### The Born weight -/

section

variable {K : Type*} [NormedDivisionRing K] [StarRing K] [Module Kᵐᵒᵖ V]

/-- a vector on a ray -/
def vec (x : Point (Submodule Kᵐᵒᵖ V)) : V := ((Submodule.ne_bot_iff x.1).1 x.2.1).choose

/-- **The Born weight of a step**, `|⟨u, v⟩|²/(⟨u, u⟩ ⟨v, v⟩)` -/
def pr (H : Herm K V) (x y : Point (Submodule Kᵐᵒᵖ V)) : ℝ := H.wt (vec x) (vec y)

/-- **The Born weight of a sequence**, the product of the weights of its steps -/
def pi (H : Herm K V) {x y : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) : ℝ := U.val H.pr

/-- **The Born ranking** -/
def IsBorn (H : Herm K V) {a : Point (Submodule Kᵐᵒᵖ V)} (R : H.excl.Ranking a) : Prop :=
  ∀ U V, R.ge U V ↔ H.pi V.2 ≤ H.pi U.2

end

/-! ### Amplitudes -/

section

variable {D : Type*} [DivisionRing D] [Module Dᵐᵒᵖ V]

/-- a choice of a vector in every state -/
def Reps (r : Point (Submodule Dᵐᵒᵖ V) → V) : Prop := ∀ x, r x ∈ x.1 ∧ r x ≠ 0

variable [StarRing D] (H : Herm D V)

/-- **The amplitude of a sequence**, `q(uₙ)⁻¹⟨uₙ, uₙ₋₁⟩ ⋯ q(u₁)⁻¹⟨u₁, u₀⟩`, for vectors `uᵢ` in its states -/
def amp (r : Point (Submodule Dᵐᵒᵖ V) → V) {x y : Point (Submodule Dᵐᵒᵖ V)} (U : H.excl.Seq x y) : D :=
  U.val fun x y => H.co (r y) (r x)

end

/-- a choice of a unit vector in every state -/
def Units {K : Type*} [NormedDivisionRing K] [StarRing K] [Module Kᵐᵒᵖ V] (H : Herm K V)
    (r : Point (Submodule Kᵐᵒᵖ V) → V) : Prop := ∀ x, r x ∈ x.1 ∧ H.form (r x) (r x) = 1

end Herm

/-! ### States as the rays of a space -/

namespace Excl

variable {X : Type*} (E : Excl X)

/-- **The states are the rays of a dense part `H₀` of the space `H`**, and exclusion is orthogonality.  The clauses
    are those of `IsSpaceOf` in `Shared/Words/Spaces.lean`. -/
abbrev IsSpace {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [AddCommGroup V]
    [Module Kᵐᵒᵖ V] (H : Herm K V) (C : Subfield K) (H₀ : AddSubgroup V) (φ : X → V) : Prop :=
  IsSpaceOf E.perp H C H₀ φ

variable {E}

/-- **the Born weight of the states**, with a vector `φ x` on the ray of every state `x` -/
def bw {K V : Type*} [NormedDivisionRing K] [StarRing K] [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V)
    (φ : X → V) (x y : X) : ℝ := H.wt (φ x) (φ y)

/-- **The Born ranking**, by the products of the Born weights -/
def Ranking.IsBornBy {a : X} (R : E.Ranking a) {K V : Type*} [NormedDivisionRing K] [StarRing K] [AddCommGroup V]
    [Module Kᵐᵒᵖ V] (H : Herm K V) (φ : X → V) : Prop :=
  ∀ U W, R.ge U W ↔ W.2.val (bw H φ) ≤ U.2.val (bw H φ)

/-- **The ranking has no gaps**: on some line through `a`, every nonempty set of steps `(a, y)` that is
    bounded below among the steps to states of the line has a greatest lower bound among them. -/
def Ranking.NoGaps {a : X} (R : E.Ranking a) : Prop :=
  ∃ b, b ≠ a ∧
    let on : X → Prop := fun y => y ∈ E.Line a b ∧ ¬ E.perp a y
    let le : X → X → Prop := fun m y => ∀ (hy : ¬ E.perp a y) (hm : ¬ E.perp a m),
        R.ge (Seq.step hy).fr (Seq.step hm).fr
    ∀ S : Set X, S.Nonempty → (∀ y ∈ S, on y) → (∃ m, on m ∧ ∀ y ∈ S, le m y) →
      ∃ m, on m ∧ (∀ y ∈ S, le m y) ∧ ∀ m', on m' → (∀ y ∈ S, le m' y) → le m' m

variable (E) in
/-- **The exclusion of every set of states leaves a state**: for a set `S` and a state `x` outside `S^⊥⊥`
    there is a state `w` in `S^⊥` such that the step from `x` to `w` is possible and every `y` in `S^⊥`
    excludes `w` exactly when it excludes `x`. -/
def LeavesSets : Prop := ∀ (S : Set X) (x : X), (¬ ∀ y, (∀ s ∈ S, E.perp s y) → E.perp x y) →
  ∃ w, (∀ s ∈ S, E.perp s w) ∧ ¬ E.perp x w ∧ ∀ y, (∀ s ∈ S, E.perp s y) → (E.perp w y ↔ E.perp x y)

section

variable {X : Type u} {E : Excl X} {a : X}

/-- **the states and the ranking come from a space over `K`** -/
def Ranking.HasSpace (R : E.Ranking a) (K : Type) [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] : Prop :=
  ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Kᵐᵒᵖ V) (H : Herm K V) (C : Subfield K) (H₀ : AddSubgroup V)
    (φ : X → V), E.IsSpace H C H₀ φ ∧ R.IsBornBy H φ

end

/-- **an isometry that fixes every state**, semilinear over `θ` -/
def IsoOver {X : Type*} {K V V' : Type*} [NormedDivisionRing K] [StarRing K] [AddCommGroup V] [Module Kᵐᵒᵖ V]
    [AddCommGroup V']
    [Module Kᵐᵒᵖ V'] (H : Herm K V) (H' : Herm K V') (φ : X → V) (φ' : X → V') (θ : K → K) : Prop :=
  ∃ U : V → V', Function.Bijective U ∧ (∀ u v, U (u + v) = U u + U v) ∧ (∀ v q, U (v <• q) = U v <• θ q) ∧
    (∀ u v, H'.form (U u) (U v) = θ (H.form u v)) ∧ ∀ x, ∃ q : K, U (φ x) = φ' x <• q

end Excl

end ChainLaw

namespace Rankings

open ChainLaw ChainLaw.Excl ChainLaw.Herm

/-! ### With a space: the Born rule -/

/-- **Two rules give the order.**  Let the dimension be at least three, and let a ranking at `a` satisfy (R1)
    and (R2).  Then `π(U) > π(V)` implies that `U` is more plausible than `V`; in particular `(a, y)` is more
    plausible than `(a, y')` if `p(a, y) > p(a, y')`. -/
def born_order : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {V : Type v} [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V), H.Inner → 3 ≤ Module.rank Kᵐᵒᵖ V →
    ∀ (a : Point (Submodule Kᵐᵒᵖ V)) (R : H.excl.Ranking a),
  R.R1 → R.R2 → (∀ U W : H.excl.From a, H.pi W.2 < H.pi U.2 → R.gt U W) ∧
    ∀ (y y' : Point (Submodule Kᵐᵒᵖ V)) (h : ¬ H.excl.perp a y) (h' : ¬ H.excl.perp a y'), H.pr a y' < H.pr a y →
      R.gt (Seq.step h).fr (Seq.step h').fr

/-- **Three rules leave only the Born ranking.**  If any two sequences can be compared, the ranking satisfies
    (R1)–(R3) if and only if it is the Born ranking, the order by `π`. -/
def born_ranking : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {V : Type v} [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V), H.Inner → 3 ≤ Module.rank Kᵐᵒᵖ V →
    ∀ (a : Point (Submodule Kᵐᵒᵖ V)) (R : H.excl.Ranking a),
  R.Total → ((R.R1 ∧ R.R2 ∧ R.R3) ↔ ∀ U W : H.excl.From a, R.ge U W ↔ H.pi W.2 ≤ H.pi U.2)

/-- **Numbers with the chain law are powers of the Born weight.**  Let every possible step have a number
    `g(x, y) ∈ (0, 1]`, equal to one only for `x = y`, with the chain law `g(x, y) = g(x, z) g(z, y)` for `z`
    implied between `x` and `y`.  Then `g = p^κ` for one `κ > 0`. -/
def powers : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {V : Type v} [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V), H.Inner → 3 ≤ Module.rank Kᵐᵒᵖ V →
  ∀ g : Point (Submodule Kᵐᵒᵖ V) → Point (Submodule Kᵐᵒᵖ V) → ℝ,
    (∀ {x y}, ¬ H.excl.perp x y → 0 < g x y ∧ g x y ≤ 1 ∧ (g x y = 1 → x = y)) →
    (∀ {x z y}, ¬ H.excl.perp x y → ¬ H.excl.perp x z → ¬ H.excl.perp z y → H.excl.Implied x z y →
      g x y = g x z * g z y) →
      ∃ κ : ℝ, 0 < κ ∧ ∀ {x y}, ¬ H.excl.perp x y → g x y = H.pr x y ^ κ

/-- **One sum fixes the power.**  If moreover `g(x, y) + g(x, y') = 1` for one pair of states `y, y' ≠ x` that
    exclude each other and have `x` in their span, then `κ = 1`. -/
def one_sum : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {V : Type v} [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V), H.Inner → ∀ (κ : ℝ)
    (x y y' : Point (Submodule Kᵐᵒᵖ V)), 0 < κ →
  H.excl.perp y y' → x.1 ≤ y.1 ⊔ y'.1 → y ≠ x → y' ≠ x → H.pr x y ^ κ + H.pr x y' ^ κ = 1 → κ = 1

/-! ### With a space: amplitudes -/

/-- **Implied states know the amplitude.**  In dimension at least four, two sequences with the same ends have
    the same amplitude if and only if one turns into the other by inserting and deleting implied states. -/
def amplitudes : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {V : Type v} [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V), H.Inner → 4 ≤ Module.rank Kᵐᵒᵖ V →
    ∀ r : Point (Submodule Kᵐᵒᵖ V) → V, H.Units r →
  ∀ {x y : Point (Submodule Kᵐᵒᵖ V)} (U W : H.excl.Seq x y), H.amp r U = H.amp r W ↔ Seq.Eqv U W

/-- **Returns tell `ℝ`, `ℂ` and `ℍ` apart.**  In dimension at least four: over `ℝ` any two returns at `a` can be
    exchanged, and every return can be turned into itself read backwards; over `ℂ` they can be exchanged, and
    some return cannot be turned into itself read backwards; over `ℍ` not all can be exchanged, and some cannot
    be turned.  So only over `ℂ` can any two returns be exchanged, but not every one be turned. -/
def returns : Prop :=
  (∀ {V : Type v} [AddCommGroup V] [Module ℝᵐᵒᵖ V] (H : Herm ℝ V), H.Inner → 4 ≤ Module.rank ℝᵐᵒᵖ V → ∀ a,
    (∀ U W : H.excl.Seq a a, Seq.Eqv (U.app W) (W.app U)) ∧ ∀ U : H.excl.Seq a a, Seq.Eqv U U.rev) ∧
  (∀ {V : Type v} [AddCommGroup V] [Module ℂᵐᵒᵖ V] (H : Herm ℂ V), H.Inner → 4 ≤ Module.rank ℂᵐᵒᵖ V → ∀ a,
    (∀ U W : H.excl.Seq a a, Seq.Eqv (U.app W) (W.app U)) ∧ ∃ U : H.excl.Seq a a, ¬ Seq.Eqv U U.rev) ∧
  (∀ {V : Type v} [AddCommGroup V] [Module ℍᵐᵒᵖ V] (H : Herm ℍ V), H.Inner → 4 ≤ Module.rank ℍᵐᵒᵖ V → ∀ a,
    (¬ ∀ U W : H.excl.Seq a a, Seq.Eqv (U.app W) (W.app U)) ∧ ∃ U : H.excl.Seq a a, ¬ Seq.Eqv U U.rev)

/-! ### Without a space: the space comes out -/

/-- **The space comes out.**  Let `X` satisfy (X1)–(X3), and let any two sequences be comparable in a ranking at
    `a`.  It satisfies (R1)–(R6) if and only if the states are the rays of a dense part of a Hilbert space over
    `ℝ`, `ℂ` or `ℍ`, exclusion is orthogonality, and it is the Born ranking. -/
def hilbert_space : Prop := ∀ {X : Type u} (E : Excl X), E.Rich → ∀ (a : X) (R : E.Ranking a), R.Total →
  ((R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6) ↔ R.HasSpace ℝ ∨ R.HasSpace ℂ ∨ R.HasSpace ℍ)

/-- **The space is unique**: the scalars of two such spaces for the same ranking have the same dimension over
    `ℝ`, and there is an isometry between them that fixes every state (`IsoOver`), linear over `ℝ` and `ℍ`, and
    linear or conjugate-linear over `ℂ`. -/
def unique : Prop := ∀ {X : Type u} (E : Excl X), E.Rich → ∀ (a : X) (R : E.Ranking a),
  (∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {K' : Type}
    [NormedDivisionRing K'] [NormedAlgebra ℝ K'] [StarRing K'] [Scalars K'] {V : Type v} {V' : Type w}
    [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup V'] [Module K'ᵐᵒᵖ V']
      (H : Herm K V) (H' : Herm K' V') (C : Subfield K) (C' : Subfield K') (H₀ : AddSubgroup V)
        (H₀' : AddSubgroup V') (φ : X → V) (φ' : X → V'), E.IsSpace H C H₀ φ → E.IsSpace H' C' H₀' φ' →
      R.IsBornBy H φ → R.IsBornBy H' φ' → Module.finrank ℝ K = Module.finrank ℝ K' ∧
        ∀ x y, bw H φ x y = bw H' φ' x y) ∧
  (∀ {V : Type v} {V' : Type w} [AddCommGroup V] [Module ℝᵐᵒᵖ V] [AddCommGroup V'] [Module ℝᵐᵒᵖ V'] (H : Herm ℝ V)
    (H' : Herm ℝ V') (C C' : Subfield ℝ) (H₀ : AddSubgroup V) (H₀' : AddSubgroup V') (φ : X → V)
      (φ' : X → V'), E.IsSpace H C H₀ φ → E.IsSpace H' C' H₀' φ' → R.IsBornBy H φ → R.IsBornBy H' φ' →
        IsoOver H H' φ φ' id) ∧
  (∀ {V : Type v} {V' : Type w} [AddCommGroup V] [Module ℂᵐᵒᵖ V] [AddCommGroup V'] [Module ℂᵐᵒᵖ V'] (H : Herm ℂ V)
    (H' : Herm ℂ V') (C C' : Subfield ℂ) (H₀ : AddSubgroup V) (H₀' : AddSubgroup V') (φ : X → V)
      (φ' : X → V'), E.IsSpace H C H₀ φ → E.IsSpace H' C' H₀' φ' → R.IsBornBy H φ → R.IsBornBy H' φ' →
        IsoOver H H' φ φ' id ∨ IsoOver H H' φ φ' (starRingEnd ℂ)) ∧
  ∀ {V : Type v} {V' : Type w} [AddCommGroup V] [Module ℍᵐᵒᵖ V] [AddCommGroup V'] [Module ℍᵐᵒᵖ V'] (H : Herm ℍ V)
    (H' : Herm ℍ V') (C C' : Subfield ℍ) (H₀ : AddSubgroup V) (H₀' : AddSubgroup V') (φ : X → V)
      (φ' : X → V'), E.IsSpace H C H₀ φ → E.IsSpace H' C' H₀' φ' → R.IsBornBy H φ → R.IsBornBy H' φ' →
        IsoOver H H' φ φ' id

/-- **When every ray is a state.**  Every ray of the Hilbert space is a state if and only if the ranking has no
    gaps and the exclusion of every set of states leaves a state. -/
def every_ray : Prop := ∀ {X : Type u} (E : Excl X), E.Rich → ∀ (a : X) (R : E.Ranking a) {K : Type}
    [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] [FiniteDimensional ℝ K] {V : Type v}
    [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V) (C : Subfield K)
  (H₀ : AddSubgroup V) (φ : X → V), E.IsSpace H C H₀ φ → R.IsBornBy H φ →
    ((∀ v, v ≠ 0 → ∃ x, ∃ q : K, v = φ x <• q) ↔ R.NoGaps ∧ E.LeavesSets)

/-- **Two observers agree, if there are no gaps.**  Let the ranking at `a` be as in `hilbert_space`, without
    gaps.  Then at every state `b` the Born ranking for the same weights is the only ranking that satisfies
    (R1)–(R3) and in which any two sequences can be compared. -/
def two_observers : Prop := ∀ {X : Type u} (E : Excl X), E.Rich → ∀ (a : X) (R : E.Ranking a) {K : Type}
    [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] [FiniteDimensional ℝ K] {V : Type v}
    [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V) (C : Subfield K)
  (H₀ : AddSubgroup V) (φ : X → V), E.IsSpace H C H₀ φ → R.IsBornBy H φ → R.NoGaps → ∀ (b : X) (R' : E.Ranking b),
    R'.Total → ((R'.R1 ∧ R'.R2 ∧ R'.R3) ↔ R'.IsBornBy H φ)

end Rankings
