import Rankings.Proofs.Backward
import Rankings.Proofs.DenseReturns
import Rankings.Proofs.Examples
import Rankings.Proofs.OctonionRules
import Shared.Plane.Kinds

/-!
# Rankings: further results

Implied states and sequences on a space, and the rules without a space.  These are statements, and
`Rankings/Proofs.lean` has their proofs.

`E : Excl X` is a set `X` of states with a relation of exclusion `E.perp`, `E.Seq x y` is the type of the
sequences from `x` to `y`, `U.app V` is `U` followed by `V`, `E.Implied x z y` says that `z` is implied between
`x` and `y`, `Seq.Eqv U V` is `U ≈ V`, and `R : E.Ranking a` is a ranking of the sequences that begin in `a`.
On a Hermitian space `H` over a division ring `H.excl` is orthogonality of rays.  `K` with `Scalars K` is `ℝ`,
`ℂ` or `ℍ`; `H.Inner` says that `⟨v, v⟩` is a positive real number for `v ≠ 0`; `H.pr x y` is the Born weight of
a step and `H.pi U` that of a sequence.  No completeness is asked unless it is said, and the dimension may be
infinite.
-/

set_option autoImplicit false

universe u v w

open scoped RightActions Quaternion

namespace Rankings

open ChainLaw ChainLaw.Excl ChainLaw.Herm

/-! ### Implied states -/

/-- **What a no leaves.**  The exclusion of `⟨z⟩` leaves of `⟨v⟩` the ray of the projection of `v` on `z^⊥`, and
    nothing else. -/
def left_state : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] (H : Herm D V) (z v : V) (hz : z ≠ 0) (hv : v ≠ 0),
  line D z hz ≠ line D v hv → ∃ hr : v - z <• H.co z v ≠ 0, ∀ w, H.excl.Leaves (line D v hv) (line D z hz) w ↔
    w = line D (v - z <• H.co z v) hr

/-- **Implied states on a space.**  `⟨z⟩` is implied between `⟨v⟩` and `⟨u⟩` if and only if
    `⟨u, z⟩ ⟨z, z⟩⁻¹ ⟨z, v⟩ = ⟨u, v⟩`; so the order of the two ends does not matter. -/
def implied_rays : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] (H : Herm D V) (z v u : V) (hz : z ≠ 0) (hv : v ≠ 0) (hu : u ≠ 0),
  (H.excl.Implied (line D v hv) (line D z hz) (line D u hu) ↔ H.form u z * (H.q z)⁻¹ * H.form z v = H.form u v) ∧
  (H.excl.Implied (line D v hv) (line D z hz) (line D u hu) ↔ H.excl.Implied (line D u hu) (line D z hz)
    (line D v hv))

/-- **The chain law**: `p(x, y) = p(x, z) p(z, y)` if `z` is implied between `x` and `y`; and `U ≈ V` implies
    `π(U) = π(V)`. -/
def chain_law : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {V : Type v} [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V), H.Inner →
  (∀ {x z y}, H.excl.Implied x z y → H.pr x y = H.pr x z * H.pr z y) ∧ ∀ {x y} (U W : H.excl.Seq x y),
    Seq.Eqv U W → H.pi U = H.pi W

/-- **A picture.**  For a unit vector `e` and `r, s ⊥ e` the Born weight of `⟨e⟩` and `⟨e + s⟩` is
    `1/(1 + |s|²)`, and `⟨e + r⟩` is implied between `⟨e⟩` and `⟨e + s⟩` if and only if `r ⊥ s - r`: a right
    angle at `r`. -/
def picture : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {V : Type v} [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V), H.Inner → ∀ (e r s : V) (e0 : e ≠ 0)
    (r0 : e + r ≠ 0) (s0 : e + s ≠ 0),
  H.form e e = 1 → H.form e r = 0 → H.form e s = 0 → H.pr (line K e e0) (line K (e + s) s0) = 1 / (1 + H.len s ^ 2) ∧
    (H.excl.Implied (line K e e0) (line K (e + r) r0) (line K (e + s) s0) ↔ H.form r (s - r) = 0)

/-- **The three boxes.**  Between the rays of `(1, 1, 1)` and `(1, 1, -1)` the basis states `0` and `1` are
    implied, although they exclude each other, and the basis state `2` is not. -/
def three_boxes : Prop := ∃ (hx : (![1, 1, 1] : Fin 3 → ℝ) ≠ 0) (hy : (![1, 1, -1] : Fin 3 → ℝ) ≠ 0)
    (h1 : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0) (h2 : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0)
    (h3 : (![0, 0, 1] : Fin 3 → ℝ) ≠ 0), ¬ (std ℝ (Fin 3)).excl.perp (line ℝ _ hx) (line ℝ _ hy) ∧
  (std ℝ (Fin 3)).excl.Implied (line ℝ _ hx) (line ℝ _ h1) (line ℝ _ hy) ∧
    (std ℝ (Fin 3)).excl.Implied (line ℝ _ hx) (line ℝ _ h2) (line ℝ _ hy) ∧
  ¬ (std ℝ (Fin 3)).excl.Implied (line ℝ _ hx) (line ℝ _ h3) (line ℝ _ hy) ∧
    (std ℝ (Fin 3)).excl.perp (line ℝ _ h1) (line ℝ _ h2)

/-! ### Sequences on a space -/

/-- **Turning a step.**  If `U` and `V` begin in the same state and `π(V) < π(U)`, then `V ≈ UL` for a sequence
    `L`. -/
def turning : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {V : Type v} [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V), H.Inner → 3 ≤ Module.rank Kᵐᵒᵖ V →
  ∀ {x c b : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x c) (W : H.excl.Seq x b), H.pi W < H.pi U →
    ∃ L : H.excl.Seq c b, Seq.Eqv W (U.app L)

/-- **Looking back**, at the sequences that end in `a`: with (R2) in the form that an earlier yes costs,
    `π(U) > π(V)` implies that `U` is more plausible than `V`; and if any two sequences can be compared, the
    three rules hold if and only if the ranking is the one by `π`. -/
def looking_back : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {V : Type v} [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V), H.Inner → 3 ≤ Module.rank Kᵐᵒᵖ V →
    ∀ (a : Point (Submodule Kᵐᵒᵖ V)) (R : H.excl.BackRanking a),
  (R.R1 → R.R2 → ∀ U W : H.excl.To a, H.pi W.2 < H.pi U.2 → R.gt U W) ∧
    (R.Total → ((R.R1 ∧ R.R2 ∧ R.R3) ↔ ∀ U W : H.excl.To a, R.ge U W ↔ H.pi W.2 ≤ H.pi U.2))

/-- **A second system.**  With `a = (1, 0)`, `u = (1, 1)` and `r = (1, 3)`, the state `u ⊗ u` is implied between
    `a ⊗ a` and `r ⊗ a`, and the weights are `1/10 = 4/10 · 1/4`. -/
def second_system : Prop := ∃ (a0 : (![1, 0] : Fin 2 → ℝ) ≠ 0) (u0 : (![1, 1] : Fin 2 → ℝ) ≠ 0)
    (r0 : (![1, 3] : Fin 2 → ℝ) ≠ 0),
  (std ℝ (Fin 2 × Fin 2)).excl.Implied (line ℝ _ (ten_ne a0 a0)) (line ℝ _ (ten_ne u0 u0)) (line ℝ _ (ten_ne r0 a0)) ∧
  (std ℝ (Fin 2 × Fin 2)).pr (line ℝ _ (ten_ne a0 a0)) (line ℝ _ (ten_ne r0 a0)) = 1 / 10 ∧
    (std ℝ (Fin 2 × Fin 2)).pr (line ℝ _ (ten_ne a0 a0)) (line ℝ _ (ten_ne u0 u0)) = 1 / 4 ∧
  (std ℝ (Fin 2 × Fin 2)).pr (line ℝ _ (ten_ne u0 u0)) (line ℝ _ (ten_ne r0 a0)) = 4 / 10

/-- **Rules for amplitudes.**  The amplitude depends only on the vectors at the ends, `π(U) = |τ_U|²`, and
    amplitudes are multiplied when one sequence follows another. -/
def amplitude_rules : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {V : Type v} [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V), H.Inner → ∀ r : Point (Submodule Kᵐᵒᵖ V) → V,
    H.Units r →
  (∀ (r' : Point (Submodule Kᵐᵒᵖ V) → V), H.Units r' → ∀ {x y} (U : H.excl.Seq x y), r x = r' x → r y = r' y →
    H.amp r U = H.amp r' U) ∧
  (∀ {x y} (U : H.excl.Seq x y), H.pi U = ‖H.amp r U‖ ^ 2) ∧
    (∀ {x y z} (U : H.excl.Seq x y) (W : H.excl.Seq y z), H.amp r (U.app W) = H.amp r W * H.amp r U) ∧
  ∀ {x y} (h : ¬ H.excl.perp x y), H.amp r (Seq.step h) = H.form (r y) (r x)

/-- **Common continuations.**  Over every division ring with involution and in dimension at least three, any two
    sequences `A` and `B` from a state have continuations with `AA' ≈ BB'`. -/
def common_continuation : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V]
    (H : Herm D V), 3 ≤ Module.rank Dᵐᵒᵖ V →
  ∀ {x y z : Point (Submodule Dᵐᵒᵖ V)} (A : H.excl.Seq x y) (B : H.excl.Seq x z), ∃ (t : _) (A' : H.excl.Seq y t)
    (B' : H.excl.Seq z t), Seq.Eqv (A.app A') (B.app B')

/-- **Returns become numbers.**  Let `∼` be an equivalence relation between the returns at `a` that allows
    implied states to be inserted, (i), and common parts to be cancelled, (ii) (`E.Rel a`).  There are a group
    `Γ` that contains the classes, with `[UV] = [V][U]`, and `ω(y, x) ∈ Γ` with `ω(x, x) = 1` such that `[U]` is
    the product of the `ω` of its steps, and `ω(y, x) = ω(y, z) ω(z, x)` for `z` implied between `x` and `y`;
    and there is a multiplicative map `c` with `[U] = c(τ_U)`. -/
def returns_as_numbers : Prop := ∀ {D : Type u} {V : Type u} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V] (H : Herm D V), 3 ≤ Module.rank Dᵐᵒᵖ V → ∀ r : Point (Submodule Dᵐᵒᵖ V) → V, Reps r →
  ∀ (a : Point (Submodule Dᵐᵒᵖ V)) (T : H.excl.Seq a a → H.excl.Seq a a → Prop), H.excl.Rel a T → ∃ (Γ : Type u)
    (_ : Group Γ) (cls : H.excl.Seq a a → Γ),
    (∀ U W, cls U = cls W ↔ T U W) ∧ (∀ U W, cls (U.app W) = cls W * cls U) ∧
    (∃ ω : Point (Submodule Dᵐᵒᵖ V) → Point (Submodule Dᵐᵒᵖ V) → Γ, (∀ x, ω x x = 1) ∧ (∀ U, cls U = U.val ω) ∧
      ∀ {x z y}, ¬ H.excl.perp x y → ¬ H.excl.perp x z → ¬ H.excl.perp z y → H.excl.Implied x z y →
        ω z y * ω x z = ω x y) ∧
    ∃ c : D → Γ, (∀ s t, s ≠ 0 → t ≠ 0 → c (s * t) = c s * c t) ∧ ∀ U, cls U = c (H.amp r U)

/-- **Detours.**  In dimension at least four, detours `(x, y, x)` of the same size `p(x, y)` are related by `≈`;
    one of size `p` and one of size `p'` give one of size `pp'`; and a detour can be moved past every sequence
    `A`. -/
def detours : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {V : Type v} [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V), H.Inner → 4 ≤ Module.rank Kᵐᵒᵖ V →
  (∀ {x y y'} (h : ¬ H.excl.perp x y) (h' : ¬ H.excl.perp x y'), H.pr x y = H.pr x y' → Seq.Eqv (Seq.back h)
    (Seq.back h')) ∧
  (∀ {x y y' y''} (h : ¬ H.excl.perp x y) (h' : ¬ H.excl.perp x y') (h'' : ¬ H.excl.perp x y''),
    H.pr x y'' = H.pr x y * H.pr x y' → Seq.Eqv ((Seq.back h).app (Seq.back h')) (Seq.back h'')) ∧
  ∀ {x z y y'} (A : H.excl.Seq x z) (h : ¬ H.excl.perp x y) (h' : ¬ H.excl.perp z y'), H.pr x y = H.pr z y' →
    Seq.Eqv ((Seq.back h).app A) (A.app (Seq.back h'))

/-- **A triangle and a detour.**  In dimension at least four let `u`, `k`, `v` be unit vectors with the positive
    inner products `⟨k, u⟩ = a`, `⟨v, k⟩ = b`, `⟨v, u⟩ = c`, and `ρ = ba/c`.  Then `(u, k, v) ≈ f_ρ (u, v)` if
    `ρ ≤ 1`, and `(u, v) ≈ f_{1/ρ} (u, k, v)` if `ρ ≥ 1`, where `f_p` is any detour `(u, y, u)` of the size
    `p(u, y) = p`.  (A size is at most one.) -/
def triangle : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {V : Type v} [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V), H.Inner → 4 ≤ Module.rank Kᵐᵒᵖ V → ∀ (u k v : V)
    (u0 : u ≠ 0) (k0 : k ≠ 0) (v0 : v ≠ 0) (a b c : ℝ),
  H.form u u = 1 → H.form k k = 1 → H.form v v = 1 → 0 < a → 0 < b → 0 < c → H.form k u = algebraMap ℝ K a →
    H.form v k = algebraMap ℝ K b → H.form v u = algebraMap ℝ K c →
  ∀ (uk : ¬ H.excl.perp (line K u u0) (line K k k0)) (kv : ¬ H.excl.perp (line K k k0) (line K v v0))
    (uv : ¬ H.excl.perp (line K u u0) (line K v v0)) (y : Point (Submodule Kᵐᵒᵖ V))
    (hy : ¬ H.excl.perp (line K u u0) y), (H.pr (line K u u0) y = b * a / c →
      Seq.Eqv ((Seq.step uk).app (Seq.step kv)) ((Seq.back hy).app (Seq.step uv))) ∧
      (H.pr (line K u u0) y = c / (b * a) → Seq.Eqv (Seq.step uv)
        ((Seq.back hy).app ((Seq.step uk).app (Seq.step kv))))

/-- **Nothing has to be cancelled**, in dimension at least four: if `AU ≈ AV` or `UA ≈ VA`, then `U ≈ V`. -/
def nothing_to_cancel : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {V : Type v} [AddCommGroup V] [Module Kᵐᵒᵖ V] (H : Herm K V), H.Inner → 4 ≤ Module.rank Kᵐᵒᵖ V →
  (∀ {x y z} (A : H.excl.Seq x y) (U W : H.excl.Seq y z), Seq.Eqv (A.app U) (A.app W) → Seq.Eqv U W) ∧
  ∀ {x y z} (A : H.excl.Seq y z) (U W : H.excl.Seq x y), Seq.Eqv (U.app A) (W.app A) → Seq.Eqv U W

/-- **Dimension three.**  Over every division ring with involution and in dimension at least three, returns have
    the same amplitude if and only if they are related by the smallest equivalence relation that allows implied
    states to be inserted and common parts to be cancelled. -/
def dimension_three : Prop := ∀ {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V]
    [Module Dᵐᵒᵖ V]
    (H : Herm D V), 3 ≤ Module.rank Dᵐᵒᵖ V → ∀ r : Point (Submodule Dᵐᵒᵖ V) → V, Reps r →
  ∀ (a : Point (Submodule Dᵐᵒᵖ V)) (U W : H.excl.Seq a a), H.amp r U = H.amp r W ↔ ∀ T, H.excl.Rel a T → T U W

/-- **Dense states.**  Let `D` be a division ring with involution, dense in `K` by `φ`, and `H` a Hermitian
    space over `D` of dimension at least three with `φ(q(v)) > 0` for `v ≠ 0`.  If common parts may be cancelled
    (`Least` is the smallest relation that allows it), any two returns can be exchanged if and only if `K` is
    commutative, and some return is not related to itself read backwards if and only if the conjugation of `K`
    is not trivial. -/
def dense_states : Prop := ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] (H : Herm D V)
    (φ : D →+* K), H.Positive φ → 3 ≤ Module.rank Dᵐᵒᵖ V →
  DenseRange φ → ∀ a : Point (Submodule Dᵐᵒᵖ V), ((∀ U W : H.excl.Seq a a, H.Least (U.app W) (W.app U)) ↔
    ∀ x y : K, x * y = y * x) ∧
    ((∃ U : H.excl.Seq a a, ¬ H.Least U U.rev) ↔ ∃ z : K, star z ≠ z)

/-! ### The rules without a space -/

/-- **The returns have numbers.**  If a ranking in which any two sequences can be compared satisfies (R2)–(R5)
    and there is a detour at `a`, the returns at `a` have numbers `g(U) ∈ (0, 1]` with `g(UV) = g(U) g(V)` such
    that the more plausible return has the greater number, and they are unique up to a positive power. -/
def numbers_of_returns : Prop := ∀ {X : Type u} (E : Excl X) (a : X) (R : E.Ranking a), R.Total → R.R2 → R.R3 →
    R.R4 → R.R5 →
    (∃ L : E.Seq a a, L.length ≠ 0) →
  (∃ g : E.Seq a a → ℝ, (∀ U, 0 < g U ∧ g U ≤ 1) ∧ (∀ U W, g (U.app W) = g U * g W) ∧ ∀ U W : E.Seq a a,
    R.ge U.fr W.fr ↔ g W ≤ g U) ∧
  ∀ g g' : E.Seq a a → ℝ, ((∀ U, 0 < g U ∧ g U ≤ 1) ∧ (∀ U W, g (U.app W) = g U * g W) ∧ ∀ U W : E.Seq a a,
    R.ge U.fr W.fr ↔ g W ≤ g U) →
    ((∀ U, 0 < g' U ∧ g' U ≤ 1) ∧ (∀ U W, g' (U.app W) = g' U * g' W) ∧ ∀ U W : E.Seq a a, R.ge U.fr W.fr ↔
      g' W ≤ g' U) → ∃ κ : ℝ, 0 < κ ∧ ∀ U, g' U = g U ^ κ

/-- **Three states in the place of four.**  Let there be three states that exclude one another, in place of
    four, and let a ranking at `a` satisfy (R1)–(R6).  Then there are numbers `p(x, y)`, zero exactly for states
    that exclude each other, whose products give the ranking, and either the states are unit vectors of a
    Hilbert space over `ℝ`, `ℂ` or `ℍ` with `p(x, y) = |⟨x, y⟩|²`, or they are points of the octonion plane with
    `p(x, y) = tr(x ∘ y)`, and then no four states exclude one another. -/
def three_states : Prop := ∀ {X : Type u} (E : Excl X), E.Rich3 → ∀ (a : X) (R : E.Ranking a), R.Total → R.R1 → R.R2 →
    R.R3 → R.R4 → R.R5 → R.R6 →
  ∃ T : Table X, (∀ x y, T.p x y = 0 ↔ E.perp x y) ∧ (∀ U V : E.From a, R.ge U V ↔ V.2.val T.p ≤ U.2.val T.p) ∧
    (T.Rays ℝ ∨ T.Rays ℂ ∨ T.Rays ℍ ∨ ((∃ Φ : X → OP2, ∀ x y, T.p x y = (Φ x).p (Φ y)) ∧
      ¬ ∃ a b c d, E.perp a b ∧ E.perp a c ∧ E.perp a d ∧ E.perp b c ∧ E.perp b d ∧ E.perp c d))

/-- **The octonion plane satisfies the rules.**  On the points of `𝕆P²`, with `tr(x ∘ y) = 0` as exclusion, (X1)
    and (X2) hold, there are three states that exclude one another but not four, and at every point the ranking
    by the products of the numbers `tr(x ∘ y)` satisfies (R1)–(R6). -/
def octonion_plane : Prop := ∀ a : OP2, OP2.table.excl.Rich3 ∧ ¬ OP2.table.excl.Rich ∧
    let R : OP2.table.excl.Ranking a := Ranking.byProd OP2.table.p
  R.Total ∧ R.R1 ∧ R.R2 ∧ R.R3 ∧ R.R4 ∧ R.R5 ∧ R.R6

end Rankings
