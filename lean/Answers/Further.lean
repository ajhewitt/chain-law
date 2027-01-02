import Answers.Words.Cases
import Answers.Words.Densities
import Answers.Words.QuatWorld
import Answers.Words.Systems
import Canon.VonNeumann.HilbertTensor

/-!
# Answers: further results

What Premise (1) gives without Premise (2); what holds for a question among others; what asking changes; two systems;
and symmetries.  These are statements, and `Answers/Proofs.lean` has their proofs.
-/

set_option autoImplicit false

universe u

open scoped InnerProductSpace Quaternion
open VonNeumannAlgebra

namespace Answers

open ChainLaw ChainLaw.World

/-! ### The premises together -/

/-- **The premises are consistent**: every complex Hilbert space of dimension at least three, with all its
    projections as answers, has (1) and (2). -/
def consistent : Prop := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (e : H) (he : ‖e‖ = 1), 3 ≤ Module.rank ℂ H →
    ∃ ans, (allProj (𝕜 := ℂ) e he).Premise1 ans ∧ (allProj (𝕜 := ℂ) e he).Premise2 ans

/-- **Rational numbers are enough**: some world with (1) and (2) has countably many answers, and all its
    probabilities are rational.  (The answers are the projections of `ℂ³` with entries in `ℚ(i)`.) -/
def rational_numbers : Prop := ∃ (A : Type) (W : World A), Countable A ∧
  (∃ ans, W.Premise1 ans ∧ W.Premise2 ans) ∧ ∀ w, ∃ q : ℚ, W.P w = q

/-- **What (2) says of one round trip holds for all.**  Let (1) and (2) hold.  Whatever three states exclude one
    another, the order of two noes can matter, and any two round trips can be exchanged. -/
def all_round_trips : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans → W.Premise2 ans → ∀ a b c,
  Excludes ans a b → Excludes ans a c → Excludes ans b c → OrderCanMatter ans a b c ∧ RoundTripsExchange ans a b c

/-- **Two other forms of (2).**  Let (1) hold.  Then (2) says: all states agree which way a round trip went.  For some seven states, finding
    `x` again is more likely after `y' z' b' s' t'` than after `z' y' b' s' t'`, whatever the state `x` strictly between `a` and `c`.  It is
    enough that this is so for some `x`, and that for none it is the other way round. -/
def all_agree : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans →
  (W.Premise2 ans ↔ ∃ a b c y z s t, Seven ans a b c y z s t ∧
    ∀ x, StrictlyBetween ans a c x → found ans z y b s t x < found ans y z b s t x) ∧
  (W.Premise2 ans ↔ ∃ a b c y z s t, Seven ans a b c y z s t ∧
    (∃ x, StrictlyBetween ans a c x ∧ found ans z y b s t x < found ans y z b s t x) ∧
    ∀ x, StrictlyBetween ans a c x → found ans z y b s t x ≤ found ans y z b s t x)

/-! ### Premise (1) without Premise (2) -/

/-- **What (1) gives.**  If (1) holds and three states exclude one another, the world is that of a real, a
    complex or a quaternionic Hilbert space of dimension at least three, or its states are a dense subplane of
    the octonion plane. -/
def from_premise1 : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans → W.ThreeStates ans →
  W.IsReal ∨ W.IsComplex ∨ W.IsQuaternionic ∨ W.IsOctonionic ans

/-- **Four states.**  If (1) holds and four states exclude one another, the octonion plane is excluded, too. -/
def four_states : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans → ∀ a b c d,
  Excludes ans a b → Excludes ans a c → Excludes ans b c → Excludes ans a d → Excludes ans b d →
    Excludes ans c d → W.IsReal ∨ W.IsComplex ∨ W.IsQuaternionic

/-- **What the order of the answers tells.**  Let (1) hold, and let `a`, `b`, `c` exclude one another.  Over `ℝ`
    the order of two noes cannot matter, and round trips can always be exchanged.  Over `ℂ` the order can
    matter, and round trips can always be exchanged.  Over `ℍ` and in the octonion plane the order can matter, but no
    round trip in which it matters in a state `x` can be exchanged there with all those that begin with the same no. -/
def what_order_tells : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans → ∀ a b c,
  Excludes ans a b → Excludes ans a c → Excludes ans b c →
    (W.IsReal → ¬ OrderCanMatter ans a b c ∧ RoundTripsExchange ans a b c) ∧
    (W.IsComplex → OrderCanMatter ans a b c ∧ RoundTripsExchange ans a b c) ∧
    (W.IsQuaternionic → OrderCanMatter ans a b c ∧ ∀ x y z, Between ans a c x → Between ans a b y → Between ans a b z →
      OrderMatters ans b x y z → ∃ r, Between ans a b r ∧ ¬ Exchange x (noes ans [y, z] b) (noes ans [y, r] b)) ∧
    (W.IsOctonionic ans → OrderCanMatter ans a b c ∧ ∀ x y z, Between ans a c x → Between ans a b y → Between ans a b z →
      OrderMatters ans b x y z → ∃ r, Between ans a b r ∧ ¬ Exchange x (noes ans [y, z] b) (noes ans [y, r] b))

/-- **Two definitions of a Hilbert space over `ℍ` agree.**  In `IsQuaternionic` it is a real Hilbert space with
    a multiplication by quaternions from the right in which lengths multiply.  For a multiplication from the
    right this says the same as the usual definition: there is an inner product with values in `ℍ` whose real
    part is the given one. -/
def quaternionic_spaces : Prop := ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (rt : ℍ →ₗ[ℝ] H →ₗ[ℝ] H), (∀ v, rt 1 v = v) → (∀ p q v, rt (p * q) v = rt q (rt p v)) →
    ((∀ q v, ‖rt q v‖ = ‖v‖ * ‖q‖) ↔ ∃ f : H → H → ℍ, (∀ u v, (f u v).re = ⟪u, v⟫_ℝ) ∧
      (∀ u v q, f u (rt q v) = f u v * q) ∧ ∀ u v, star (f u v) = f v u)

/-- **The case of `ℍ` occurs**: `ℍⁿ`, `n ≥ 3`, with all its projections. -/
def quaternions_occur : Prop := ∀ (n : ℕ), 3 ≤ n → ∀ (e : Quat.V (Fin n)) (he : ‖e‖ = 1),
  (Quat.world e he).IsQuaternionic ∧
    ∃ ans, (Quat.world e he).Premise1 ans ∧ (Quat.world e he).ThreeStates ans

/-- **The case of the octonions occurs**: some world with (1) has three states that exclude one another, and its
    states are all points of the octonion plane. -/
def octonions_occur : Prop := ∃ (A : Type) (W : World A) (ans : W.State → A), W.Premise1 ans ∧
  W.ThreeStates ans ∧ ∃ Φ, W.OctonionRep ans Φ ∧ Function.Surjective Φ

/-- **Without three states that exclude one another.**  If (1) holds and no three states exclude one another,
    there is only the own state, or the states come in pairs: every state `y` excludes exactly one state `z`,
    and `p(x, y) + p(x, z) = 1` for all `x`. -/
def no_three_states : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans → ¬ W.ThreeStates ans →
  (∀ x : W.State, x = own W) ∨ W.InPairs ans

/-! ### A question among others -/

/-- **Nothing stands alone.**  Let (1) hold.  Then these are equivalent: (i) two different questions, each open
    in some state, have no order; (ii) nothing stands alone; (iii) some answer does not wipe out what came
    before; (iv) three states exclude one another.  In that case any two questions as in (i) are partners. -/
def nothing_alone : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans →
  List.TFAE [W.TwoFree, W.NothingAlone, W.Spares, W.ThreeStates ans] ∧
    (W.ThreeStates ans → ∀ Q R, ¬ W.SameQuestion Q R → (∃ x : W.State, OpenIn x Q) →
      (∃ x : W.State, OpenIn x R) → W.NoOrder Q R → W.Partner Q R)

/-- **A qubit among other questions.**  Let (1) hold and let the questions in `S` form a qubit with the numbers
    `q`.  (a) If nothing stands alone, `q(Y, Z) = (1 + n_Y · n_Z)/2 = cos²(θ/2)`.  (b) So it is if some question
    `B`, open in some state, has no order with any of them, and it is then a partner of each.  (c) If something
    stands alone, the states come in pairs. -/
def qubit_law : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans →
  ∀ (S : Set A) (q : A → A → ℝ), W.Qubit S q →
    (W.NothingAlone → W.Rule S q) ∧
    (∀ B, (∃ x : W.State, OpenIn x B) → (∀ Y ∈ S, W.NoOrder B Y) →
      W.Rule S q ∧ ∀ Y ∈ S, W.Partner Y B) ∧
    (¬ W.NothingAlone → W.InPairs ans)

/-- **A qubit with a sphere in dimension five.**  On `ℂ⁴`, with all projections as answers, some questions form
    a qubit whose unit vectors fill the unit sphere of a space of dimension five.  Each of its questions has a
    partner, but only trivial questions have no order with all of them. -/
def qubit_of_dimension_five : Prop := ∀ (e : EuclideanSpace ℂ (Fin 4)) (he : ‖e‖ = 1),
  let W := allProj (𝕜 := ℂ) e he
  ∃ (S : Set (Proj ℂ (EuclideanSpace ℂ (Fin 4)))) (q : _ → _ → ℝ)
    (n : Proj ℂ (EuclideanSpace ℂ (Fin 4)) → EuclideanSpace ℝ (Fin 5)),
    W.Qubit S q ∧ (∀ Y ∈ S, ‖n Y‖ = 1) ∧ (∀ m, ‖m‖ = 1 → ∃ Y ∈ S, n Y = m) ∧
    (∀ Y ∈ S, ∀ Z ∈ S, q Y Z = (1 + ⟪n Y, n Z⟫_ℝ) / 2) ∧
    (∀ Y ∈ S, ∃ B, W.Partner Y B) ∧ ∀ B, (∀ Y ∈ S, W.NoOrder B Y) → W.Trivial B

/-- **A qubit that is a whole system.**  Let *here* and *elsewhere* be as in `two_systems`.  If all questions
    here, apart from the trivial one, form a qubit, then its unit vectors fill the unit sphere of a space of
    dimension three. -/
def qubit_of_dimension_three : Prop := ∀ (A : Type u) (W : World A) (H : Type u) [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (e : H) (Qh : A → H →L[ℂ] H), Rep W e Qh → Gapless Qh →
    ∀ here elsewhere : Set A, W.Split here elsewhere →
      ∀ q : A → A → ℝ, W.Qubit {Y | Y ∈ here ∧ ¬ W.Trivial Y} q →
        ∃ n : A → EuclideanSpace ℝ (Fin 3), (∀ Y ∈ here, ¬ W.Trivial Y → ‖n Y‖ = 1) ∧
          (∀ m : EuclideanSpace ℝ (Fin 3), ‖m‖ = 1 → ∃ Y ∈ here, ¬ W.Trivial Y ∧ n Y = m) ∧
          ∀ Y ∈ here, ¬ W.Trivial Y → ∀ Z ∈ here, ¬ W.Trivial Z → q Y Z = (1 + ⟪n Y, n Z⟫_ℝ) / 2

/-- **An example of a qubit that is a whole system**: all projections of `ℂ²`, with only the trivial questions
    elsewhere. -/
def qubit_of_dimension_three_example : Prop := ∀ (e : EuclideanSpace ℂ (Fin 2)) (he : ‖e‖ = 1),
  let W := allProj (𝕜 := ℂ) e he
  W.Split Set.univ {Q | W.Trivial Q} ∧ ∃ q, W.Qubit {Y | Y ∈ Set.univ ∧ ¬ W.Trivial Y} q

/-- **One way is closed.**  Let (1) and (2) hold.  If `P(uQ′v) = 0`, then `P(uQv) = P(uv)`. -/
def one_way_closed : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans → W.Premise2 ans →
  ∀ (u v : List A) (Q : A), W.P (u ++ W.no Q :: v) = 0 → W.P (u ++ Q :: v) = W.P (u ++ v)

/-! ### States and their numbers -/

/-- **From sequences to a table.**  Let (1) hold.  (a) If `Q` is certain in `y`, then
    `p(x, y) = p(x, Q) p(xQ, y)`, and `p(x, y) = 0` if `Q` is not possible in `x`.  (b) `p(x, xQ) = p(x, Q)`;
    `xQ = x` if `Q` is certain in `x`; `xy = y`.  (c) Exclusion is symmetric.  (d) `Q′` is certain in the states
    that exclude every state in which `Q` is certain.  (e) Answers that are certain in the same states are the
    same. -/
def table_of_states : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans → ∀ (Q R : A) (x y : W.State),
  (y.prob [Q] = 1 →
    (∀ s, Leads x [Q] s → s.prob [Q] = 1 ∧ x.prob [ans y] = x.prob [Q] * s.prob [ans y]) ∧
      (x.prob [Q] = 0 → x.prob [ans y] = 0)) ∧
  (∀ s, Leads x [Q] s → x.prob [ans s] = x.prob [Q] ∧ (x.prob [Q] = 1 → s = x)) ∧
  (∀ s, Leads x [ans y] s → s = y) ∧
  (Excludes ans x y ↔ Excludes ans y x) ∧
  (x.prob [W.no Q] = 1 ↔ ∀ z : W.State, z.prob [Q] = 1 → Excludes ans x z) ∧
  ((∀ z : W.State, z.prob [Q] = 1 ↔ z.prob [R] = 1) → W.Same Q R)

/-- **Transition probabilities are symmetric**, if three states exclude one another. -/
def symmetric : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans → W.ThreeStates ans →
  ∀ x y : W.State, x.prob [ans y] = y.prob [ans x]

/-- **Three ways interfere only in pairs.**  Let `c`, `u`, `t` exclude one another, and let `x` be a state of
    their plane.  The probability of a yes to `y`, less what is left of it when one of the three ways is closed
    by a no, plus what is left when one way is taken by a yes, is zero: there is no third-order interference. -/
def three_ways : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans → ∀ c u t x y : W.State,
  Excludes ans c u → Excludes ans c t → Excludes ans u t →
    (∀ z, Excludes ans z c → Excludes ans z u → Excludes ans z t → Excludes ans x z) →
      x.prob [ans y] - (x.prob [W.no (ans c), ans y] + x.prob [W.no (ans u), ans y] +
        x.prob [W.no (ans t), ans y]) + (x.prob [ans c, ans y] + x.prob [ans u, ans y] +
          x.prob [ans t, ans y]) = 0

/-- **The chain law without a word about states.**  If every state has an answer that is certain in it alone,
    the chain law of (1) is equivalent to the chain law without a word about states. -/
def law_of_sequences : Prop := ∀ (A : Type u) (W : World A) (ans : W.State → A),
  (∀ x y : W.State, y.prob [ans x] = 1 ↔ y = x) → (W.Premise1 ans ↔ W.ChainLaw)

/-- **When two questions have no order.**  (a) Two questions have no order if and only if no answer to one of
    them spoils an answer to the other.  (b) If `Q` is certain wherever `R` is, their questions have no order.
    -/
def no_order : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans → ∀ Q R,
  (W.NoOrder Q R ↔ ∀ B₁ B₂, (B₁ = Q ∨ B₁ = W.no Q) → (B₂ = R ∨ B₂ = W.no R) →
      ∀ x : W.State, x.prob [B₁, B₂, W.no B₁] = 0 ∧ x.prob [B₂, B₁, W.no B₂] = 0) ∧
  ((∀ x : W.State, x.prob [R] = 1 → x.prob [Q] = 1) → W.NoOrder Q R)

/-- **The theorem of Hurwitz, in any dimension**: a real inner product space of any dimension, with a product
    that has a unit and multiplies lengths, is `ℝ`, `ℂ`, `ℍ` or the octonions, with its product, its lengths and
    its unit. -/
def hurwitz : Prop := ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℝ K] (C : LengthMul K),
  (∃ f : ℝ ≃ₗᵢ[ℝ] K, f 1 = C.one ∧ ∀ x y, f (x * y) = C.mul (f x) (f y)) ∨
  (∃ f : ℂ ≃ₗᵢ[ℝ] K, f 1 = C.one ∧ ∀ x y, f (x * y) = C.mul (f x) (f y)) ∨
  (∃ f : ℍ ≃ₗᵢ[ℝ] K, f 1 = C.one ∧ ∀ x y, f (x * y) = C.mul (f x) (f y)) ∨
  (∃ f : Oct ≃ₗᵢ[ℝ] K, f (Oct.mk 1 0) = C.one ∧ ∀ x y, f (Oct.mul x y) = C.mul (f x) (f y))

/-! ### Asking makes a difference -/

/-- **To know or to change.**  An answer that is possible in `x` is certain there if and only if it leaves the
    state as it was. -/
def know_or_change : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans →
  ∀ (x : W.State) (Q : A), 0 < x.prob [Q] → (x.prob [Q] = 1 ↔ Leads x [Q] x)

/-- **Nothing is told for free.**  Let the question of `Q` be open in `x`, and let `Q` be certain after the
    answers `L`.  Then one of these answers belongs to a question that is open in `x`, and the answer that asks
    for `x` is certain no longer. -/
def cost : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans → ∀ (x s : W.State) (L : List A) (Q : A),
  OpenIn x Q → Leads x L s → s.prob [Q] = 1 → (∃ R ∈ L, OpenIn x R) ∧ s.prob [ans x] < 1

/-- **How much a question changes.**  Let (1) hold, and let three states exclude one another.  Let `Q` be open
    in `x` and lead to `t`, and `Q′` to `s`.  With the product `f_x · f_y = p(x, y)/2` the squared length of
    `f_x - p(x,Q) f_t - p(x,Q′) f_s` is `p(x,Q) p(x,Q′)`. -/
def how_much_changes : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans → W.ThreeStates ans →
  ∀ (x t s : W.State) (Q : A), Leads x [Q] t → Leads x [W.no Q] s →
    let p := fun x y : W.State => x.prob [ans y]
    let a := x.prob [Q]
    let b := x.prob [W.no Q]
    (p x x + a * a * p t t + b * b * p s s - a * p x t - a * p t x - b * p x s - b * p s x
      + a * b * p t s + a * b * p s t) / 2 = a * b

/-- **Interference.**  Asking changes the probability of `uv` by at most `2 √(P(uQv) P(uQ′v))`. -/
def interference : Prop := ∀ (A : Type u) (W : World A) ans, W.Premise1 ans → W.Premise2 ans →
  ∀ (u v : List A) (Q : A), |W.P (u ++ v) - (W.P (u ++ Q :: v) + W.P (u ++ W.no Q :: v))| ≤
    2 * Real.sqrt (W.P (u ++ Q :: v) * W.P (u ++ W.no Q :: v))

/-- **Mixtures.**  If a question is put after `u` and its answer is not known, the density operator `ϱ` becomes
    `Q̂ ϱ Q̂ + Q̂′ ϱ Q̂′`: this gives the probabilities `P(uQv) + P(uQ′v)`. -/
def mixtures : Prop := ∀ (A : Type u) (W : World A) (H : Type u) [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] (e : H) (Qh : A → H →L[ℂ] H),
    Rep W e Qh → ∀ (u : List A) (Q : A), ∃ ϱ : H →L[ℂ] H, (∀ v, dens Qh ϱ v = W.P (u ++ v)) ∧
      ∀ v, dens Qh (Qh Q * ϱ * Qh Q + Qh (W.no Q) * ϱ * Qh (W.no Q)) v =
        W.P (u ++ Q :: v) + W.P (u ++ W.no Q :: v)

/-! ### Two systems -/

/-- **Two systems are a tensor product.**  Let there be no gaps, and let *here* and *elsewhere* each consist of
    all questions that have no order with any question of the other, with only trivial questions in both.  Then
    `H = H₁ ⊗ H₂`, with the projections `M ⊗ 1` here and `1 ⊗ N` elsewhere, if and only if some answer here
    fixes all probabilities here. -/
def two_systems : Prop := ∀ (A : Type u) (W : World A) (H : Type u) [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (e : H) (Qh : A → H →L[ℂ] H), Rep W e Qh →
    Gapless Qh → ∀ here elsewhere : Set A, W.Split here elsewhere →
      (IsTensor Qh here elsewhere ↔ W.FixesAll here)

/-- **Two systems in finite dimension**: both statements are true. -/
def two_systems_finite : Prop := ∀ (A : Type u) (W : World A) (H : Type u) [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] (e : H) (Qh : A → H →L[ℂ] H),
    Rep W e Qh → Gapless Qh → ∀ here elsewhere : Set A, W.Split here elsewhere →
      IsTensor Qh here elsewhere ∧ W.FixesAll here

/-- **Every tensor product is two systems**: if the answers here are the projections `M ⊗ 1` and those elsewhere
    the projections `1 ⊗ N`, then each of the two sets consists of all questions that have no order with any
    question of the other, and only trivial ones are in both. -/
def tensor_products : Prop := ∀ (A : Type u) (W : World A) (H : Type u) [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (e : H) (Qh : A → H →L[ℂ] H), Rep W e Qh →
    Gapless Qh → ∀ here elsewhere : Set A, IsTensor Qh here elsewhere → W.Split here elsewhere

/-- **One of two systems has a density operator**: the probabilities of the sequences of answers here are those
    of `∑ |v i⟩⟨v i|` on `H₁`, with `∑ ‖v i‖² = 1`. -/
def two_systems_density : Prop := ∀ (A : Type u) (W : World A)
  (H₁ : Type u) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  (H₂ : Type u) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (e : H) (Qh : A → H →L[ℂ] H), Rep W e Qh →
  ∀ (U : HilbertTensor H₁ H₂ ≃ₗᵢ[ℂ] H) (here : Set A) (M : A → H₁ →L[ℂ] H₁),
    (∀ Q ∈ here, ∀ v, Qh Q (U v) = U (leftAmp (M Q) v)) →
    ∃ (ι : Set H₂) (v : ι → H₁), HasSum (fun i => ‖v i‖ ^ 2) 1 ∧
      ∀ w : List A, (∀ Q ∈ w, Q ∈ here) → HasSum (fun i => ‖apply M w (v i)‖ ^ 2) (W.P w)

/-- **A noisy source does no harm.**  If the answer `c` leaves the same state whatever came before it, then what
    follows `c` is a world by itself, to which all theorems apply. -/
def noisy_source : Prop := ∀ (A : Type u) (W : World A) (c : A), 0 < W.P [c] →
  (∀ u w, W.P (u ++ c :: w) * W.P [c] = W.P (u ++ [c]) * W.P (c :: w)) →
    ∃ W' : World A, W'.no = W.no ∧ ∀ u w, W.P (u ++ c :: w) = W.P (u ++ [c]) * W'.P w

/-- **Noise.**  Let `0 ≤ N ≤ 1` on `H₁`, and let `f` and `g` be orthogonal unit vectors of `H₂`.  With the
    positive roots `S` of `N` and `S'` of `1 - N` some unitary map `U` of `H₁ ⊗ H₂` takes `v ⊗ f` to
    `S v ⊗ f + S' v ⊗ g` for all `v`, and the ideal question of `f`, put after `U`, gets a yes in the state
    `v ⊗ f` with the probability `⟨v, N v⟩`. -/
def noise : Prop := ∀ (H₁ : Type u) [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  (H₂ : Type u) [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
  (N : H₁ →L[ℂ] H₁), 0 ≤ N → N ≤ 1 → ∀ (f g : H₂), ‖f‖ = 1 → ‖g‖ = 1 → ⟪f, g⟫_ℂ = 0 →
    ∃ (S S' : H₁ →L[ℂ] H₁) (U : HilbertTensor H₁ H₂ ≃ₗᵢ[ℂ] HilbertTensor H₁ H₂),
      0 ≤ S ∧ 0 ≤ S' ∧ S * S = N ∧ S' * S' = 1 - N ∧
      (∀ v, U (tensorVector v f) = tensorVector (S v) f + tensorVector (S' v) g) ∧
      ∀ v, ((‖rightAmp (onRay (𝕜 := ℂ) f).1 (U (tensorVector v f))‖ ^ 2 : ℝ) : ℂ) = ⟪v, N v⟫_ℂ

/-- **A source of the chain law.**  Set (1) and (2) aside, and suppose only that a question makes no difference
    if its answer is settled by what came before.  If the questions here have no order with those elsewhere, and
    each that is not trivial has one there that agrees with it in the own state, then the chain law holds here.
    -/
def source_of_the_chain_law : Prop := ∀ (A : Type u) (W : World A), W.Settled → ∀ (here elsewhere : Set A)
  (closed : ∀ Q ∈ here, W.no Q ∈ here), (∀ Q ∈ here, ∀ R ∈ elsewhere, W.NoOrder Q R) →
    (∀ Q ∈ here, W.Trivial Q ∨ ∃ R ∈ elsewhere, W.Twin Q R) → (W.restrict here closed).ChainLaw

/-- **From the source to a state.**  Such a system as a whole is in a mixture, and no question here asks for it.  But
    let `c` be a possible answer here, and `W'` what follows it.  If each state `x` of `W'` has an answer here that is
    certain in it alone and leaves the same state whatever came before it, then (1) holds in `W'`. -/
def source_in_a_state : Prop := ∀ (A : Type u) (W : World A), W.Settled → ∀ (here elsewhere : Set A)
  (closed : ∀ Q ∈ here, W.no Q ∈ here), (∀ Q ∈ here, ∀ R ∈ elsewhere, W.NoOrder Q R) →
    (∀ Q ∈ here, W.Trivial Q ∨ ∃ R ∈ elsewhere, W.Twin Q R) →
    let V := W.restrict here closed
    ∀ (c : here) (W' : World here), 0 < V.P [c] → W'.no = V.no → (∀ w, V.P (c :: w) = V.P [c] * W'.P w) →
      ∀ ans : W'.State → here, (∀ x y : W'.State, y.prob [ans x] = 1 ↔ y = x) →
        (∀ x u w, V.P (u ++ ans x :: w) * V.P [ans x] = V.P (u ++ [ans x]) * V.P (ans x :: w)) → W'.Premise1 ans

/-- **A maximally entangled pair** is an example for the source of the chain law: for some unit vector `e` of
    `ℂⁿ ⊗ ℂⁿ`, with all projections as answers, every question `M ⊗ 1` has a twin `1 ⊗ N`. -/
def entangled_pair : Prop := ∀ (n : ℕ), 0 < n →
  let V := EuclideanSpace ℂ (Fin n)
  ∃ (e : HilbertTensor V V) (he : ‖e‖ = 1), (allProj (𝕜 := ℂ) e he).Settled ∧
    ∀ (Q : Proj ℂ (HilbertTensor V V)) (M : V →L[ℂ] V), IsStarProjection M → Q.1 = leftAmp M →
      ∃ (R : Proj ℂ (HilbertTensor V V)) (N : V →L[ℂ] V),
        IsStarProjection N ∧ R.1 = rightAmp N ∧ (allProj (𝕜 := ℂ) e he).Twin Q R

/-! ### Symmetry -/

/-- **Symmetries.**  A permutation of the answers that takes noes to noes and states to states, and keeps all
    probabilities `p(x, Q)`, comes from a unitary or antiunitary map. -/
def symmetries : Prop := ∀ (A : Type u) (W : World A) (H : Type u) [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (e : H) (Qh : A → H →L[ℂ] H), Rep W e Qh →
    ∀ (g : A ≃ A), (∀ Q, g (W.no Q) = W.no (g Q)) → ∀ (f : W.State ≃ W.State),
      (∀ x Q, (f x).prob [g Q] = x.prob [Q]) →
        (∃ U : H ≃ₗᵢ[ℂ] H, ∀ Q v, Qh (g Q) (U v) = U (Qh Q v)) ∨
          (∃ U : H ≃ₗᵢ⋆[ℂ] H, ∀ Q v, Qh (g Q) (U v) = U (Qh Q v))

/-- **Up to names there is exactly one `P` without gaps for every dimension.**  If two worlds without gaps
    belong to Hilbert spaces of the same dimension, their answers correspond to one another, noes to noes, and
    corresponding sequences have the same probability. -/
def one_kinematics : Prop := ∀ (A : Type u) (W : World A) (H : Type u) [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] (e : H) (Qh : A → H →L[ℂ] H), Rep W e Qh → Gapless Qh →
  ∀ (A' : Type u) (W' : World A') (H' : Type u) [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
    [CompleteSpace H'] (e' : H') (Qh' : A' → H' →L[ℂ] H'), Rep W' e' Qh' → Gapless Qh' →
    Nonempty (H ≃ₗᵢ[ℂ] H') → ∃ r : A → A' → Prop, (∀ Q, ∃ Q', r Q Q') ∧ (∀ Q', ∃ Q, r Q Q') ∧
      (∀ Q Q', r Q Q' → r (W.no Q) (W'.no Q')) ∧
      ∀ w w', List.Forall₂ r w w' → W.P w = W'.P w'

end Answers
