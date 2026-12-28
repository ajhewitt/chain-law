import Answers.Proofs.Forward
import Answers.Proofs.Kinds
import Answers.Proofs.OctonionStates
import Answers.Proofs.RealRow
import Answers.Proofs.RightForward
import Shared.Table.Scalars

/-!
# The four number systems: `Answers.from_premise1` and `Answers.what_order_tells`

For three states that exclude one another the changes along one of them are an algebra in which
lengths multiply.  By Hurwitz's theorem it is `ℝ`, `ℂ`, `ℍ` or the octonions, and this decides
between the four cases (`Premise1.kinds`).  What the two halves of (2) say is then the same for all such
triples (`Premise1.space`).
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion

universe u

namespace ChainLaw.World

variable {A : Type u} {W : World A} {ans : W.State → A}

/-- A projection is known from the vectors that it fixes. -/
theorem proj_of_fixed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : H →L[ℝ] H} (hP : IsStarProjection P) {v : H} (h : ∀ x, P x = x ↔ ∃ q : ℝ, x = q • v) :
    P = (Submodule.span ℝ {v}).starProjection := by
  have twice : ∀ x, P (P x) = P x := fun x =>
    congrArg (fun B : H →L[ℝ] H => B x) hP.isIdempotentElem.eq
  have symm : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := by
    intro x y
    have h := hP.isSelfAdjoint
    rw [ContinuousLinearMap.isSelfAdjoint_iff'] at h
    conv_lhs => rw [← h]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  ext x
  refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
  · obtain ⟨q, hq⟩ := (h _).1 (twice x)
    rw [hq]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · rw [Submodule.mem_orthogonal]
    intro w hw
    obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have fix : P (q • v) = q • v := (h _).2 ⟨q, rfl⟩
    rw [inner_sub_right, ← symm, fix, sub_self]

/-- Over `ℝ` this is a real Hilbert space in the usual sense. -/
theorem RightRep.real {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {R : RightMul ℝ H} {e : H} {Qh : A → H →L[ℝ] H} (h : RightRep W R e Qh) : Rep W e Qh where
  unit := h.unit
  proj := h.proj
  no := h.no
  born := h.born
  dense := by
    refine h.dense.mono ?_
    rintro _ ⟨w, q, rfl⟩
    exact ⟨w, q, R.real q _⟩
  ray w hw := by
    obtain ⟨Q, hQ⟩ := h.ray w hw
    refine ⟨Q, proj_of_fixed (h.proj Q) fun x => (hQ x).trans ?_⟩
    exact exists_congr fun q => by rw [show R.rt q _ = q • _ from R.real q _]

/-- Three states that exclude one another are three rays that are orthogonal. -/
theorem _root_.ChainLaw.Vecs.three {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {H1 : W.Premise1 ans} {R : RightMul K H}
    {ψ : W.State → H} (V : Vecs H1.table R ψ) {a b c : W.State} (ab : Excludes ans a b)
    (ac : Excludes ans a c) (bc : Excludes ans b c) : R.Three := by
  have nz : ∀ x, ψ x ≠ 0 := fun x k => by
    have := V.norm_one x
    rw [k, norm_zero] at this; exact zero_ne_one this
  exact ⟨ψ a, ψ b, ψ c, nz _, nz _, nz _, fun q => ⟨V.perp ab q, V.perp ac q, V.perp bc q⟩⟩

/-- **The four cases for one triple.**  (In the case of `ℂ` the two halves of (2) follow from the
    representation.) -/
theorem Premise1.kinds (H : W.Premise1 ans) {a b c : W.State} (ab : Excludes ans a b)
    (ac : Excludes ans a c) (bc : Excludes ans b c) :
    (W.IsReal ∧
      ¬ OrderCanMatter ans a b c) ∨
    W.IsComplex ∨
    (W.IsQuaternionic ∧
      OrderCanMatter ans a b c ∧ ¬ RoundTripsExchange ans a b c) ∨
    (W.IsOctonionic ans ∧ (OrderCanMatter ans a b c ∧ ¬ RoundTripsExchange ans a b c) ∧
      ∀ d, Excludes ans a d → Excludes ans b d → ¬ Excludes ans c d) := by
  have h : H.table.Three := ⟨a, b, c, ab, ac, bc⟩
  have ab' : H.table.p a b = 0 := ab
  have ac' : H.table.p a c = 0 := ac
  have bc' : H.table.p b c = 0 := bc
  obtain ⟨v₀, hv, hva, hvb⟩ := H.table.third ab'
  obtain ⟨C, h1, h2⟩ := (h.sys c).numbers ac' bc' ab' hv hva hvb
  -- if the order of two noes cannot matter, all numbers are real
  have real : ¬ OrderCanMatter ans a b c → ∀ m, C.conj m = m := by
    intro no
    refine (h.sys c).real_of_order ac' bc' ab' hv h1 h2 fun v hv' => ?_
    by_contra hne
    exact no ((H.order_pairs h ab ac bc).2 ⟨v₀, v, hv, hv', hne⟩)
  -- if round trips can be exchanged, the numbers commute
  have com : RoundTripsExchange ans a b c → ∀ m n, C.mul m n = C.mul n m := by
    intro ex
    exact (h.sys c).comm_of_exchange ac' bc' ab' hv h1 h2 hva hvb fun v w hv' hw =>
      H.exchange_pairs h ab ac bc ex v₀ v v₀ w hv hv' hv hw
  rcases C.hurwitz with ⟨F, sur⟩ | ⟨F, sur⟩ | ⟨F, sur⟩ | ⟨F, sur⟩
  · -- the real numbers
    left
    constructor
    · obtain ⟨R, com, ray⟩ := (h.sys c).scalars ac' bc' ab' hv hva hvb h1 F sur
      obtain ⟨H', i1, i2, i3, R', ψ, V⟩ := h.exists_vecs R com ray ac'
      refine ⟨H', i1, i2, i3, _, _, V.rep.real, ?_⟩
      have on : Orthonormal ℝ ![ψ a, ψ b, ψ c] := by
        constructor
        · intro i; fin_cases i <;> exact V.norm_one _
        · intro i j hij
          fin_cases i <;> fin_cases j <;> first
            | exact absurd rfl hij
            | exact (V.perp ab).inner
            | exact (V.perp ac).inner
            | exact (V.perp bc).inner
            | exact (V.perp ab).symm.inner
            | exact (V.perp ac).symm.inner
            | exact (V.perp bc).symm.inner
      have := on.linearIndependent.cardinal_lift_le_rank
      simpa using this
    · rw [H.order_pairs h ab ac bc]
      rintro ⟨u, v, hu, hv', hne⟩
      refine hne ((h.sys c).order_of_real ac' bc' ab' hv h1 hva hvb (fun m => ?_) hu hv')
      obtain ⟨t, rfl⟩ := sur m
      rw [← F.map_conj]; rfl
  · -- the complex numbers
    right; left
    have assoc : ∀ m n y, C.mul m (C.mul n y) = C.mul (C.mul m n) y := by
      intro m n y
      obtain ⟨m, rfl⟩ := sur m
      obtain ⟨n, rfl⟩ := sur n
      obtain ⟨y, rfl⟩ := sur y
      rw [← F.map_mul, ← F.map_mul, ← F.map_mul, ← F.map_mul, mul_assoc]
    have comm : ∀ m n, C.mul m n = C.mul n m := by
      intro m n
      obtain ⟨m, rfl⟩ := sur m
      obtain ⟨n, rfl⟩ := sur n
      rw [← F.map_mul, ← F.map_mul, mul_comm]
    have some : OrderCanMatter ans a b c := by
      by_contra no
      have := real no (F.f Complex.I)
      rw [← F.map_conj] at this
      have k := congrArg Complex.im (F.f.injective this)
      norm_num at k
    obtain ⟨x, y, z, hx, hy, hz, om⟩ := some
    obtain ⟨xon, hxc⟩ := H.not_a ab ac hx hy hz om
    obtain ⟨v, hv', Ry⟩ := H.opps ab ac bc ((H.between ab).1 hy)
    obtain ⟨u, hu, Rz⟩ := H.opps ab ac bc ((H.between ab).1 hz)
    obtain ⟨I, I1, I2, I3, I4⟩ := (h.sys c).exists_I ac' bc' ab' ⟨x, u, v, xon, hxc, hu, hv',
      H.order_at h ac Ry Rz xon hxc om, fun w hw => (congrArg (fun A : Module.End ℝ (h.Ch c) => A (h.ch c x))
        ((h.sys c).exchange_of_comm ac' bc' ab' hv h1 hva hvb comm assoc hu hv' hw hv')).symm⟩
    exact rep_of_unit H { I := I, sq := I1, iso := I2, comm := I3, line := I4 : h.Unit c }
  · -- the quaternions
    right; right; left
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨R, com, ray⟩ := (h.sys c).scalars ac' bc' ab' hv hva hvb h1 F sur
      obtain ⟨H', i1, i2, i3, R', ψ, V⟩ := h.exists_vecs R com ray ac'
      exact ⟨H', i1, i2, i3, R', _, _, V.rep, V.three ab ac bc⟩
    · by_contra no
      obtain ⟨x, hx⟩ := quat_not_real
      have := real no (F.f x)
      rw [← F.map_conj] at this
      exact hx (F.f.injective this)
    · intro ex
      obtain ⟨x, y, hxy⟩ := quat_not_comm
      have := com ex (F.f x) (F.f y)
      rw [← F.map_mul, ← F.map_mul] at this
      exact hxy (F.f.injective this)
  · -- the octonions
    right; right; right
    refine ⟨Table.OctCase.rep (F := F) ⟨ac', bc', ab', hv, hva, hvb, h1, h2, sur⟩, ⟨?_, ?_⟩, ?_⟩
    · by_contra no
      obtain ⟨x, hx⟩ := quat_not_real
      have := real no (F.f (Oct.mk x 0))
      rw [← F.map_conj] at this
      exact hx (congrArg (fun x : Oct => x.fst) (F.f.injective this))
    · intro ex
      obtain ⟨x, y, hxy⟩ := quat_not_comm
      have := com ex (F.f (Oct.mk x 0)) (F.f (Oct.mk y 0))
      rw [← F.map_mul, ← F.map_mul] at this
      have k := congrArg (fun x : Oct => x.fst) (F.f.injective this)
      have k2 : x * y - star 0 * 0 = y * x - star 0 * 0 := k
      exact hxy (by simpa using k2)
    · -- a fourth state would make them associative
      intro d ad bd cd
      refine Oct.not_assoc fun x y z => ?_
      have := (h.sys c).assoc ac' bc' (H.table.symm0 cd) ab' ad bd hv h1 h2 (F.f x) (F.f y) (F.f z)
      rw [← F.map_mul, ← F.map_mul, ← F.map_mul, ← F.map_mul] at this
      exact F.f.injective this

/-- **`Answers.from_premise1`, and what it says of (2).**  If (1) holds and three states exclude one another,
    there are four cases, and in each of them (2) says the same for all such triples. -/
theorem Premise1.space (H : W.Premise1 ans) (h3 : W.ThreeStates ans) :
    (W.IsReal ∧
      ∀ a b c, Excludes ans a b → Excludes ans a c → Excludes ans b c →
        ¬ OrderCanMatter ans a b c ∧ RoundTripsExchange ans a b c) ∨
    (W.IsComplex ∧
      ∀ a b c, Excludes ans a b → Excludes ans a c → Excludes ans b c →
        OrderCanMatter ans a b c ∧ RoundTripsExchange ans a b c) ∨
    (W.IsQuaternionic ∧
      ∀ a b c, Excludes ans a b → Excludes ans a c → Excludes ans b c →
        OrderCanMatter ans a b c ∧ ¬ RoundTripsExchange ans a b c) ∨
    (W.IsOctonionic ans ∧
      ∀ a b c, Excludes ans a b → Excludes ans a c → Excludes ans b c →
        OrderCanMatter ans a b c ∧ ¬ RoundTripsExchange ans a b c) := by
  -- over `ℝ` and `ℂ` the rows hold for every triple
  have real : W.IsReal → ∀ a b c, Excludes ans a b → Excludes ans a c → Excludes ans b c →
        ¬ OrderCanMatter ans a b c ∧ RoundTripsExchange ans a b c := by
    rintro ⟨_, _, _, _, e, Qh, R, -⟩ a b c ab ac bc
    obtain ⟨h1, h2⟩ := R.real_row ((excludes_choice H R.one).1 ab) ((excludes_choice H R.one).1 ac)
      ((excludes_choice H R.one).1 bc)
    exact ⟨fun h => h1 (can_choice H R.one h), exchange_choice R.one H h2⟩
  have complex : W.IsComplex → ∀ a b c, Excludes ans a b → Excludes ans a c → Excludes ans b c →
        OrderCanMatter ans a b c ∧ RoundTripsExchange ans a b c := by
    rintro ⟨_, _, _, _, e, Qh, R, -⟩ a b c ab ac bc
    obtain ⟨h1, h2⟩ := R.two_all ((excludes_choice H R.one).1 ab) ((excludes_choice H R.one).1 ac)
      ((excludes_choice H R.one).1 bc)
    exact ⟨can_choice R.one H h1, exchange_choice R.one H h2⟩
  -- so one triple decides for all
  have spread : ∀ {a b c : W.State}, Excludes ans a b → Excludes ans a c → Excludes ans b c →
      OrderCanMatter ans a b c ∧ ¬ RoundTripsExchange ans a b c →
      ∀ a b c, Excludes ans a b → Excludes ans a c → Excludes ans b c →
        OrderCanMatter ans a b c ∧ ¬ RoundTripsExchange ans a b c := by
    intro a b c ab ac bc h a' b' c' ab' ac' bc'
    rcases H.kinds ab' ac' bc' with ⟨k, -⟩ | k | ⟨-, k⟩ | ⟨-, k, -⟩
    · exact absurd h.1 (real k a b c ab ac bc).1
    · exact absurd (complex k a b c ab ac bc).2 h.2
    · exact k
    · exact k
  obtain ⟨a, b, c, ab, ac, bc⟩ := h3
  rcases H.kinds ab ac bc with ⟨k, -⟩ | k | ⟨k, h⟩ | ⟨k, h, -⟩
  · exact Or.inl ⟨k, real k⟩
  · exact Or.inr (Or.inl ⟨k, complex k⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨k, spread ab ac bc h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨k, spread ab ac bc h⟩))

/-- **Four states that exclude one another** leave no room for the octonions. -/
theorem Premise1.four (H : W.Premise1 ans) {a b c d : W.State} (ab : Excludes ans a b) (ac : Excludes ans a c)
    (bc : Excludes ans b c) (ad : Excludes ans a d) (bd : Excludes ans b d) (cd : Excludes ans c d) :
    W.IsReal ∨ W.IsComplex ∨ W.IsQuaternionic := by
  rcases H.kinds ab ac bc with ⟨k, -⟩ | k | ⟨k, -⟩ | ⟨-, -, no⟩
  · exact Or.inl k
  · exact Or.inr (Or.inl k)
  · exact Or.inr (Or.inr k)
  · exact absurd cd (no d ad bd)

end ChainLaw.World
