import Mathlib.Tactic.Positivity
import Shared.Space.Basic
import Shared.Space.ScalarFacts
import Shared.Space.Standard
import Shared.Table.OctonionStates
import Shared.Table.RightHilbert
import Shared.Table.Scalars

/-!
# The four kinds of tables, and coordinates

The classification of the tables with single exclusion, without the language of sequences: the points of a table
with three points that exclude one another are unit vectors over `ℝ`, `ℂ` or `ℍ`, or points of the octonion
plane.  With an orthonormal basis of points they are vectors of `Kⁿ`.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion RightActions

universe u

namespace ChainLaw

namespace Table

variable {X : Type u} {T : Table X}

/-- the states are unit vectors of a Hilbert space over `K` -/
def Rays (T : Table X) (K : Type) [NormedDivisionRing K] [NormedAlgebra ℝ K] : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (R : RightMul K H) (ψ : X → H), Vecs T R ψ

/-- the octonion case, for a table -/
theorem OctCase.toRays {h : T.Three} {a b c v₀ : X} {C : LengthMul ((h.sys c).Na a)}
    {F : LengthMul.Into (A := Oct) Oct.mul Oct.conj (Oct.mk 1 0) C}
    (O : Table.OctCase h a b c v₀ C F) : ∃ (t : X → ℝ) (α β : X → Oct) (n : ∀ x, t x ^ 2 + ‖α x‖ ^ 2 + ‖β x‖ ^ 2 = 1),
      (∀ x y, T.p x y = (OP2.ray (t x) (α x) (β x) (n x)).p (OP2.ray (t y) (α y) (β y) (n y))) ∧
      ((α c = 0 ∧ β c = 0) ∧ (t a = 0 ∧ β a = 0) ∧ t b = 0 ∧ α b = 0) ∧
      DenseRange fun x => OP2.ray (t x) (α x) (β x) (n x) := by
  obtain ⟨t, ω, v, d1, d2, d3, d4, d5⟩ := h.exists_data O.ha
  have n : ∀ x, t x ^ 2 + ‖O.al (ω x)‖ ^ 2 + ‖O.be (ω x)‖ ^ 2 = 1 := fun x => by
    rw [add_assoc, O.norm_eq (O.on (d1 x).1) (d1 x).2.1]; exact (d1 x).2.2
  have tz : ∀ {x}, T.p x c = 0 → t x = 0 := fun {x} hx => by
    have := d4 x; rw [hx] at this; exact pow_eq_zero_iff two_ne_zero |>.1 this
  refine ⟨t, fun x => O.al (ω x), fun x => O.be (ω x), n, fun x y => ?_, ⟨?_, ⟨tz O.ha, ?_⟩, tz O.hb, ?_⟩, ?_⟩
  · rw [OP2.ray_p, O.inner_eq (O.on (d1 y).1) (d1 y).2.1,
      ← O.along (O.on (d1 x).1) (O.on (d1 y).1) (d1 x).2.1 (d1 y).2.1]
    exact d2 x y
  · have h1 := n c
    rw [d4 c, T.self] at h1
    have h2 := sq_nonneg ‖O.al (ω c)‖
    have h3 := sq_nonneg ‖O.be (ω c)‖
    exact ⟨norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith)), norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))⟩
  · -- the component along `b` of a change along `a`
    have fix := (d1 a).2.1
    rw [d5 a O.ha] at fix
    have k := O.along (O.on O.ha) (O.on O.hb) fix (ω' := ω b) (by have := (d1 b).2.1; rwa [d5 b O.hb] at this)
    have e := O.be_inner (ω a) (ω a)
    have z : (h.sys c).pr b (ω a) = 0 := by
      rw [← fix]
      exact congrArg (fun A : Module.End ℝ (h.Ch c) => A (ω a)) ((h.sys c).nul O.hb O.ha O.hab)
    rw [z, inner_zero_left] at e
    exact inner_self_eq_zero.1 e
  · have fix := (d1 b).2.1
    rw [d5 b O.hb] at fix
    have e := O.al_inner (ω b) (ω b)
    have z : (h.sys c).pr a (ω b) = 0 := by
      rw [← fix]
      exact congrArg (fun A : Module.End ℝ (h.Ch c) => A (ω b)) ((h.sys c).nul O.ha O.hb (T.symm0 O.hab))
    rw [z, inner_zero_left] at e
    exact inner_self_eq_zero.1 e
  · -- the points are dense in the octonion plane
    refine OP2.dense_of (D := {p | ∃ x, T.p x c ≠ 0 ∧ p = (O.al (h.ch c x), O.be (h.ch c x))}) ?_ ?_
    · rw [Metric.dense_iff]
      rintro ⟨x, y⟩ ε hε
      obtain ⟨g, g1, g2⟩ := O.onto x y
      obtain ⟨z, hz, hd⟩ := h.dense_ch c g hε
      refine ⟨_, ?_, z, hz, rfl⟩
      rw [Metric.mem_ball, dist_comm, Prod.dist_eq, dist_eq_norm, dist_eq_norm, ← g1, ← g2]
      show max ‖O.al g - O.al (h.ch c z)‖ ‖O.be g - O.be (h.ch c z)‖ < ε
      rw [← O.al_sub, ← O.be_sub]
      exact max_lt ((O.le _).1.trans_lt hd) ((O.le _).2.trans_lt hd)
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨p, e⟩ := d3 x hx
      refine ⟨_, ⟨x, rfl⟩, ?_⟩
      have r0 : (t x)⁻¹ ≠ 0 := inv_ne_zero p.ne'
      rw [← OP2.quot_ray (n x) r0, e, O.al_smul, O.be_smul, smul_smul, smul_smul,
        inv_mul_cancel₀ p.ne', one_smul, one_smul]

/-- the octonion case, for a table -/
theorem OctCase.toOP2 {h : T.Three} {a b c v₀ : X} {C : LengthMul ((h.sys c).Na a)}
    {F : LengthMul.Into (A := Oct) Oct.mul Oct.conj (Oct.mk 1 0) C}
    (O : Table.OctCase h a b c v₀ C F) : ∃ Φ : X → OP2, ∀ x y, T.p x y = (Φ x).p (Φ y) := by
  obtain ⟨t, α, β, n, e, -⟩ := O.toRays
  exact ⟨_, e⟩

/-- **The four kinds**, with the places of the three states in the octonion case -/
theorem kinds_frame {a b c : X} (ab : T.p a b = 0) (ac : T.p a c = 0) (bc : T.p b c = 0) :
    T.Rays ℝ ∨ T.Rays ℂ ∨ T.Rays ℍ ∨
      ((∃ (t : X → ℝ) (α β : X → Oct) (n : ∀ x, t x ^ 2 + ‖α x‖ ^ 2 + ‖β x‖ ^ 2 = 1),
        (∀ x y, T.p x y = (OP2.ray (t x) (α x) (β x) (n x)).p (OP2.ray (t y) (α y) (β y) (n y))) ∧
        ((α c = 0 ∧ β c = 0) ∧ (t a = 0 ∧ β a = 0) ∧ t b = 0 ∧ α b = 0) ∧
        DenseRange fun x => OP2.ray (t x) (α x) (β x) (n x)) ∧
        ∀ d, T.p a d = 0 → T.p b d = 0 → T.p d c ≠ 0) := by
  have h : T.Three := ⟨a, b, c, ab, ac, bc⟩
  obtain ⟨v₀, hv, hva, hvb⟩ := T.third ab
  obtain ⟨C, h1, h2⟩ := (h.sys c).numbers ac bc ab hv hva hvb
  rcases C.hurwitz with ⟨F, sur⟩ | ⟨F, sur⟩ | ⟨F, sur⟩ | ⟨F, sur⟩
  · obtain ⟨R, com, ray⟩ := (h.sys c).scalars ac bc ab hv hva hvb h1 F sur
    obtain ⟨H', i1, i2, i3, R', ψ, V⟩ := h.exists_vecs R com ray ac
    exact Or.inl ⟨H', i1, i2, i3, R', ψ, V⟩
  · obtain ⟨R, com, ray⟩ := (h.sys c).scalars ac bc ab hv hva hvb h1 F sur
    obtain ⟨H', i1, i2, i3, R', ψ, V⟩ := h.exists_vecs R com ray ac
    exact Or.inr (Or.inl ⟨H', i1, i2, i3, R', ψ, V⟩)
  · obtain ⟨R, com, ray⟩ := (h.sys c).scalars ac bc ab hv hva hvb h1 F sur
    obtain ⟨H', i1, i2, i3, R', ψ, V⟩ := h.exists_vecs R com ray ac
    exact Or.inr (Or.inr (Or.inl ⟨H', i1, i2, i3, R', ψ, V⟩))
  · have O : Table.OctCase h a b c v₀ C F := ⟨ac, bc, ab, hv, hva, hvb, h1, h2, sur⟩
    exact Or.inr (Or.inr (Or.inr ⟨O.toRays, fun d ad bd dc => O.no_fourth dc ad bd⟩))

/-- **The four kinds.** -/
theorem kinds {a b c : X} (ab : T.p a b = 0) (ac : T.p a c = 0) (bc : T.p b c = 0) :
    T.Rays ℝ ∨ T.Rays ℂ ∨ T.Rays ℍ ∨
      ((∃ Φ : X → OP2, ∀ x y, T.p x y = (Φ x).p (Φ y)) ∧
        ∀ d, T.p a d = 0 → T.p b d = 0 → T.p d c ≠ 0) := by
  rcases T.kinds_frame ab ac bc with h | h | h | ⟨⟨t, α, β, n, e, -⟩, k⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨⟨_, e⟩, k⟩))

end Table

/-! ### Coordinates -/

namespace Vecs

variable {X : Type u} {T : Table X} {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K]
  [StarRing K] [Scalars K]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : RightMul K H} {ψ : X → H}

omit [Scalars K] in
theorem _root_.ChainLaw.two_dot [Scalars K] (p q : K) :
    algebraMap ℝ K (2 * RightMul.dot p q) = star p * q + star q * p := by
  have h : 2 * RightMul.dot p q = ‖p + q‖ ^ 2 - ‖p‖ ^ 2 - ‖q‖ ^ 2 := by
    unfold RightMul.dot; ring
  rw [h, map_sub, map_sub, ← Scalars.star_mul, ← Scalars.star_mul, ← Scalars.star_mul, star_add]
  noncomm_ring

/-- a vector has one component along a ray -/
theorem _root_.ChainLaw.RightMul.Part.unique {u v : H} (hu : ‖u‖ = 1) {m m' : K}
    (h : R.Part u v m) (h' : R.Part u v m') : m = m' := by
  have k1 := (R.part_iff hu).1 h
  have k2 := (R.part_iff hu).1 h'
  have k4 : ∀ l : K, algebraMap ℝ K 0 = star l * (m - m') + star (m - m') * l := by
    intro l
    have a1 := two_dot l m
    have a2 := two_dot l m'
    rw [(k1 l).symm.trans (k2 l)] at a1
    rw [map_zero, star_sub, mul_sub, sub_mul]
    have := a1.symm.trans a2
    calc (0 : K) = (star l * m + star m * l) - (star l * m' + star m' * l) := by
          rw [this, sub_self]
      _ = _ := by abel
  have k5 := k4 (m - m')
  rw [Scalars.star_mul, ← map_add] at k5
  have := Scalars.real_inj k5
  have : ‖m - m'‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))

/-- the map of `Kⁿ` that belongs to a family of vectors -/
def comb (R : RightMul K H) {ι : Type*} [Fintype ι] (e : ι → H) (w : ι → K) : H :=
  ∑ i, R.rt (w i) (e i)

variable {ι : Type*} [Fintype ι] {e : ι → H} (n : ∀ i, ‖e i‖ = 1)
  (o : ∀ i j, i ≠ j → R.Perp (e i) (e j))

include n o in
theorem comb_inner (u w : ι → K) :
    ⟪comb R e u, comb R e w⟫_ℝ = ∑ i, RightMul.dot (u i) (w i) := by
  classical
  unfold comb
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [R.inner_dot, n, one_pow, one_mul]
  · intro j _ hj
    exact (o i j hj.symm).rt _ _
  · intro h; exact absurd (Finset.mem_univ i) h

include n o in
/-- it is linear and keeps the form -/
theorem comb_perp {u w : ι → K} (h : (std K ι).form u w = 0) : R.Perp (comb R e u) (comb R e w) := by
  intro k
  have e1 : R.rt k (comb R e u) = comb R e fun i => u i * k := by
    unfold comb
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (R.mul _ _ _).symm
  rw [e1, comb_inner n o]
  refine (mul_eq_zero.1 (Scalars.real_inj (K := K) ?_ : 2 * _ = (0 : ℝ))).resolve_left two_ne_zero
  rw [Finset.mul_sum, map_sum, map_zero]
  have h1 : ∑ i, star (u i * k) * w i = 0 := by
    have : ∑ i, star (u i * k) * w i = star k * ∑ i, star (u i) * w i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [star_mul, mul_assoc]
    rw [this]; exact (congrArg (star k * ·) h).trans (mul_zero _)
  have h2 : ∑ i, star (w i) * (u i * k) = 0 := by
    have : ∑ i, star (w i) * (u i * k) = star (∑ i, star (u i * k) * w i) := by
      rw [star_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star]
    rw [this, h1, star_zero]
  calc _ = ∑ i, (star (u i * k) * w i + star (w i) * (u i * k)) :=
        Finset.sum_congr rfl fun i _ => two_dot _ _
    _ = 0 := by rw [Finset.sum_add_distrib, h1, h2, add_zero]

/-- **Coordinates.**  If the probabilities of finitely many states that exclude one another add up to
    one in every state, the states are unit vectors of `Kⁿ`, and `p(x, y) = |⟨x, y⟩|²`. -/
theorem coords (V : Vecs T R ψ) {a : ι → X} (ex : ∀ i j, i ≠ j → T.p (a i) (a j) = 0)
    (sum : ∀ x, ∑ i, T.p x (a i) = 1) : ∃ v : X → (ι → K),
      (∀ x, (std K ι).q (v x) = 1) ∧ (∀ x y, ‖(std K ι).form (v x) (v y)‖ ^ 2 = T.p x y) ∧
      ∀ i j, i ≠ j → v (a i) j = 0 := by
  classical
  have n : ∀ i, ‖ψ (a i)‖ = 1 := fun i => V.norm_one _
  have o : ∀ i j, i ≠ j → R.Perp (ψ (a i)) (ψ (a j)) := by
    intro i j hij
    obtain ⟨m, hm, e⟩ := V.part (a i) (a j)
    rw [ex i j hij, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at e
    intro k
    have := hm k
    rwa [e, map_zero, LinearMap.zero_apply, sub_zero] at this
  -- the coordinates are the parts along the states
  choose m hm em using fun (x : X) (i : ι) => V.part (a i) x
  have em' : ∀ x i, ‖m x i‖ ^ 2 = T.p x (a i) := fun x i => by
    rw [em]
    obtain ⟨m', h1, h2⟩ := V.part x (a i)
    obtain ⟨m'', h3, h4⟩ := RightMul.Part.symm R (V.norm_one _) (V.norm_one _) h1
    have : m x i = m'' := RightMul.Part.unique (V.norm_one _) (hm x i) h3
    rw [← em, this, h4, h2]
  have q1 : ∀ x, (std K ι).q (m x) = 1 := fun x => by
    refine (Scalars.sum_eq (m x)).trans ?_
    rw [Finset.sum_congr rfl fun i _ => em' x i, sum, map_one]
  -- the vector is the sum of its parts
  have rep : ∀ x, ψ x = comb R (fun i => ψ (a i)) (m x) := by
    intro x
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    have a1 : ⟪comb R (fun i => ψ (a i)) (m x), ψ x⟫_ℝ = 1 := by
      unfold comb
      rw [sum_inner, ← sum x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(R.part_iff (n i)).1 (hm x i), ← em' x i]
      unfold RightMul.dot
      have : ‖m x i + m x i‖ = 2 * ‖m x i‖ := by
        rw [← two_mul, norm_mul, show (2 : K) = algebraMap ℝ K 2 by rw [map_ofNat],
          norm_algebraMap', Real.norm_eq_abs, abs_two]
      rw [this]; ring
    have a2 : ⟪comb R (fun i => ψ (a i)) (m x), comb R (fun i => ψ (a i)) (m x)⟫_ℝ = 1 := by
      rw [comb_inner n o, ← sum x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← em' x i]
      unfold RightMul.dot
      have : ‖m x i + m x i‖ = 2 * ‖m x i‖ := by
        rw [← two_mul, norm_mul, show (2 : K) = algebraMap ℝ K 2 by rw [map_ofNat],
          norm_algebraMap', Real.norm_eq_abs, abs_two]
      rw [this]; ring
    have a3 : ⟪ψ x, comb R (fun i => ψ (a i)) (m x)⟫_ℝ = 1 := by rw [real_inner_comm]; exact a1
    rw [inner_sub_left, inner_sub_right, inner_sub_right, a2, a1, a3,
      real_inner_self_eq_norm_sq, V.norm_one]
    norm_num
  refine ⟨m, q1, fun x y => ?_, fun i j hij => ?_⟩
  · -- the part of `y` along `x`
    set k := (std K ι).form (m x) (m y) with hk
    obtain ⟨m', h1, h2⟩ := V.part x y
    have p1 : R.Part (ψ x) (ψ y) k := by
      unfold RightMul.Part
      have e1 : ψ y - R.rt k (ψ x) = comb R (fun i => ψ (a i)) (m y - fun i => m x i * k) := by
        rw [rep x, rep y]
        unfold comb
        rw [map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.sub_apply, map_sub, LinearMap.sub_apply, R.mul]
      rw [e1, rep x]
      refine comb_perp n o ?_
      have := (std K ι).smul_right (m x) (m x) k
      rw [(std K ι).sub_right]
      refine sub_eq_zero.2 ?_
      refine Eq.trans ?_ this.symm
      have q := q1 x
      unfold Herm.q at q
      rw [q, one_mul]
    have : k = m' := RightMul.Part.unique (V.norm_one _) p1 h1
    rw [this, h2]
  · have := em' (a i) j
    rw [ex i j hij, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at this
    exact this

end Vecs

end ChainLaw
