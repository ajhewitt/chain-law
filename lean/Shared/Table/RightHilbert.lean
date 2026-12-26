import Shared.Table.Hilbert
import Shared.Table.Numbers
import Shared.Table.RightSpaces

/-!
# The space over the numbers

Over a division ring `K`, for `Answers.from_premise1`: if the changes are a right space
over `K` and the changes along every state are one ray, then the states are unit vectors of a Hilbert
space over `K` with the right transition probabilities, and their rays are dense.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

universe u

namespace ChainLaw

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K]

/-- The states are unit vectors `ψ x` of a space over `K`; the component of `ψ y` along the ray of
    `ψ x` has the squared length `p x y`, and the rays are dense. -/
structure Vecs {X : Type*} (T : Table X) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (R : RightMul K H) (ψ : X → H) : Prop where
  norm_one : ∀ x, ‖ψ x‖ = 1
  part : ∀ x y, ∃ m, R.Part (ψ x) (ψ y) m ∧ ‖m‖ ^ 2 = T.p x y
  dense : Dense {v : H | ∃ (x : X) (q : K), v = R.rt q (ψ x)}

namespace Table.Three

open RightMul

variable {X : Type u} {T : Table X} {h : T.Three} {c : X}

theorem exists_vecs (R : RightMul K (h.Ch c))
    (com : ∀ q v, T.p v c = 0 → R.rt q * (h.sys c).pr v = (h.sys c).pr v * R.rt q)
    (ray : ∀ v, T.p v c = 0 → ∀ ω ω', (h.sys c).pr v ω = ω → ω ≠ 0 → (h.sys c).pr v ω' = ω' →
      ∃ q, ω' = R.rt q ω) {a : X} (ha : T.p a c = 0) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
      (R' : RightMul K H) (ψ : X → H), Vecs T R' ψ := by
  classical
  set S := h.sys c with hS
  have comv : ∀ q v, T.p v c = 0 → ∀ x, R.rt q (S.pr v x) = S.pr v (R.rt q x) := fun q v hv x =>
    congrArg (fun A : Module.End ℝ (h.Ch c) => A x) (com q v hv)
  -- a unit vector along every state that excludes `c`
  have unit : ∀ v, T.p v c = 0 → ∃ ω : h.Ch c, S.pr v ω = ω ∧ ‖ω‖ = 1 := by
    intro v vc
    obtain ⟨x, hx, hxc, h0⟩ := S.nu_ne vc
    have fix := S.pr_nu vc hx hxc
    have n0 : ‖S.nu x‖ ≠ 0 := norm_ne_zero_iff.2 h0
    refine ⟨‖S.nu x‖⁻¹ • S.nu x, by rw [map_smul, fix], ?_⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  choose! e he1 he2 using unit
  have nz : ∀ {ω : h.Ch c}, ‖ω‖ = 1 → ω ≠ 0 := fun h k => by
    rw [k, norm_zero] at h; exact zero_ne_one h
  -- the component of a change along `v` along the ray of one along `u`
  have along : ∀ u v ω ω', T.p u c = 0 → T.p v c = 0 → S.pr u ω = ω → ω ≠ 0 → S.pr v ω' = ω' →
      ∃ l, (∀ k, ⟪R.rt k ω, ω'⟫_ℝ = ‖ω‖ ^ 2 * dot k l) ∧
        ‖l‖ ^ 2 * ‖ω‖ ^ 2 = T.p u v * ‖ω'‖ ^ 2 := by
    intro u v ω ω' hu hv h1 h0 h2
    have fix : S.pr u (S.pr u ω') = S.pr u ω' :=
      congrArg (fun A : Module.End ℝ (h.Ch c) => A ω') (S.idem hu)
    obtain ⟨l, hl⟩ := ray u hu ω _ h1 h0 fix
    refine ⟨l, fun k => ?_, ?_⟩
    · conv_lhs => rw [← h1]
      rw [comv k u hu, S.adj hu, hl, R.inner_dot]
    · have e3 : ‖S.pr u ω'‖ ^ 2 = T.p u v * ‖ω'‖ ^ 2 := by
        have k : S.pr v (S.pr u (S.pr v ω')) = T.p v u • S.pr v ω' :=
          congrArg (fun A : Module.End ℝ (h.Ch c) => A ω') (S.pr_mul hv hu)
        rw [← real_inner_self_eq_norm_sq, S.adj hu, fix]
        conv_lhs => rw [← h2]
        rw [S.adj hv, k, h2, real_inner_smul_right, real_inner_self_eq_norm_sq, h.sym v u]
      rw [← e3, hl, R.norm]; ring
  -- the numbers, as the ray of a unit vector along `a`
  have inv : ∀ q, ∀ v ∈ S.Na a, R.rt q v ∈ S.Na a := fun q v hv => by
    rw [S.mem_Na ha] at hv ⊢
    rw [← comv q a ha, hv]
  let o : S.Na a := ⟨e a, (S.mem_Na ha).2 (he1 a ha)⟩
  have o1 : ‖o‖ = 1 := he2 a ha
  let R₀ : RightMul K (S.Na a) := R.restrict (S.Na a) inv
  have all : ∀ n : S.Na a, ∃ z, n = R₀.rt z o := fun n => by
    obtain ⟨z, hz⟩ := ray a ha (e a) n.1 (he1 a ha) (nz (he2 a ha)) ((S.mem_Na ha).1 n.2)
    exact ⟨z, Subtype.ext hz⟩
  let E := WithLp 2 (S.Na a × h.Ch c)
  let R₁ : RightMul K E := R₀.prod R
  let φ : X → E := fun x => if T.p x c = 0 then WithLp.toLp 2 (0, e x) else
    Real.sqrt (T.p x c) • WithLp.toLp 2 (o, h.ch c x)
  have φ0 : ∀ x, T.p x c = 0 → φ x = WithLp.toLp 2 (0, e x) := fun x hx => by
    simp only [φ, if_pos hx]
  have φ1 : ∀ x, T.p x c ≠ 0 → φ x = Real.sqrt (T.p x c) • WithLp.toLp 2 (o, h.ch c x) :=
    fun x hx => by simp only [φ, if_neg hx]
  have root : ∀ x, Real.sqrt (T.p x c) ^ 2 = T.p x c := fun x => Real.sq_sqrt (T.nonneg _ _)
  have ip : ∀ k (n n' : S.Na a) (g g' : h.Ch c),
      ⟪R₁.rt k (WithLp.toLp 2 (n, g)), (WithLp.toLp 2 (n', g') : E)⟫_ℝ =
        ⟪R₀.rt k n, n'⟫_ℝ + ⟪R.rt k g, g'⟫_ℝ := fun k n n' g g' => by
    rw [prod_rt, WithLp.prod_inner_apply]
  have norm1 : ∀ x, ‖φ x‖ = 1 := by
    intro x
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    by_cases hx : T.p x c = 0
    · rw [φ0 x hx, WithLp.prod_norm_sq_eq_of_L2]
      show ‖(0 : S.Na a)‖ ^ 2 + ‖e x‖ ^ 2 = _
      rw [he2 x hx, norm_zero]; norm_num
    · rw [φ1 x hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, root, WithLp.prod_norm_sq_eq_of_L2]
      show T.p x c * (‖o‖ ^ 2 + ‖h.ch c x‖ ^ 2) = _
      rw [o1, h.norm_ch hx]; field_simp; ring
  have dot0 : ∀ k : K, dot k 0 = 0 := fun k => by unfold dot; rw [add_zero, norm_zero]; ring
  have dot_smul : ∀ (r : ℝ) (k l : K), dot k (r • l) = r * dot k l := by
    intro r k l
    have k1 := R.inner_dot k (r • l) (e a)
    have k2 := R.inner_dot k l (e a)
    rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, k2, he2 a ha] at k1
    linarith
  have dot_add : ∀ (k l l' : K), dot k (l + l') = dot k l + dot k l' := by
    intro k l l'
    have k1 := R.inner_dot k (l + l') (e a)
    have k2 := R.inner_dot k l (e a)
    have k3 := R.inner_dot k l' (e a)
    rw [map_add, LinearMap.add_apply, inner_add_right, k2, k3, he2 a ha] at k1
    linarith
  -- one state excludes `c`
  have mixed : ∀ x y, T.p x c = 0 → T.p y c ≠ 0 →
      ∃ m, R₁.Part (φ x) (φ y) m ∧ ‖m‖ ^ 2 = T.p x y := by
    intro x y hx hy
    have ey : ∀ k l, ⟪R.rt k (e x), h.ch c y⟫_ℝ = dot k l →
        ⟪R₁.rt k (φ x), φ y⟫_ℝ = dot k (Real.sqrt (T.p y c) • l) := by
      intro k l hl
      rw [φ0 x hx, φ1 y hy, real_inner_smul_right, ip, map_zero, inner_zero_left, zero_add, hl,
        dot_smul]
    by_cases hyc : y = c
    · subst hyc
      refine ⟨0, (R₁.part_iff (norm1 x)).2 fun k => ?_, by rw [hx]; simp⟩
      have := ey k 0 (by rw [h.ch_self, inner_zero_right, dot0])
      rwa [smul_zero] at this
    · obtain ⟨b1, b2⟩ := h.ch_along hy hyc
      obtain ⟨l, l1, l2⟩ := along x _ (e x) _ hx b1 (he1 x hx) (nz (he2 x hx)) b2
      refine ⟨Real.sqrt (T.p y c) • l, (R₁.part_iff (norm1 x)).2 fun k => ey k l ?_, ?_⟩
      · rw [l1, he2 x hx]; ring
      · rw [he2 x hx, h.norm_ch hy] at l2
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, root, h.sym x y,
          T.no_eq (b := c) (x := y) hx, h.sym (T.lv c y) x]
        have : ‖l‖ ^ 2 = T.p x (T.lv c y) * ((T.p y c)⁻¹ - 1) := by linarith
        rw [this]; field_simp
  have part : ∀ x y, ∃ m, R₁.Part (φ x) (φ y) m ∧ ‖m‖ ^ 2 = T.p x y := by
    intro x y
    by_cases hx : T.p x c = 0
    · by_cases hy : T.p y c = 0
      · obtain ⟨l, l1, l2⟩ := along x y (e x) (e y) hx hy (he1 x hx) (nz (he2 x hx)) (he1 y hy)
        refine ⟨l, (R₁.part_iff (norm1 x)).2 fun k => ?_, ?_⟩
        · rw [φ0 x hx, φ0 y hy, ip, map_zero, inner_zero_left, zero_add, l1, he2 x hx]; ring
        · rw [he2 x hx, he2 y hy] at l2; linarith
      · exact mixed x y hx hy
    · by_cases hy : T.p y c = 0
      · obtain ⟨m, m1, m2⟩ := mixed y x hy hx
        obtain ⟨n, n1, n2⟩ := m1.symm (R := R₁) (norm1 y) (norm1 x)
        exact ⟨n, n1, by rw [n2, m2, h.sym]⟩
      · -- both states contain `c`
        have key : ∀ l, (∀ k, ⟪R.rt k (h.ch c x), h.ch c y⟫_ℝ = ‖h.ch c x‖ ^ 2 * dot k l) →
            ‖h.ch c x‖ ^ 2 * (‖l‖ ^ 2 * ‖h.ch c x‖ ^ 2) =
              ((T.p x c)⁻¹ - 1) * ((T.p y c)⁻¹ - 1) * T.p (T.lv c x) (T.lv c y) →
            ∃ m, R₁.Part (φ x) (φ y) m ∧ ‖m‖ ^ 2 = T.p x y := by
          intro l l1 l2
          set r := ‖h.ch c x‖ ^ 2 with hr
          refine ⟨(Real.sqrt (T.p x c) * Real.sqrt (T.p y c)) • (1 + r • l),
            (R₁.part_iff (norm1 x)).2 fun k => ?_, ?_⟩
          · rw [φ1 x hx, φ1 y hy, map_smul, real_inner_smul_left, real_inner_smul_right, ip, l1]
            have e1 : ⟪R₀.rt k o, o⟫_ℝ = dot k 1 := by
              have := R₀.inner_dot k 1 o
              rwa [R₀.one, o1, one_pow, one_mul] at this
            rw [e1, dot_smul, dot_add, dot_smul]; ring
          · have k := h.pair_nu_nu hx hy
            have e1 : ⟪h.ch c x, h.ch c y⟫_ℝ = h.pair (h.nu c x) (h.nu c y) := rfl
            have e2 : r * dot 1 l = h.pair (h.nu c x) (h.nu c y) := by
              rw [← e1, ← l1 1, R.one]
            have e3 : ‖(1 : K) + r • l‖ ^ 2 = 1 + 2 * (r * dot 1 l) + r * (‖l‖ ^ 2 * r) := by
              have a1 : ‖(1 : K) + r • l‖ ^ 2 = 2 * dot 1 (r • l) + ‖(1 : K)‖ ^ 2 + ‖r • l‖ ^ 2 := by
                unfold dot; ring
              rw [a1, dot_smul, norm_one, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring
            rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, root, root, e3, e2, l2, k]
            field_simp
            ring
        by_cases hxc : x = c
        · refine key 0 (fun k => ?_) ?_
          · rw [hxc, h.ch_self, map_zero, inner_zero_left, norm_zero]; ring
          · rw [hxc, h.ch_self, T.self, norm_zero]; norm_num
        obtain ⟨a1, a2⟩ := h.ch_along hx hxc
        have ω0 : h.ch c x ≠ 0 := by
          intro k
          have := h.norm_ch hx
          rw [k, norm_zero] at this
          have k1 : (T.p x c)⁻¹ = 1 := by linarith
          exact hxc (T.eq_of_one (by rwa [inv_eq_one] at k1))
        by_cases hyc : y = c
        · refine key 0 (fun k => ?_) ?_
          · rw [hyc, h.ch_self, inner_zero_right, dot0, mul_zero]
          · rw [hyc, T.self, norm_zero]; norm_num
        · obtain ⟨b1, b2⟩ := h.ch_along hy hyc
          obtain ⟨l, l1, l2⟩ := along _ _ _ _ a1 b1 a2 ω0 b2
          refine key l l1 ?_
          rw [l2, h.norm_ch hx, h.norm_ch hy]; ring
  -- density
  have near : ∀ (v : E) (ε : ℝ), 0 < ε → ∃ (x : X) (q : K), ‖v - R₁.rt q (φ x)‖ < ε := by
    have one : ∀ (z : K) (g : h.Ch c) (ε : ℝ), z ≠ 0 → 0 < ε → ∃ (x : X) (q : K),
        ‖(WithLp.toLp 2 (R₀.rt z o, g) : E) - R₁.rt q (φ x)‖ < ε := by
      intro z g ε hz hε
      have pz : 0 < ‖z‖ := norm_pos_iff.2 hz
      obtain ⟨x, hx, hd⟩ := h.dense_ch c (R.rt z⁻¹ g) (div_pos hε pz)
      have r0 : Real.sqrt (T.p x c) ≠ 0 := by
        intro k
        have := root x
        rw [k] at this; exact hx (by rw [← this]; norm_num)
      refine ⟨x, (Real.sqrt (T.p x c))⁻¹ • z, ?_⟩
      have e1 : (WithLp.toLp 2 (R₀.rt z o, g) : E) - R₁.rt ((Real.sqrt (T.p x c))⁻¹ • z) (φ x) =
          WithLp.toLp 2 (0, R.rt z (R.rt z⁻¹ g - h.ch c x)) := by
        rw [φ1 x hx, map_smul (R₁.rt _), map_smul R₁.rt, LinearMap.smul_apply, smul_smul,
          mul_inv_cancel₀ r0, one_smul, prod_rt, ← WithLp.toLp_sub, map_sub, R.rt_inv hz]
        congr 1
        ext1
        · exact sub_self _
        · rfl
      rw [e1, WithLp.norm_toLp_snd, R.norm]
      rwa [lt_div_iff₀ pz] at hd
    intro v ε hε
    obtain ⟨n, g, rfl⟩ : ∃ (n : S.Na a) (g : h.Ch c), v = WithLp.toLp 2 (n, g) := ⟨v.fst, v.snd, rfl⟩
    obtain ⟨z, rfl⟩ := all n
    by_cases hz : z = 0
    · subst hz
      have h2 : (ε / 2 : ℝ) ≠ 0 := (half_pos hε).ne'
      obtain ⟨x, q, hq⟩ := one ((ε / 2) • (1 : K)) g (ε / 2) (smul_ne_zero h2 one_ne_zero)
        (half_pos hε)
      refine ⟨x, q, ?_⟩
      have e3 : ‖(WithLp.toLp 2 (R₀.rt (0 : K) o, g) : E) -
          WithLp.toLp 2 (R₀.rt ((ε / 2) • (1 : K)) o, g)‖ = ε / 2 := by
        rw [← WithLp.toLp_sub]
        have : ((R₀.rt (0 : K) o, g) - (R₀.rt ((ε / 2) • (1 : K)) o, g) : S.Na a × h.Ch c) =
            (-((ε / 2) • o), 0) := by
          ext1
          · show R₀.rt (0 : K) o - R₀.rt ((ε / 2) • (1 : K)) o = _
            rw [map_zero, map_smul, LinearMap.zero_apply, LinearMap.smul_apply, R₀.one, zero_sub]
          · exact sub_self _
        rw [this, WithLp.norm_toLp_fst, norm_neg, norm_smul, o1, Real.norm_eq_abs,
          abs_of_pos (half_pos hε), mul_one]
      calc _ = ‖((WithLp.toLp 2 (R₀.rt (0 : K) o, g) : E) -
            WithLp.toLp 2 (R₀.rt ((ε / 2) • (1 : K)) o, g)) +
            (WithLp.toLp 2 (R₀.rt ((ε / 2) • (1 : K)) o, g) - R₁.rt q (φ x))‖ := by
              congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ < ε := by rw [e3]; linarith
    · exact one z g ε hz hε
  refine ⟨UniformSpace.Completion E, inferInstance, inferInstance, inferInstance, R₁.complete,
    fun x => (φ x : UniformSpace.Completion E), ⟨fun x => ?_, fun x y => ?_, ?_⟩⟩
  · rw [UniformSpace.Completion.norm_coe]; exact norm1 x
  · obtain ⟨m, m1, m2⟩ := part x y
    refine ⟨m, fun k => ?_, m2⟩
    rw [R₁.complete_coe, R₁.complete_coe, ← UniformSpace.Completion.coe_sub,
      UniformSpace.Completion.inner_coe]
    exact m1 k
  · rw [Metric.dense_iff]
    intro v ε hε
    obtain ⟨w, hw⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt v (half_pos hε)
    obtain ⟨x, q, hq⟩ := near w (ε / 2) (half_pos hε)
    refine ⟨R₁.complete.rt q (φ x : UniformSpace.Completion E), ?_, x, q, rfl⟩
    rw [Metric.mem_ball, dist_comm]
    have e1 : dist (w : UniformSpace.Completion E)
        (R₁.complete.rt q (φ x : UniformSpace.Completion E)) = ‖w - R₁.rt q (φ x)‖ := by
      rw [R₁.complete_coe, UniformSpace.Completion.dist_eq, dist_eq_norm]
    calc _ ≤ _ := dist_triangle _ (w : UniformSpace.Completion E) _
      _ < ε := by rw [e1]; linarith

end Table.Three

end ChainLaw
