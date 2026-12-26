import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Shared.Table.Model

/-!
# The complex Hilbert space

With the imaginary
unit the changes are a complex space, the Hilbert space is the completion of the sum of `ℂ`, for
`c` itself, and the changes, and every state is a ray of it.
-/

set_option autoImplicit false

open scoped InnerProductSpace
open ComplexConjugate

namespace ChainLaw

/-- A linear map with `I² = -1` that keeps inner products. -/
structure ImUnit (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  I : Module.End ℝ E
  sq : I * I = -1
  iso : ∀ x y, ⟪I x, I y⟫_ℝ = ⟪x, y⟫_ℝ

namespace ImUnit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : ImUnit E)

theorem II (x : E) : U.I (U.I x) = -x := congrArg (fun A : Module.End ℝ E => A x) U.sq

theorem skew (x y : E) : ⟪U.I x, y⟫_ℝ = -⟪x, U.I y⟫_ℝ := by
  rw [← U.iso (U.I x) y, U.II, inner_neg_left]

theorem self_zero (x : E) : ⟪x, U.I x⟫_ℝ = 0 := by
  have h1 := U.skew x x
  rw [real_inner_comm] at h1; linarith

/-- The same space with complex numbers as scalars: `i` is the operator `I`. -/
def Cx (_ : ImUnit E) : Type _ := E

/-- A vector of the real space as a vector of the complex one. -/
def of (x : E) : U.Cx := x

/-- A vector of the complex space as a vector of the real one. -/
def back (x : U.Cx) : E := x

noncomputable instance : AddCommGroup U.Cx := inferInstanceAs (AddCommGroup E)

noncomputable instance : SMul ℂ U.Cx :=
  ⟨fun z x => U.of (z.re • U.back x + z.im • U.I (U.back x))⟩

theorem smul_back (z : ℂ) (x : U.Cx) :
    U.back (z • x) = z.re • U.back x + z.im • U.I (U.back x) := rfl
theorem back_add (x y : U.Cx) : U.back (x + y) = U.back x + U.back y := rfl
theorem back_zero : U.back 0 = 0 := rfl
theorem back_inj {x y : U.Cx} (h : U.back x = U.back y) : x = y := h

noncomputable instance : Module ℂ U.Cx where
  one_smul x := U.back_inj (by
    rw [U.smul_back, Complex.one_re, Complex.one_im, one_smul, zero_smul, add_zero])
  mul_smul z w x := U.back_inj (by
    rw [U.smul_back, U.smul_back, U.smul_back, map_add, map_smul, map_smul, U.II,
      Complex.mul_re, Complex.mul_im]
    module)
  smul_zero z := U.back_inj (by
    rw [U.smul_back, U.back_zero, map_zero, smul_zero, smul_zero, add_zero])
  smul_add z x y := U.back_inj (by
    rw [U.smul_back, U.back_add, U.back_add, U.smul_back, U.smul_back, map_add]; module)
  add_smul z w x := U.back_inj (by
    rw [U.smul_back, U.back_add, U.smul_back, U.smul_back, Complex.add_re, Complex.add_im]
    module)
  zero_smul x := U.back_inj (by
    rw [U.smul_back, Complex.zero_re, Complex.zero_im, zero_smul, zero_smul, add_zero,
      U.back_zero])

/-- The complex inner product whose real part is the given one. -/
@[instance_reducible]
noncomputable def core : InnerProductSpace.Core ℂ U.Cx where
  inner x y := ⟨⟪U.back x, U.back y⟫_ℝ, -⟪U.back x, U.I (U.back y)⟫_ℝ⟩
  conj_inner_symm x y := by
    apply Complex.ext
    · exact real_inner_comm _ _
    · show -(-⟪U.back y, U.I (U.back x)⟫_ℝ) = -⟪U.back x, U.I (U.back y)⟫_ℝ
      rw [neg_neg, ← U.skew, real_inner_comm]
  re_inner_nonneg x := real_inner_self_nonneg (F := E) (x := U.back x)
  add_left x y z := by
    apply Complex.ext
    · exact inner_add_left (𝕜 := ℝ) (E := E) _ _ _
    · show -⟪U.back x + U.back y, U.I (U.back z)⟫_ℝ =
        -⟪U.back x, U.I (U.back z)⟫_ℝ + -⟪U.back y, U.I (U.back z)⟫_ℝ
      rw [inner_add_left]; ring
  smul_left x y z := by
    have e : ∀ w : E, ⟪z.re • U.back x + z.im • U.I (U.back x), w⟫_ℝ =
        z.re * ⟪U.back x, w⟫_ℝ + z.im * ⟪U.I (U.back x), w⟫_ℝ := by
      intro w; rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    apply Complex.ext
    · rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      show ⟪z.re • U.back x + z.im • U.I (U.back x), U.back y⟫_ℝ =
        z.re * ⟪U.back x, U.back y⟫_ℝ - -z.im * -⟪U.back x, U.I (U.back y)⟫_ℝ
      rw [e, U.skew]; ring
    · rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      show -⟪z.re • U.back x + z.im • U.I (U.back x), U.I (U.back y)⟫_ℝ =
        z.re * -⟪U.back x, U.I (U.back y)⟫_ℝ + -z.im * ⟪U.back x, U.back y⟫_ℝ
      rw [e, U.iso]; ring
  definite x hx := by
    have h1 : ⟪U.back x, U.back x⟫_ℝ = 0 := congrArg Complex.re hx
    exact U.back_inj (inner_self_eq_zero.1 h1)

noncomputable instance : NormedAddCommGroup U.Cx := U.core.toNormedAddCommGroup
noncomputable instance : InnerProductSpace ℂ U.Cx := InnerProductSpace.ofCore U.core.toCore

theorem inner_of (x y : E) : ⟪U.of x, U.of y⟫_ℂ = ⟨⟪x, y⟫_ℝ, -⟪x, U.I y⟫_ℝ⟩ := rfl

theorem norm_of (x : E) : ‖U.of x‖ = ‖x‖ := by
  have h1 : ‖U.of x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [@norm_sq_eq_re_inner ℂ, U.inner_of, ← real_inner_self_eq_norm_sq]; rfl
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

theorem sq_norm_inner (x y : E) :
    ‖⟪U.of x, U.of y⟫_ℂ‖ ^ 2 = ⟪x, y⟫_ℝ ^ 2 + ⟪x, U.I y⟫_ℝ ^ 2 := by
  rw [U.inner_of, ← Complex.normSq_eq_norm_sq, Complex.normSq_mk]; ring

end ImUnit

universe u

namespace Table

variable {X : Type u} {T : Table X}

/-- What the proof of `Answers.hilbert_space` knows of the imaginary unit. -/
structure Three.Unit (h : T.Three) (c : X) extends ImUnit (h.Ch c) where
  comm : ∀ v, T.p v c = 0 → I * (h.sys c).pr v = (h.sys c).pr v * I
  line : ∀ v, T.p v c = 0 → ∀ ω ω', (h.sys c).pr v ω = ω → ω ≠ 0 →
    (h.sys c).pr v ω' = ω' → ω' ∈ Submodule.span ℝ {ω, I ω}

namespace Three

variable {h : T.Three} {c : X}

theorem norm_ch (h : T.Three) {c x : X} (hx : T.p x c ≠ 0) :
    ‖h.ch c x‖ ^ 2 = (T.p x c)⁻¹ - 1 := by
  rw [← real_inner_self_eq_norm_sq, h.inner_eq, h.ch_val, h.pair_nu_self hx]

/-- The inner product of two changes that lie along `u` and `v`. -/
theorem Unit.along (U : h.Unit c) {u v : X} (uc : T.p u c = 0) (vc : T.p v c = 0)
    {ω ω' : h.Ch c} (h1 : (h.sys c).pr u ω = ω) (h2 : (h.sys c).pr v ω' = ω') :
    ‖⟪U.of ω, U.of ω'⟫_ℂ‖ ^ 2 = T.p u v * ‖ω‖ ^ 2 * ‖ω'‖ ^ 2 := by
  rw [U.sq_norm_inner]
  by_cases h0 : ω = 0
  · rw [h0]; simp
  set S := h.sys c with hS
  have fix : S.pr u (S.pr u ω') = S.pr u ω' :=
    congrArg (fun A : Module.End ℝ (h.Ch c) => A ω') (S.idem uc)
  obtain ⟨α, β, e⟩ := Submodule.mem_span_pair.1 (U.line u uc ω _ h1 h0 fix)
  have e1 : ⟪ω, ω'⟫_ℝ = α * ‖ω‖ ^ 2 := by
    conv_lhs => rw [← h1]
    rw [S.adj uc, ← e, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      U.self_zero, real_inner_self_eq_norm_sq]; ring
  have c1 : S.pr u (U.I ω') = U.I (S.pr u ω') :=
    (congrArg (fun A : Module.End ℝ (h.Ch c) => A ω') (U.comm u uc)).symm
  have e2 : ⟪ω, U.I ω'⟫_ℝ = -(β * ‖ω‖ ^ 2) := by
    conv_lhs => rw [← h1]
    rw [S.adj uc, c1, ← e, map_add, map_smul, map_smul, U.II, inner_add_right,
      real_inner_smul_right, real_inner_smul_right, U.self_zero, inner_neg_right,
      real_inner_self_eq_norm_sq]; ring
  have e3 : ‖S.pr u ω'‖ ^ 2 = T.p u v * ‖ω'‖ ^ 2 := by
    have k : S.pr v (S.pr u (S.pr v ω')) = T.p v u • S.pr v ω' :=
      congrArg (fun A : Module.End ℝ (h.Ch c) => A ω') (S.pr_mul vc uc)
    rw [← real_inner_self_eq_norm_sq, S.adj uc, fix]
    conv_lhs => rw [← h2]
    rw [S.adj vc, k, h2, real_inner_smul_right, real_inner_self_eq_norm_sq, h.sym v u]
  have e4 : ‖S.pr u ω'‖ ^ 2 = (α ^ 2 + β ^ 2) * ‖ω‖ ^ 2 := by
    have i0 : ⟪U.I ω, ω⟫_ℝ = 0 := by rw [real_inner_comm]; exact U.self_zero ω
    have ex : ⟪α • ω + β • U.I ω, α • ω + β • U.I ω⟫_ℝ = α * (α * ⟪ω, ω⟫_ℝ) +
        α * (β * ⟪ω, U.I ω⟫_ℝ) + (β * (α * ⟪U.I ω, ω⟫_ℝ) + β * (β * ⟪U.I ω, U.I ω⟫_ℝ)) := by
      rw [inner_add_left, inner_add_right, inner_add_right]
      simp only [real_inner_smul_left, real_inner_smul_right]
      ring
    rw [← e, ← real_inner_self_eq_norm_sq, ex, U.self_zero, i0, U.iso,
      real_inner_self_eq_norm_sq]; ring
  rw [e1, e2]
  calc (α * ‖ω‖ ^ 2) ^ 2 + (-(β * ‖ω‖ ^ 2)) ^ 2
      = ((α ^ 2 + β ^ 2) * ‖ω‖ ^ 2) * ‖ω‖ ^ 2 := by ring
    _ = _ := by rw [← e4, e3]; ring

/-- The change at a state other than `c` lies along what the no to `c` leaves of it. -/
theorem ch_along (h : T.Three) {c x : X} (hx : T.p x c ≠ 0) (hne : x ≠ c) :
    T.p (T.lv c x) c = 0 ∧ (h.sys c).pr (T.lv c x) (h.ch c x) = h.ch c x := by
  have h1 : T.p (T.lv c x) c = 0 := T.lv_perp hne
  exact ⟨h1, (h.sys c).pr_nu h1 (by rw [T.p_lv hne]; ring) hx⟩

theorem ch_self (h : T.Three) (c : X) : h.ch c c = 0 :=
  Ch.ext (by rw [h.ch_val, h.nu_self, map_zero])

/-- The Born rule for two states that do not exclude `c`. -/
theorem Unit.born (U : h.Unit c) {x y : X} (hx : T.p x c ≠ 0) (hy : T.p y c ≠ 0) :
    ‖1 + ⟪U.of (h.ch c x), U.of (h.ch c y)⟫_ℂ‖ ^ 2 * (T.p x c * T.p y c) = T.p x y := by
  have k := h.pair_nu_nu hx hy
  have e1 : ⟪h.ch c x, h.ch c y⟫_ℝ = h.pair (h.nu c x) (h.nu c y) := rfl
  have e2 : ‖⟪U.of (h.ch c x), U.of (h.ch c y)⟫_ℂ‖ ^ 2 =
      ((T.p x c)⁻¹ - 1) * ((T.p y c)⁻¹ - 1) * T.p (T.lv c x) (T.lv c y) := by
    by_cases h1 : x = c
    · subst h1
      rw [h.ch_self, T.self]; simp [U.sq_norm_inner]
    by_cases h2 : y = c
    · subst h2
      rw [h.ch_self, T.self]; simp [U.sq_norm_inner]
    obtain ⟨a1, a2⟩ := h.ch_along hx h1
    obtain ⟨b1, b2⟩ := h.ch_along hy h2
    rw [U.along a1 b1 a2 b2, h.norm_ch hx, h.norm_ch hy]; ring
  have e3 : ‖1 + ⟪U.of (h.ch c x), U.of (h.ch c y)⟫_ℂ‖ ^ 2 =
      1 + 2 * ⟪h.ch c x, h.ch c y⟫_ℝ + ‖⟪U.of (h.ch c x), U.of (h.ch c y)⟫_ℂ‖ ^ 2 := by
    rw [U.sq_norm_inner, U.inner_of, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  rw [e3, e2, e1, k]
  field_simp
  ring

/-- **The changes at the states are dense.** -/
theorem dense_ch (h : T.Three) (c : X) (g : h.Ch c) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, T.p x c ≠ 0 ∧ ‖g - h.ch c x‖ < ε := by
  let G : AddSubgroup (h.Ch c) := (h.G c).comap (Ch.val (h := h) (c := c)).toAddMonoidHom
  have memG : ∀ g : h.Ch c, g ∈ G ↔ ∃ x, T.p x c ≠ 0 ∧ h.ch c x = g := by
    intro g
    constructor
    · rintro ⟨x, hx, e⟩; exact ⟨x, hx, Ch.ext e⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
  have multiples : ∀ x, T.p x c ≠ 0 → ∀ r : ℝ, r • h.ch c x ∈ G.topologicalClosure := by
    intro x hx r
    obtain ⟨κ, k0, k1, hk⟩ := h.scale hx
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have lim : Filter.Tendsto (fun n : ℕ => κ ^ n * (‖h.ch c x‖ + 1)) Filter.atTop
        (nhds (0 * (‖h.ch c x‖ + 1))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one k0.le k1).mul_const _
    rw [zero_mul] at lim
    obtain ⟨n, hn⟩ := ((tendsto_order.1 lim).2 ε hε).exists
    have pn : 0 < κ ^ n := pow_pos k0 n
    refine ⟨⌊r / κ ^ n⌋ • (κ ^ n • h.ch c x), G.zsmul_mem ?_ _, ?_⟩
    · show (Ch.val (κ ^ n • h.ch c x)) ∈ h.G c
      rw [map_smul]; exact hk n
    · have e : r • h.ch c x - ⌊r / κ ^ n⌋ • (κ ^ n • h.ch c x) =
          (r - ⌊r / κ ^ n⌋ * κ ^ n) • h.ch c x := by
        rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, sub_smul]
      rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs]
      have b1 := Int.floor_le (r / κ ^ n)
      have b2 := Int.lt_floor_add_one (r / κ ^ n)
      rw [le_div_iff₀ pn] at b1
      rw [div_lt_iff₀ pn] at b2
      have b3 : |r - ⌊r / κ ^ n⌋ * κ ^ n| ≤ κ ^ n := by
        rw [abs_le]; constructor <;> nlinarith
      have b4 := norm_nonneg (h.ch c x)
      calc |r - ⌊r / κ ^ n⌋ * κ ^ n| * ‖h.ch c x‖ ≤ κ ^ n * ‖h.ch c x‖ :=
            mul_le_mul_of_nonneg_right b3 b4
        _ ≤ κ ^ n * (‖h.ch c x‖ + 1) := by nlinarith
        _ < ε := hn
  have all : ∀ r : ℝ, r • g ∈ G.topologicalClosure := by
    refine Submodule.span_induction (p := fun g _ => ∀ r : ℝ, r • g ∈ G.topologicalClosure)
      ?_ ?_ ?_ ?_ (h.ch_span g)
    · rintro _ ⟨x, hx, rfl⟩; exact multiples x hx
    · intro r; rw [smul_zero]; exact AddSubgroup.zero_mem _
    · intro a b _ _ h1 h2 r; rw [smul_add]; exact AddSubgroup.add_mem _ (h1 r) (h2 r)
    · intro s a _ h1 r; rw [smul_smul]; exact h1 _
  have m := all 1
  rw [one_smul] at m
  obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 m ε hε
  obtain ⟨x, hx, rfl⟩ := (memG y).1 hy
  exact ⟨x, hx, by rwa [← dist_eq_norm]⟩

/-- The states are rays of a complex Hilbert space, their transition
    probabilities are given by the Born rule, and the rays are dense. -/
theorem Unit.exists_space (U : h.Unit c) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (ψ : X → H), (∀ x y, ‖⟪ψ x, ψ y⟫_ℂ‖ ^ 2 = T.p x y) ∧
        Dense {v : H | ∃ (x : X) (z : ℂ), v = z • ψ x} := by
  classical
  -- a unit vector along every state that excludes `c`
  have unit : ∀ v, T.p v c = 0 → ∃ ω : h.Ch c, (h.sys c).pr v ω = ω ∧ ‖ω‖ = 1 := by
    intro v vc
    obtain ⟨x, hx, hxc, h0⟩ := (h.sys c).nu_ne vc
    have fix := (h.sys c).pr_nu vc hx hxc
    have n0 : ‖(h.sys c).nu x‖ ≠ 0 := norm_ne_zero_iff.2 h0
    refine ⟨‖(h.sys c).nu x‖⁻¹ • (h.sys c).nu x, by rw [map_smul, fix], ?_⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  choose! e he1 he2 using unit
  let E := WithLp 2 (ℂ × U.Cx)
  let φ : X → E := fun x => if T.p x c = 0 then WithLp.toLp 2 (0, U.of (e x)) else
    (Real.sqrt (T.p x c) : ℂ) • WithLp.toLp 2 (1, U.of (h.ch c x))
  have φ0 : ∀ x, T.p x c = 0 → φ x = WithLp.toLp 2 (0, U.of (e x)) := fun x hx => by
    simp only [φ, if_pos hx]
  have φ1 : ∀ x, T.p x c ≠ 0 →
      φ x = (Real.sqrt (T.p x c) : ℂ) • WithLp.toLp 2 (1, U.of (h.ch c x)) := fun x hx => by
    simp only [φ, if_neg hx]
  have root : ∀ x, ‖(Real.sqrt (T.p x c) : ℂ)‖ ^ 2 = T.p x c := by
    intro x
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (T.nonneg _ _)]
  have mixed : ∀ x y, T.p x c ≠ 0 → T.p y c = 0 → ‖⟪φ x, φ y⟫_ℂ‖ ^ 2 = T.p x y := by
    intro x y hx hy
    rw [φ1 x hx, φ0 y hy, inner_smul_left, norm_mul, RCLike.norm_conj, mul_pow, root,
      WithLp.prod_inner_apply]
    show T.p x c * ‖⟪(1 : ℂ), (0 : ℂ)⟫_ℂ + ⟪U.of (h.ch c x), U.of (e y)⟫_ℂ‖ ^ 2 = _
    rw [inner_zero_right, zero_add]
    by_cases hxc : x = c
    · subst hxc
      rw [h.ch_self, U.sq_norm_inner, T.symm0 hy]; simp
    · obtain ⟨a1, a2⟩ := h.ch_along hx hxc
      rw [U.along a1 hy a2 (he1 y hy), h.norm_ch hx, he2 y hy, T.no_eq (b := c) (x := x) hy]
      field_simp
  have born : ∀ x y, ‖⟪φ x, φ y⟫_ℂ‖ ^ 2 = T.p x y := by
    intro x y
    by_cases hx : T.p x c = 0
    · by_cases hy : T.p y c = 0
      · rw [φ0 x hx, φ0 y hy, WithLp.prod_inner_apply]
        show ‖⟪(0 : ℂ), (0 : ℂ)⟫_ℂ + ⟪U.of (e x), U.of (e y)⟫_ℂ‖ ^ 2 = _
        rw [inner_zero_right, zero_add, U.along hx hy (he1 x hx) (he1 y hy), he2 x hx, he2 y hy]
        ring
      · rw [norm_inner_symm, mixed y x hy hx, h.sym]
    · by_cases hy : T.p y c = 0
      · exact mixed x y hx hy
      · rw [φ1 x hx, φ1 y hy, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
          RCLike.norm_conj, mul_pow, mul_pow, root, root, WithLp.prod_inner_apply]
        show T.p x c * (T.p y c * ‖⟪(1 : ℂ), (1 : ℂ)⟫_ℂ +
          ⟪U.of (h.ch c x), U.of (h.ch c y)⟫_ℂ‖ ^ 2) = _
        rw [← U.born hx hy]
        simp only [RCLike.inner_apply, map_one, mul_one]; ring
  -- density
  have near : ∀ (v : E) (ε : ℝ), 0 < ε → ∃ (x : X) (z : ℂ), ‖v - z • φ x‖ < ε := by
    have one : ∀ (z : ℂ) (ω : h.Ch c) (ε : ℝ), z ≠ 0 → 0 < ε → ∃ (x : X) (w : ℂ),
        ‖(WithLp.toLp 2 (z, U.of ω) : E) - w • φ x‖ < ε := by
      intro z ω ε hz hε
      have nz : 0 < ‖z‖ := norm_pos_iff.2 hz
      obtain ⟨x, hx, hd⟩ := h.dense_ch c (U.back (z⁻¹ • U.of ω)) (div_pos hε nz)
      have r0 : (Real.sqrt (T.p x c) : ℂ) ≠ 0 := by
        intro k
        have := root x
        rw [k] at this; simp at this; exact hx this.symm
      refine ⟨x, z * (Real.sqrt (T.p x c) : ℂ)⁻¹, ?_⟩
      have e1 : (WithLp.toLp 2 (z, U.of ω) : E) - (z * (Real.sqrt (T.p x c) : ℂ)⁻¹) • φ x =
          WithLp.toLp 2 (0, z • (z⁻¹ • U.of ω - U.of (h.ch c x))) := by
        rw [φ1 x hx, smul_smul, mul_assoc, inv_mul_cancel₀ r0, mul_one, ← WithLp.toLp_smul,
          ← WithLp.toLp_sub, smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
        congr 1
        ext
        · simp
        · rfl
      rw [e1, WithLp.norm_toLp_snd, norm_smul]
      have e2 : ‖z⁻¹ • U.of ω - U.of (h.ch c x)‖ < ε / ‖z‖ := by
        have := U.norm_of ((U.back (z⁻¹ • U.of ω)) - h.ch c x)
        rw [← this] at hd; exact hd
      rw [lt_div_iff₀ nz] at e2; linarith
    intro v ε hε
    obtain ⟨z, ω, rfl⟩ : ∃ (z : ℂ) (ω : h.Ch c), v = WithLp.toLp 2 (z, U.of ω) :=
      ⟨v.fst, v.snd, rfl⟩
    by_cases hz : z = 0
    · subst hz
      obtain ⟨x, w, hw⟩ := one ((ε / 2 : ℝ) : ℂ) ω (ε / 2)
        (by simpa using hε.ne') (half_pos hε)
      refine ⟨x, w, ?_⟩
      have e3 : ‖(WithLp.toLp 2 ((0 : ℂ), U.of ω) : E) -
          WithLp.toLp 2 (((ε / 2 : ℝ) : ℂ), U.of ω)‖ = ε / 2 := by
        rw [← WithLp.toLp_sub]
        have : ((0 : ℂ), U.of ω) - (((ε / 2 : ℝ) : ℂ), U.of ω) =
            (-((ε / 2 : ℝ) : ℂ), (0 : U.Cx)) := by
          ext
          · simp
          · simp
        rw [this, WithLp.norm_toLp_fst, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos hε)]
      calc _ = ‖((WithLp.toLp 2 ((0 : ℂ), U.of ω) : E) -
            WithLp.toLp 2 (((ε / 2 : ℝ) : ℂ), U.of ω)) +
            (WithLp.toLp 2 (((ε / 2 : ℝ) : ℂ), U.of ω) - w • φ x)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
        _ < ε := by rw [e3]; linarith
    · exact one z ω ε hz hε
  refine ⟨UniformSpace.Completion E, inferInstance, inferInstance, inferInstance,
    fun x => (φ x : UniformSpace.Completion E), fun x y => ?_, ?_⟩
  · rw [UniformSpace.Completion.inner_coe]; exact born x y
  · rw [Metric.dense_iff]
    intro v ε hε
    obtain ⟨u, hu⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt v (half_pos hε)
    obtain ⟨x, z, hz⟩ := near u (ε / 2) (half_pos hε)
    refine ⟨z • (φ x : UniformSpace.Completion E), ?_, x, z, rfl⟩
    rw [Metric.mem_ball, dist_comm]
    have e1 : dist (u : UniformSpace.Completion E) (z • (φ x : UniformSpace.Completion E)) =
        ‖u - z • φ x‖ := by
      rw [← UniformSpace.Completion.coe_smul, UniformSpace.Completion.dist_eq, dist_eq_norm]
    calc _ ≤ _ := dist_triangle _ (u : UniformSpace.Completion E) _
      _ < ε := by rw [e1]; linarith

end Three

end Table

end ChainLaw
