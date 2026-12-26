import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Shared.Table.System
import Shared.Words.Octonions

/-!
# The changes along a state are an algebra in which lengths multiply

The opening step in the proof of `Answers.from_premise1`.  Let `a`, `b` and `c` exclude one
another.  The maps of `N_a` that go by way of a fixed third state of the line of `a` and `b` and by
way of `b` form a space `maps`, in which every map multiplies all lengths by one number.  A map is
known from the value at one vector, and every vector is a value.  So `N_a` is an algebra in which
lengths multiply (`numbers`), and by Hurwitz's theorem it is `ℝ`, `ℂ`, `ℍ` or the octonions.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.Sys

variable {X : Type*} {T : Table X} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {c : X} (S : Sys T c E)

/-- The changes along `a`. -/
def Na (a : X) : Submodule ℝ E := LinearMap.range (S.pr a)

variable {a b : X} (ha : T.p a c = 0) (hb : T.p b c = 0) (hab : T.p a b = 0)

include ha in
theorem mem_Na {x : E} : x ∈ S.Na a ↔ S.pr a x = x := by
  constructor
  · rintro ⟨y, rfl⟩; exact congrArg (fun A : Module.End ℝ E => A y) (S.idem ha)
  · intro h; exact ⟨x, h⟩

/-- The maps by way of `v₀` and `b`, and combinations of them. -/
def maps (a b v₀ : X) : Submodule ℝ (Module.End ℝ E) :=
  Submodule.span ℝ {A | ∃ v, T.p v a + T.p v b = 1 ∧ S.G a b v₀ v = A}

variable {v₀ : X}

include ha in
theorem maps_P {L : Module.End ℝ E} (hL : L ∈ S.maps a b v₀) : S.pr a * L = L ∧ L * S.pr a = L := by
  refine Submodule.span_induction (p := fun L _ => S.pr a * L = L ∧ L * S.pr a = L) ?_ ?_ ?_ ?_ hL
  · rintro _ ⟨v, _, rfl⟩; exact ⟨S.PG ha _ _, S.GP ha _ _⟩
  · exact ⟨mul_zero _, zero_mul _⟩
  · intro A B _ _ h1 h2; rw [mul_add, add_mul, h1.1, h1.2, h2.1, h2.2]; exact ⟨rfl, rfl⟩
  · intro r A _ h1; rw [mul_smul_comm, smul_mul_assoc, h1.1, h1.2]; exact ⟨rfl, rfl⟩

section

variable (hv : T.p v₀ a + T.p v₀ b = 1) (hva : T.p v₀ a ≠ 0) (hvb : T.p v₀ b ≠ 0)

include ha hb hab hv in
/-- **For all maps** `L*M + M*L` is a number. -/
theorem maps_symm {L M : Module.End ℝ E} (hL : L ∈ S.maps a b v₀) (hM : M ∈ S.maps a b v₀) :
    ∃ r : ℝ, ∀ x y, ⟪L x, M y⟫_ℝ + ⟪M x, L y⟫_ℝ = r * ⟪S.pr a x, S.pr a y⟫_ℝ := by
  have vc := perp_of ha hb hab hv
  refine Submodule.span_induction (p := fun L _ => ∃ r : ℝ, ∀ x y,
    ⟪L x, M y⟫_ℝ + ⟪M x, L y⟫_ℝ = r * ⟪S.pr a x, S.pr a y⟫_ℝ) ?_ ?_ ?_ ?_ hL
  · rintro _ ⟨u, hu, rfl⟩
    have uc := perp_of ha hb hab hu
    refine Submodule.span_induction (p := fun M _ => ∃ r : ℝ, ∀ x y,
      ⟪S.G a b v₀ u x, M y⟫_ℝ + ⟪M x, S.G a b v₀ u y⟫_ℝ = r * ⟪S.pr a x, S.pr a y⟫_ℝ)
      ?_ ?_ ?_ ?_ hM
    · rintro _ ⟨w, hw, rfl⟩
      have wc := perp_of ha hb hab hw
      obtain ⟨r, hr⟩ := S.G_symm ha hb hab hu hw
      refine ⟨T.p v₀ a * T.p b v₀ * r, fun x y => ?_⟩
      have e1 : S.G a b u v₀ (S.G a b v₀ w y) = (T.p v₀ a * T.p b v₀) • S.G a b u w y :=
        congrArg (fun A : Module.End ℝ E => A y) (S.G_mul ha hb vc)
      have e2 : S.G a b w v₀ (S.G a b v₀ u y) = (T.p v₀ a * T.p b v₀) • S.G a b w u y :=
        congrArg (fun A : Module.End ℝ E => A y) (S.G_mul ha hb vc)
      have e3 : S.G a b u w y + S.G a b w u y = r • S.pr a y :=
        congrArg (fun A : Module.End ℝ E => A y) hr
      have e4 : S.pr a (S.pr a y) = S.pr a y :=
        congrArg (fun A : Module.End ℝ E => A y) (S.idem ha)
      rw [S.G_adj ha hb vc uc, S.G_adj ha hb vc wc, e1, e2, ← inner_add_right, ← smul_add, e3,
        S.adj ha, e4, real_inner_smul_right, real_inner_smul_right]
      ring
    · exact ⟨0, fun x y => by simp⟩
    · rintro A B _ _ ⟨r, h1⟩ ⟨s, h2⟩
      refine ⟨r + s, fun x y => ?_⟩
      simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
      linear_combination h1 x y + h2 x y
    · rintro t A _ ⟨r, h1⟩
      refine ⟨t * r, fun x y => ?_⟩
      simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
      linear_combination t * h1 x y
  · exact ⟨0, fun x y => by simp⟩
  · rintro A B _ _ ⟨r, h1⟩ ⟨s, h2⟩
    refine ⟨r + s, fun x y => ?_⟩
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
    linear_combination h1 x y + h2 x y
  · rintro t A _ ⟨r, h1⟩
    refine ⟨t * r, fun x y => ?_⟩
    simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    linear_combination t * h1 x y

include ha hb hab hv in
/-- Every map multiplies all lengths by one number. -/
theorem maps_length {L : Module.End ℝ E} (hL : L ∈ S.maps a b v₀) :
    ∃ r : ℝ, ∀ x, ‖L x‖ ^ 2 = r * ‖S.pr a x‖ ^ 2 := by
  obtain ⟨r, h⟩ := S.maps_symm ha hb hab hv hL hL
  refine ⟨r / 2, fun x => ?_⟩
  have := h x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this
  linear_combination this / 2

include ha hb hab hv in
/-- A map is known from its value at one vector. -/
theorem maps_inj {L : Module.End ℝ E} (hL : L ∈ S.maps a b v₀) {ω : E} (hω : S.pr a ω = ω)
    (h0 : ω ≠ 0) (h : L ω = 0) : L = 0 := by
  obtain ⟨r, hr⟩ := S.maps_length ha hb hab hv hL
  have r0 : r = 0 := by
    have := hr ω
    rw [h, hω, norm_zero] at this
    have n : ‖ω‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h0)
    have k : r * ‖ω‖ ^ 2 = 0 := by rw [← this]; norm_num
    exact (mul_eq_zero.1 k).resolve_right n
  ext x
  have := hr x
  rw [r0, zero_mul] at this
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)

include ha hb hab hv hva hvb in
/-- Every change along `a` is a value. -/
theorem maps_onto {x : X} (hx : T.p x c + T.p x a = 1) (hxc : T.p x c ≠ 0) (hx0 : S.nu x ≠ 0)
    {η : E} (hη : S.pr a η = η) : ∃ L ∈ S.maps a b v₀, L (S.nu x) = η := by
  refine Submodule.span_induction (p := fun η _ => ∃ L ∈ S.maps a b v₀, L (S.nu x) = η)
    ?_ ?_ ?_ ?_ (S.back ha hb hab hx hxc hx0 hv hva hvb hη)
  · rintro _ ⟨w, hw, rfl⟩; exact ⟨_, Submodule.subset_span ⟨w, hw, rfl⟩, rfl⟩
  · exact ⟨0, Submodule.zero_mem _, rfl⟩
  · rintro _ _ _ _ ⟨L, hL, rfl⟩ ⟨M, hM, rfl⟩; exact ⟨L + M, Submodule.add_mem _ hL hM, rfl⟩
  · rintro r _ _ ⟨L, hL, rfl⟩; exact ⟨r • L, Submodule.smul_mem _ _ hL, rfl⟩

include ha hb hab hv hva hvb in
/-- The projection itself is one of the maps. -/
theorem maps_one : S.pr a ∈ S.maps a b v₀ := by
  have vc := perp_of ha hb hab hv
  have e : S.G a b v₀ v₀ = (T.p v₀ b * T.p a v₀) • S.pr a := by
    unfold G
    simp only [S.sand vc hb, S.pr_mul ha vc, mul_smul_comm, smul_smul]
  have n : T.p v₀ b * T.p a v₀ ≠ 0 := mul_ne_zero hvb fun k => hva (T.symm0 k)
  have : S.pr a = (T.p v₀ b * T.p a v₀)⁻¹ • S.G a b v₀ v₀ := by
    rw [e, smul_smul, inv_mul_cancel₀ n, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v₀, hv, rfl⟩)

include ha hb hab hv hva hvb in
/-- The changes along `a` are an algebra in which lengths multiply, and the maps by way
    of `v₀` and `b` are its multiplications from the left. -/
theorem numbers : ∃ C : LengthMul (S.Na a),
    (∀ L ∈ S.maps a b v₀, ∃ m : S.Na a, ∀ y : S.Na a, L y = C.mul m y) ∧
      ∀ m : S.Na a, ∃ L ∈ S.maps a b v₀, ∀ y : S.Na a, L y = C.mul m y := by
  obtain ⟨x, hx, hxc, hx0⟩ := S.nu_ne ha
  have fix := S.pr_nu ha hx hxc
  have n0 : ‖S.nu x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  set ω := ‖S.nu x‖⁻¹ • S.nu x with hω
  have ω1 : ‖ω‖ = 1 := by rw [hω, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  have ω0 : ω ≠ 0 := by intro k; rw [k, norm_zero] at ω1; exact zero_ne_one ω1
  have fω : S.pr a ω = ω := by rw [hω, map_smul, fix]
  have out : ∀ {L}, L ∈ S.maps a b v₀ → ∀ y, L y ∈ S.Na a := fun hL y =>
    (S.mem_Na ha).2 (congrArg (fun A : Module.End ℝ E => A y) (S.maps_P ha hL).1)
  -- the value at `ω`
  let ev : S.maps a b v₀ →ₗ[ℝ] S.Na a :=
    { toFun := fun L => ⟨L.1 ω, out L.2 ω⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective ev := by
    rw [injective_iff_map_eq_zero]
    intro L h
    exact Subtype.ext (S.maps_inj ha hb hab hv L.2 fω ω0 (congrArg Subtype.val h))
  have sur : Function.Surjective ev := by
    intro η
    obtain ⟨L, hL, e⟩ := S.maps_onto ha hb hab hv hva hvb hx hxc hx0
      (η := ‖S.nu x‖ • η.1) (by rw [map_smul, (S.mem_Na ha).1 η.2])
    refine ⟨⟨L, hL⟩, Subtype.ext ?_⟩
    show L ω = η.1
    rw [hω, map_smul, e, smul_smul, inv_mul_cancel₀ n0, one_smul]
  let ψ := LinearEquiv.ofBijective ev ⟨inj, sur⟩
  have hψ : ∀ η, (ψ.symm η).1 ω = η.1 := fun η =>
    congrArg Subtype.val (ψ.apply_symm_apply η)
  let C : LengthMul (S.Na a) :=
    { mul := LinearMap.mk₂ ℝ (fun m y => ⟨(ψ.symm m).1 y.1, out (ψ.symm m).2 _⟩)
        (fun m n y => Subtype.ext (by rw [map_add]; rfl))
        (fun r m y => Subtype.ext (by rw [map_smul]; rfl))
        (fun m y z => Subtype.ext (map_add _ _ _))
        (fun r m y => Subtype.ext (map_smul _ _ _))
      one := ⟨ω, (S.mem_Na ha).2 fω⟩
      one_mul := fun y => by
        have : ψ.symm ⟨ω, (S.mem_Na ha).2 fω⟩ =
            ⟨S.pr a, S.maps_one ha hb hab hv hva hvb⟩ := by
          rw [LinearEquiv.symm_apply_eq]; exact Subtype.ext fω.symm
        refine Subtype.ext ?_
        show (ψ.symm ⟨ω, _⟩).1 y.1 = y.1
        rw [this]; exact (S.mem_Na ha).1 y.2
      mul_one := fun m => Subtype.ext (hψ m)
      norm_one := ω1
      norm_mul := fun m y => by
        obtain ⟨r, hr⟩ := S.maps_length ha hb hab hv (ψ.symm m).2
        have h1 := hr ω
        rw [hψ, fω, ω1, one_pow, mul_one] at h1
        have h2 := hr y.1
        rw [← h1, (S.mem_Na ha).1 y.2, ← mul_pow] at h2
        exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).1 h2 }
  refine ⟨C, fun L hL => ⟨ev ⟨L, hL⟩, fun y => ?_⟩, fun m => ⟨(ψ.symm m).1, (ψ.symm m).2, fun y => rfl⟩⟩
  show L y = (ψ.symm (ψ ⟨L, hL⟩)).1 y.1
  rw [ψ.symm_apply_apply]

end

end ChainLaw.Sys
