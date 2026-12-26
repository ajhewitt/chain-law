import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Shared.Table.Symmetry

/-!
# What a question changes

`F` is the real vector space spanned by the functions
`f x = p x ·`, `no b` is the no to `b` as a linear map of it, `pair` the symmetric form with
`2 (f x · f y) = p x y`, and `nu c x` the change at `x`, when the question `c` is put.
-/

set_option autoImplicit false

namespace ChainLaw.Table

variable {X : Type*} (T : Table X)

/-- The real vector space spanned by the functions `y ↦ p x y`. -/
def F : Submodule ℝ (X → ℝ) := Submodule.span ℝ (Set.range T.p)

/-- The function `y ↦ p x y`, as a vector. -/
def f (x : X) : T.F := ⟨T.p x, Submodule.subset_span ⟨x, rfl⟩⟩

@[simp] theorem f_apply (x y : X) : (T.f x : X → ℝ) y = T.p x y := rfl

variable {T}

theorem F_ind {P : T.F → Prop} (h0 : ∀ x, P (T.f x)) (hz : P 0)
    (ha : ∀ g h, P g → P h → P (g + h)) (hs : ∀ (a : ℝ) g, P g → P (a • g)) : ∀ g, P g := by
  rintro ⟨g, hg⟩
  refine Submodule.span_induction (p := fun g hg => P ⟨g, hg⟩) ?_ hz ?_ ?_ hg
  · rintro _ ⟨x, rfl⟩; exact h0 x
  · intro a b ha' hb' h1 h2; exact ha _ _ h1 h2
  · intro a b hb h1; exact hs a _ h1

theorem F_ext {M : Type*} [AddCommMonoid M] [Module ℝ M] {A B : T.F →ₗ[ℝ] M}
    (h : ∀ x, A (T.f x) = B (T.f x)) : A = B := by
  ext g
  refine F_ind (P := fun g => A g = B g) h (by simp) ?_ ?_ g
  · intro g g' h1 h2; rw [map_add, map_add, h1, h2]
  · intro a g h1; rw [map_smul, map_smul, h1]

theorem F_eq {g g' : T.F} (h : ∀ y, (g : X → ℝ) y = (g' : X → ℝ) y) : g = g' :=
  Subtype.ext (funext h)

variable (T) in
/-- The value at `y`, as a linear map. -/
def ev (y : X) : T.F →ₗ[ℝ] ℝ := (LinearMap.proj y).comp T.F.subtype

@[simp] theorem ev_apply (y : X) (g : T.F) : T.ev y g = (g : X → ℝ) y := rfl

variable (T) in
/-- The no to `b`, on all functions. -/
def noFun (b : X) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun g y := (1 - T.p y b) * g (T.lv b y)
  map_add' g g' := by funext y; simp only [Pi.add_apply]; ring
  map_smul' a g := by funext y; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

namespace Three

theorem noFun_p (h : T.Three) (b x : X) :
    T.noFun b (T.p x) = (1 - T.p x b) • T.p (T.lv b x) := by
  funext y
  show (1 - T.p y b) * T.p x (T.lv b y) = (1 - T.p x b) * T.p (T.lv b x) y
  by_cases hx : x = b
  · subst hx
    by_cases hy : y = x
    · subst hy; rw [T.self]; ring
    · rw [T.symm0 (T.lv_perp hy), T.self]; ring
  · by_cases hy : y = b
    · subst hy; rw [T.lv_perp hx, T.self]; ring
    · rw [T.single hx (T.lv_perp hy), T.both (T.lv_perp hx) hy, h.sym (T.lv b y) y, T.p_lv hy]
      ring

/-- **The no to `b` is linear.** -/
def no (h : T.Three) (b : X) : T.F →ₗ[ℝ] T.F :=
  (T.noFun b).restrict (p := T.F) (q := T.F) (by
    intro g hg
    refine Submodule.span_induction (p := fun g _ => T.noFun b g ∈ T.F) ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨x, rfl⟩
      rw [h.noFun_p]; exact T.F.smul_mem _ (T.f _).2
    · simp
    · intro a c _ _ h1 h2; rw [map_add]; exact T.F.add_mem h1 h2
    · intro a c _ h1; rw [map_smul]; exact T.F.smul_mem _ h1)

theorem no_apply (h : T.Three) (b : X) (g : T.F) (y : X) :
    (h.no b g : X → ℝ) y = (1 - T.p y b) * (g : X → ℝ) (T.lv b y) := rfl

theorem no_f (h : T.Three) (b x : X) : h.no b (T.f x) = (1 - T.p x b) • T.f (T.lv b x) :=
  Subtype.ext (h.noFun_p b x)

theorem no_no (h : T.Three) (b : X) (g : T.F) : h.no b (h.no b g) = h.no b g := by
  apply F_eq; intro y
  simp only [no_apply]
  by_cases hy : y = b
  · subst hy; rw [T.self]; ring
  · have := T.lv_perp hy
    rw [this, T.lv_of_perp this]; ring

/-- The noes to two states that exclude one another can be exchanged. -/
theorem no_comm (h : T.Three) {b d : X} (hbd : T.p b d = 0) (g : T.F) :
    h.no b (h.no d g) = h.no d (h.no b g) := by
  apply F_eq; intro y
  simp only [no_apply]
  have e1 := T.no_eq (b := b) (x := y) (T.symm0 hbd)
  have e2 := T.no_eq (b := d) (x := y) hbd
  by_cases hk : 1 - T.p y b - T.p y d = 0
  · have k1 : (1 - T.p y b) * (1 - T.p (T.lv b y) d) = 0 := by linear_combination hk + e1
    have k2 : (1 - T.p y d) * (1 - T.p (T.lv d y) b) = 0 := by linear_combination hk + e2
    rw [← mul_assoc, ← mul_assoc, k1, k2, zero_mul, zero_mul]
  · have hyb : y ≠ b := by
      rintro rfl; apply hk; rw [T.self, hbd]; ring
    have hyd : y ≠ d := by
      rintro rfl; apply hk; rw [T.self, T.symm0 hbd]; ring
    have h1 : T.lv b y ≠ d := by
      intro k; rw [k, T.self] at e1; exact hk (by linarith)
    have h2 : T.lv d y ≠ b := by
      intro k; rw [k, T.self] at e2; exact hk (by linarith)
    have a1 : T.p (T.lv d (T.lv b y)) b = 0 := T.perp_lv h1 hbd (T.lv_perp hyb)
    have a2 : T.p (T.lv d (T.lv b y)) d = 0 := T.lv_perp h1
    have b1 : T.p (T.lv b (T.lv d y)) b = 0 := T.lv_perp h2
    have b2 : T.p (T.lv b (T.lv d y)) d = 0 := T.perp_lv h2 (T.symm0 hbd) (T.lv_perp hyd)
    have same : ∀ s, T.p s b = 0 → T.p s d = 0 →
        T.p (T.lv d (T.lv b y)) s = T.p (T.lv b (T.lv d y)) s := by
      intro s s1 s2
      have c1 := T.single hyb s1
      rw [T.single h1 s2] at c1
      have c2 := T.single hyd s2
      rw [T.single h2 s1] at c2
      refine mul_left_cancel₀ hk ?_
      linear_combination c2 - c1 - T.p (T.lv d (T.lv b y)) s * e1 +
        T.p (T.lv b (T.lv d y)) s * e2
    have e : T.lv d (T.lv b y) = T.lv b (T.lv d y) := by
      have := same _ a1 a2
      rw [T.self] at this
      exact (T.eq_of_one this.symm).symm
    rw [e]
    linear_combination (g : X → ℝ) (T.lv b (T.lv d y)) * (e1 - e2)

/-! ### The form -/

theorem exists_pair (h : T.Three) :
    ∃ B : T.F →ₗ[ℝ] T.F →ₗ[ℝ] ℝ, ∀ x g, B (T.f x) g = (g : X → ℝ) x / 2 := by
  classical
  let L : (X →₀ ℝ) →ₗ[ℝ] T.F := Finsupp.linearCombination ℝ T.f
  let M : (X →₀ ℝ) →ₗ[ℝ] (T.F →ₗ[ℝ] ℝ) :=
    Finsupp.linearCombination ℝ fun x => (1 / 2 : ℝ) • T.ev x
  have hL : LinearMap.range L = ⊤ := by
    rw [eq_top_iff]
    intro g _
    refine F_ind (P := fun g => g ∈ LinearMap.range L) ?_ ?_ ?_ ?_ g
    · intro x; exact ⟨Finsupp.single x 1, by simp [L]⟩
    · exact Submodule.zero_mem _
    · intro g g' h1 h2; exact Submodule.add_mem _ h1 h2
    · intro a g h1; exact Submodule.smul_mem _ a h1
  obtain ⟨S, hS⟩ := L.exists_rightInverse_of_surjective hL
  have hM : ∀ a y, M a (T.f y) = (L a : X → ℝ) y / 2 := by
    intro a y
    induction a using Finsupp.induction_linear with
    | zero => simp
    | add a b h1 h2 =>
      rw [map_add, map_add, LinearMap.add_apply, h1, h2]
      show _ = ((L a : X → ℝ) y + (L b : X → ℝ) y) / 2
      ring
    | single x r =>
      have e1 : M (Finsupp.single x r) (T.f y) = r * (1 / 2 * T.p y x) := by simp [M]
      have e2 : (L (Finsupp.single x r) : X → ℝ) y = r * T.p x y := by simp [L]
      rw [e1, e2, h.sym y x]; ring
  refine ⟨M.comp S, fun x g => ?_⟩
  have h0 : L (S (T.f x) - Finsupp.single x 1) = 0 := by
    have : L (S (T.f x)) = T.f x := by
      have := congrArg (fun A : T.F →ₗ[ℝ] T.F => A (T.f x)) hS
      simpa using this
    rw [map_sub, this]; simp [L]
  have h1 : M (S (T.f x) - Finsupp.single x 1) = 0 := by
    refine F_ext fun y => ?_
    rw [hM, h0]; simp
  rw [map_sub, sub_eq_zero] at h1
  show M (S (T.f x)) g = _
  rw [h1]; simp [M]; ring

/-- The symmetric form with `2 (f x · f y) = p x y`. -/
noncomputable def pair (h : T.Three) : T.F →ₗ[ℝ] T.F →ₗ[ℝ] ℝ := Classical.choose h.exists_pair

theorem pair_f (h : T.Three) (x : X) (g : T.F) : h.pair (T.f x) g = (g : X → ℝ) x / 2 :=
  Classical.choose_spec h.exists_pair x g

theorem pair_f' (h : T.Three) (g : T.F) (x : X) : h.pair g (T.f x) = (g : X → ℝ) x / 2 := by
  refine F_ind (P := fun g => h.pair g (T.f x) = (g : X → ℝ) x / 2) ?_ ?_ ?_ ?_ g
  · intro y; rw [h.pair_f, f_apply, f_apply, h.sym]
  · simp
  · intro g g' h1 h2
    rw [map_add, LinearMap.add_apply, h1, h2]
    show _ = ((g : X → ℝ) x + (g' : X → ℝ) x) / 2
    ring
  · intro a g h1
    rw [map_smul, LinearMap.smul_apply, h1]
    show a * _ = (a * (g : X → ℝ) x) / 2
    ring

theorem pair_symm (h : T.Three) (g g' : T.F) : h.pair g g' = h.pair g' g := by
  refine F_ind (P := fun g => h.pair g g' = h.pair g' g) ?_ ?_ ?_ ?_ g
  · intro x; rw [h.pair_f, h.pair_f']
  · simp
  · intro a b h1 h2; rw [map_add, map_add, LinearMap.add_apply, h1, h2]
  · intro a b h1; rw [map_smul, map_smul, LinearMap.smul_apply, h1]

theorem pair_no (h : T.Three) (b : X) (g g' : T.F) :
    h.pair (h.no b g) g' = h.pair g (h.no b g') := by
  refine F_ind (P := fun g => h.pair (h.no b g) g' = h.pair g (h.no b g')) ?_ ?_ ?_ ?_ g
  · intro x
    rw [h.no_f, map_smul, LinearMap.smul_apply, h.pair_f, h.pair_f, h.no_apply, smul_eq_mul]
    ring
  · simp
  · intro a c h1 h2; simp only [map_add, LinearMap.add_apply, h1, h2]
  · intro a c h1; simp only [map_smul, LinearMap.smul_apply, h1]

/-! ### The change -/

/-- What is left of a vector without its parts along `c` and beside `c`: the interference between
    `c` and the rest. -/
def D (h : T.Three) (c : X) : T.F →ₗ[ℝ] T.F :=
  LinearMap.id - h.no c - (T.ev c).smulRight (T.f c)

theorem D_apply (h : T.Three) (c : X) (g : T.F) :
    h.D c g = g - h.no c g - (g : X → ℝ) c • T.f c := rfl

theorem no_f_self (h : T.Three) (c : X) : h.no c (T.f c) = 0 := by
  rw [h.no_f, T.self, sub_self, zero_smul]

theorem no_D (h : T.Three) (c : X) (g : T.F) : h.no c (h.D c g) = 0 := by
  rw [D_apply, map_sub, map_sub, map_smul, h.no_no, h.no_f_self, sub_self, smul_zero, sub_zero]

theorem D_at (h : T.Three) (c : X) (g : T.F) : (h.D c g : X → ℝ) c = 0 := by
  rw [D_apply]
  show (g : X → ℝ) c - (h.no c g : X → ℝ) c - (g : X → ℝ) c * T.p c c = 0
  rw [h.no_apply, T.self]; ring

theorem D_perp (h : T.Three) {c y : X} (hy : T.p y c = 0) : h.D c (T.f y) = 0 := by
  rw [D_apply, h.no_f, T.lv_of_perp hy, f_apply, hy]; simp

theorem D_no (h : T.Three) {b c : X} (hbc : T.p b c = 0) (g : T.F) :
    h.D c (h.no b g) = h.no b (h.D c g) := by
  have hcb := T.symm0 hbc
  have e1 : (h.no b g : X → ℝ) c = (g : X → ℝ) c := by
    rw [h.no_apply, hcb, T.lv_of_perp hcb]; ring
  have e2 : h.no b (T.f c) = T.f c := by
    rw [h.no_f, hcb, T.lv_of_perp hcb]; simp
  rw [D_apply, D_apply, map_sub, map_sub, map_smul, e1, e2, h.no_comm hbc]

/-- **The change at `x`**, in units of `p x c`.  (It is `0` if `x` excludes `c`.) -/
noncomputable def nu (h : T.Three) (c x : X) : T.F := (T.p x c)⁻¹ • h.D c (T.f x)

theorem nu_of_perp (h : T.Three) {c x : X} (hx : T.p x c = 0) : h.nu c x = 0 := by
  rw [nu, hx, inv_zero, zero_smul]

theorem nu_self (h : T.Three) (c : X) : h.nu c c = 0 := by
  rw [nu, D_apply, h.no_f_self, f_apply, T.self]; simp

theorem no_nu_self (h : T.Three) (c x : X) : h.no c (h.nu c x) = 0 := by
  rw [nu, map_smul, h.no_D, smul_zero]

theorem nu_at (h : T.Three) (c x : X) : (h.nu c x : X → ℝ) c = 0 := by
  show (T.p x c)⁻¹ * (h.D c (T.f x) : X → ℝ) c = 0
  rw [h.D_at, mul_zero]

theorem nu_apply (h : T.Three) (c x y : X) : (h.nu c x : X → ℝ) y =
    (T.p x c)⁻¹ * (T.p x y - (1 - T.p x c) * T.p (T.lv c x) y - T.p x c * T.p c y) := by
  show (T.p x c)⁻¹ * (h.D c (T.f x) : X → ℝ) y = _
  rw [D_apply, h.no_f]; rfl

/-- The change does not show in what excludes `c`. -/
theorem nu_apply_perp (h : T.Three) {c y : X} (x : X) (hy : T.p y c = 0) :
    (h.nu c x : X → ℝ) y = 0 := by
  rw [h.nu_apply, T.symm0 hy, ← T.no_eq hy]; ring

/-- The no to `b` takes the change of `x` along `c` to that of the state which it leaves of `x`. -/
theorem no_nu (h : T.Three) {b c : X} (hbc : T.p b c = 0) (x : X) :
    h.no b (h.nu c x) = h.nu c (T.lv b x) := by
  by_cases hx : x = b
  · subst hx
    rw [T.lv_self, h.nu_of_perp hbc, map_zero]
  · have k := T.single hx (T.symm0 hbc)
    have hne : 1 - T.p x b ≠ 0 := by have := T.lt_one hx; intro k; linarith
    rw [nu, nu, map_smul, ← h.D_no hbc, h.no_f, map_smul, smul_smul, k, mul_inv]
    congr 1; field_simp

/-- What is orthogonal to `c` and to what excludes `c` is tested by the changes. -/
theorem pair_nu (h : T.Three) {c : X} {g : T.F} (h1 : h.no c g = 0) (h2 : (g : X → ℝ) c = 0)
    (y : X) : h.pair g (h.nu c y) = (T.p y c)⁻¹ * (g : X → ℝ) y / 2 := by
  rw [nu, map_smul, D_apply, map_sub, map_sub, map_smul, ← h.pair_no, h1, map_zero,
    LinearMap.zero_apply, h.pair_f', h.pair_f', h2, smul_eq_mul, smul_eq_mul]
  ring

/-- The form at the changes of `x` and `y` along `c`, in terms of the probabilities. -/
theorem pair_nu_nu (h : T.Three) {c x y : X} (hx : T.p x c ≠ 0) (hy : T.p y c ≠ 0) :
    2 * h.pair (h.nu c x) (h.nu c y) = T.p x y / (T.p x c * T.p y c) - 1 -
      ((T.p x c)⁻¹ - 1) * ((T.p y c)⁻¹ - 1) * T.p (T.lv c x) (T.lv c y) := by
  rw [h.pair_nu (h.no_nu_self c x) (h.nu_at c x), h.nu_apply]
  have e : (1 - T.p x c) * T.p (T.lv c x) y =
      (1 - T.p x c) * (1 - T.p y c) * T.p (T.lv c x) (T.lv c y) := by
    by_cases hxc : x = c
    · subst hxc; rw [T.self]; ring
    by_cases hyc : y = c
    · subst hyc; rw [T.self, T.lv_perp hxc]; ring
    rw [T.both (T.lv_perp hxc) hyc, h.sym (T.lv c y) y, T.p_lv hyc]; ring
  rw [e, h.sym c y]
  field_simp
  ring

/-- The square of the length of the change of `x` along `c`. -/
theorem pair_nu_self (h : T.Three) {c x : X} (hx : T.p x c ≠ 0) :
    h.pair (h.nu c x) (h.nu c x) = (T.p x c)⁻¹ - 1 := by
  have := h.pair_nu_nu hx hx
  rw [T.self, T.self] at this
  have e : (1 : ℝ) / (T.p x c * T.p x c) = (T.p x c)⁻¹ * (T.p x c)⁻¹ := by field_simp
  rw [e] at this
  linear_combination this / 2

/-- The form at two changes on a line through `c`. -/
theorem pair_nu_line (h : T.Three) {c u x y : X} (huc : T.p u c = 0)
    (hx : T.p x c + T.p x u = 1) (hxc : T.p x c ≠ 0)
    (hy : T.p y c + T.p y u = 1) (hyc : T.p y c ≠ 0) :
    2 * h.pair (h.nu c x) (h.nu c y) = ((T.p x c)⁻¹ - 1) + ((T.p y c)⁻¹ - 1) -
      (1 - T.p x y) / (T.p x c * T.p y c) := by
  rw [h.pair_nu_nu hxc hyc]
  have e : ((T.p x c)⁻¹ - 1) * ((T.p y c)⁻¹ - 1) * T.p (T.lv c x) (T.lv c y) =
      ((T.p x c)⁻¹ - 1) * ((T.p y c)⁻¹ - 1) := by
    by_cases h1 : x = c
    · subst h1; rw [T.self]; simp
    by_cases h2 : y = c
    · subst h2; rw [T.self]; simp
    rw [T.lv_line huc hx h1, T.lv_line huc hy h2, T.self, mul_one]
  rw [e]; field_simp; ring

end Three

end ChainLaw.Table
