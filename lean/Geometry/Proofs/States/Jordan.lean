import Geometry.Proofs.States.Purity
import Geometry.Words.Jordan

/-!
# The product: the state space of a Euclidean Jordan algebra

The product with a pure state `x` is half of `1 + (yes to x) - (no to x)` (`L`).  For two pure states it does not matter which of
them is on the left (`swap`), so there is a product on the whole space (`mul`).  With it the space is a Euclidean Jordan algebra
(`jordan`), and the cone is the set of the squares (`mem_iff_square`).
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.StateCone

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {S : StateCone W}

variable (S) in
/-- half of `1 + (yes to x) - (no to x)` -/
def L (x : W) : W →ₗ[ℝ] W := (1 / 2 : ℝ) • (LinearMap.id + (innerₛₗ ℝ x).smulRight x - S.T x)

theorem L_apply (x v : W) : S.L x v = (1 / 2 : ℝ) • (v + ⟪x, v⟫_ℝ • x - S.T x v) := rfl

theorem L_self {x : W} (hx : x ∈ S.pure) : S.L x x = x := by
  rw [L_apply, S.self hx, S.T_self hx, one_smul, sub_zero, ← two_smul ℝ x, smul_smul]; norm_num

theorem L_excl {x y : W} (hx : x ∈ S.pure) (hy : y ∈ S.pure) (h : ⟪x, y⟫_ℝ = 0) : S.L x y = 0 := by
  rw [L_apply, h, T_pure hx hy h, zero_smul, add_zero, sub_self, smul_zero]

theorem L_one {x : W} (hx : x ∈ S.pure) : S.L x S.one = x := by
  rw [L_apply, real_inner_comm, S.one_pure hx, S.T_one hx]; module

theorem L_symm {x : W} (hx : x ∈ S.pure) (v w : W) : ⟪S.L x v, w⟫_ℝ = ⟪v, S.L x w⟫_ℝ := by
  simp only [L_apply, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    S.T_symm hx]
  rw [real_inner_comm x v]; ring

theorem L_commute {x y : W} (hx : x ∈ S.pure) (hy : y ∈ S.pure) (h : ⟪x, y⟫_ℝ = 0) (v : W) :
    S.L x (S.L y v) = S.L y (S.L x v) := by
  have h' : ⟪y, x⟫_ℝ = 0 := by rw [real_inner_comm, h]
  have e1 : ⟪x, S.T y v⟫_ℝ = ⟪x, v⟫_ℝ := by rw [← S.T_symm hy, T_pure hy hx h']
  have e2 : ⟪y, S.T x v⟫_ℝ = ⟪y, v⟫_ℝ := by rw [← S.T_symm hx, T_pure hx hy h]
  simp only [L_apply, real_inner_smul_right, inner_add_right, inner_sub_right, map_smul, map_add, map_sub, h, h', e1, e2,
    T_pure hx hy h, T_pure hy hx h', comm hx hy h]
  module

variable [FiniteDimensional ℝ W]

/-- **A symmetry.**  `x` and what it leaves of `y` have the same sum as `y` and what it leaves of `x`. -/
theorem swap {x y : W} (hx : x ∈ S.pure) (hy : y ∈ S.pure) : S.L x y = S.L y x := by
  rcases eq_or_ne x y with rfl | hne
  · rfl
  obtain ⟨hp, a, ha, ea⟩ := purity hx hy hne
  obtain ⟨-, b, hb, eb⟩ := purity hy hx hne.symm
  rw [real_inner_comm x y] at eb
  set p := ⟪x, y⟫_ℝ with hpdef
  have hq : 1 - p ≠ 0 := by linarith
  have xa : ⟪x, a⟫_ℝ = 0 := by
    have := T_orth hx y
    rw [ea, real_inner_smul_right] at this
    exact (mul_eq_zero.1 this).resolve_left hq
  have yb : ⟪y, b⟫_ℝ = 0 := by
    have := T_orth hy x
    rw [eb, real_inner_smul_right] at this
    exact (mul_eq_zero.1 this).resolve_left hq
  have ya : ⟪y, a⟫_ℝ = 1 - p := by
    have := T_sq hx y
    rw [ea, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, S.self ha, mul_one] at this
    exact (mul_left_cancel₀ hq this).symm
  have xb : ⟪x, b⟫_ℝ = 1 - p := by
    have := T_sq hy x
    rw [eb, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, S.self hb, mul_one] at this
    exact (mul_left_cancel₀ hq this).symm
  have hg : S.one - x - a ∈ S.C := by
    have := S.T_mem hx (S.T_mem ha (one_mem hx))
    rwa [S.T_one ha, map_sub, S.T_one hx, T_pure hx ha xa] at this
  have yg : ⟪y, S.one - x - a⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_sub_right, real_inner_comm, S.one_pure hy, real_inner_comm, ← hpdef, ya]; ring
  have xg : ⟪x, S.one - x - a⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_sub_right, real_inner_comm, S.one_pure hx, S.self hx, xa]; ring
  have ab : ⟪b, a⟫_ℝ = p := by
    have h1 : ⟪S.T y x, S.one - x - a⟫_ℝ = 0 := by rw [S.T_symm hy, S.T_fix hy hg yg, xg]
    rw [eb, real_inner_smul_left] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left hq
    rw [inner_sub_right, inner_sub_right, real_inner_comm, S.one_pure hb, real_inner_comm, xb] at h2
    linarith
  have key : (x + a) - (y + b) = 0 := zero_of_sq (by
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, S.self hx, S.self hy, S.self ha, S.self hb]
    linarith [real_inner_comm x y, real_inner_comm x a, real_inner_comm x b, real_inner_comm y a, real_inner_comm y b, real_inner_comm b a])
  rw [L_apply, L_apply, ea, eb, real_inner_comm x y, ← hpdef]
  have h3 : a = y + b - x := by rw [sub_eq_zero] at key; rw [← key]; abel
  rw [h3]; module

theorem span_pure : ⊤ ≤ Submodule.span ℝ S.pure := fun v _ => by
  obtain ⟨t, c, hp, -, -, rfl⟩ := S.spec v
  exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span (hp x hx))

variable (S) in
/-- a basis of pure states -/
def basis := Module.Basis.ofSpan (span_pure (S := S))

theorem basis_mem (i) : S.basis i ∈ S.pure := Module.Basis.ofSpan_subset (span_pure (S := S)) ⟨i, rfl⟩

variable (S) in
/-- **the product** -/
def mul : W →ₗ[ℝ] W →ₗ[ℝ] W := S.basis.constr ℝ fun i => S.L (S.basis i)

theorem mul_right {y : W} (hy : y ∈ S.pure) (v : W) : S.mul v y = S.L y v := by
  have : S.mul.flip y = S.L y := S.basis.ext fun i => by
    rw [LinearMap.flip_apply, mul, Module.Basis.constr_basis, swap (basis_mem i) hy]
  exact LinearMap.congr_fun this v

theorem mul_left {x : W} (hx : x ∈ S.pure) : S.mul x = S.L x :=
  ext_pure (S := S) fun y hy => by rw [mul_right hy, swap hy hx]

theorem mul_comm' (a b : W) : S.mul a b = S.mul b a := by
  have : S.mul = S.mul.flip := ext_pure (S := S) fun x hx => ext_pure (S := S) fun y hy => by
    rw [LinearMap.flip_apply, mul_left hx, mul_left hy, swap hx hy]
  exact LinearMap.congr_fun₂ this a b

theorem mul_sum {t : Finset W} (ht : S.Excl t) (c : W → ℝ) : S.mul (∑ x ∈ t, c x • x) = ∑ x ∈ t, c x • S.L x := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [map_smul, mul_left (ht.1 x hx)]

theorem mul_sum_mem {t : Finset W} (ht : S.Excl t) (c : W → ℝ) {y : W} (hy : y ∈ t) : S.mul (∑ x ∈ t, c x • x) y = c y • y := by
  rw [mul_sum ht, LinearMap.sum_apply, Finset.sum_eq_single_of_mem y hy fun x hx hne => ?_]
  · rw [LinearMap.smul_apply, L_self (ht.1 y hy)]
  · rw [LinearMap.smul_apply, L_excl (ht.1 x hx) (ht.1 y hy) (ht.2 x hx y hy hne), smul_zero]

theorem mul_sums {t : Finset W} (ht : S.Excl t) (c d : W → ℝ) :
    S.mul (∑ x ∈ t, c x • x) (∑ x ∈ t, d x • x) = ∑ x ∈ t, (c x * d x) • x := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [map_smul, mul_sum_mem ht c hx, smul_smul, mul_comm]

variable (S) in
/-- **The space of the states is a Euclidean Jordan algebra.** -/
def jordan : EuclideanJordan W where
  mul := S.mul
  one := S.one
  comm := mul_comm'
  one_mul a := by
    have : S.mul S.one = LinearMap.id := ext_pure (S := S) fun x hx => by rw [mul_right hx, L_one hx, LinearMap.id_apply]
    rw [this, LinearMap.id_apply]
  jordan a b := by
    obtain ⟨t, c, hp, ho, -, rfl⟩ := S.spec a
    have ht : S.Excl t := ⟨hp, ho⟩
    rw [mul_sums ht, mul_sum ht, mul_sum ht]
    have : Commute (∑ x ∈ t, c x • S.L x : Module.End ℝ W) (∑ x ∈ t, (c x * c x) • S.L x) :=
      Commute.sum_left _ _ _ fun x hx => Commute.sum_right _ _ _ fun y hy => by
        refine Commute.smul_left (Commute.smul_right ?_ _) _
        rcases eq_or_ne x y with rfl | hne
        · exact Commute.refl _
        · exact LinearMap.ext fun v => L_commute (hp x hx) (hp y hy) (ho x hx y hy hne) v
    exact LinearMap.congr_fun this b
  assoc a b c := by
    obtain ⟨t, d, hp, ho, -, rfl⟩ := S.spec a
    rw [mul_sum ⟨hp, ho⟩, LinearMap.sum_apply, LinearMap.sum_apply, _root_.sum_inner, _root_.inner_sum]
    exact Finset.sum_congr rfl fun x hx => by
      rw [LinearMap.smul_apply, LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right, L_symm (hp x hx)]
  trace e he hne hmin := by
    obtain ⟨t, d, hp, ho, -, e'⟩ := S.spec e
    have ht : S.Excl t := ⟨hp, ho⟩
    have hd : ∀ x ∈ t, d x * d x = d x := fun x hx => by
      have h := congrArg (fun v => ⟪v, x⟫_ℝ) he
      simp only [e', mul_sums ht] at h
      rwa [inner_sum ht _ hx, inner_sum ht _ hx] at h
    obtain ⟨x, hx, hx0⟩ : ∃ x ∈ t, d x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hne (by rw [e']; exact Finset.sum_eq_zero fun x hx => by rw [hcon x hx, zero_smul])
    have hx1 : d x = 1 := mul_left_cancel₀ hx0 (by rw [hd x hx, mul_one])
    have hxe : x = e := by
      refine (hmin x (by rw [mul_left (hp x hx), L_self (hp x hx)]) (by rw [e', mul_sum_mem ht d hx, hx1, one_smul])).resolve_left ?_
      rintro rfl
      have := S.self (hp _ hx)
      rw [inner_zero_left] at this
      exact zero_ne_one this
    rw [← hxe, real_inner_comm, S.one_pure (hp x hx)]

/-- **The cone is the set of the squares.** -/
theorem mem_iff_square (v : W) : v ∈ S.C ↔ ∃ a, v = S.jordan.mul a a := by
  constructor
  · intro hv
    obtain ⟨t, c, hp, ho, -, e⟩ := S.spec v
    have ht : S.Excl t := ⟨hp, ho⟩
    have hc : ∀ x ∈ t, 0 ≤ c x := fun x hx => by
      rw [← inner_sum ht c hx, ← e]; exact S.nonneg hv (S.pure_mem (hp x hx))
    refine ⟨∑ x ∈ t, Real.sqrt (c x) • x, ?_⟩
    change v = S.mul _ _
    rw [mul_sums ht, e]
    exact Finset.sum_congr rfl fun x hx => by rw [Real.mul_self_sqrt (hc x hx)]
  · rintro ⟨a, rfl⟩
    obtain ⟨t, c, hp, ho, -, rfl⟩ := S.spec a
    change S.mul _ _ ∈ S.C
    rw [mul_sums ⟨hp, ho⟩]
    exact sum_mem ⟨hp, ho⟩ (fun x _ => mul_self_nonneg (c x)) ⟨0, S.zero_mem⟩

end ChainLaw.StateCone
