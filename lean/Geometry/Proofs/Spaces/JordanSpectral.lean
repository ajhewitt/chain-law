import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import Geometry.Words.Jordan

/-!
# The functional calculus in a Euclidean Jordan algebra

The multiplication operators of the powers of `a` commute, so the powers of `a` multiply as they should.  With
the spectral theorem for the symmetric operator `v ↦ a ∘ v` this gives, for every function on its eigenvalues,
an element of the algebra, and products go to products.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Polynomial

namespace ChainLaw

namespace EuclideanJordan

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (J : EuclideanJordan V)

theorem mul_one (a : V) : J.mul a J.one = a := by rw [J.comm, J.one_mul]

/-! ### The linearized identity -/

theorem lin1 (a c b : V) : J.mul c (J.mul (J.mul a a) b) - J.mul (J.mul a a) (J.mul c b) + (2 : ℝ) • (J.mul a (J.mul (J.mul a c) b) - J.mul (J.mul a c) (J.mul a b)) = 0 := by
  have h1 := J.jordan (a + c) b
  have h2 := J.jordan (a - c) b
  have h3 := J.jordan c b
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, J.comm c a] at h1 h2
  linear_combination (norm := module) (1 / 2 : ℝ) • h1 - (1 / 2 : ℝ) • h2 - h3

theorem lin2 (a c d b : V) : J.mul c (J.mul (J.mul a d) b) - J.mul (J.mul a d) (J.mul c b) + (J.mul a (J.mul (J.mul d c) b) - J.mul (J.mul d c) (J.mul a b)) +
    (J.mul d (J.mul (J.mul a c) b) - J.mul (J.mul a c) (J.mul d b)) = 0 := by
  have h1 := J.lin1 (a + d) c b
  have h2 := J.lin1 a c b
  have h3 := J.lin1 d c b
  simp only [map_add, LinearMap.add_apply, J.comm d a] at h1
  linear_combination (norm := module) (1 / 2 : ℝ) • h1 - (1 / 2 : ℝ) • h2 - (1 / 2 : ℝ) • h3

/-- the multiplication by `(a ∘ d) ∘ b` -/
theorem op (a d b v : V) : J.mul (J.mul (J.mul a d) b) v = J.mul (J.mul a d) (J.mul b v) - J.mul a (J.mul b (J.mul d v)) + J.mul (J.mul a b) (J.mul d v) - J.mul d (J.mul b (J.mul a v)) +
    J.mul (J.mul d b) (J.mul a v) := by
  have h := J.lin2 a v d b
  rw [J.comm v (J.mul (J.mul a d) b), J.comm v b, J.comm (J.mul d v) b, J.comm (J.mul a v) b, J.comm (J.mul d v) (J.mul a b), J.comm (J.mul a v) (J.mul d b)] at h
  linear_combination (norm := module) h

/-! ### Powers -/

/-- the multiplication by `x` commutes with those by `a` and `a²` -/
def Com (x a : V) : Prop := (∀ v, J.mul x (J.mul a v) = J.mul a (J.mul x v)) ∧ ∀ v, J.mul x (J.mul (J.mul a a) v) = J.mul (J.mul a a) (J.mul x v)

variable {J}

theorem Com.step {x a : V} (h : J.Com x a) (h' : J.Com (J.mul a x) a) : J.Com (J.mul (J.mul a a) x) a := by
  constructor
  · intro v
    simp only [J.op a a x, map_add, map_sub, h.1, h'.1, ← J.jordan a]
  · intro v
    simp only [J.op a a x, map_add, map_sub, h.2, h'.2, J.jordan a]

theorem Com.add {x y a : V} (h : J.Com x a) (h' : J.Com y a) : J.Com (x + y) a :=
  ⟨fun v => by simp only [map_add, LinearMap.add_apply, h.1, h'.1], fun v => by simp only [map_add, LinearMap.add_apply, h.2, h'.2]⟩

theorem Com.smul {x a : V} (r : ℝ) (h : J.Com x a) : J.Com (r • x) a :=
  ⟨fun v => by simp only [map_smul, LinearMap.smul_apply, h.1], fun v => by simp only [map_smul, LinearMap.smul_apply, h.2]⟩

variable (J)

/-- the powers -/
def pw (a : V) (n : ℕ) : V := ((J.mul a : Module.End ℝ V) ^ n) J.one

theorem pw_succ (a : V) (n : ℕ) : J.pw a (n + 1) = J.mul a (J.pw a n) := by
  unfold pw; rw [pow_succ']; rfl

theorem sq_pw (a : V) (n : ℕ) : J.mul (J.mul a a) (J.pw a n) = J.pw a (n + 2) := by
  induction n with
  | zero => rw [J.pw_succ, J.pw_succ]; show J.mul (J.mul a a) J.one = J.mul a (J.mul a J.one); rw [J.mul_one, J.mul_one]
  | succ n ih => rw [J.pw_succ, ← J.jordan, ih, J.pw_succ a (n + 2)]

theorem com_pw (a : V) (n : ℕ) : J.Com (J.pw a n) a := by
  have key : J.Com (J.pw a n) a ∧ J.Com (J.pw a (n + 1)) a := by
    induction n with
    | zero =>
      have e : J.pw a 0 = J.one := rfl
      refine ⟨by rw [e]; exact ⟨fun v => by rw [J.one_mul, J.one_mul], fun v => by rw [J.one_mul, J.one_mul]⟩, ?_⟩
      rw [J.pw_succ, e, J.mul_one]
      exact ⟨fun v => rfl, fun v => J.jordan a v⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have := Com.step ih.1 (by rw [← J.pw_succ]; exact ih.2)
      rwa [J.sq_pw] at this
  exact key.1

/-- **a polynomial in `a`** -/
def poly (a : V) (p : ℝ[X]) : V := Polynomial.aeval (J.mul a : Module.End ℝ V) p J.one

theorem com_poly (a : V) (p : ℝ[X]) : J.Com (J.poly a p) a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => unfold poly at *; rw [map_add]; exact hp.add hq
  | monomial n c =>
    have : J.poly a (Polynomial.monomial n c) = c • J.pw a n := by
      unfold poly pw; rw [Polynomial.aeval_monomial]; rfl
    rw [this]; exact (J.com_pw a n).smul c

variable {J}

/-- an operator that commutes with the multiplication by `a` commutes with its polynomials -/
theorem comm_aeval {T : V →ₗ[ℝ] V} {a : V} (h : ∀ v, T (J.mul a v) = J.mul a (T v)) (p : ℝ[X]) (v : V) :
    T (Polynomial.aeval (J.mul a : Module.End ℝ V) p v) = Polynomial.aeval (J.mul a : Module.End ℝ V) p (T v) := by
  induction p using Polynomial.induction_on' generalizing v with
  | add p q hp hq => rw [map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | monomial n c =>
    have key : ∀ (n : ℕ) (v : V), T (((J.mul a : Module.End ℝ V) ^ n) v) = ((J.mul a : Module.End ℝ V) ^ n) (T v) := by
      intro n
      induction n with
      | zero => intro v; rfl
      | succ n ih => intro v; rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
    rw [Polynomial.aeval_monomial]
    show T (c • ((J.mul a : Module.End ℝ V) ^ n) v) = c • ((J.mul a : Module.End ℝ V) ^ n) (T v)
    rw [map_smul, key]

variable (J)

/-- **products of polynomials in `a`** -/
theorem poly_mul (a : V) (p q : ℝ[X]) : J.mul (J.poly a p) (J.poly a q) = J.poly a (p * q) := by
  have := comm_aeval (T := J.mul (J.poly a p)) (J.com_poly a p).1 q J.one
  unfold poly at *
  rw [this, J.mul_one, mul_comm, map_mul]; rfl

theorem poly_X (a : V) : J.poly a Polynomial.X = a := by unfold poly; rw [Polynomial.aeval_X, J.mul_one]
theorem poly_one (a : V) : J.poly a 1 = J.one := by unfold poly; rw [map_one]; rfl

/-! ### The functional calculus -/

theorem symmetric (a : V) : (J.mul a).IsSymmetric := fun x y => J.assoc a x y

variable [FiniteDimensional ℝ V]

/-- **The functional calculus**: to every function on a finite set of real numbers belongs a polynomial in `a`;
    sums and products go to sums and products, `1` to `1`, and the identity to `a`. -/
theorem calculus (a : V) : ∃ (S : Finset ℝ) (F : (ℝ → ℝ) →ₗ[ℝ] V), (∀ r s, J.mul (F r) (F s) = F (r * s)) ∧ F 1 = J.one ∧ F id = a ∧ (∀ r s : ℝ → ℝ, (∀ μ ∈ S, r μ = s μ) → F r = F s) ∧
    ∀ r, ∃ p, F r = J.poly a p := by
  have hT := J.symmetric a
  have hn : Module.finrank ℝ V = Module.finrank ℝ V := rfl
  let S : Finset ℝ := Finset.univ.image (hT.eigenvalues hn)
  have ext : ∀ p q : ℝ[X], (∀ μ ∈ S, p.eval μ = q.eval μ) → J.poly a p = J.poly a q := by
    intro p q h
    have : Polynomial.aeval (J.mul a : Module.End ℝ V) p = Polynomial.aeval (J.mul a : Module.End ℝ V) q := by
      refine (hT.eigenvectorBasis hn).toBasis.ext fun i => ?_
      have ev := hT.hasEigenvector_eigenvectorBasis hn i
      rw [OrthonormalBasis.coe_toBasis, Module.End.aeval_apply_of_hasEigenvector ev, Module.End.aeval_apply_of_hasEigenvector ev]
      congr 1
      exact h _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    unfold poly; rw [this]
  let F : (ℝ → ℝ) →ₗ[ℝ] V := (LinearMap.applyₗ J.one) ∘ₗ (Polynomial.aeval (J.mul a : Module.End ℝ V)).toLinearMap ∘ₗ Lagrange.interpolate S id
  have F' : ∀ r, F r = J.poly a (Lagrange.interpolate S id r) := fun r => rfl
  have ev : ∀ (r : ℝ → ℝ), ∀ μ ∈ S, (Lagrange.interpolate S id r).eval μ = r μ := fun r μ hμ => Lagrange.eval_interpolate_at_node r Function.injective_id.injOn hμ
  refine ⟨S, F, fun r s => ?_, ?_, ?_, fun r s h => ?_, fun r => ⟨_, F' r⟩⟩
  · rw [F', F', F', J.poly_mul]
    exact ext _ _ fun μ hμ => by rw [Polynomial.eval_mul, ev _ μ hμ, ev _ μ hμ, ev _ μ hμ]; rfl
  · rw [F', ← J.poly_one a]
    exact ext _ _ fun μ hμ => by rw [ev _ μ hμ, Polynomial.eval_one]; rfl
  · rw [F']; conv_rhs => rw [← J.poly_X a]
    exact ext _ _ fun μ hμ => by rw [ev _ μ hμ, Polynomial.eval_X]; rfl
  · rw [F', F']
    exact ext _ _ fun μ hμ => by rw [ev _ μ hμ, ev _ μ hμ, h μ hμ]

end EuclideanJordan

end ChainLaw
