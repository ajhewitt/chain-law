import Mathlib.Analysis.Quaternion
import Shared.Words.Lattices

/-!
# Spaces

Hermitian spaces over a division ring with involution, the scalars `ℝ`, `ℂ` and `ℍ`, the Born weight, and
what it says that the points of a set are the rays of a space.  In Mathlib a right vector space is a module
over `Dᵐᵒᵖ`, and `v <• a` is the vector `v a`.  This file holds definitions only.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

/-- **An anisotropic Hermitian form**: `⟨u, w⟩` is additive in `w`, `⟨u, w β⟩ = ⟨u, w⟩ β`,
    `⟨w, u⟩ = ⟨u, w⟩*`, and `⟨v, v⟩ = 0` only for `v = 0`. -/
structure Herm (D V : Type*) [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] where
  form : V → V → D
  add_right : ∀ u v w, form u (v + w) = form u v + form u w
  smul_right : ∀ u v (a : D), form u (v <• a) = form u v * a
  symm : ∀ u v, form v u = star (form u v)
  aniso : ∀ v, form v v = 0 → v = 0

namespace Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
variable (H : Herm D V)

/-- `q(v) = ⟨v, v⟩` -/
def q (v : V) : D := H.form v v

/-- The coefficient of the projection of `v` on the line of `u`, which is `u (co u v)`. -/
def co (u v : V) : D := (H.q u)⁻¹ * H.form u v

/-- `P^⊥`, the vectors orthogonal to `P` -/
def perp (P : Submodule Dᵐᵒᵖ V) : Submodule Dᵐᵒᵖ V where
  carrier := {w | ∀ u ∈ P, H.form u w = 0}
  add_mem' := fun {a b} ha hb u hu => by rw [H.add_right, ha u hu, hb u hu, add_zero]
  zero_mem' := fun u _ => by
    have h := H.add_right u 0 0
    rw [add_zero] at h
    exact left_eq_add.1 h
  smul_mem' := fun c w hw u hu => by
    have h := H.smul_right u w c.unop
    rw [MulOpposite.op_unop] at h
    rw [h, hw u hu, zero_mul]

/-- `u` is the orthogonal projection `v_P` of `v` on `P`. -/
def IsProj (P : Submodule Dᵐᵒᵖ V) (v u : V) : Prop := u ∈ P ∧ v - u ∈ H.perp P

end Herm

/-- The line `⟨v⟩` of a vector `v ≠ 0`, as a point of the lattice of subspaces -/
def line (D : Type*) {V : Type*} [DivisionRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] (v : V) (hv : v ≠ 0) :
    Point (Submodule Dᵐᵒᵖ V) :=
  ⟨Submodule.span Dᵐᵒᵖ {v}, isAtom_iff_le_of_ge.2 ⟨by rwa [Ne, Submodule.span_singleton_eq_bot],
    fun P hP hle => by
      obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff P).1 hP
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hle hw)
      have ha : a ≠ 0 := fun h => hw0 (by rw [h, zero_smul])
      rw [Submodule.span_le, Set.singleton_subset_iff]
      have := P.smul_mem a⁻¹ hw
      rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at this⟩⟩

/-! ### The scalars, and the Born weight read through an embedding -/

open scoped Quaternion

/-- What `ℝ`, `ℂ` and `ℍ` have in common: a normed division algebra over `ℝ` with a conjugation such
    that `z̄ z = |z|²`. -/
class Scalars (K : Type*) [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] : Prop where
  star_mul_self' : ∀ z : K, star z * z = algebraMap ℝ K (‖z‖ ^ 2)

instance : Scalars ℝ := ⟨fun z => by
  show z * z = ‖z‖ ^ 2; rw [Real.norm_eq_abs, sq_abs, pow_two]⟩

instance : Scalars ℂ := ⟨fun z => by
  show (starRingEnd ℂ) z * z = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]; rfl⟩

instance : Scalars ℍ := ⟨fun z => by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← pow_two]; rfl⟩

namespace Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
variable (H : Herm D V)
variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K]

/-- (i) `φ(q(w)⁻¹ q(v))` is a positive real number, for all `v, w ≠ 0`. -/
def Positive (φ : D →+* K) : Prop :=
  ∀ v w, v ≠ 0 → w ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ ((H.q w)⁻¹ * H.q v) = algebraMap ℝ K r

/-- (iii) `p(⟨v⟩, P) = φ(q(v)⁻¹ q(v_P))` -/
def Born (φ : D →+* K) (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ) : Prop :=
  ∀ (v : V) (hv : v ≠ 0) (P : Submodule Dᵐᵒᵖ V) (u : V), H.IsProj P v u →
    algebraMap ℝ K (p (line D v hv) P) = φ ((H.q v)⁻¹ * H.q u)

/-- **What `Geometry.spaces` says of `φ`**: it is an injective ring homomorphism of the scalars with dense
    image, with (i), (ii) `φ(q(v)⁻¹ a* q(v))` is the conjugate of `φ(a)`, and (iii). -/
structure Fits [StarRing K] (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ) (φ : D →+* K) :
    Prop where
  inj : Function.Injective φ
  dense : DenseRange φ
  pos : H.Positive φ
  star : ∀ v (a : D), v ≠ 0 → φ ((H.q v)⁻¹ * star a * H.q v) = star (φ a)
  born : H.Born φ p

end Herm

/-! ### Inner products, lengths and completeness -/

namespace Herm

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [AddCommGroup V] [Module Kᵐᵒᵖ V]

/-- **An inner product**: `⟨v, v⟩` is a positive real number for `v ≠ 0`. -/
def Inner (H : Herm K V) : Prop := ∀ v, v ≠ 0 → ∃ r : ℝ, 0 < r ∧ H.q v = algebraMap ℝ K r

/-- the Born weight of two vectors -/
noncomputable def wt (H : Herm K V) (u v : V) : ℝ := ‖H.form u v‖ ^ 2 / (‖H.q u‖ * ‖H.q v‖)

variable (H : Herm K V)

/-- the length of a vector -/
noncomputable def len (v : V) : ℝ := √‖H.q v‖

/-- **Complete**: every Cauchy sequence has a limit. -/
def Complete : Prop := ∀ s : ℕ → V, (∀ ε > 0, ∃ N, ∀ m n, N ≤ m → N ≤ n → H.len (s m - s n) < ε) →
  ∃ v, ∀ ε > 0, ∃ N, ∀ n, N ≤ n → H.len (s n - v) < ε

end Herm

/-- **The points of `X` are the rays of `H₀`.**  `V` is a complete space with an inner product with values in
    `K`, `C` is a division ring that is dense in `K` and closed under conjugation, and `H₀` is a dense
    `C`-subspace of `V` with inner products in `C`.  The map `φ` takes a vector on the ray of every point: the
    rays of `H₀` are the points, and the relation `perp` is orthogonality. -/
structure IsSpaceOf {X K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [AddCommGroup V]
    [Module Kᵐᵒᵖ V] (perp : X → X → Prop) (H : Herm K V) (C : Subfield K) (H₀ : AddSubgroup V) (φ : X → V) :
    Prop where
  inner : H.Inner
  complete : H.Complete
  star_mem : ∀ c ∈ C, star c ∈ C
  dense_C : ∀ (z : K), ∀ ε > 0, ∃ c ∈ C, ‖z - c‖ < ε
  smul_mem : ∀ h ∈ H₀, ∀ c ∈ C, h <• c ∈ H₀
  form_mem : ∀ u ∈ H₀, ∀ v ∈ H₀, H.form u v ∈ C
  dense : ∀ v, ∀ ε > 0, ∃ h ∈ H₀, H.len (v - h) < ε
  mem : ∀ x, φ x ∈ H₀ ∧ φ x ≠ 0
  ray : ∀ h ∈ H₀, h ≠ 0 → ∃ x, ∃ c ∈ C, h = φ x <• c
  inj : ∀ x y (c : K), φ x = φ y <• c → x = y
  perp : ∀ x y, perp x y ↔ H.form (φ x) (φ y) = 0

end ChainLaw
