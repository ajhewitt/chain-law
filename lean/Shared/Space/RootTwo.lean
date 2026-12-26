import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Normed.Algebra.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# The field `ℚ(√2)`

The field `ℚ(√2)`, with the identity as involution, and its two embeddings in `ℝ`.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

/-- **The field `ℚ(√2)`** -/
def Q2 : Type := QuadraticAlgebra ℚ 2 0

namespace Q2

theorem no_root (r : ℚ) : r ^ 2 ≠ 2 := by
  intro h
  have h1 : ((r : ℝ)) ^ 2 = 2 := by exact_mod_cast h
  have h2 : √2 = |(r : ℝ)| := by rw [← h1, Real.sqrt_sq_eq_abs]
  exact irrational_sqrt_two ⟨|r|, by rw [h2]; push_cast; rfl⟩

instance : Fact (∀ r : ℚ, r ^ 2 ≠ 2 + 0 * r) := ⟨fun r => by rw [zero_mul, add_zero]; exact no_root r⟩
instance : Field Q2 := inferInstanceAs (Field (QuadraticAlgebra ℚ 2 0))
/-- the involution is the identity -/
instance : StarRing Q2 := starRingOfComm
instance : TrivialStar Q2 := ⟨fun _ => rfl⟩

/-- `a + b √2` -/
def mk (a b : ℚ) : Q2 := (⟨a, b⟩ : QuadraticAlgebra ℚ 2 0)

/-- `√2` -/
def w : Q2 := mk 0 1

theorem ext_iff {a b c d : ℚ} : mk a b = mk c d ↔ a = c ∧ b = d := QuadraticAlgebra.ext_iff

theorem exists_mk (z : Q2) : ∃ a b, z = mk a b := ⟨z.re, z.im, rfl⟩

theorem mk_add (a b c d : ℚ) : mk a b + mk c d = mk (a + c) (b + d) := rfl
theorem mk_mul (a b c d : ℚ) : mk a b * mk c d = mk (a * c + 2 * b * d) (a * d + b * c) := by
  refine QuadraticAlgebra.ext ?_ ?_
  · show a * c + 2 * b * d = _; rfl
  · show a * d + b * c + 0 * b * d = a * d + b * c; ring
theorem mk_neg (a b : ℚ) : -mk a b = mk (-a) (-b) := rfl
theorem mk_one : mk 1 0 = 1 := rfl
theorem mk_zero : mk 0 0 = 0 := rfl
theorem w_sq : w * w = mk 2 0 := by unfold w; rw [mk_mul, ext_iff]; norm_num

/-- the embedding that sends `√2` to a root `s` of `2` -/
def emb (s : {s : ℝ // s * s = 2}) : Q2 →+* ℝ :=
  (QuadraticAlgebra.lift (R := ℚ) (a := 2) (b := 0) (A := ℝ) ⟨s.1, by rw [s.2, zero_smul, add_zero]; simp [Algebra.smul_def]⟩).toRingHom

theorem emb_mk (s : {s : ℝ // s * s = 2}) (a b : ℚ) : emb s (mk a b) = a + b * s.1 := by
  show (a : ℚ) • (1 : ℝ) + (b : ℚ) • s.1 = _
  simp [Algebra.smul_def]

/-- the embedding with `√2 > 0` -/
def sp : Q2 →+* ℝ := emb ⟨√2, Real.mul_self_sqrt (by norm_num)⟩
/-- the embedding with `√2 < 0` -/
def sm : Q2 →+* ℝ := emb ⟨-√2, by rw [neg_mul_neg, Real.mul_self_sqrt (by norm_num)]⟩

theorem sp_mk (a b : ℚ) : sp (mk a b) = a + b * √2 := emb_mk _ _ _
theorem sm_mk (a b : ℚ) : sm (mk a b) = a - b * √2 := by rw [sm, emb_mk]; ring

theorem root_lt : 1.41 < √2 ∧ √2 < 1.42 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem dense_of (f : Q2 →+* ℝ) : DenseRange f := by
  refine Dense.mono ?_ (Rat.denseRange_cast (𝕜 := ℝ))
  rintro _ ⟨q, rfl⟩
  exact ⟨(q : Q2), map_ratCast f q⟩

theorem nat_cast (f : Q2 →+* ℝ) (n : ℕ) : f (n : Q2) = n := map_natCast f n

/-- **The two embeddings are the only homomorphisms into a real division algebra.** -/
theorem hom_eq {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] (f : Q2 →+* K) :
    (∀ z, f z = algebraMap ℝ K (sp z)) ∨ ∀ z, f z = algebraMap ℝ K (sm z) := by
  have rat : ∀ a : ℚ, f (mk a 0) = algebraMap ℝ K a := by
    intro a
    have h1 : mk a 0 = (a : Q2) := rfl
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℝ K).injective
    rw [h1, map_ratCast, map_ratCast]
  have h2 : f w * f w = algebraMap ℝ K √2 * algebraMap ℝ K √2 := by
    rw [← map_mul, w_sq, rat, ← map_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3 : (f w - algebraMap ℝ K √2) * (f w + algebraMap ℝ K √2) = 0 := by
    rw [sub_mul, mul_add, mul_add, h2, Algebra.commutes √2 (f w)]; abel
  have spl : ∀ a b, mk a b = mk a 0 + mk b 0 * w := by
    intro a b; unfold w; rw [mk_mul, mk_add, ext_iff]; constructor <;> ring
  rcases mul_eq_zero.1 h3 with h | h
  · left
    intro z
    obtain ⟨a, b, rfl⟩ := exists_mk z
    rw [sp_mk, spl, map_add, map_mul, rat, rat, sub_eq_zero.1 h, ← map_mul, ← map_add]
  · right
    intro z
    obtain ⟨a, b, rfl⟩ := exists_mk z
    have : f w = algebraMap ℝ K (-√2) := by rw [map_neg]; exact eq_neg_of_add_eq_zero_left h
    rw [sm_mk, spl, map_add, map_mul, rat, rat, this, ← map_mul, ← map_add]; congr 1; ring

end Q2

end ChainLaw
