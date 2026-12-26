import Mathlib.Analysis.Quaternion
import Answers.Words.AllProjections
import Answers.Words.Notions

/-!
# The quaternionic world

`ℍⁿ` as a real Hilbert space with the multiplication from the right, and the world whose answers are
the real projections that commute with it.  Mathlib has no Hilbert spaces over `ℍ`.  This file holds
the definitions, and what they need.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section

open scoped InnerProductSpace Quaternion

namespace ChainLaw.Quat

variable {ι : Type*} [Fintype ι]

variable (ι) in
/-- The space `ℍⁿ`, as a real Hilbert space. -/
abbrev V : Type _ := PiLp 2 (fun _ : ι => ℍ)

/-- Multiplication by a quaternion from the right. -/
def rt (q : ℍ) (v : V ι) : V ι := WithLp.toLp 2 fun i => v i * q

/-- The inner product with values in `ℍ`. -/
def hh (u v : V ι) : ℍ := ∑ i, star (u i) * v i

@[simp] theorem rt_apply (q : ℍ) (v : V ι) (i : ι) : rt q v i = v i * q := rfl

theorem rt_add (q : ℍ) (u v : V ι) : rt q (u + v) = rt q u + rt q v := by
  ext1 i; simp [add_mul]

theorem rt_sub (q : ℍ) (u v : V ι) : rt q (u - v) = rt q u - rt q v := by
  ext1 i; simp [sub_mul]

theorem add_rt (p q : ℍ) (v : V ι) : rt (p + q) v = rt p v + rt q v := by
  ext1 i; simp [mul_add]

theorem rt_smul (q : ℍ) (r : ℝ) (v : V ι) : rt q (r • v) = r • rt q v := by
  ext1 i; simp

theorem smul_rt (r : ℝ) (q : ℍ) (v : V ι) : rt (r • q) v = r • rt q v := by
  ext1 i; simp

theorem rt_rt (p q : ℍ) (v : V ι) : rt p (rt q v) = rt (q * p) v := by
  ext1 i; simp [mul_assoc]

@[simp] theorem rt_one (v : V ι) : rt 1 v = v := by ext1 i; simp

@[simp] theorem rt_zero (v : V ι) : rt 0 v = 0 := by ext1 i; simp

theorem hh_add (u v w : V ι) : hh u (v + w) = hh u v + hh u w := by
  simp [hh, mul_add, Finset.sum_add_distrib]

theorem hh_sub (u v w : V ι) : hh u (v - w) = hh u v - hh u w := by
  simp [hh, mul_sub, Finset.sum_sub_distrib]

theorem add_hh (u v w : V ι) : hh (u + v) w = hh u w + hh v w := by
  simp [hh, add_mul, Finset.sum_add_distrib]

theorem hh_smul (u v : V ι) (r : ℝ) : hh u (r • v) = r • hh u v := by
  simp [hh, Finset.smul_sum]

theorem smul_hh (u v : V ι) (r : ℝ) : hh (r • u) v = r • hh u v := by
  simp [hh, Finset.smul_sum]

theorem hh_rt (u v : V ι) (q : ℍ) : hh u (rt q v) = hh u v * q := by
  simp [hh, Finset.sum_mul, mul_assoc]

theorem rt_hh (u v : V ι) (q : ℍ) : hh (rt q u) v = star q * hh u v := by
  simp [hh, Finset.mul_sum, mul_assoc]

theorem hh_star (u v : V ι) : star (hh u v) = hh v u := by
  simp [hh]

theorem re_hh (u v : V ι) : (hh u v).re = ⟪u, v⟫_ℝ := by
  rw [PiLp.inner_apply]
  have h : ∀ s : Finset ι, (∑ i ∈ s, star (u i) * v i).re = ∑ i ∈ s, ⟪u i, v i⟫_ℝ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s hi ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Quaternion.re_add, ih, Quaternion.inner_def]
      congr 1
      simp [Quaternion.re_mul]
  exact h Finset.univ

theorem hh_self (v : V ι) : hh v v = ((‖v‖ ^ 2 : ℝ) : ℍ) := by
  have s : star (hh v v) = hh v v := hh_star v v
  have r : (hh v v).re = ‖v‖ ^ 2 := by rw [re_hh, real_inner_self_eq_norm_sq]
  rw [Quaternion.star_eq_self.1 s, r]

theorem norm_rt (q : ℍ) (v : V ι) : ‖rt q v‖ = ‖v‖ * ‖q‖ := by
  have h : ‖rt q v‖ ^ 2 = (‖v‖ * ‖q‖) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← re_hh, hh_rt, rt_hh, hh_self, mul_pow]
    have : star q * ((‖v‖ ^ 2 : ℝ) : ℍ) * q = ((‖v‖ ^ 2 * ‖q‖ ^ 2 : ℝ) : ℍ) := by
      rw [← Quaternion.coe_commutes, mul_assoc, Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self,
        ← pow_two, ← Quaternion.coe_mul]
    rw [this, Quaternion.re_coe]
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 h

/-! ### The projections -/

/-- The projections that commute with the multiplication from the right. -/
def QProj (ι : Type*) [Fintype ι] : Set (Proj ℝ (V ι)) := {P | ∀ q v, P.1 (rt q v) = rt q (P.1 v)}

theorem QProj_no (e : V ι) (he : ‖e‖ = 1) :
    ∀ Q ∈ QProj ι, (allProj (𝕜 := ℝ) e he).no Q ∈ QProj ι := by
  intro Q hQ q v
  show rt q v - Q.1 (rt q v) = rt q (v - Q.1 v)
  rw [hQ, rt_sub]

variable (e : V ι) (he : ‖e‖ = 1)

/-- **The world of all quaternionic projections.** -/
def world : World (QProj ι) := (allProj (𝕜 := ℝ) e he).restrict (QProj ι) (QProj_no e he)

end ChainLaw.Quat
