import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Geometry.Proofs.States.Jordan

/-!
# Cones with frames

A cone in a Euclidean space, no two vectors of which have a negative inner product, and in which every vector of the space is a
combination of orthonormal vectors of the cone with a fixed sum, is the cone of squares of a Euclidean Jordan algebra.  There
are no states and no tests in this statement; what has to be shown is that the projections of the noes keep the cone.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.ConeFrames

universe v

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- the hypotheses of `Geometry.cones` -/
structure Data (C : Set V) (one : V) : Prop where
  closed : IsClosed C
  zero_mem : (0 : V) ∈ C
  add_mem : ∀ v ∈ C, ∀ w ∈ C, v + w ∈ C
  smul_mem : ∀ r : ℝ, 0 ≤ r → ∀ v ∈ C, r • v ∈ C
  nonneg : ∀ v ∈ C, ∀ w ∈ C, 0 ≤ ⟪v, w⟫_ℝ
  frame : ∀ v, ∃ (t : Finset V) (c : V → ℝ), (∀ x ∈ t, x ∈ C ∧ ⟪x, x⟫_ℝ = 1) ∧
    (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ⟪x, y⟫_ℝ = 0) ∧ ∑ x ∈ t, x = one ∧ v = ∑ x ∈ t, c x • x

variable {C : Set V} {one : V} (D : Data C one)
include D

namespace Data

theorem sum_mem {t : Finset V} {c : V → ℝ} (h : ∀ x ∈ t, 0 ≤ c x ∧ x ∈ C) : ∑ x ∈ t, c x • x ∈ C := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using D.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact D.add_mem _ (D.smul_mem _ (h a (Finset.mem_insert_self a s)).1 _ (h a (Finset.mem_insert_self a s)).2) _
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

omit D in
theorem coef {t : Finset V} {c : V → ℝ} (h1 : ∀ x ∈ t, x ∈ C ∧ ⟪x, x⟫_ℝ = 1) (o : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ⟪x, y⟫_ℝ = 0)
    {y : V} (hy : y ∈ t) : ⟪∑ x ∈ t, c x • x, y⟫_ℝ = c y := by
  rw [sum_inner, Finset.sum_eq_single_of_mem y hy fun x hx ne => ?_]
  · rw [real_inner_smul_left, (h1 y hy).2, mul_one]
  · rw [real_inner_smul_left, o x hx y hy ne, mul_zero]

/-- the unit has the inner product one with the vectors of a frame -/
theorem one_inner {t : Finset V} (h1 : ∀ x ∈ t, x ∈ C ∧ ⟪x, x⟫_ℝ = 1) (o : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ⟪x, y⟫_ℝ = 0)
    (s : ∑ x ∈ t, x = one) {y : V} (hy : y ∈ t) : ⟪one, y⟫_ℝ = 1 := by
  have := coef (c := fun _ => 1) h1 o hy
  simp only [one_smul] at this
  rwa [s] at this

/-- the pure states: the vectors `x` of the cone with `⟪x, x⟫ = ⟪1, x⟫ = 1` -/
def pure (_ : Data C one) : Set V := {x | x ∈ C ∧ ⟪x, x⟫_ℝ = 1 ∧ ⟪one, x⟫_ℝ = 1}

/-- a pure state belongs to every frame of which it is a combination -/
theorem mem_frame {x : V} (hx : x ∈ D.pure) {t : Finset V} {c : V → ℝ} (h1 : ∀ x ∈ t, x ∈ C ∧ ⟪x, x⟫_ℝ = 1)
    (o : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ⟪x, y⟫_ℝ = 0) (s : ∑ x ∈ t, x = one) (e : x = ∑ y ∈ t, c y • y) : x ∈ t := by
  classical
  have val : ∀ y ∈ t, c y = ⟪x, y⟫_ℝ := fun y hy => by conv_rhs => rw [e, coef h1 o hy]
  have pos : ∀ y ∈ t, 0 ≤ c y := fun y hy => by rw [val y hy]; exact D.nonneg _ hx.1 _ (h1 y hy).1
  have sum1 : ∑ y ∈ t, c y = 1 := by
    have h : ⟪x, one⟫_ℝ = 1 := by rw [real_inner_comm]; exact hx.2.2
    rw [← s, inner_sum] at h
    rw [← h]; exact Finset.sum_congr rfl val
  have sum2 : ∑ y ∈ t, c y * c y = 1 := by
    have h := hx.2.1
    nth_rewrite 2 [e] at h
    rw [inner_sum] at h
    rw [← h]
    exact Finset.sum_congr rfl fun y hy => by rw [real_inner_smul_right, ← val y hy]
  have le1 : ∀ y ∈ t, c y ≤ 1 := fun y hy => by rw [← sum1]; exact Finset.single_le_sum pos hy
  -- one coefficient is one
  have zero : ∀ y ∈ t, c y * (1 - c y) = 0 := by
    have h : ∑ y ∈ t, c y * (1 - c y) = 0 := by
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib]; rw [sum1, sum2, sub_self]
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (pos y hy) (sub_nonneg.2 (le1 y hy))).1 h
  obtain ⟨y, hy, hc⟩ : ∃ y ∈ t, c y ≠ 0 := by
    by_contra k
    push Not at k
    rw [Finset.sum_eq_zero k] at sum1
    exact zero_ne_one sum1
  have cy : c y = 1 := by linarith [(mul_eq_zero.1 (zero y hy)).resolve_left hc]
  have rest : ∀ z ∈ t, z ≠ y → c z = 0 := fun z hz ne => by
    have h := Finset.add_sum_erase t c hy
    rw [sum1, cy] at h
    have h' : ∑ z ∈ t.erase y, c z = 0 := by linarith
    exact (Finset.sum_eq_zero_iff_of_nonneg fun z hz => pos z (Finset.mem_of_mem_erase hz)).1 h' z (Finset.mem_erase.2 ⟨ne, hz⟩)
  have : x = y := by
    rw [e, Finset.sum_eq_single_of_mem y hy fun z hz ne => by rw [rest z hz ne, zero_smul], cy, one_smul]
  rwa [this]

/-- the rest of the unit -/
theorem rest_mem {x : V} (hx : x ∈ D.pure) : one - x ∈ C := by
  classical
  obtain ⟨t, c, h1, o, s, e⟩ := D.frame x
  have hxt := D.mem_frame hx h1 o s e
  rw [← s, ← Finset.add_sum_erase t _ hxt, add_sub_cancel_left]
  have := D.sum_mem (t := t.erase x) (c := fun _ => 1) fun y hy => ⟨zero_le_one, (h1 y (Finset.mem_of_mem_erase hy)).1⟩
  simpa using this

/-- the span of the vectors of the cone that `x` excludes -/
def off (_ : Data C one) (x : V) : Submodule ℝ V := Submodule.span ℝ {g | g ∈ C ∧ ⟪x, g⟫_ℝ = 0}

theorem off_orth {x w : V} (hw : w ∈ D.off x) : ⟪x, w⟫_ℝ = 0 := by
  have : D.off x ≤ LinearMap.ker (innerₛₗ ℝ x) := Submodule.span_le.2 fun g hg => LinearMap.mem_ker.2 hg.2
  exact LinearMap.mem_ker.1 (this hw)

theorem rest_off {x : V} (hx : x ∈ D.pure) : one - x ∈ D.off x :=
  Submodule.subset_span ⟨D.rest_mem hx, by rw [inner_sub_right, hx.2.1, real_inner_comm, hx.2.2, sub_self]⟩

/-- `h` lies inside: from `h` one can go a little in every direction of the span -/
def Inside (_ : Data C one) (x h : V) : Prop := h ∈ C ∧ ⟪x, h⟫_ℝ = 0 ∧ ∀ w ∈ Submodule.span ℝ {g | g ∈ C ∧ ⟪x, g⟫_ℝ = 0}, ∃ ε : ℝ, 0 < ε ∧ h + ε • w ∈ C

/-- a vector inside has only positive coefficients at the vectors of a frame that `x` excludes, and these add to `1 - x` -/
theorem inside_frame {x h : V} (hx : x ∈ D.pure) (hh : D.Inside x h) {t : Finset V} {c : V → ℝ} (h1 : ∀ x ∈ t, x ∈ C ∧ ⟪x, x⟫_ℝ = 1)
    (o : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ⟪x, y⟫_ℝ = 0) (s : ∑ x ∈ t, x = one) (e : h = ∑ y ∈ t, c y • y) :
    (∀ g ∈ t, 0 ≤ c g) ∧ (∀ g ∈ t, 0 < c g → ⟪x, g⟫_ℝ = 0) ∧ one - x = ∑ g ∈ t with 0 < c g, g := by
  classical
  have val : ∀ y ∈ t, c y = ⟪h, y⟫_ℝ := fun y hy => by conv_rhs => rw [e, coef h1 o hy]
  have pos : ∀ y ∈ t, 0 ≤ c y := fun y hy => by rw [val y hy]; exact D.nonneg _ hh.1 _ (h1 y hy).1
  have exc : ∀ g ∈ t, 0 < c g → ⟪x, g⟫_ℝ = 0 := by
    have h0 := hh.2.1
    rw [e, inner_sum] at h0
    simp only [real_inner_smul_right] at h0
    intro g hg cg
    have := (Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (pos y hy) (D.nonneg _ hx.1 _ (h1 y hy).1)).1 h0 g hg
    exact (mul_eq_zero.1 this).resolve_left cg.ne'
  have zC := D.rest_mem hx
  -- the inner products of `1 - x` with the frame
  have z1 : ∀ g ∈ t, 0 < c g → ⟪one - x, g⟫_ℝ = 1 := fun g hg cg => by
    rw [inner_sub_left, D.one_inner h1 o s hg, exc g hg cg, sub_zero]
  have z0 : ∀ g ∈ t, ¬ 0 < c g → ⟪one - x, g⟫_ℝ = 0 := fun g hg cg => by
    have c0 : c g = 0 := le_antisymm (not_lt.1 cg) (pos g hg)
    obtain ⟨ε, hε, mem⟩ := hh.2.2 (-(one - x)) (Submodule.neg_mem _ (D.rest_off hx))
    have h2 := D.nonneg _ mem _ (h1 g hg).1
    rw [inner_add_left, ← val g hg, c0, zero_add, real_inner_smul_left, inner_neg_left] at h2
    have h3 := D.nonneg _ zC _ (h1 g hg).1
    nlinarith
  refine ⟨pos, exc, ?_⟩
  set z := one - x with hz
  set z' := ∑ g ∈ t with 0 < c g, g with hz'
  have a : ⟪z, z'⟫_ℝ = ((t.filter fun g => 0 < c g).card : ℝ) := by
    rw [hz', inner_sum, Finset.sum_congr rfl fun g hg => z1 g (Finset.mem_filter.1 hg).1 (Finset.mem_filter.1 hg).2]; simp
  have b : ⟪z', z'⟫_ℝ = ((t.filter fun g => 0 < c g).card : ℝ) := by
    rw [hz', sum_inner, Finset.sum_congr rfl fun g hg => show ⟪g, ∑ y ∈ t with 0 < c y, y⟫_ℝ = 1 from ?_]
    · simp
    · have hg' := Finset.mem_filter.1 hg
      rw [inner_sum, Finset.sum_eq_single_of_mem g hg fun y hy ne => o g hg'.1 y (Finset.mem_filter.1 hy).1 ne.symm]
      exact (h1 g hg'.1).2
  have d : ⟪z, z⟫_ℝ = ((t.filter fun g => 0 < c g).card : ℝ) := by
    have h2 : ⟪z, x⟫_ℝ = 0 := by rw [real_inner_comm]; exact D.off_orth (D.rest_off hx)
    have h3 : ⟪z, z⟫_ℝ = ⟪z, one⟫_ℝ := by
      conv_lhs => rw [hz, inner_sub_right, ← hz, h2, sub_zero]
    rw [h3, ← s, inner_sum, ← Finset.sum_filter_add_sum_filter_not t (fun g => 0 < c g),
      Finset.sum_congr rfl fun g hg => z1 g (Finset.mem_filter.1 hg).1 (Finset.mem_filter.1 hg).2,
      Finset.sum_congr (rfl : (t.filter fun g => ¬ 0 < c g) = _) fun g hg => z0 g (Finset.mem_filter.1 hg).1 (Finset.mem_filter.1 hg).2]
    simp
  have : ⟪z - z', z - z'⟫_ℝ = 0 := by
    rw [inner_sub_left z z' (z - z'), inner_sub_right z z z', inner_sub_right z' z z', real_inner_comm z z', a, b, d]; ring
  exact sub_eq_zero.1 (inner_self_eq_zero.1 this)

/-- some vector lies inside -/
theorem exists_inside [FiniteDimensional ℝ V] (x : V) : ∃ h, D.Inside x h := by
  classical
  obtain ⟨b, hb, sp, li⟩ := exists_linearIndependent ℝ {g | g ∈ C ∧ ⟪x, g⟫_ℝ = 0}
  have fin : b.Finite := li.setFinite
  let B := fin.toFinset
  have hB : ∀ g ∈ B, g ∈ C ∧ ⟪x, g⟫_ℝ = 0 := fun g hg => hb (fin.mem_toFinset.1 hg)
  refine ⟨∑ g ∈ B, g, ?_, ?_, fun w hw => ?_⟩
  · have := D.sum_mem (t := B) (c := fun _ => 1) fun g hg => ⟨zero_le_one, (hB g hg).1⟩
    simpa using this
  · rw [inner_sum]; exact Finset.sum_eq_zero fun g hg => (hB g hg).2
  · rw [← sp, ← fin.coe_toFinset, Submodule.mem_span_finset'] at hw
    obtain ⟨a, rfl⟩ := hw
    -- a bound for the coefficients
    let m := ∑ g : B, |a g| + 1
    have m0 : 0 < m := by have := Finset.sum_nonneg fun (g : B) (_ : g ∈ Finset.univ) => abs_nonneg (a g); linarith
    refine ⟨m⁻¹, inv_pos.2 m0, ?_⟩
    have e : ∑ g ∈ B, g + m⁻¹ • ∑ g : B, a g • (g : V) = ∑ g : B, (1 + m⁻¹ * a g) • (g : V) := by
      rw [Finset.smul_sum, ← Finset.sum_coe_sort B fun g => g, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => by rw [add_smul, one_smul, mul_smul]
    rw [e]
    have key : ∀ g : B, 0 ≤ 1 + m⁻¹ * a g := fun g => by
      have h1 : |a g| ≤ m := by
        have := Finset.single_le_sum (f := fun g : B => |a g|) (fun g _ => abs_nonneg (a g)) (Finset.mem_univ g)
        linarith
      have h2 : m⁻¹ * |a g| ≤ 1 := by rw [inv_mul_le_iff₀ m0]; linarith
      have h3 := mul_le_mul_of_nonneg_left (neg_abs_le (a g)) (inv_pos.2 m0).le
      linarith
    refine Finset.sum_induction _ (· ∈ C) (fun v w hv hw => D.add_mem v hv w hw) D.zero_mem fun g _ => D.smul_mem _ (key g) _ (hB g g.2).1

/-- `1 - x` lies inside -/
theorem rest_inside [FiniteDimensional ℝ V] {x : V} (hx : x ∈ D.pure) : D.Inside x (one - x) := by
  classical
  obtain ⟨h, hh⟩ := D.exists_inside x
  obtain ⟨t, c, h1, o, s, e⟩ := D.frame h
  obtain ⟨pos, exc, sum⟩ := D.inside_frame hx hh h1 o s e
  let m := ∑ g ∈ t, c g + 1
  have m0 : 0 < m := by have := Finset.sum_nonneg pos; linarith
  have le : ∀ g ∈ t, m⁻¹ * c g ≤ 1 := fun g hg => by
    rw [inv_mul_le_iff₀ m0]
    have := Finset.single_le_sum pos hg
    linarith
  -- `1 - x` is more than a multiple of `h`
  have more : one - x - m⁻¹ • h ∈ C := by
    have e2 : h = ∑ g ∈ t with 0 < c g, c g • g := by
      rw [e, ← Finset.sum_filter_add_sum_filter_not t (fun g => 0 < c g)]
      rw [Finset.sum_eq_zero (s := t.filter fun g => ¬ 0 < c g) fun g hg => ?_, add_zero]
      have hg' := Finset.mem_filter.1 hg
      rw [le_antisymm (not_lt.1 hg'.2) (pos g hg'.1), zero_smul]
    have e3 : one - x - m⁻¹ • h = ∑ g ∈ t with 0 < c g, (1 - m⁻¹ * c g) • g := by
      rw [sum]
      conv_lhs => rw [e2]
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun g _ => by rw [sub_smul, one_smul, mul_smul]
    rw [e3]
    exact D.sum_mem fun g hg => ⟨by have := le g (Finset.mem_filter.1 hg).1; linarith, (h1 g (Finset.mem_filter.1 hg).1).1⟩
  refine ⟨D.rest_mem hx, D.off_orth (D.rest_off hx), fun w hw => ?_⟩
  obtain ⟨ε, hε, mem⟩ := hh.2.2 w hw
  refine ⟨m⁻¹ * ε, mul_pos (inv_pos.2 m0) hε, ?_⟩
  have := D.add_mem _ more _ (D.smul_mem m⁻¹ (inv_pos.2 m0).le _ mem)
  rwa [show one - x - m⁻¹ • h + m⁻¹ • (h + ε • w) = one - x + (m⁻¹ * ε) • w by rw [mul_smul]; module] at this

/-- a vector of the span that is not negative on the excluded vectors of the cone lies in the cone -/
theorem mem_of_nonneg [FiniteDimensional ℝ V] {x : V} (hx : x ∈ D.pure) {w : V} (hw : w ∈ D.off x)
    (h : ∀ g ∈ C, ⟪x, g⟫_ℝ = 0 → 0 ≤ ⟪w, g⟫_ℝ) : w ∈ C := by
  classical
  have ins := D.rest_inside hx
  obtain ⟨ε, hε, mem⟩ := ins.2.2 w hw
  -- half way
  have ins' : D.Inside x (one - x + (ε / 2) • w) := by
    refine ⟨?_, by rw [inner_add_right, real_inner_smul_right, ins.2.1, D.off_orth hw, mul_zero, add_zero], fun w' hw' => ?_⟩
    · have := D.add_mem _ (D.smul_mem (1 / 2) (by norm_num) _ ins.1) _ (D.smul_mem (1 / 2) (by norm_num) _ mem)
      rwa [show (1 / 2 : ℝ) • (one - x) + (1 / 2 : ℝ) • (one - x + ε • w) = one - x + (ε / 2) • w by module] at this
    · obtain ⟨ε', hε', mem'⟩ := ins.2.2 w' hw'
      refine ⟨ε' / 2, by positivity, ?_⟩
      have := D.add_mem _ (D.smul_mem (1 / 2) (by norm_num) _ mem') _ (D.smul_mem (1 / 2) (by norm_num) _ mem)
      rwa [show (1 / 2 : ℝ) • (one - x + ε' • w') + (1 / 2 : ℝ) • (one - x + ε • w) = one - x + (ε / 2) • w + (ε' / 2) • w' by module] at this
  obtain ⟨t, c, h1, o, s, e⟩ := D.frame (one - x + (ε / 2) • w)
  obtain ⟨pos, exc, sum⟩ := D.inside_frame hx ins' h1 o s e
  have half : (ε / 2) • w = ∑ g ∈ t with 0 < c g, (c g - 1) • g := by
    have e2 : one - x + (ε / 2) • w = ∑ g ∈ t with 0 < c g, c g • g := by
      rw [e, ← Finset.sum_filter_add_sum_filter_not t (fun g => 0 < c g)]
      rw [Finset.sum_eq_zero (s := t.filter fun g => ¬ 0 < c g) fun g hg => ?_, add_zero]
      have hg' := Finset.mem_filter.1 hg
      rw [le_antisymm (not_lt.1 hg'.2) (pos g hg'.1), zero_smul]
    simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
    rw [← e2, ← sum]; abel
  have coefs : ∀ g ∈ t.filter fun g => 0 < c g, 0 ≤ c g - 1 := fun g hg => by
    have hg' := Finset.mem_filter.1 hg
    have k := h g (h1 g hg'.1).1 (exc g hg'.1 hg'.2)
    have k2 : ⟪(ε / 2) • w, g⟫_ℝ = c g - 1 := by
      rw [half, sum_inner, Finset.sum_eq_single_of_mem g hg fun y hy ne => by
        rw [real_inner_smul_left, o y (Finset.mem_filter.1 hy).1 g hg'.1 ne, mul_zero], real_inner_smul_left, (h1 g hg'.1).2, mul_one]
    rw [← k2, real_inner_smul_left]
    exact mul_nonneg (by positivity) k
  have mem2 : (ε / 2) • w ∈ C := by
    rw [half]; exact D.sum_mem fun g hg => ⟨coefs g hg, (h1 g (Finset.mem_filter.1 hg).1).1⟩
  have := D.smul_mem (ε / 2)⁻¹ (by positivity) _ mem2
  rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at this

/-- **the cone, with the projections of the noes** -/
def stateCone [FiniteDimensional ℝ V] : StateCone V where
  C := C
  one := one
  pure := D.pure
  T x := ((D.off x).starProjection : V →ₗ[ℝ] V)
  closed := D.closed
  zero_mem := D.zero_mem
  add_mem hv hw := D.add_mem _ hv _ hw
  smul_mem hr hv := D.smul_mem _ hr _ hv
  nonneg hv hw := D.nonneg _ hv _ hw
  pure_mem hx := hx.1
  self hx := hx.2.1
  one_pure hx := hx.2.2
  spec v := by
    obtain ⟨t, c, h1, o, s, e⟩ := D.frame v
    exact ⟨t, c, fun x hx => ⟨(h1 x hx).1, (h1 x hx).2, D.one_inner h1 o s hx⟩, o, s, e⟩
  T_mem {x v} hx hv := by
    refine D.mem_of_nonneg hx (Submodule.starProjection_apply_mem _ _) fun g hg h => ?_
    have hg' : g ∈ D.off x := Submodule.subset_span ⟨hg, h⟩
    show 0 ≤ ⟪(D.off x).starProjection v, g⟫_ℝ
    rw [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hg']
    exact D.nonneg _ hv _ hg
  T_symm _ v w := Submodule.inner_starProjection_left_eq_right _ v w
  T_fix {x v} _ hv h := Submodule.starProjection_eq_self_iff.2 (Submodule.subset_span ⟨hv, h⟩)
  T_self {x} _ := (Submodule.starProjection_apply_eq_zero_iff _).2 ((Submodule.mem_orthogonal' _ _).2 fun w hw => D.off_orth hw)
  T_one {x} hx := by
    have h0 : (D.off x).starProjection x = 0 :=
      (Submodule.starProjection_apply_eq_zero_iff _).2 ((Submodule.mem_orthogonal' _ _).2 fun w hw => D.off_orth hw)
    have h1 : (D.off x).starProjection (one - x) = one - x := Submodule.starProjection_eq_self_iff.2 (D.rest_off hx)
    rw [map_sub, h0, sub_zero] at h1
    exact h1

end Data

end ChainLaw.ConeFrames
