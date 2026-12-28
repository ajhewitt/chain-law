import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The cone over the states, in a space with an inner product

Tests with symmetric probabilities make the space of the states Euclidean (`Frames.lean`).  A `StateCone` is what is kept of them
then: a closed cone, no two vectors of which have a negative inner product; the pure states, which are unit vectors in the cone;
a frame of pure states for every vector; and for every pure state `x` a symmetric map `T x` that keeps the cone, which is what
the no to `x` does.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw

/-- The cone over the states in a space with an inner product.  `T x` is what the no to `x` does. -/
structure StateCone (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] where
  C : Set W
  one : W
  pure : Set W
  T : W → W →ₗ[ℝ] W
  closed : IsClosed C
  zero_mem : (0 : W) ∈ C
  add_mem : ∀ {v w}, v ∈ C → w ∈ C → v + w ∈ C
  smul_mem : ∀ {r : ℝ} {v}, 0 ≤ r → v ∈ C → r • v ∈ C
  nonneg : ∀ {v w}, v ∈ C → w ∈ C → 0 ≤ ⟪v, w⟫_ℝ
  pure_mem : ∀ {x}, x ∈ pure → x ∈ C
  self : ∀ {x}, x ∈ pure → ⟪x, x⟫_ℝ = 1
  one_pure : ∀ {x}, x ∈ pure → ⟪one, x⟫_ℝ = 1
  spec : ∀ v, ∃ (t : Finset W) (c : W → ℝ), (∀ x ∈ t, x ∈ pure) ∧
    (∀ x ∈ t, ∀ y ∈ t, x ≠ y → ⟪x, y⟫_ℝ = 0) ∧ ∑ x ∈ t, x = one ∧ v = ∑ x ∈ t, c x • x
  T_mem : ∀ {x v}, x ∈ pure → v ∈ C → T x v ∈ C
  T_symm : ∀ {x}, x ∈ pure → ∀ v w, ⟪T x v, w⟫_ℝ = ⟪v, T x w⟫_ℝ
  T_fix : ∀ {x v}, x ∈ pure → v ∈ C → ⟪x, v⟫_ℝ = 0 → T x v = v
  T_self : ∀ {x}, x ∈ pure → T x x = 0
  T_one : ∀ {x}, x ∈ pure → T x one = one - x

namespace StateCone

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (S : StateCone W)

/-- a set of states that exclude one another -/
def Excl (t : Finset W) : Prop :=
  (∀ x ∈ t, x ∈ S.pure) ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ⟪x, y⟫_ℝ = 0

variable {S}

theorem Excl.sub {t s : Finset W} (ht : S.Excl t) (h : s ⊆ t) : S.Excl s :=
  ⟨fun x hx => ht.1 x (h hx), fun x hx y hy => ht.2 x (h hx) y (h hy)⟩

theorem inner_sum {t : Finset W} (ht : S.Excl t) (c : W → ℝ) {y : W} (hy : y ∈ t) :
    ⟪∑ x ∈ t, c x • x, y⟫_ℝ = c y := by
  rw [_root_.sum_inner, Finset.sum_eq_single y]
  · rw [real_inner_smul_left, S.self (ht.1 y hy), mul_one]
  · intro x hx hne
    rw [real_inner_smul_left, ht.2 x hx y hy hne, mul_zero]
  · exact fun h => absurd hy h

theorem inner_sums {t : Finset W} (ht : S.Excl t) (c d : W → ℝ) :
    ⟪∑ x ∈ t, c x • x, ∑ x ∈ t, d x • x⟫_ℝ = ∑ x ∈ t, c x * d x := by
  rw [_root_.inner_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [real_inner_smul_right, inner_sum ht c hy, mul_comm]

theorem sum_mem {t : Finset W} (ht : S.Excl t) {c : W → ℝ} (hc : ∀ x ∈ t, 0 ≤ c x) (hne : S.C.Nonempty) :
    ∑ x ∈ t, c x • x ∈ S.C := by
  classical
  have h0 : (0 : W) ∈ S.C := by
    obtain ⟨v, hv⟩ := hne
    simpa using S.smul_mem le_rfl hv
  induction t using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact S.add_mem (S.smul_mem (hc a (Finset.mem_insert_self a s)) (S.pure_mem (ht.1 a (Finset.mem_insert_self a s))))
      (ih (ht.sub (Finset.subset_insert a s)) fun x hx => hc x (Finset.mem_insert_of_mem hx))

/-- a linear map is known from its values at the pure states -/
theorem ext_pure {M : Type*} [AddCommGroup M] [Module ℝ M] {f g : W →ₗ[ℝ] M} (h : ∀ x ∈ S.pure, f x = g x) : f = g := by
  ext v
  obtain ⟨t, c, hp, -, -, rfl⟩ := S.spec v
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [map_smul, map_smul, h x (hp x hx)]

theorem T_orth {x : W} (hx : x ∈ S.pure) (v : W) : ⟪x, S.T x v⟫_ℝ = 0 := by
  rw [← S.T_symm hx, S.T_self hx, inner_zero_left]

theorem T_idem {x : W} (hx : x ∈ S.pure) (v : W) : S.T x (S.T x v) = S.T x v := by
  have : S.T x ∘ₗ S.T x = S.T x := ext_pure (S := S) fun y hy =>
    S.T_fix hx (S.T_mem hx (S.pure_mem hy)) (T_orth hx y)
  exact LinearMap.congr_fun this v

theorem T_pure {x y : W} (hx : x ∈ S.pure) (hy : y ∈ S.pure) (h : ⟪x, y⟫_ℝ = 0) : S.T x y = y :=
  S.T_fix hx (S.pure_mem hy) h

/-- the square length of what the no leaves -/
theorem T_sq {x : W} (hx : x ∈ S.pure) (v : W) : ⟪S.T x v, S.T x v⟫_ℝ = ⟪v, S.T x v⟫_ℝ := by
  rw [S.T_symm hx, T_idem hx]

theorem one_T {x : W} (hx : x ∈ S.pure) (v : W) : ⟪S.one, S.T x v⟫_ℝ = ⟪S.one, v⟫_ℝ - ⟪x, v⟫_ℝ := by
  rw [← S.T_symm hx, S.T_one hx, inner_sub_left]

theorem comm {x y : W} (hx : x ∈ S.pure) (hy : y ∈ S.pure) (h : ⟪x, y⟫_ℝ = 0) (v : W) :
    S.T x (S.T y v) = S.T y (S.T x v) := by
  have hyx : S.T y x = x := T_pure hy hx (by rw [real_inner_comm, h])
  have h1 : ∀ w, S.T x (S.T y (S.T x w)) = S.T y (S.T x w) := fun w => by
    have : S.T x ∘ₗ S.T y ∘ₗ S.T x = S.T y ∘ₗ S.T x := ext_pure (S := S) fun z hz =>
      S.T_fix hx (S.T_mem hy (S.T_mem hx (S.pure_mem hz))) (by
        change ⟪x, S.T y (S.T x z)⟫_ℝ = 0
        rw [← S.T_symm hy, hyx, T_orth hx])
    exact LinearMap.congr_fun this w
  refine ext_inner_right ℝ fun w => ?_
  rw [← h1 v, S.T_symm hx, S.T_symm hy, ← h1 w, ← S.T_symm hx, ← S.T_symm hy, ← S.T_symm hx]

/-- on the cone the length is at most the weight -/
theorem norm_le {v : W} (hv : v ∈ S.C) : ‖v‖ ≤ ⟪S.one, v⟫_ℝ := by
  obtain ⟨t, c, hp, ho, h1, e⟩ := S.spec v
  have ht : S.Excl t := ⟨hp, ho⟩
  have hc : ∀ x ∈ t, 0 ≤ c x := fun x hx => by
    rw [← inner_sum ht c hx, ← e]; exact S.nonneg hv (S.pure_mem (hp x hx))
  have hs : ⟪S.one, v⟫_ℝ = ∑ x ∈ t, c x := by
    rw [← h1, _root_.sum_inner]
    exact Finset.sum_congr rfl fun x hx => by rw [real_inner_comm, e, inner_sum ht c hx]
  have h2 : ‖v‖ ^ 2 ≤ (∑ x ∈ t, c x) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, e, inner_sums ht, sq, Finset.sum_mul]
    exact Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (Finset.single_le_sum hc hx) (hc x hx)
  rw [hs]
  exact le_of_not_gt fun h => by nlinarith [norm_nonneg v, Finset.sum_nonneg hc]

theorem one_nonneg {v : W} (hv : v ∈ S.C) : 0 ≤ ⟪S.one, v⟫_ℝ := (norm_nonneg v).trans (norm_le hv)

/-- what a state gives to `x` it cannot give to anything that `x` excludes -/
theorem mono {x g s : W} (hx : x ∈ S.pure) (hg : g ∈ S.C) (h : ⟪x, g⟫_ℝ = 0) (hs : s ∈ S.C) :
    ⟪g, s⟫_ℝ ≤ ‖g‖ * (⟪S.one, s⟫_ℝ - ⟪x, s⟫_ℝ) := by
  rw [← S.T_fix hx hg h, S.T_symm hx, S.T_fix hx hg h, ← one_T hx]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (norm_le (S.T_mem hx hs)) (norm_nonneg _))

/-- a vector of the cone with length and weight one is a pure state, and it belongs to a frame -/
theorem mem_frame {v : W} (hv : v ∈ S.C) (h1 : ⟪v, v⟫_ℝ = 1) (h2 : ⟪S.one, v⟫_ℝ = 1) :
    ∃ t : Finset W, S.Excl t ∧ ∑ x ∈ t, x = S.one ∧ v ∈ t := by
  obtain ⟨t, c, hp, ho, h3, e⟩ := S.spec v
  have ht : S.Excl t := ⟨hp, ho⟩
  have hc : ∀ x ∈ t, 0 ≤ c x := fun x hx => by
    rw [← inner_sum ht c hx, ← e]; exact S.nonneg hv (S.pure_mem (hp x hx))
  have hs : ∑ x ∈ t, c x = 1 := by
    rw [← h2, ← h3, _root_.sum_inner]
    exact Finset.sum_congr rfl fun x hx => by rw [real_inner_comm, e, inner_sum ht c hx]
  have hq : ∑ x ∈ t, c x * c x = 1 := by rw [← inner_sums ht, ← e, h1]
  have hle : ∀ x ∈ t, c x ≤ 1 := fun x hx => hs ▸ Finset.single_le_sum hc hx
  have hz : ∀ x ∈ t, c x * (1 - c x) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg fun x hx => mul_nonneg (hc x hx) (sub_nonneg.2 (hle x hx))).1 ?_
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hs, hq, sub_self]
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ t, c x ≠ 0 := by
    by_contra hcon
    push Not at hcon
    rw [Finset.sum_eq_zero hcon] at hs
    exact zero_ne_one hs
  have hx1 : c x = 1 := by
    rcases mul_eq_zero.1 (hz x hx) with h | h
    · exact absurd h hx0
    · linarith
  have hvx : ⟪v, x⟫_ℝ = 1 := by rw [e, inner_sum ht c hx, hx1]
  have : v = x := by
    have h0 : ⟪v - x, v - x⟫_ℝ = 0 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, h1, hvx, real_inner_comm, hvx, S.self (hp x hx)]; ring
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)
  exact ⟨t, ht, h3, this ▸ hx⟩

theorem frame_of {x : W} (hx : x ∈ S.pure) : ∃ t : Finset W, S.Excl t ∧ ∑ y ∈ t, y = S.one ∧ x ∈ t :=
  mem_frame (S.pure_mem hx) (S.self hx) (S.one_pure hx)

/-- the vector `v` as `a s + r - w`, where `a` is the greatest value of `v` at the states -/
theorem top {x : W} (hx : x ∈ S.pure) (v : W) : ∃ s ∈ S.pure, ∃ a : ℝ, ∃ r ∈ S.C, ∃ w ∈ S.C,
    v = a • s + r - w ∧ ⟪s, r⟫_ℝ = 0 ∧ ⟪s, w⟫_ℝ = 0 ∧ ⟪r, w⟫_ℝ = 0 ∧ ∀ y ∈ S.C, ⟪v, y⟫_ℝ ≤ a * ⟪S.one, y⟫_ℝ := by
  classical
  obtain ⟨t, c, hp, ho, h1, e⟩ := S.spec v
  have ht : S.Excl t := ⟨hp, ho⟩
  have hne : t.Nonempty := by
    rcases t.eq_empty_or_nonempty with h | h
    · have := S.one_pure hx
      rw [← h1, h, Finset.sum_empty, inner_zero_left] at this
      exact absurd this zero_ne_one
    · exact h
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image t c hne
  have hu := ht.sub (Finset.erase_subset s t)
  have hC : S.C.Nonempty := ⟨x, S.pure_mem hx⟩
  have hsu : ∀ d : W → ℝ, ⟪s, ∑ y ∈ t.erase s, d y • y⟫_ℝ = 0 := fun d => by
    rw [_root_.inner_sum]
    refine Finset.sum_eq_zero fun y hy => ?_
    rw [real_inner_smul_right, ho s hs y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm, mul_zero]
  refine ⟨s, hp s hs, c s, ∑ y ∈ t.erase s, max (c y) 0 • y, sum_mem hu (fun _ _ => le_max_right _ _) hC,
    ∑ y ∈ t.erase s, max (-c y) 0 • y, sum_mem hu (fun _ _ => le_max_right _ _) hC, ?_, hsu _, hsu _, ?_, ?_⟩
  · rw [add_sub_assoc, ← Finset.sum_sub_distrib, e, ← Finset.add_sum_erase t _ hs]
    congr 1
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← sub_smul]
    congr 1
    rcases le_total 0 (c y) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [inner_sums hu]
    refine Finset.sum_eq_zero fun y _ => ?_
    rcases le_total 0 (c y) with h | h
    · rw [max_eq_right (show -c y ≤ 0 by linarith), mul_zero]
    · rw [max_eq_right h, zero_mul]
  · intro y hy
    rw [e, ← h1, _root_.sum_inner, _root_.sum_inner, Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_right (hmax z hz) (S.nonneg (S.pure_mem (hp z hz)) hy)

end StateCone

end ChainLaw
