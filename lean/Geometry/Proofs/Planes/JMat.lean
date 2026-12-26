import Geometry.Proofs.Planes.JPlane

/-!
# The Jordan algebra `H₃(C, Γ)`

The 3×3 matrices `X` over `C` with `Γ⁻¹ X̄ᵀ Γ = X`, with the product `X ∘ Y = (XY + YX)/2`.  This file
gives the matrix of a point, shows that the points are the idempotents of trace one, that orthogonal
points have the product zero, and that every idempotent is `0`, a point, `1` minus a point, or `1`.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace ChainLaw

variable {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C]

/-- **A matrix of `H₃(C, Γ)`**: `Γ⁻¹ X̄ᵀ Γ = X` -/
@[ext] structure JMat (J : JData F C) where
  x : Fin 3 → Fin 3 → C
  herm : ∀ i j, x i j = (J.g j / J.g i) • J.conj (x j i)

namespace JData

variable (J : JData F C)

/-- `X ∘ Y = (XY + YX)/2`, entry by entry -/
def jordan (X Y : Fin 3 → Fin 3 → C) (i j : Fin 3) : C :=
  (1 / 2 : F) • ((∑ k, J.mul (X i k) (Y k j)) + ∑ k, J.mul (Y i k) (X k j))

/-- the trace; the diagonal entries of a matrix of `H₃(C, Γ)` are scalars -/
def tr (X : Fin 3 → Fin 3 → C) : F := J.B (∑ i, X i i) J.one

/-- the unit matrix -/
def id3 (i j : Fin 3) : C := if i = j then J.one else 0

theorem jordan_symm (X Y : Fin 3 → Fin 3 → C) : J.jordan X Y = J.jordan Y X := by
  funext i j; unfold jordan; rw [add_comm]

include J in
theorem half_add (x : C) : (1 / 2 : F) • (x + x) = x := by
  have := J.two
  rw [← two_smul F, smul_smul, one_div, inv_mul_cancel₀ this, one_smul]

theorem jordan_self (X : Fin 3 → Fin 3 → C) (i j : Fin 3) : J.jordan X X i j = ∑ k, J.mul (X i k) (X k j) := J.half_add _

theorem jordan_id (X : Fin 3 → Fin 3 → C) : J.jordan X J.id3 = X := by
  funext i j
  unfold jordan id3
  have h1 : ∑ k, J.mul (X i k) (if k = j then J.one else 0) = X i j := by
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [if_neg hk, J.mul_zero]) (fun h => absurd (Finset.mem_univ j) h), if_pos rfl, J.mul_one]
  have h2 : ∑ k, J.mul (if i = k then J.one else 0) (X k j) = X i j := by
    rw [Finset.sum_eq_single i (fun k _ hk => by rw [if_neg (Ne.symm hk), J.zero_mul]) (fun h => absurd (Finset.mem_univ i) h), if_pos rfl, J.one_mul]
  rw [h1, h2, J.half_add]

theorem jordan_zero (X : Fin 3 → Fin 3 → C) : J.jordan X 0 = 0 := by
  funext i j
  unfold jordan
  have h1 : ∑ k, J.mul (X i k) ((0 : Fin 3 → Fin 3 → C) k j) = 0 := Finset.sum_eq_zero fun k _ => J.mul_zero _
  have h2 : ∑ k, J.mul ((0 : Fin 3 → Fin 3 → C) i k) (X k j) = 0 := Finset.sum_eq_zero fun k _ => J.zero_mul _
  rw [h1, h2, add_zero, smul_zero]; rfl

theorem jordan_sub (X Y Z : Fin 3 → Fin 3 → C) : J.jordan X (Y - Z) = J.jordan X Y - J.jordan X Z := by
  funext i j
  show J.jordan X (Y - Z) i j = J.jordan X Y i j - J.jordan X Z i j
  unfold jordan
  rw [← smul_sub]
  congr 1
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine congrArg₂ _ (Finset.sum_congr rfl fun k _ => ?_) (Finset.sum_congr rfl fun k _ => ?_)
  · exact J.mul_sub _ _ _
  · exact J.sub_mul _ _ _

theorem sub_jordan (X Y Z : Fin 3 → Fin 3 → C) : J.jordan (Y - Z) X = J.jordan Y X - J.jordan Z X := by
  rw [J.jordan_symm, J.jordan_sub, J.jordan_symm X Y, J.jordan_symm X Z]

theorem tr_sub (X Y : Fin 3 → Fin 3 → C) : J.tr (X - Y) = J.tr X - J.tr Y := by
  unfold tr
  have : ∑ i, (X - Y) i i = ∑ i, X i i - ∑ i, Y i i := by rw [← Finset.sum_sub_distrib]; rfl
  rw [this, LinearMap.map_sub₂]

theorem tr_id : J.tr J.id3 = 3 := by
  unfold tr id3
  rw [Fin.sum_univ_three, if_pos rfl, if_pos rfl, if_pos rfl, J.B_add, J.B_add, J.one_one]; norm_num

theorem tr_zero : J.tr 0 = 0 := by
  unfold tr
  have h : ∑ i, (0 : Fin 3 → Fin 3 → C) i i = 0 := Finset.sum_eq_zero fun _ _ => rfl
  rw [h, J.zero_B]

/-- the trace of a product -/
theorem tr_jordan (X Y : Fin 3 → Fin 3 → C) : J.tr (J.jordan X Y) = ∑ i, ∑ k, J.B (J.mul (X i k) (Y k i)) J.one := by
  have B_sum : ∀ f : Fin 3 → C, J.B (∑ i, f i) J.one = ∑ i, J.B (f i) J.one := fun f => by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, J.B_add, J.B_add]
  unfold tr
  rw [B_sum]
  unfold jordan
  have e : ∀ i, J.B ((1 / 2 : F) • ((∑ k, J.mul (X i k) (Y k i)) + ∑ k, J.mul (Y i k) (X k i))) J.one =
      1 / 2 * ((∑ k, J.B (J.mul (X i k) (Y k i)) J.one) + ∑ k, J.B (J.mul (Y i k) (X k i)) J.one) := fun i => by
    rw [J.B_smul, J.B_add, B_sum, B_sum]
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, Finset.sum_add_distrib]
  have : ∑ i, ∑ k, J.B (J.mul (Y i k) (X k i)) J.one = ∑ i, ∑ k, J.B (J.mul (X i k) (Y k i)) J.one := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => J.B_comm _ _
  rw [this, ← two_mul, ← mul_assoc, one_div, inv_mul_cancel₀ J.two, one_mul]

/-- **The trace form is associative.** -/
theorem tr_assoc (X Y Z : Fin 3 → Fin 3 → C) : J.tr (J.jordan (J.jordan X Y) Z) = J.tr (J.jordan X (J.jordan Y Z)) := by
  rw [tr_jordan, tr_jordan]
  have B_sum : ∀ f : Fin 3 → C, J.B (∑ i, f i) J.one = ∑ i, J.B (f i) J.one := fun f => by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, J.B_add, J.B_add]
  have mul_sum : ∀ (x : C) (f : Fin 3 → C), J.mul x (∑ i, f i) = ∑ i, J.mul x (f i) := fun x f => map_sum _ _ _
  have sum_mul : ∀ (x : C) (f : Fin 3 → C), J.mul (∑ i, f i) x = ∑ i, J.mul (f i) x := fun x f => by
    rw [Fin.sum_univ_three, Fin.sum_univ_three, J.add_mul, J.add_mul]
  have l : ∀ i k, J.B (J.mul (J.jordan X Y i k) (Z k i)) J.one =
      1 / 2 * ((∑ j, J.B (J.mul (J.mul (X i j) (Y j k)) (Z k i)) J.one) + ∑ j, J.B (J.mul (J.mul (Y i j) (X j k)) (Z k i)) J.one) := by
    intro i k
    unfold jordan
    rw [J.smul_mul, J.B_smul, J.add_mul, J.B_add, sum_mul, sum_mul, B_sum, B_sum]
  have r : ∀ i k, J.B (J.mul (X i k) (J.jordan Y Z k i)) J.one =
      1 / 2 * ((∑ j, J.B (J.mul (X i k) (J.mul (Y k j) (Z j i))) J.one) + ∑ j, J.B (J.mul (X i k) (J.mul (Z k j) (Y j i))) J.one) := by
    intro i k
    unfold jordan
    rw [J.mul_smul, J.B_smul, J.mul_add, J.B_add, mul_sum, mul_sum, B_sum, B_sum]
  simp only [l, r, ← Finset.mul_sum, Finset.sum_add_distrib]
  congr 2
  · -- `(xy)z = x(yz)`
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => J.B_assoc _ _ _
  · -- `(yx)z = y(xz)`, and `x(zy) = (xz)y`
    have e : ∀ i k j, J.B (J.mul (X i k) (J.mul (Z k j) (Y j i))) J.one = J.B (J.mul (J.mul (Y j i) (X i k)) (Z k j)) J.one := by
      intro i k j
      rw [← J.B_assoc, J.B_comm, ← J.B_assoc]
    simp only [e]
    -- rename the indices
    rw [Finset.sum_comm' (s := Finset.univ) (t := fun _ => Finset.univ) (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
    calc ∑ k, ∑ i, ∑ j, J.B (J.mul (J.mul (Y i j) (X j k)) (Z k i)) J.one
        = ∑ k, ∑ j, ∑ i, J.B (J.mul (J.mul (Y i j) (X j k)) (Z k i)) J.one := Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ j, ∑ k, ∑ i, J.B (J.mul (J.mul (Y i j) (X j k)) (Z k i)) J.one := Finset.sum_comm

/-! ### The matrix of a point -/

/-- the three coordinates as elements of `C` -/
def vec (x : JPt C) : Fin 3 → C := ![(r x : F) • J.one, J.a x, J.b x]

theorem vec0 (x : JPt C) : J.vec x 0 = (r x : F) • J.one := rfl
theorem vec1 (x : JPt C) : J.vec x 1 = J.a x := rfl
theorem vec2 (x : JPt C) : J.vec x 2 = J.b x := rfl

theorem q_sum (x : JPt C) : J.q x = ∑ i, J.g i * J.n (J.vec x i) := by
  rw [Fin.sum_univ_three, vec0, vec1, vec2, J.n_smul, J.n_one, mul_one]; rfl

/-- in a product `(x ȳ)(y z̄)` of the coordinates of a point the middle can be taken out -/
theorem middle (x : JPt C) (i k j : Fin 3) : J.mul (J.mul (J.vec x i) (J.conj (J.vec x k))) (J.mul (J.vec x k) (J.conj (J.vec x j))) =
    J.n (J.vec x k) • J.mul (J.vec x i) (J.conj (J.vec x j)) := by
  by_cases h1 : k = i
  · rw [h1, J.mul_conj_self, J.smul_mul, J.one_mul]
  by_cases h2 : k = j
  · rw [h2, J.mul_conj_self, J.mul_smul, J.mul_one]
  by_cases h3 : i = j
  · have : J.mul (J.vec x k) (J.conj (J.vec x i)) = J.conj (J.mul (J.vec x i) (J.conj (J.vec x k))) := by rw [J.conj_mul, J.conj_conj]
    rw [← h3, this, J.mul_conj_self, J.n_mul, J.n_conj, J.mul_conj_self, smul_smul, mul_comm]
  have : i = 0 ∨ k = 0 ∨ j = 0 := by omega
  rcases this with h | h | h
  · rw [h, vec0, J.smul_mul, J.one_mul, J.smul_mul, J.inv_left, J.smul_mul, J.one_mul, smul_smul, smul_smul, mul_comm]
  · rw [h, vec0, J.conj_smul, J.conj_one, J.mul_smul, J.mul_one, J.smul_mul, J.smul_mul, J.one_mul, J.mul_smul, smul_smul, J.n_smul, J.n_one,
      mul_one, pow_two]
  · rw [h, vec0, J.conj_smul, J.conj_one, J.mul_smul, J.mul_one, J.mul_smul, J.inv_right', J.mul_smul, J.mul_one, smul_smul, smul_smul, mul_comm]

/-- **The matrix of a point**: `v v̄ᵀ Γ / q(v)` -/
def mat (x : JPt C) (i j : Fin 3) : C := (J.g j * (J.q x)⁻¹) • J.mul (J.vec x i) (J.conj (J.vec x j))

theorem mat_herm (x : JPt C) (i j : Fin 3) : J.mat x i j = (J.g j / J.g i) • J.conj (J.mat x j i) := by
  have := J.g_ne i
  unfold mat
  rw [J.conj_smul, J.conj_mul, J.conj_conj, smul_smul]
  congr 1
  field_simp

theorem mat_idem (x : JPt C) : J.jordan (J.mat x) (J.mat x) = J.mat x := by
  funext i j
  rw [jordan_self]
  have e : ∀ k, J.mul (J.mat x i k) (J.mat x k j) =
      (J.g k * J.n (J.vec x k)) • ((J.q x)⁻¹ * (J.g j * (J.q x)⁻¹)) • J.mul (J.vec x i) (J.conj (J.vec x j)) := by
    intro k
    unfold mat
    rw [J.smul_mul, J.mul_smul, J.middle, smul_smul, smul_smul, smul_smul]
    congr 1; ring
  rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_smul, ← J.q_sum, smul_smul, ← mul_assoc, mul_inv_cancel₀ (J.q_ne x), one_mul]
  rfl

theorem mat_tr (x : JPt C) : J.tr (J.mat x) = 1 := by
  unfold tr
  have e : ∀ i, J.mat x i i = (J.g i * J.n (J.vec x i)) • (J.q x)⁻¹ • J.one := fun i => by
    unfold mat; rw [J.mul_conj_self, smul_smul, smul_smul]; congr 1; ring
  rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.sum_smul, ← J.q_sum, smul_smul, mul_inv_cancel₀ (J.q_ne x), one_smul, J.one_one]

/-- **The trace form at two points.** -/
theorem tr_mat (x y : JPt C) : J.tr (J.jordan (J.mat x) (J.mat y)) = J.E x y / (J.q x * J.q y) := by
  rw [tr_jordan]
  have e : ∀ i k, J.B (J.mul (J.mat x i k) (J.mat y k i)) J.one =
      ((J.q x)⁻¹ * (J.q y)⁻¹) * (J.g i * J.g k * J.B (J.mul (J.vec x i) (J.conj (J.vec x k))) (J.mul (J.vec y i) (J.conj (J.vec y k)))) := by
    intro i k
    unfold mat
    rw [J.smul_mul, J.mul_smul, J.B_smul, J.B_smul, J.adj_right, J.one_mul, J.conj_mul, J.conj_conj]
    ring
  simp only [e, ← Finset.mul_sum]
  have : ∑ i, ∑ k, J.g i * J.g k * J.B (J.mul (J.vec x i) (J.conj (J.vec x k))) (J.mul (J.vec y i) (J.conj (J.vec y k))) = J.E x y := by
    simp only [Fin.sum_univ_three, vec0, vec1, vec2]
    have s1 : ∀ (r : F) (x : C), J.mul (r • J.one) x = r • x := fun r x => by rw [J.smul_mul, J.one_mul]
    have s2 : ∀ (r : F) (x : C), J.mul x (J.conj (r • J.one)) = r • x := fun r x => by rw [J.conj_smul, J.conj_one, J.mul_smul, J.mul_one]
    have s3 : ∀ x y z w : C, J.B (J.mul x (J.conj y)) (J.mul z (J.conj w)) = J.B (J.mul y (J.conj x)) (J.mul w (J.conj z)) := fun x y z w => by
      rw [← J.conj_BB, J.conj_mul, J.conj_mul, J.conj_conj, J.conj_conj]
    have s4 : ∀ x y : C, J.B (J.mul x (J.conj x)) (J.mul y (J.conj y)) = J.n x * J.n y := fun x y => by
      rw [J.mul_conj_self, J.mul_conj_self, J.B_smul, J.B_smul', J.one_one, mul_one]
    rw [s3 (J.b x) (J.a x)]
    simp only [s1, s2, s4, J.B_smul, J.B_smul', J.conj_BB]
    rw [J.one_one]
    unfold E E0
    ring
  rw [this, div_eq_mul_inv, mul_inv, mul_comm]

/-! ### Orthogonal points have product zero -/

/-- the numerator of an entry of the product of two points -/
def S (v w : Fin 3 → C) (i j : Fin 3) : C := ∑ k, J.g k • J.mul (J.mul (v i) (J.conj (v k))) (J.mul (w k) (J.conj (w j)))

theorem mul_mat (x y : JPt C) (i j : Fin 3) : ∑ k, J.mul (J.mat x i k) (J.mat y k j) =
    (J.g j * (J.q x)⁻¹ * (J.q y)⁻¹) • J.S (J.vec x) (J.vec y) i j := by
  unfold S
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold mat
  rw [J.smul_mul, J.mul_smul, smul_smul, smul_smul]
  congr 1; ring

theorem S_conj (v w : Fin 3 → C) (i j : Fin 3) : J.S w v i j = J.conj (J.S v w j i) := by
  unfold S
  rw [Fin.sum_univ_three, Fin.sum_univ_three, J.conj_add, J.conj_add, J.conj_smul, J.conj_smul, J.conj_smul]
  simp only [J.conj_mul, J.conj_conj]

/-- **Orthogonal points have the product zero.** -/
theorem jordan_orth {x y : JPt C} (h : J.E x y = 0) : J.jordan (J.mat x) (J.mat y) = 0 := by
  -- it is enough to look at the numerators
  suffices H : ∀ i j, J.S (J.vec x) (J.vec y) i j + J.S (J.vec y) (J.vec x) i j = 0 by
    funext i j
    unfold jordan
    rw [mul_mat, mul_mat, mul_right_comm (J.g j) (J.q y)⁻¹, ← smul_add, H, smul_zero, smul_zero]; rfl
  have key : ∀ {x y : JPt C}, J.E x y = 0 → J.S (J.vec x) (J.vec y) 1 0 = 0 ∧ J.S (J.vec x) (J.vec y) 2 0 = 0 ∧ J.S (J.vec x) (J.vec y) 1 2 = 0 ∧
      J.S (J.vec x) (J.vec y) 2 1 = 0 := by
    intro x y h
    have L1 : (J.g 0 * (r x * r y)) • J.a x + (J.g 1 * J.n (J.a x)) • J.a y + J.g 2 • J.mul (J.mul (J.a x) (J.conj (J.b x))) (J.b y) = 0 := by
      refine J.aniso _ ?_
      have := J.E0_a (r x) (J.a x) (J.b x) (r y) (J.a y) (J.b y)
      rw [show J.E0 (r x) (J.a x) (J.b x) (r y) (J.a y) (J.b y) = 0 from h, zero_mul] at this
      exact this.symm
    have L2 : (J.g 0 * (r x * r y)) • J.b x + J.g 1 • J.mul (J.mul (J.b x) (J.conj (J.a x))) (J.a y) + (J.g 2 * J.n (J.b x)) • J.b y = 0 := by
      refine J.aniso _ ?_
      have := J.E0_b (r x) (J.a x) (J.b x) (r y) (J.a y) (J.b y)
      rw [show J.E0 (r x) (J.a x) (J.b x) (r y) (J.a y) (J.b y) = 0 from h, zero_mul] at this
      exact this.symm
    have s1 : ∀ (r : F) (x : C), J.mul (r • J.one) x = r • x := fun r x => by rw [J.smul_mul, J.one_mul]
    have s2 : ∀ (r : F) (x : C), J.mul x (J.conj (r • J.one)) = r • x := fun r x => by rw [J.conj_smul, J.conj_one, J.mul_smul, J.mul_one]
    unfold S
    simp only [Fin.sum_univ_three, vec0, vec1, vec2]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := congrArg (fun z => (r y : F) • z) L1
      beta_reduce at this
      rw [smul_zero] at this
      rw [← this]
      simp only [s1, s2, J.mul_conj_self, J.smul_mul, J.mul_smul, J.mul_one, J.one_mul]
      module
    · have := congrArg (fun z => (r y : F) • z) L2
      beta_reduce at this
      rw [smul_zero] at this
      rw [← this]
      simp only [s1, s2, J.mul_conj_self, J.smul_mul, J.mul_smul, J.mul_one, J.one_mul]
      module
    · have := congrArg (fun z => J.mul z (J.conj (J.b y))) L1
      beta_reduce at this
      rw [J.zero_mul] at this
      rw [← this]
      simp only [s1, s2, J.add_mul, J.mul_conj_self, J.smul_mul, J.mul_smul, J.mul_one, J.one_mul, J.inv_right]
      module
    · have := congrArg (fun z => J.mul z (J.conj (J.a y))) L2
      beta_reduce at this
      rw [J.zero_mul] at this
      rw [← this]
      simp only [s1, s2, J.add_mul, J.mul_conj_self, J.smul_mul, J.mul_smul, J.mul_one, J.one_mul, J.inv_right]
      module
  obtain ⟨a10, a20, a12, a21⟩ := key h
  obtain ⟨b10, b20, b12, b21⟩ := key (x := y) (y := x) (by rw [J.E_symm]; exact h)
  have z : ∀ i j, J.S (J.vec x) (J.vec y) i j = 0 → J.S (J.vec y) (J.vec x) i j = 0 → J.S (J.vec x) (J.vec y) i j + J.S (J.vec y) (J.vec x) i j = 0 :=
    fun i j h1 h2 => by rw [h1, h2, add_zero]
  have c : ∀ {v w : Fin 3 → C} {i j}, J.S v w j i = 0 → J.S w v i j = 0 := fun {v w i j} h => by rw [J.S_conj v w, h, J.conj_zero]
  -- the diagonal
  have dia : ∀ i, J.B (J.S (J.vec x) (J.vec y) i i) J.one = 0 → J.S (J.vec x) (J.vec y) i i + J.S (J.vec y) (J.vec x) i i = 0 := fun i hi => by
    rw [J.S_conj (J.vec x) (J.vec y), J.add_conj, hi, mul_zero, zero_smul]
  have s1 : ∀ (r : F) (x : C), J.mul (r • J.one) x = r • x := fun r x => by rw [J.smul_mul, J.one_mul]
  have s2 : ∀ (r : F) (x : C), J.mul x (J.conj (r • J.one)) = r • x := fun r x => by rw [J.conj_smul, J.conj_one, J.mul_smul, J.mul_one]
  have L1 : (J.g 0 * (r x * r y)) • J.a x + (J.g 1 * J.n (J.a x)) • J.a y + J.g 2 • J.mul (J.mul (J.a x) (J.conj (J.b x))) (J.b y) = 0 := by
    refine J.aniso _ ?_
    have := J.E0_a (r x) (J.a x) (J.b x) (r y) (J.a y) (J.b y)
    rw [show J.E0 (r x) (J.a x) (J.b x) (r y) (J.a y) (J.b y) = 0 from h, zero_mul] at this
    exact this.symm
  have L2 : (J.g 0 * (r x * r y)) • J.b x + J.g 1 • J.mul (J.mul (J.b x) (J.conj (J.a x))) (J.a y) + (J.g 2 * J.n (J.b x)) • J.b y = 0 := by
    refine J.aniso _ ?_
    have := J.E0_b (r x) (J.a x) (J.b x) (r y) (J.a y) (J.b y)
    rw [show J.E0 (r x) (J.a x) (J.b x) (r y) (J.a y) (J.b y) = 0 from h, zero_mul] at this
    exact this.symm
  have d1 : J.B (J.S (J.vec x) (J.vec y) 1 1) J.one = 0 := by
    have := congrArg (fun z => J.B z (J.a y)) L1
    beta_reduce at this
    rw [J.zero_B] at this
    rw [← this]
    unfold S
    simp only [Fin.sum_univ_three, vec0, vec1, vec2, s1, s2, J.mul_conj_self, J.smul_mul, J.mul_smul, J.mul_one, J.one_mul, J.B_add, J.B_smul, J.one_one]
    have e1 : J.B (J.mul (J.a x) (J.conj (J.a y))) J.one = J.B (J.a x) (J.a y) := by rw [J.adj_right, J.conj_conj, J.one_mul]
    have e2 : J.B (J.mul (J.mul (J.a x) (J.conj (J.b x))) (J.mul (J.b y) (J.conj (J.a y)))) J.one =
        J.B (J.mul (J.mul (J.a x) (J.conj (J.b x))) (J.b y)) (J.a y) := by
      rw [J.adj_right, J.one_mul, J.conj_mul, J.conj_conj, J.adj_right _ (J.b y)]
    rw [e1, e2]
    show _ = _ + _ * J.n (J.a y) + _
    ring
  have d2 : J.B (J.S (J.vec x) (J.vec y) 2 2) J.one = 0 := by
    have := congrArg (fun z => J.B z (J.b y)) L2
    beta_reduce at this
    rw [J.zero_B] at this
    rw [← this]
    unfold S
    simp only [Fin.sum_univ_three, vec0, vec1, vec2, s1, s2, J.mul_conj_self, J.smul_mul, J.mul_smul, J.mul_one, J.one_mul, J.B_add, J.B_smul, J.one_one]
    have e1 : J.B (J.mul (J.b x) (J.conj (J.b y))) J.one = J.B (J.b x) (J.b y) := by rw [J.adj_right, J.conj_conj, J.one_mul]
    have e2 : J.B (J.mul (J.mul (J.b x) (J.conj (J.a x))) (J.mul (J.a y) (J.conj (J.b y)))) J.one =
        J.B (J.mul (J.mul (J.b x) (J.conj (J.a x))) (J.a y)) (J.b y) := by
      rw [J.adj_right, J.one_mul, J.conj_mul, J.conj_conj, J.adj_right _ (J.a y)]
    rw [e1, e2]
    show _ = _ + _ + _ * J.n (J.b y)
    ring
  have d0 : J.B (J.S (J.vec x) (J.vec y) 0 0) J.one = 0 := by
    have val : J.B (J.S (J.vec x) (J.vec y) 0 0) J.one = (r x * r y) * (J.g 0 * (r x * r y) + J.g 1 * J.B (J.a x) (J.a y) + J.g 2 * J.B (J.b x) (J.b y)) := by
      unfold S
      simp only [Fin.sum_univ_three, vec0, vec1, vec2, s1, J.conj_smul, J.conj_one, J.smul_mul, J.mul_smul, J.mul_one, J.one_mul, J.B_add, J.B_smul, J.one_one]
      have e : ∀ x y : C, J.B (J.mul (J.conj x) y) J.one = J.B x y := fun x y => by
        rw [J.adj_left, J.conj_conj, J.mul_one, J.symm]
      rw [e, e]; ring
    rw [val]
    by_cases ha : J.a x = 0
    · by_cases hb : J.b x = 0
      · have : J.E x y = (J.g 0 * r x * r y) ^ 2 := by
          unfold E E0; rw [ha, hb, J.n_zero, J.zero_B, J.zero_B, J.zero_mul, J.zero_B]; ring
        rw [this] at h
        have h := pow_eq_zero_iff two_ne_zero |>.1 h
        rw [mul_assoc] at h
        rw [(mul_eq_zero.1 h).resolve_left (J.g_ne 0), zero_mul]
      · have := congrArg (fun z => J.B z (J.b x)) L2
        beta_reduce at this
        rw [J.zero_B, J.B_add, J.B_add, J.B_smul, J.B_smul, J.B_smul, ha, J.conj_zero, J.mul_zero, J.zero_mul, J.zero_B, J.symm (J.b y)] at this
        have nb := J.n_ne hb
        rw [ha, J.zero_B]
        have k : J.n (J.b x) * (J.g 0 * (r x * r y) + J.g 1 * 0 + J.g 2 * J.B (J.b x) (J.b y)) = 0 := by
          change _ * J.n (J.b x) + _ + _ = 0 at this; linear_combination this
        rw [(mul_eq_zero.1 k).resolve_left nb, mul_zero]
    · have := congrArg (fun z => J.B z (J.a x)) L1
      beta_reduce at this
      have e2 : J.B (J.mul (J.mul (J.a x) (J.conj (J.b x))) (J.b y)) (J.a x) = J.n (J.a x) * J.B (J.b x) (J.b y) := by
        rw [J.adj_right, J.B_left, J.conj_BB]
      rw [J.zero_B, J.B_add, J.B_add, J.B_smul, J.B_smul, J.B_smul, e2, J.symm (J.a y)] at this
      have na := J.n_ne ha
      have k : J.n (J.a x) * (J.g 0 * (r x * r y) + J.g 1 * J.B (J.a x) (J.a y) + J.g 2 * J.B (J.b x) (J.b y)) = 0 := by
        rw [← this]; show _ = _ * J.n (J.a x) + _ + _; ring
      rw [(mul_eq_zero.1 k).resolve_left na, mul_zero]
  intro i j
  fin_cases i <;> fin_cases j
  · exact dia 0 d0
  · exact z 0 1 (c b10) (c a10)
  · exact z 0 2 (c b20) (c a20)
  · exact z 1 0 a10 b10
  · exact dia 1 d1
  · exact z 1 2 a12 b12
  · exact z 2 0 a20 b20
  · exact z 2 1 a21 b21
  · exact dia 2 d2

end JData

end ChainLaw
