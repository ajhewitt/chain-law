import Geometry.Proofs.Planes.JMat

/-!
# The lattice of idempotents of `H₃(C, Γ)`

Every idempotent is `0`, the matrix of a point, `1` minus the matrix of a point, or `1`, and for the
order `P ≤ R ↔ P ∘ R = P` and the complement `1 - P` the idempotents are the elements of the
orthocomplemented projective plane of `Geometry/Proofs/Planes/JPlane.lean`.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace ChainLaw

variable {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C]

/-- **An idempotent of `H₃(C, Γ)`** -/
structure JIdem (J : JData F C) extends JMat J where
  idem : J.jordan x x = x

namespace JData

variable (J : JData F C)

/-! ### Numbers of an idempotent -/

/-- the arithmetic behind the classification of the idempotents -/
theorem four {d0 d1 d2 A B C : F} (D0 : d0 ^ 2 + A + B = d0) (D1 : d1 ^ 2 + A + C = d1) (D2 : d2 ^ 2 + B + C = d2)
    (R0 : A * B = (1 - d1 - d2) ^ 2 * C) (R1 : A * C = (1 - d0 - d2) ^ 2 * B) (R2 : B * C = (1 - d0 - d1) ^ 2 * A)
    (T1 : (1 - d0 - d1) * A = (1 - d0 - d2) * B) (T2 : (1 - d0 - d2) * B = (1 - d1 - d2) * C) :
    d0 + d1 + d2 = 1 ∨ d0 + d1 + d2 = 2 ∨ (A = 0 ∧ B = 0 ∧ C = 0 ∧ d0 = 0 ∧ d1 = 0 ∧ d2 = 0) ∨
      (A = 0 ∧ B = 0 ∧ C = 0 ∧ d0 = 1 ∧ d1 = 1 ∧ d2 = 1) := by
  have zo : ∀ {d : F}, d ^ 2 = d → d = 0 ∨ d = 1 := fun {d} h => by
    have : d * (d - 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
  -- one of the three does not vanish and the other two do
  have two : ∀ {a b c X : F}, a ^ 2 = a → (1 - b - c) * X = 0 → X ≠ 0 → a + b + c = 1 ∨ a + b + c = 2 := by
    intro a b c X ha h hX
    have h := (mul_eq_zero.1 h).resolve_right hX
    rcases zo ha with k | k
    · exact Or.inl (by linear_combination k - h)
    · exact Or.inr (by linear_combination k - h)
  by_cases hA : A = 0
  · rw [hA, mul_zero] at R2
    rcases mul_eq_zero.1 R2 with hB | hC
    · by_cases hC : C = 0
      · rw [hA, hB] at D0; rw [hA, hC] at D1; rw [hB, hC] at D2
        rcases zo (d := d0) (by linear_combination D0) with k0 | k0 <;> rcases zo (d := d1) (by linear_combination D1) with k1 | k1 <;>
          rcases zo (d := d2) (by linear_combination D2) with k2 | k2
        · exact Or.inr (Or.inr (Or.inl ⟨hA, hB, hC, k0, k1, k2⟩))
        · exact Or.inl (by rw [k0, k1, k2]; ring)
        · exact Or.inl (by rw [k0, k1, k2]; ring)
        · exact Or.inr (Or.inl (by rw [k0, k1, k2]; ring))
        · exact Or.inl (by rw [k0, k1, k2]; ring)
        · exact Or.inr (Or.inl (by rw [k0, k1, k2]; ring))
        · exact Or.inr (Or.inl (by rw [k0, k1, k2]; ring))
        · exact Or.inr (Or.inr (Or.inr ⟨hA, hB, hC, k0, k1, k2⟩))
      · have := two (a := d0) (b := d1) (c := d2) (X := C) (by linear_combination D0 - hA - hB) (by rw [← T2, hB, mul_zero]) hC
        rcases this with k | k
        · exact Or.inl k
        · exact Or.inr (Or.inl k)
    · by_cases hB : B = 0
      · rw [hA, hB] at D0; rw [hA, hC] at D1; rw [hB, hC] at D2
        rcases zo (d := d0) (by linear_combination D0) with k0 | k0 <;> rcases zo (d := d1) (by linear_combination D1) with k1 | k1 <;>
          rcases zo (d := d2) (by linear_combination D2) with k2 | k2
        · exact Or.inr (Or.inr (Or.inl ⟨hA, hB, hC, k0, k1, k2⟩))
        · exact Or.inl (by rw [k0, k1, k2]; ring)
        · exact Or.inl (by rw [k0, k1, k2]; ring)
        · exact Or.inr (Or.inl (by rw [k0, k1, k2]; ring))
        · exact Or.inl (by rw [k0, k1, k2]; ring)
        · exact Or.inr (Or.inl (by rw [k0, k1, k2]; ring))
        · exact Or.inr (Or.inl (by rw [k0, k1, k2]; ring))
        · exact Or.inr (Or.inr (Or.inr ⟨hA, hB, hC, k0, k1, k2⟩))
      · have := two (a := d1) (b := d0) (c := d2) (X := B) (by linear_combination D1 - hA - hC) (by rw [T2, hC, mul_zero]) hB
        rcases this with k | k
        · exact Or.inl (by linear_combination k)
        · exact Or.inr (Or.inl (by linear_combination k))
  · by_cases hB : B = 0
    · have hC : C = 0 := by rw [hB, mul_zero] at R1; exact (mul_eq_zero.1 R1).resolve_left hA
      have := two (a := d2) (b := d0) (c := d1) (X := A) (by linear_combination D2 - hB - hC) (by rw [T1, hB, mul_zero]) hA
      rcases this with k | k
      · exact Or.inl (by linear_combination k)
      · exact Or.inr (Or.inl (by linear_combination k))
    · have e1 : A = (1 - d1 - d2) * (1 - d0 - d2) := mul_right_cancel₀ hB (by linear_combination R0 - (1 - d1 - d2) * T2)
      have e2 : B = (1 - d1 - d2) * (1 - d0 - d1) := mul_left_cancel₀ hA (by linear_combination R0 - (1 - d1 - d2) * T2 - (1 - d1 - d2) * T1)
      have : (d0 + d1 + d2 - 1) * (d0 + d1 + d2 - 2) = 0 := by linear_combination D0 - e1 - e2
      rcases mul_eq_zero.1 this with k | k
      · exact Or.inl (sub_eq_zero.1 k)
      · exact Or.inr (Or.inl (sub_eq_zero.1 k))

end JData

theorem sum_three {M : Type*} [AddCommMonoid M] {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (f : Fin 3 → M) :
    ∑ l, f l = f i + f j + f k := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | exact absurd rfl ij | exact absurd rfl ik | exact absurd rfl jk | skip
  · rfl
  · exact add_right_comm _ _ _
  · show f 0 + f 1 + f 2 = f 1 + f 0 + f 2; rw [add_comm (f 0)]
  · show f 0 + f 1 + f 2 = f 1 + f 2 + f 0; rw [add_assoc, add_comm (f 0)]
  · show f 0 + f 1 + f 2 = f 2 + f 0 + f 1; rw [add_comm (f 2), add_right_comm]
  · show f 0 + f 1 + f 2 = f 2 + f 1 + f 0; rw [add_comm (f 2), add_right_comm (f 1), add_comm (f 1)]

namespace JIdem

variable {J : JData F C} (X : JIdem J)

/-- the diagonal entries as scalars -/
def d (i : Fin 3) : F := J.B (X.x i i) J.one

theorem diag (i : Fin 3) : X.x i i = X.d i • J.one := by
  refine J.conj_fix ?_
  have := X.herm i i
  rw [div_self (J.g_ne i), one_smul] at this
  exact this.symm

/-- the product of an entry with its transpose, as a scalar -/
def A (i j : Fin 3) : F := J.g i / J.g j * J.n (X.x i j)

theorem conj_x (i j : Fin 3) : J.conj (X.x i j) = (J.g j / J.g i) • X.x j i := by
  have h1 := J.g_ne i; have h2 := J.g_ne j
  rw [X.herm j i, smul_smul, show J.g j / J.g i * (J.g i / J.g j) = 1 by field_simp, one_smul]

theorem mul_transpose (i j : Fin 3) : J.mul (X.x i j) (X.x j i) = X.A i j • J.one := by
  rw [X.herm j i, J.mul_smul, J.mul_conj_self, smul_smul]; rfl

theorem A_symm (i j : Fin 3) : X.A i j = X.A j i := by
  have h1 := J.g_ne i; have h2 := J.g_ne j
  unfold A
  rw [X.herm j i, J.n_smul, J.n_conj]; field_simp

theorem x_zero {i j : Fin 3} (h : X.A i j = 0) : X.x i j = 0 :=
  J.aniso _ ((mul_eq_zero.1 h).resolve_left (div_ne_zero (J.g_ne i) (J.g_ne j)))

theorem entry (i j : Fin 3) : ∑ k, J.mul (X.x i k) (X.x k j) = X.x i j := by
  rw [← J.jordan_self]; exact congrFun (congrFun X.idem i) j

theorem dia {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : X.d i ^ 2 + X.A i j + X.A i k = X.d i := by
  have := X.entry i i
  rw [sum_three ij ik jk, X.mul_transpose i j, X.mul_transpose i k, X.diag, J.smul_mul, J.one_mul, smul_smul, ← add_smul, ← add_smul] at this
  have := J.smul_one_inj this
  rw [pow_two]; exact this

theorem off {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : J.mul (X.x i k) (X.x k j) = (1 - X.d i - X.d j) • X.x i j := by
  have := X.entry i j
  rw [sum_three ij ik jk, X.diag i, X.diag j, J.smul_mul, J.one_mul, J.mul_smul, J.mul_one] at this
  have h : J.mul (X.x i k) (X.x k j) = X.x i j - X.d i • X.x i j - X.d j • X.x i j := by
    calc J.mul (X.x i k) (X.x k j) = (X.d i • X.x i j + X.d j • X.x i j + J.mul (X.x i k) (X.x k j)) - X.d i • X.x i j - X.d j • X.x i j := by abel
      _ = _ := by rw [this]
  rw [h]; module

theorem rel1 {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : X.A i k * X.A k j = (1 - X.d i - X.d j) ^ 2 * X.A i j := by
  have := congrArg J.n (X.off ij ik jk)
  rw [J.n_mul, J.n_smul] at this
  have h1 := J.g_ne i; have h2 := J.g_ne j; have h3 := J.g_ne k
  unfold A
  calc J.g i / J.g k * J.n (X.x i k) * (J.g k / J.g j * J.n (X.x k j)) = J.g i / J.g j * (J.n (X.x i k) * J.n (X.x k j)) := by field_simp
    _ = _ := by rw [this]; ring

theorem rel2 {i j k : Fin 3} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) : (1 - X.d i - X.d j) * X.A i j = (1 - X.d i - X.d k) * X.A i k := by
  have h1 := congrArg (fun z => J.B (J.mul z (X.x j i)) J.one) (X.off ij ik jk)
  have h2 := congrArg (fun z => J.B (J.mul (X.x i k) z) J.one) (X.off ik.symm jk.symm ij)
  beta_reduce at h1 h2
  rw [J.smul_mul, J.B_smul, X.mul_transpose, J.B_smul, J.one_one, mul_one, J.B_assoc] at h1
  rw [J.mul_smul, J.B_smul, X.mul_transpose, J.B_smul, J.one_one, mul_one] at h2
  rw [← h1, h2]; ring

theorem tr_eq : J.tr X.x = X.d 0 + X.d 1 + X.d 2 := by
  unfold JData.tr
  rw [Fin.sum_univ_three, J.B_add, J.B_add]; rfl

/-- **The kinds of idempotents.** -/
theorem kinds : J.tr X.x = 1 ∨ J.tr X.x = 2 ∨ X.x = 0 ∨ X.x = J.id3 := by
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have D0 := X.dia n01 n02 n12
  have D1 := X.dia n01.symm n12 n02
  have D2 := X.dia n02.symm n12.symm n01
  have R0 := X.rel1 (i := 1) (j := 2) (k := 0) n12 n01.symm n02.symm
  have R1 := X.rel1 (i := 0) (j := 2) (k := 1) n02 n01 n12.symm
  have R2 := X.rel1 (i := 0) (j := 1) (k := 2) n01 n02 n12
  have T1 := X.rel2 (i := 0) (j := 1) (k := 2) n01 n02 n12
  have T2 := X.rel2 (i := 2) (j := 0) (k := 1) n02.symm n12.symm n01
  rw [X.A_symm 1 0] at D1 R0
  rw [X.A_symm 2 0, X.A_symm 2 1] at D2 T2
  rw [X.A_symm 2 1] at R2
  have all : ∀ {i j : Fin 3}, i ≠ j → X.A 0 1 = 0 → X.A 0 2 = 0 → X.A 1 2 = 0 → X.x i j = 0 := by
    intro i j ij h1 h2 h3
    refine X.x_zero ?_
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | assumption | (rw [X.A_symm]; assumption)
  rw [X.tr_eq]
  rcases JData.four (d0 := X.d 0) (d1 := X.d 1) (d2 := X.d 2) (A := X.A 0 1) (B := X.A 0 2) (C := X.A 1 2) D0 D1 D2 R0 R1 (by rw [← R2])
    T1 (by linear_combination T2) with h | h | ⟨h1, h2, h3, k0, k1, k2⟩ | ⟨h1, h2, h3, k0, k1, k2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inl ?_))
    funext i j
    by_cases ij : i = j
    · rw [← ij, X.diag]
      have : X.d i = 0 := by fin_cases i <;> assumption
      rw [this, zero_smul]; rfl
    · exact all ij h1 h2 h3
  · refine Or.inr (Or.inr (Or.inr ?_))
    funext i j
    unfold JData.id3
    by_cases ij : i = j
    · rw [if_pos ij, ← ij, X.diag]
      have : X.d i = 1 := by fin_cases i <;> assumption
      rw [this, one_smul]
    · rw [if_neg ij]; exact all ij h1 h2 h3

/-! ### Trace one -/

/-- the pivot: a point whose coordinates are a multiple of a column has the matrix `X` -/
theorem of_column (h1 : ∀ {i j}, i ≠ j → X.A i j = X.d i * X.d j) (t : X.d 0 + X.d 1 + X.d 2 = 1) {p : Fin 3} (hp : X.d p ≠ 0) {y : JPt C}
    (hy : ∀ i, J.vec y i = (X.d p)⁻¹ • X.x i p) : X.x = J.mat y := by
  have gp := J.g_ne p
  have q : J.q y = J.g p * (X.d p)⁻¹ := by
    rw [J.q_sum]
    have e : ∀ i, J.g i * J.n (J.vec y i) = J.g p * (X.d p)⁻¹ * X.d i := by
      intro i
      rw [hy, J.n_smul]
      by_cases ip : i = p
      · rw [ip, X.diag, J.n_smul, J.n_one]; field_simp
      · have := h1 ip
        unfold A at this
        have gi := J.g_ne i
        have : J.n (X.x i p) = J.g p / J.g i * (X.d i * X.d p) := by rw [← this]; field_simp
        rw [this]; field_simp
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, Fin.sum_univ_three, t, mul_one]
  funext i j
  have gj := J.g_ne j
  have : J.mat y i j = (X.d p)⁻¹ • J.mul (X.x i p) (X.x p j) := by
    unfold JData.mat
    rw [q, hy, hy, J.conj_smul, X.conj_x, J.smul_mul, J.mul_smul, J.mul_smul, smul_smul, smul_smul, smul_smul]
    congr 1; field_simp
  rw [this]
  -- the product of the entries is `d` times the entry
  have key : J.mul (X.x i p) (X.x p j) = X.d p • X.x i j := by
    by_cases ip : i = p
    · rw [ip, X.diag, J.smul_mul, J.one_mul]
    by_cases jp : p = j
    · rw [← jp, X.diag, J.mul_smul, J.mul_one]
    by_cases ij : i = j
    · rw [← ij, X.mul_transpose, h1 ip, X.diag, smul_smul, mul_comm]
    rw [X.off ij ip (Ne.symm jp)]
    congr 1
    have s := sum_three ij ip (Ne.symm jp) X.d
    rw [Fin.sum_univ_three, t] at s
    linear_combination s
  rw [key, smul_smul, inv_mul_cancel₀ hp, one_smul]

/-- **The idempotents of trace one are the points.** -/
theorem of_tr_one (h : J.tr X.x = 1) : ∃ y, X.x = J.mat y := by
  have t := h
  rw [X.tr_eq] at t
  have h1 : ∀ {i j}, i ≠ j → X.A i j = X.d i * X.d j := by
    have key : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → X.A i j = X.d i * X.d j := by
      intro i j k ij ik jk
      have s := sum_three ij ik jk X.d
      rw [Fin.sum_univ_three, t] at s
      have a := X.dia ij ik jk
      have b := X.dia ij.symm jk ik
      have c := X.dia ik.symm jk.symm ij
      rw [X.A_symm j i] at b
      rw [X.A_symm k i, X.A_symm k j] at c
      refine mul_left_cancel₀ J.two ?_
      linear_combination a + b - c + (X.d i + X.d j - X.d k) * s
    intro i j ij
    obtain ⟨k, ik, jk⟩ : ∃ k, i ≠ k ∧ j ≠ k := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl ij | exact ⟨0, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
    exact key ij ik jk
  have zero : ∀ {i j}, i ≠ j → X.d i = 0 → X.x i j = 0 ∧ X.x j i = 0 := fun {i j} ij hi =>
    ⟨X.x_zero (by rw [h1 ij, hi, zero_mul]), X.x_zero (by rw [h1 ij.symm, hi, mul_zero])⟩
  by_cases h0 : X.d 0 = 0
  · by_cases h2 : X.d 1 = 0
    · have d2 : X.d 2 = 1 := by rw [h0, h2, zero_add, zero_add] at t; exact t
      have ne : X.d 2 ≠ 0 := by rw [d2]; exact one_ne_zero
      refine ⟨.tip, X.of_column h1 t ne fun i => ?_⟩
      rw [d2, inv_one, one_smul]
      fin_cases i
      · show (0 : F) • J.one = X.x 0 2
        rw [zero_smul, (zero (by decide) h0).1]
      · show 0 = X.x 1 2
        rw [(zero (by decide) h2).1]
      · show J.one = X.x 2 2
        rw [X.diag, d2, one_smul]
    · refine ⟨.mid ((X.d 1)⁻¹ • X.x 2 1), X.of_column h1 t h2 fun i => ?_⟩
      fin_cases i
      · show (0 : F) • J.one = _ • X.x 0 1
        rw [zero_smul, (zero (by decide) h0).1, smul_zero]
      · show J.one = _ • X.x 1 1
        rw [X.diag, smul_smul, inv_mul_cancel₀ h2, one_smul]
      · rfl
  · refine ⟨.aff ((X.d 0)⁻¹ • X.x 1 0) ((X.d 0)⁻¹ • X.x 2 0), X.of_column h1 t h0 fun i => ?_⟩
    fin_cases i
    · show (1 : F) • J.one = _ • X.x 0 0
      rw [one_smul, X.diag, smul_smul, inv_mul_cancel₀ h0, one_smul]
    · rfl
    · rfl

variable (J)

/-- the matrix of a point as an idempotent -/
def ofPt (y : JPt C) : JIdem J := ⟨⟨J.mat y, J.mat_herm y⟩, J.mat_idem y⟩

variable {J}

/-- the complement `1 - X` -/
def compl : JIdem J where
  x := J.id3 - X.x
  herm i j := by
    show J.id3 i j - X.x i j = (J.g j / J.g i) • J.conj (J.id3 j i - X.x j i)
    have : J.conj (J.id3 j i - X.x j i) = J.conj (J.id3 j i) - J.conj (X.x j i) := by
      rw [sub_eq_add_neg, J.conj_add, J.conj_neg, ← sub_eq_add_neg]
    rw [this, smul_sub, ← X.herm]
    congr 1
    unfold JData.id3
    by_cases h : i = j
    · rw [if_pos h, if_pos h.symm, h, div_self (J.g_ne j), J.conj_one, one_smul]
    · rw [if_neg h, if_neg (Ne.symm h), J.conj_zero, smul_zero]
  idem := by
    rw [J.jordan_sub, J.jordan_id, J.sub_jordan, J.jordan_symm J.id3, J.jordan_id, X.idem, sub_self, sub_zero]

variable (J)

/-- the matrix `0` as an idempotent -/
def zero : JIdem J where
  x := 0
  herm i j := by show (0 : C) = _ • J.conj 0; rw [J.conj_zero, smul_zero]
  idem := J.jordan_zero 0

variable {J}

theorem ext' {X Y : JIdem J} (h : X.x = Y.x) : X = Y := by
  obtain ⟨⟨x, h1⟩, h2⟩ := X
  obtain ⟨⟨y, h3⟩, h4⟩ := Y
  cases h; rfl

/-- **Every idempotent is `0`, a point, `1` minus a point, or `1`.** -/
theorem cases (X : JIdem J) : X = zero J ∨ (∃ y, X = ofPt J y) ∨ (∃ y, X = (ofPt J y).compl) ∨ X = (zero J).compl := by
  rcases X.kinds with h | h | h | h
  · obtain ⟨y, hy⟩ := X.of_tr_one h
    exact Or.inr (Or.inl ⟨y, ext' hy⟩)
  · have : J.tr X.compl.x = 1 := by
      show J.tr (J.id3 - X.x) = 1
      rw [J.tr_sub, J.tr_id, h]; norm_num
    obtain ⟨y, hy⟩ := X.compl.of_tr_one this
    refine Or.inr (Or.inr (Or.inl ⟨y, ext' ?_⟩))
    show X.x = J.id3 - J.mat y
    rw [← hy]; exact (sub_sub_cancel _ _).symm
  · exact Or.inl (ext' h)
  · refine Or.inr (Or.inr (Or.inr (ext' ?_)))
    show X.x = J.id3 - 0
    rw [sub_zero, h]

end JIdem

end ChainLaw
