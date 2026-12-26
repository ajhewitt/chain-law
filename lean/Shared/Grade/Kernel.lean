import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Positivity

/-!
# Kernels with many similarities, and the growth of chains

For any set
with a symmetric kernel whose similarities are transitive on pairs of points.  The chain constant
`F n` bounds the kernel along chains of `n` steps.  It is multiplicative, so `F n = n^β`, and if
`1 < F 2 < ∞` the power `q^(1/β)` is a metric.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

/-- A symmetric kernel, positive except on the diagonal, whose similarities are transitive on the pairs
    of different points -/
structure Kern (Y : Type*) where
  q : Y → Y → ℝ
  nonneg : ∀ x y, 0 ≤ q x y
  zero : ∀ x y, q x y = 0 ↔ x = y
  symm : ∀ x y, q x y = q y x
  sim : ∀ u v u' v', u ≠ v → u' ≠ v' → ∃ (f : Y → Y) (κ : ℝ), 0 < κ ∧ f u = u' ∧ f v = v' ∧
    ∀ x y, q (f x) (f y) = κ * q x y

namespace Kern

variable {Y : Type*} (Q : Kern Y)

theorem self (x : Y) : Q.q x x = 0 := (Q.zero x x).2 rfl

theorem pos {x y : Y} (h : x ≠ y) : 0 < Q.q x y :=
  lt_of_le_of_ne (Q.nonneg x y) fun e => h ((Q.zero x y).1 e.symm)

/-- Along every chain of `n` steps the kernel is at most `K` times the longest step. -/
def Bd (n : ℕ) (K : ℝ) : Prop :=
  ∀ (x : ℕ → Y) (M : ℝ), (∀ i < n, Q.q (x i) (x (i + 1)) ≤ M) → Q.q (x 0) (x n) ≤ K * M

variable {Q}

theorem Bd.mono {n : ℕ} (hn : 1 ≤ n) {K K' : ℝ} (h : Q.Bd n K) (hK : K ≤ K') : Q.Bd n K' := by
  intro x M hM
  have M0 : 0 ≤ M := (Q.nonneg _ _).trans (hM 0 hn)
  exact (h x M hM).trans (mul_le_mul_of_nonneg_right hK M0)

theorem Bd.down {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) {K : ℝ} (b : Q.Bd n K) : Q.Bd m K := by
  intro x M hM
  have M0 : 0 ≤ M := (Q.nonneg _ _).trans (hM 0 hm)
  have := b (fun i => x (min i m)) M fun i _ => by
    by_cases hi : i < m
    · rw [min_eq_left hi.le, min_eq_left (by omega)]; exact hM i hi
    · rw [min_eq_right (by omega), min_eq_right (by omega), Q.self]; exact M0
  simpa [min_eq_right h] using this

variable (Q) in
theorem bd_one : Q.Bd 1 1 := fun x M hM => by rw [one_mul]; exact hM 0 one_pos

theorem Bd.mul {m n : ℕ} {K K' : ℝ} (h : Q.Bd m K) (h' : Q.Bd n K') : Q.Bd (m * n) (K * K') := by
  intro x M hM
  have := h (fun i => x (i * n)) (K' * M) fun i hi => by
    have := h' (fun j => x (i * n + j)) M fun j hj => by
      have : i * n + j < m * n := by nlinarith
      exact hM _ this
    simpa [Nat.succ_mul, add_mul] using this
  simpa [mul_assoc] using this

/-- a chain that breaks the bound, between any two points -/
theorem chain_of {n : ℕ} (hn : 1 ≤ n) {K : ℝ} (hK : 0 ≤ K) (h : ¬ Q.Bd n K) {u v : Y} (uv : u ≠ v) :
    ∃ x : ℕ → Y, x 0 = u ∧ x n = v ∧ ∀ i < n, K * Q.q (x i) (x (i + 1)) < Q.q u v := by
  unfold Bd at h
  push Not at h
  obtain ⟨x, M, hM, lt⟩ := h
  have M0 : 0 ≤ M := (Q.nonneg _ _).trans (hM 0 hn)
  have ne : x 0 ≠ x n := fun e => by
    rw [e, Q.self] at lt
    exact absurd lt (not_lt.2 (mul_nonneg hK M0))
  obtain ⟨f, κ, κ0, h1, h2, eq⟩ := Q.sim _ _ u v ne uv
  refine ⟨fun i => f (x i), h1, h2, fun i hi => ?_⟩
  rw [eq, ← h1, ← h2, eq, mul_left_comm]
  refine mul_lt_mul_of_pos_left ?_ κ0
  exact (mul_le_mul_of_nonneg_left (hM i hi) hK).trans_lt lt

theorem not_bd_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {K K' : ℝ} (hK : 0 < K) (hK' : 0 < K')
    (h : ¬ Q.Bd m K) (h' : ¬ Q.Bd n K') : ¬ Q.Bd (m * n) (K * K') := by
  intro b
  -- some chain of `m` steps that breaks the bound
  have ex := h
  unfold Bd at ex
  push Not at ex
  obtain ⟨x, M, hM, lt⟩ := ex
  -- every step is replaced by a chain
  have : ∀ i, ∃ y : ℕ → Y, y 0 = x i ∧ y n = x (i + 1) ∧
      ∀ j < n, K' * Q.q (y j) (y (j + 1)) ≤ Q.q (x i) (x (i + 1)) := by
    intro i
    by_cases e : x i = x (i + 1)
    · exact ⟨fun _ => x i, rfl, e, fun j _ => by rw [Q.self, mul_zero]; exact Q.nonneg _ _⟩
    · obtain ⟨y, h1, h2, h3⟩ := chain_of hn hK'.le h' e
      exact ⟨y, h1, h2, fun j hj => (h3 j hj).le⟩
  choose y y0 yn yM using this
  have n0 : 0 < n := hn
  have key := b (fun k => y (k / n) (k % n)) (M / K') fun k hk => by
    have k1 : k / n < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm] at hk)
    have k2 := Nat.mod_lt k n0
    have s1 := (yM (k / n) (k % n) k2).trans (hM _ k1)
    -- the next point of the long chain
    have next : y ((k + 1) / n) ((k + 1) % n) = y (k / n) (k % n + 1) := by
      by_cases e : k % n + 1 = n
      · have h1 : k + 1 = n * (k / n + 1) := by
          have := Nat.div_add_mod k n; rw [mul_add, mul_one]; omega
        rw [h1, Nat.mul_div_cancel_left _ n0, Nat.mul_mod_right, y0, e, yn]
      · have h1 : k + 1 = n * (k / n) + (k % n + 1) := by have := Nat.div_add_mod k n; omega
        have h2 : k % n + 1 < n := by omega
        have h3 : (k + 1) / n = k / n := by
          rw [h1, Nat.mul_add_div n0, Nat.div_eq_of_lt h2, add_zero]
        have h4 : (k + 1) % n = k % n + 1 := by
          rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt h2]
        rw [h3, h4]
    rw [next, le_div_iff₀ hK', mul_comm]
    exact s1
  have e0 : y (0 / n) (0 % n) = x 0 := by rw [Nat.zero_div, Nat.zero_mod, y0]
  have e1 : y (m * n / n) (m * n % n) = x m := by
    rw [Nat.mul_div_cancel _ n0, Nat.mul_mod_left, y0]
  beta_reduce at key
  rw [e0, e1] at key
  have : K * K' * (M / K') = K * M := by field_simp
  rw [this] at key
  exact absurd lt (not_lt.2 key)

/-! ### The chain constant -/

variable (Q)

/-- The least bound for chains of `n` steps -/
def F (n : ℕ) : ℝ := sInf {K | 0 ≤ K ∧ Q.Bd n K}

variable {Q}

/-- there are at least two points -/
def Two (_ : Kern Y) : Prop := ∃ u v : Y, u ≠ v

theorem bd_all {K : ℝ} (hK : 0 ≤ K) (h : Q.Bd 2 K) (n : ℕ) (hn : 1 ≤ n) : ∃ K', 0 ≤ K' ∧ Q.Bd n K' := by
  have : ∀ k : ℕ, Q.Bd (2 ^ k) (K ^ k) := by
    intro k
    induction k with
    | zero => simpa using Q.bd_one
    | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul h
  exact ⟨K ^ n, pow_nonneg hK n, (this n).down hn (Nat.lt_two_pow_self).le⟩

section finite

variable {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (fin : Q.Bd 2 K₀) (two : Q.Two)

include hK₀ fin

theorem bd_F {n : ℕ} (hn : 1 ≤ n) : Q.Bd n (Q.F n) := by
  intro x M hM
  have M0 : 0 ≤ M := (Q.nonneg _ _).trans (hM 0 hn)
  obtain ⟨K', h0, h1⟩ := bd_all hK₀ fin n hn
  have ne : {K | 0 ≤ K ∧ Q.Bd n K}.Nonempty := ⟨K', h0, h1⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨K, ⟨k0, k1⟩, k2⟩ := Real.lt_sInf_add_pos ne (ε := ε / (M + 1)) (by positivity)
  refine (k1 x M hM).trans ?_
  have : K * M ≤ (Q.F n + ε / (M + 1)) * M := mul_le_mul_of_nonneg_right k2.le M0
  refine this.trans ?_
  rw [add_mul]
  have : ε / (M + 1) * M ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

omit hK₀ fin in
theorem F_le {n : ℕ} {K : ℝ} (hK : 0 ≤ K) (h : Q.Bd n K) : Q.F n ≤ K :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hK, h⟩

omit hK₀ fin in
theorem not_bd {n : ℕ} {K : ℝ} (hK : 0 ≤ K) (h : K < Q.F n) : ¬ Q.Bd n K :=
  fun b => absurd (F_le hK b) (not_le.2 h)

include two

theorem one_le_F {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Q.F n := by
  obtain ⟨u, v, uv⟩ := two
  have h := bd_F hK₀ fin hn (fun i => if i = 0 then u else v) (Q.q u v) fun i _ => by
    by_cases hi : i = 0
    · rw [if_pos hi, if_neg (by omega)]
    · rw [if_neg hi, if_neg (by omega), Q.self]; exact Q.nonneg _ _
  rw [if_pos rfl, if_neg (by omega)] at h
  have p := Q.pos uv
  by_contra k
  push Not at k
  nlinarith

theorem F_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : Q.F (m * n) = Q.F m * Q.F n := by
  have f1 := one_le_F hK₀ fin two hm
  have f2 := one_le_F hK₀ fin two hn
  apply le_antisymm
  · exact F_le (by positivity) ((bd_F hK₀ fin hm).mul (bd_F hK₀ fin hn))
  · -- a little less than the product is no bound
    have mn : 1 ≤ m * n := Nat.mul_pos hm hn
    refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
    by_cases c0 : c ≤ 0
    · exact c0.trans (zero_le_one.trans (one_le_F hK₀ fin two mn))
    push Not at c0
    -- split `c = K K'`
    obtain ⟨r, r0, r1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ c < (r * Q.F m) * (r * Q.F n) := by
      have p : 0 < Q.F m * Q.F n := by positivity
      have h1 : c / (Q.F m * Q.F n) < 1 := (div_lt_one p).2 hc
      have h0 : 0 < c / (Q.F m * Q.F n) := div_pos c0 p
      obtain ⟨r, hr1, hr2⟩ := exists_between (show √(c / (Q.F m * Q.F n)) < 1 by
        rw [Real.sqrt_lt' one_pos]; simpa using h1)
      have r0 : 0 < r := (Real.sqrt_pos.2 h0).trans hr1
      refine ⟨r, r0, hr2, ?_⟩
      have := (Real.sqrt_lt' r0).1 hr1
      rw [div_lt_iff₀ p] at this
      nlinarith
    have b1 := not_bd (Q := Q) (n := m) (K := r * Q.F m) (by positivity) (by nlinarith)
    have b2 := not_bd (Q := Q) (n := n) (K := r * Q.F n) (by positivity) (by nlinarith)
    have b := not_bd_mul hm hn (by positivity) (by positivity) b1 b2
    by_contra k
    push Not at k
    exact b ((bd_F hK₀ fin mn).mono mn (k.le.trans hr.le))

theorem F_mono {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : Q.F m ≤ Q.F n :=
  F_le (zero_le_one.trans (one_le_F hK₀ fin two (hm.trans h)))
    ((bd_F hK₀ fin (hm.trans h)).down hm h)

theorem F_pow {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : Q.F (n ^ j) = Q.F n ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero]
    exact le_antisymm (F_le zero_le_one Q.bd_one) (one_le_F hK₀ fin two le_rfl)
  | succ j ih => rw [pow_succ, pow_succ, F_mul hK₀ fin two (Nat.pow_pos hn) hn, ih]

/-- **`F n = n^β` with `β = log₂ (F 2)`.** -/
theorem F_eq {n : ℕ} (hn : 1 ≤ n) : Q.F n = (n : ℝ) ^ Real.logb 2 (Q.F 2) := by
  have f1 := one_le_F hK₀ fin two hn
  have f2 := one_le_F hK₀ fin two (n := 2) (by norm_num)
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have lF2 : 0 ≤ Real.log (Q.F 2) := Real.log_nonneg f2
  -- compare the logarithms
  have key : Real.log (Q.F n) * Real.log 2 = Real.log n * Real.log (Q.F 2) := by
    have bound : ∀ j : ℕ, |Real.log (Q.F n) * Real.log 2 - Real.log n * Real.log (Q.F 2)| * j ≤
        Real.log 2 * Real.log (Q.F 2) := by
      intro j
      set k := Nat.log 2 (n ^ j) with hk
      have nj : n ^ j ≠ 0 := (Nat.pow_pos hn).ne'
      have k1 : 2 ^ k ≤ n ^ j := Nat.pow_log_le_self 2 nj
      have k2 : n ^ j < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self one_lt_two _
      have h1 := F_mono hK₀ fin two (Nat.pow_pos two_pos) k1
      have h2 := F_mono hK₀ fin two (Nat.pow_pos hn) k2.le
      rw [F_pow hK₀ fin two (n := 2) (by norm_num), F_pow hK₀ fin two hn] at h1
      rw [F_pow hK₀ fin two (n := 2) (by norm_num), F_pow hK₀ fin two hn] at h2
      have a1 : k * Real.log (Q.F 2) ≤ j * Real.log (Q.F n) := by
        have := Real.log_le_log (by positivity) h1
        rwa [Real.log_pow, Real.log_pow] at this
      have a2 : j * Real.log (Q.F n) ≤ (k + 1 : ℕ) * Real.log (Q.F 2) := by
        have := Real.log_le_log (by positivity) h2
        rwa [Real.log_pow, Real.log_pow] at this
      have b1 : k * Real.log 2 ≤ j * Real.log n := by
        have : ((2 : ℕ) ^ k : ℝ) ≤ (n : ℝ) ^ j := by exact_mod_cast k1
        have := Real.log_le_log (by positivity) this
        rw [Real.log_pow, Real.log_pow] at this
        exact_mod_cast this
      have b2 : j * Real.log n ≤ (k + 1 : ℕ) * Real.log 2 := by
        have : (n : ℝ) ^ j ≤ ((2 : ℕ) ^ (k + 1) : ℝ) := by exact_mod_cast k2.le
        have := Real.log_le_log (by positivity) this
        rw [Real.log_pow, Real.log_pow] at this
        exact_mod_cast this
      push_cast at a2 b2
      have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      rw [show |Real.log (Q.F n) * Real.log 2 - Real.log n * Real.log (Q.F 2)| * j =
        |(Real.log (Q.F n) * Real.log 2 - Real.log n * Real.log (Q.F 2)) * j| by
          rw [abs_mul, abs_of_nonneg j0], abs_le]
      constructor <;> nlinarith
    by_contra ne
    have p : 0 < |Real.log (Q.F n) * Real.log 2 - Real.log n * Real.log (Q.F 2)| :=
      abs_pos.2 (sub_ne_zero.2 ne)
    obtain ⟨j, hj⟩ := exists_nat_gt (Real.log 2 * Real.log (Q.F 2) /
      |Real.log (Q.F n) * Real.log 2 - Real.log n * Real.log (Q.F 2)|)
    rw [div_lt_iff₀ p] at hj
    have := bound j
    linarith
  have F0 : 0 < Q.F n := by linarith
  have n0 : (0 : ℝ) < n := by linarith
  rw [← Real.exp_log F0, Real.rpow_def_of_pos n0]
  congr 1
  unfold Real.logb
  field_simp
  exact key

end finite

/-! ### The metric -/

section metric

variable {K₀ : ℝ} (hK₀ : 0 ≤ K₀) (fin : Q.Bd 2 K₀) (two : Q.Two) (gt : 1 < Q.F 2)

/-- the exponent with `(F 2)^e = 2` -/
def expo (Q : Kern Y) : ℝ := (Real.logb 2 (Q.F 2))⁻¹

/-- `ρ = q^e` -/
def rho (Q : Kern Y) (x y : Y) : ℝ := Q.q x y ^ Q.expo

include gt

theorem beta_pos : 0 < Real.logb 2 (Q.F 2) := Real.logb_pos one_lt_two gt

theorem expo_pos : 0 < Q.expo := inv_pos.2 (beta_pos gt)

theorem rho_self (x : Y) : Q.rho x x = 0 := by
  unfold rho; rw [Q.self, Real.zero_rpow (expo_pos gt).ne']

omit gt in
theorem rho_nonneg (x y : Y) : 0 ≤ Q.rho x y := Real.rpow_nonneg (Q.nonneg x y) _

theorem rho_zero {x y : Y} : Q.rho x y = 0 ↔ x = y := by
  unfold rho
  rw [Real.rpow_eq_zero (Q.nonneg x y) (expo_pos gt).ne', Q.zero]

omit gt in
theorem rho_symm (x y : Y) : Q.rho x y = Q.rho y x := by unfold rho; rw [Q.symm]

include hK₀ fin two

theorem F_expo {n : ℕ} (hn : 1 ≤ n) : Q.F n ^ Q.expo = n := by
  rw [F_eq hK₀ fin two hn, ← Real.rpow_mul (Nat.cast_nonneg n)]
  unfold expo
  rw [mul_inv_cancel₀ (beta_pos gt).ne', Real.rpow_one]

/-- a chain of `n` steps, each shorter than `ρ/κ` for a given `κ < n` -/
theorem rho_chain {n : ℕ} (hn : 1 ≤ n) {κ : ℝ} (κ0 : 0 < κ) (κn : κ < n) {u v : Y} (uv : u ≠ v) :
    ∃ x : ℕ → Y, x 0 = u ∧ x n = v ∧ ∀ i < n, κ * Q.rho (x i) (x (i + 1)) < Q.rho u v := by
  have e0 := expo_pos gt
  have e' : (Q.expo)⁻¹ * Q.expo = 1 := inv_mul_cancel₀ e0.ne'
  have lt : κ ^ (Q.expo)⁻¹ < Q.F n := by
    have h1 : κ < Q.F n ^ Q.expo := by rw [F_expo hK₀ fin two gt hn]; exact κn
    have f1 := one_le_F hK₀ fin two hn
    have := Real.rpow_lt_rpow κ0.le h1 (inv_pos.2 e0)
    rwa [← Real.rpow_mul (by linarith), mul_inv_cancel₀ e0.ne', Real.rpow_one] at this
  obtain ⟨x, h1, h2, h3⟩ := chain_of hn (Real.rpow_nonneg κ0.le _)
    (not_bd (Real.rpow_nonneg κ0.le _) lt) uv
  refine ⟨x, h1, h2, fun i hi => ?_⟩
  have := Real.rpow_lt_rpow (mul_nonneg (Real.rpow_nonneg κ0.le _) (Q.nonneg _ _)) (h3 i hi) e0
  rwa [Real.mul_rpow (Real.rpow_nonneg κ0.le _) (Q.nonneg _ _), ← Real.rpow_mul κ0.le, e',
    Real.rpow_one] at this

/-- along a chain of `n` steps of length at most `M` -/
theorem rho_bd {n : ℕ} (hn : 1 ≤ n) (x : ℕ → Y) {M : ℝ} (hM : ∀ i < n, Q.rho (x i) (x (i + 1)) ≤ M) :
    Q.rho (x 0) (x n) ≤ n * M := by
  have e0 := expo_pos gt
  have M0 : 0 ≤ M := (rho_nonneg _ _).trans (hM 0 hn)
  have f1 := one_le_F hK₀ fin two hn
  have h := bd_F hK₀ fin hn x (M ^ (Q.expo)⁻¹) fun i hi => by
    have := Real.rpow_le_rpow (rho_nonneg _ _) (hM i hi) (inv_pos.2 e0).le
    unfold rho at this
    rwa [← Real.rpow_mul (Q.nonneg _ _), mul_inv_cancel₀ e0.ne', Real.rpow_one] at this
  have := Real.rpow_le_rpow (Q.nonneg _ _) h e0.le
  rwa [Real.mul_rpow (by linarith) (Real.rpow_nonneg M0 _), F_expo hK₀ fin two gt hn,
    ← Real.rpow_mul M0, inv_mul_cancel₀ e0.ne', Real.rpow_one] at this

/-- **The triangle inequality.** -/
theorem rho_tri (x z y : Y) : Q.rho x y ≤ Q.rho x z + Q.rho z y := by
  by_cases xz : x = z
  · rw [xz, rho_self gt, zero_add]
  by_cases zy : z = y
  · rw [zy, rho_self gt, add_zero]
  have A0 : 0 < Q.rho x z := lt_of_le_of_ne (rho_nonneg _ _) fun e => xz ((rho_zero gt).1 e.symm)
  have B0 : 0 < Q.rho z y := lt_of_le_of_ne (rho_nonneg _ _) fun e => zy ((rho_zero gt).1 e.symm)
  set A := Q.rho x z
  set B := Q.rho z y
  -- join a chain of `m` steps to one of `n` steps
  have join : ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n → ∀ {κ κ' M : ℝ}, 0 < κ → κ < m → 0 < κ' → κ' < n →
      A / κ ≤ M → B / κ' ≤ M → Q.rho x y ≤ (m + n : ℕ) * M := by
    intro m n hm hn κ κ' M k0 km k0' kn h1 h2
    obtain ⟨u, u0, um, us⟩ := rho_chain hK₀ fin two gt hm k0 km xz
    obtain ⟨v, v0, vn, vs⟩ := rho_chain hK₀ fin two gt hn k0' kn zy
    have := rho_bd hK₀ fin two gt (n := m + n) (by omega)
      (fun i => if i < m then u i else v (i - m)) (M := M) fun i hi => by
        by_cases c1 : i + 1 < m
        · rw [if_pos (by omega), if_pos c1]
          refine le_trans ?_ h1
          rw [le_div_iff₀ k0, mul_comm]; exact (us i (by omega)).le
        by_cases c2 : i < m
        · have e : i + 1 = m := by omega
          rw [if_pos c2, if_neg c1, e, Nat.sub_self, v0, ← um]
          refine le_trans ?_ h1
          rw [le_div_iff₀ k0, mul_comm]
          have := (us i c2).le
          rwa [e] at this
        · rw [if_neg c2, if_neg c1, show i + 1 - m = (i - m) + 1 by omega]
          refine le_trans ?_ h2
          rw [le_div_iff₀ k0', mul_comm]; exact (vs _ (by omega)).le
    rw [if_pos (by omega : 0 < m), if_neg (by omega), u0, Nat.add_sub_cancel_left, vn] at this
    exact this
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- `N` large, `m` just above `N A` and `n` just above `N B`
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ε)
  have N0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  set m := ⌊N * A⌋₊ + 1 with hm
  set n := ⌊N * B⌋₊ + 1 with hn
  have m1 : N * A < m := by rw [hm]; push_cast; exact Nat.lt_floor_add_one _
  have n1 : N * B < n := by rw [hn]; push_cast; exact Nat.lt_floor_add_one _
  have m2 : (m : ℝ) ≤ N * A + 1 := by
    rw [hm]; push_cast; linarith [Nat.floor_le (mul_pos N0 A0).le]
  have n2 : (n : ℝ) ≤ N * B + 1 := by
    rw [hn]; push_cast; linarith [Nat.floor_le (mul_pos N0 B0).le]
  have k := join (m := m) (n := n) (by omega) (by omega) (κ := N * A) (κ' := N * B) (M := 1 / N)
    (by positivity) m1 (by positivity) n1 (by
      rw [div_le_div_iff₀ (by positivity) N0]; linarith) (by
      rw [div_le_div_iff₀ (by positivity) N0]; linarith)
  refine k.trans ?_
  push_cast
  rw [mul_one_div, div_le_iff₀ N0]
  have : 4 < ε * N := by rwa [div_lt_iff₀ hε, mul_comm] at hN
  nlinarith

/-- **Points at a given part of the way.** -/
theorem rho_part {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (κ0 : 0 < κ) (κn : κ < n) {u v : Y} (uv : u ≠ v) :
    ∃ z, κ * Q.rho u z ≤ Q.rho u v ∧ κ * Q.rho z v ≤ (n - 1) * Q.rho u v := by
  obtain ⟨x, x0, xn, hx⟩ := rho_chain hK₀ fin two gt (by omega) κ0 κn uv
  refine ⟨x 1, ?_, ?_⟩
  · have := (hx 0 (by omega)).le
    rwa [x0] at this
  · have := rho_bd hK₀ fin two gt (n := n - 1) (by omega) (fun i => x (i + 1)) (M := Q.rho u v / κ)
      fun i hi => by
        rw [le_div_iff₀ κ0, mul_comm]; exact (hx (i + 1) (by omega)).le
    beta_reduce at this
    rw [show n - 1 + 1 = n by omega, xn, Nat.cast_sub (by omega), Nat.cast_one] at this
    calc κ * Q.rho (x 1) v ≤ κ * ((n - 1) * (Q.rho u v / κ)) := mul_le_mul_of_nonneg_left this κ0.le
      _ = _ := by field_simp

end metric

end Kern

end ChainLaw
