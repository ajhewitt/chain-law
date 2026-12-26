import Rankings.Proofs.Weight

/-!
# The Born rule

`Rankings.born_ranking` and `Rankings.powers`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw

namespace Excl.Ranking

variable {X : Type*} {E : Excl X} {a : X} {R : E.Ranking a}

theorem tie.symm {U V : E.From a} (h : R.tie U V) : R.tie V U := ⟨h.2, h.1⟩
theorem tie.trans {U V W : E.From a} (h : R.tie U V) (h' : R.tie V W) : R.tie U W :=
  ⟨R.trans h.1 h'.1, R.trans h'.2 h.2⟩
theorem gt.trans {U V W : E.From a} (h : R.gt U V) (h' : R.gt V W) : R.gt U W :=
  ⟨R.trans h.1 h'.1, fun k => h.2 (R.trans h'.1 k)⟩
theorem gt.tie {U V W : E.From a} (h : R.gt U V) (h' : R.tie V W) : R.gt U W :=
  ⟨R.trans h.1 h'.1, fun k => h.2 (R.trans h'.1 k)⟩

/-- (R1) for several states -/
theorem R1.eqv (h : R.R1) {y : X} {U V : E.Seq a y} (k : Seq.Eqv U V) : R.tie U.fr V.fr := by
  induction k with
  | refl U => exact ⟨R.refl _, R.refl _⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | ins P S xy xz zy i => exact h P S xy xz zy i

/-- (R2) for several steps -/
theorem R2.many (h : R.R2) {x y : X} (P : E.Seq a x) (L : E.Seq x y) (n : L.length ≠ 0) :
    R.gt P.fr (P.app L).fr := by
  revert n
  revert P
  refine Seq.ind (P := fun {x y} (L : E.Seq x y) => ∀ P : E.Seq a x, L.length ≠ 0 →
    R.gt P.fr (P.app L).fr) (fun x P n => absurd rfl n) (fun {x y z} k S ne ih P _ => ?_) L
  have h1 := h P k ne
  by_cases s : S.length = 0
  · cases S with
    | nil => rw [Seq.app_nil]; exact h1
    | cons _ _ _ S => exact absurd s (Nat.succ_ne_zero _)
  · have := ih (P.app (Seq.step k)) s
    rw [Seq.app_assoc] at this
    exact h1.trans this

end Excl.Ranking

namespace Herm

open Excl

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} (I : H.Inner) (big : H.Big)

include I big

omit [Scalars K] [NormedAlgebra ℝ K] I big in
/-- a sequence without steps is certain -/
theorem pi_len_zero {x y : Point (Submodule Kᵐᵒᵖ V)} (L : H.excl.Seq x y) (k : L.length = 0) :
    H.pi L = 1 := by
  cases L with
  | nil => rfl
  | cons _ _ _ S => exact absurd k (Nat.succ_ne_zero _)

/-- a detour of a weight as near to one as we like -/
theorem exists_detour (x : Point (Submodule Kᵐᵒᵖ V)) {μ : ℝ} (m0 : 0 < μ) (m1 : μ < 1) :
    ∃ L : H.excl.Seq x x, L.length ≠ 0 ∧ H.pi L = μ := by
  have s0 : 0 < √μ := Real.sqrt_pos.2 m0
  have s1 : √μ < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using m1
  obtain ⟨m, h, e, ne, -⟩ := exists_side I big x x s0 s1
  refine ⟨(Seq.step h).app (Seq.step fun k => h (H.excl.symm k)), ?_, ?_⟩
  · rw [Seq.length_app, Seq.length_step h ne]; omega
  · rw [pi_app, pi_step I, pi_step I, pr_comm m x, e, Real.mul_self_sqrt m0.le]

variable {a : Point (Submodule Kᵐᵒᵖ V)} {R : H.excl.Ranking a}

/-- **`Rankings.born_order`**: two rules give the order. -/
theorem born_a (h1 : R.R1) (h2 : R.R2) {U W : H.excl.From a} (h : H.pi W.2 < H.pi U.2) : R.gt U W := by
  obtain ⟨L, hL⟩ := turn I big U.2 W.2 h
  have e := pi_eqv I hL
  have n : L.length ≠ 0 := fun k => by
    have : H.pi W.2 = H.pi U.2 := by
      rw [e, pi_app]
      rw [pi_len_zero L k, mul_one]
    exact h.ne this
  exact (h2.many U.2 L n).tie (h1.eqv hL).symm

/-- **`Rankings.born_ranking`**: three rules leave only the Born ranking. -/
theorem born_b (t : R.Total) : (R.R1 ∧ R.R2 ∧ R.R3) ↔ H.IsBorn R := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have eq : ∀ U W : H.excl.From a, H.pi U.2 = H.pi W.2 → R.ge W U := by
      intro U W e
      by_contra k
      have g : R.gt U W := ⟨(t U W).resolve_right k, k⟩
      obtain ⟨L, n, hL⟩ := h3 U.2 W g
      have lt : H.pi (U.2.app L) < H.pi W.2 := by
        rw [pi_app, ← e]
        exact mul_lt_of_lt_one_right (pi_pos I _) (pi_lt_one I L n)
      exact (born_a I big h1 h2 (U := W) (W := ⟨_, U.2.app L⟩) lt).2 hL
    intro U W
    constructor
    · intro g
      by_contra k
      push Not at k
      exact (born_a I big h1 h2 k).2 g
    · intro g
      rcases g.lt_or_eq with k | k
      · exact (born_a I big h1 h2 k).1
      · exact eq W U k
  · intro B
    refine ⟨fun P S xy xz zy i => ?_, fun P h ne => ?_, fun U W g => ?_⟩
    · have := pi_eqv I (Seq.Eqv.ins P S xy xz zy i)
      exact ⟨(B _ _).2 this.ge, (B _ _).2 this.le⟩
    · have : H.pi (P.app (Seq.step h)) < H.pi P := by
        rw [pi_app, pi_step I]
        exact mul_lt_of_lt_one_right (pi_pos I _) (pr_lt_one I ne)
      exact ⟨(B _ _).2 this.le, fun k => absurd ((B _ _).1 k) (not_le.2 this)⟩
    · have lt : H.pi W.2 < H.pi U := by
        by_contra k; push Not at k; exact g.2 ((B _ _).2 k)
      have p0 := pi_pos I U
      have p1 := pi_pos I W.2
      obtain ⟨L, n, e⟩ := exists_detour I big _ (μ := H.pi W.2 / H.pi U) (by positivity)
        ((div_lt_one p0).2 lt)
      refine ⟨L, n, (B _ _).2 ?_⟩
      show _ ≤ H.pi (U.app L)
      rw [pi_app, e, mul_div_cancel₀ _ p0.ne']

/-! ### With numbers -/

omit I big [Scalars K] [NormedAlgebra ℝ K] [StarRing K] in
/-- numbers whose powers are ordered alike -/
theorem rpow_of_order {A B P Q : ℝ} (hA : 0 < A) (hP : 0 < P) (hQ : 0 < Q)
    (h1 : ∀ n m : ℕ, n * A < m * P → n * B ≤ m * Q) (h2 : ∀ n m : ℕ, m * P < n * A → m * Q ≤ n * B) :
    B * P = A * Q := by
  have key : ∀ {A B P Q : ℝ}, 0 < A → 0 < P → 0 < Q → (∀ n m : ℕ, n * A < m * P → n * B ≤ m * Q) →
      B * P ≤ A * Q := by
    intro A B P Q hA hP hQ h
    by_contra k
    push Not at k
    -- a rational number between `A/P` and `B/Q`
    have lt : A / P < B / Q := by rw [div_lt_div_iff₀ hP hQ]; exact k
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn lt
    have q0 : (0 : ℝ) < q := (by positivity : 0 < A / P).trans q1
    have q0 : 0 < q := by exact_mod_cast q0
    have d0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    have e : (q : ℝ) = q.num.toNat / q.den := by
      have h3 : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.2 q0).le
      have h4 : ((q.num.toNat : ℤ) : ℝ) = (q.num : ℝ) := by rw [h3]
      rw [← Int.cast_natCast (R := ℝ), h4]
      exact_mod_cast (Rat.num_div_den q).symm
    rw [e] at q1 q2
    have h5 := h q.den q.num.toNat (by
      rw [div_lt_div_iff₀ hP d0] at q1; linarith)
    rw [div_lt_div_iff₀ d0 hQ] at q2
    linarith
  refine le_antisymm (key hA hP hQ h1) ?_
  by_cases B0 : 0 < B
  · have := key (A := P) (B := Q) (P := A) (Q := B) hP hA B0 fun n m h => h2 m n h
    linarith
  · -- then `Q` would be bounded
    exfalso
    push Not at B0
    obtain ⟨n, hn⟩ := exists_nat_gt (P / A)
    have h3 := h2 n 1 (by rw [div_lt_iff₀ hA] at hn; push_cast; linarith)
    push_cast at h3
    have : (n : ℝ) * B ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) B0
    linarith

/-- **`Rankings.powers`**: numbers below one with the chain law are a power of the Born weight. -/
theorem numbers {g : Point (Submodule Kᵐᵒᵖ V) → Point (Submodule Kᵐᵒᵖ V) → ℝ}
    (pos : ∀ {x y}, ¬ H.excl.perp x y → 0 < g x y) (le : ∀ {x y}, ¬ H.excl.perp x y → g x y ≤ 1)
    (one : ∀ {x y}, ¬ H.excl.perp x y → g x y = 1 → x = y)
    (chain : ∀ {x z y}, ¬ H.excl.perp x y → ¬ H.excl.perp x z → ¬ H.excl.perp z y →
      H.excl.Implied x z y → g x y = g x z * g z y) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ {x y}, ¬ H.excl.perp x y → g x y = H.pr x y ^ κ := by
  -- the values of sequences
  have self : ∀ x, g x x = 1 := fun x => by
    have h := H.excl.irrefl x
    have := chain h h h (Or.inl rfl)
    exact (mul_eq_left₀ (pos h).ne').1 this.symm
  let G : ∀ {x y}, H.excl.Seq x y → ℝ := fun U => U.val g
  have Gapp : ∀ {x y z} (U : H.excl.Seq x y) (W : H.excl.Seq y z), G (U.app W) = G U * G W :=
    fun U W => (Seq.val_app _ _ _).trans (mul_comm _ _)
  have Gstep : ∀ {x y} (h : ¬ H.excl.perp x y), G (Seq.step h) = g x y := fun h => Seq.val_step _ _ self
  have Geqv : ∀ {x y} {U W : H.excl.Seq x y}, Seq.Eqv U W → G U = G W := fun h =>
    h.val g self fun h1 h2 h3 i => by rw [chain h1 h2 h3 i, mul_comm]
  have Gpos : ∀ {x y} (U : H.excl.Seq x y), 0 < G U := by
    intro x y U
    induction U with
    | nil => exact one_pos
    | cons x ne h S ih => exact mul_pos ih (pos h)
  have Gle : ∀ {x y} (U : H.excl.Seq x y), G U ≤ 1 := by
    intro x y U
    induction U with
    | nil => exact le_rfl
    | cons x ne h S ih => exact mul_le_one₀ ih (pos h).le (le h)
  have Glt : ∀ {x y} (U : H.excl.Seq x y), U.length ≠ 0 → G U < 1 := by
    intro x y U n
    cases U with
    | nil => exact absurd rfl n
    | cons _ ne h S =>
      show G S * g _ _ < 1
      have h1 := Gle S
      have h2 := pos h
      have h3 : g _ _ < 1 := lt_of_le_of_ne (le h) fun e => ne (one h e)
      nlinarith
  -- the order of the weights
  have ord : ∀ {x y z} (U : H.excl.Seq x y) (W : H.excl.Seq x z), H.pi W < H.pi U → G W < G U := by
    intro x y z U W h
    obtain ⟨L, hL⟩ := turn I big U W h
    have e := pi_eqv I hL
    have n : L.length ≠ 0 := fun k => by
      rw [pi_app, pi_len_zero L k, mul_one] at e; exact h.ne e
    rw [Geqv hL, Gapp]
    exact mul_lt_of_lt_one_right (Gpos U) (Glt L n)
  have pow_val : ∀ {x} (L : H.excl.Seq x x) (n : ℕ), H.pi (L.pow n) = H.pi L ^ n ∧ G (L.pow n) = G L ^ n := by
    intro x L n
    induction n with
    | zero => exact ⟨(pow_zero _).symm, (pow_zero _).symm⟩
    | succ n ih =>
      show H.pi (L.app (L.pow n)) = _ ∧ G (L.app (L.pow n)) = _
      rw [pi_app, Gapp, ih.1, ih.2, pow_succ, pow_succ]
      exact ⟨mul_comm _ _, mul_comm _ _⟩
  obtain ⟨a, a0, ha⟩ : ∃ a : V, a ≠ 0 ∧ H.form a a = 1 := by
    obtain ⟨t, t0, -⟩ := big 0 0
    obtain ⟨u, hu, -⟩ := exists_unit I t0
    exact ⟨u, unit_ne hu, unit_form I hu⟩
  set o := line K a a0
  -- one detour fixes the power
  obtain ⟨L₀, n0, e0⟩ := exists_detour I big o (μ := 1 / 2) (by norm_num) (by norm_num)
  have P0 : 0 < -Real.log (H.pi L₀) := neg_pos.2 (Real.log_neg (pi_pos I _) (pi_lt_one I _ n0))
  have Q0 : 0 < -Real.log (G L₀) := neg_pos.2 (Real.log_neg (Gpos _) (Glt _ n0))
  set κ := Real.log (G L₀) / Real.log (H.pi L₀) with hκ
  have κ0 : 0 < κ := div_pos_of_neg_of_neg (by linarith) (by linarith)
  have returns : ∀ L : H.excl.Seq o o, L.length ≠ 0 → Real.log (G L) = κ * Real.log (H.pi L) := by
    intro L n
    have A0 : 0 < -Real.log (H.pi L) := neg_pos.2 (Real.log_neg (pi_pos I _) (pi_lt_one I _ n))
    have cmp : ∀ (L L' : H.excl.Seq o o) (n m : ℕ),
        n * -Real.log (H.pi L) < m * -Real.log (H.pi L') → n * -Real.log (G L) ≤ m * -Real.log (G L') := by
      intro L L' n m h
      have h1 : H.pi (L'.pow m) < H.pi (L.pow n) := by
        rw [(pow_val _ _).1, (pow_val _ _).1, ← Real.log_lt_log_iff (pow_pos (pi_pos I _) _)
          (pow_pos (pi_pos I _) _), Real.log_pow, Real.log_pow]
        linarith
      have h2 := ord _ _ h1
      rw [(pow_val _ _).2, (pow_val _ _).2, ← Real.log_lt_log_iff (pow_pos (Gpos _) _)
        (pow_pos (Gpos _) _), Real.log_pow, Real.log_pow] at h2
      linarith
    have := rpow_of_order A0 P0 Q0 (fun n m h => cmp L L₀ n m h) fun n m h => cmp L₀ L m n h
    rw [hκ, div_mul_eq_mul_div, eq_div_iff (by linarith)]
    linarith
  -- detours near one
  have near : ∀ (x : Point (Submodule Kᵐᵒᵖ V)) {η : ℝ}, η < 1 → ∃ L : H.excl.Seq x x, L.length ≠ 0 ∧ η < G L := by
    intro x η h1
    by_cases η0 : η ≤ 0
    · obtain ⟨L, n, -⟩ := exists_detour I big x (μ := 1 / 2) (by norm_num) (by norm_num)
      exact ⟨L, n, η0.trans_lt (Gpos L)⟩
    push Not at η0
    obtain ⟨L₁, n1, e1⟩ := exists_detour I big x (μ := 1 / 2) (by norm_num) (by norm_num)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (Gpos L₁) h1
    have k0 : k ≠ 0 := by
      rintro rfl; rw [pow_zero] at hk; exact absurd (Gle L₁) (not_le.2 hk)
    -- a detour whose `k`-th power is more probable than `L₁`
    obtain ⟨μ, m1, m2⟩ : ∃ μ : ℝ, (0 < μ ∧ μ < 1) ∧ 1 / 2 < μ ^ k := by
      have c : ContinuousAt (fun μ : ℝ => μ ^ k) 1 := (continuous_pow k).continuousAt
      have : ∀ᶠ μ in nhds (1 : ℝ), 1 / 2 < μ ^ k := c.eventually (lt_mem_nhds (by norm_num))
      obtain ⟨δ, d0, h⟩ := Metric.eventually_nhds_iff.1 this
      refine ⟨1 - min (δ / 2) (1 / 2), ⟨?_, ?_⟩, h ?_⟩
      · have := min_le_right (δ / 2) (1 / 2); linarith
      · have : 0 < min (δ / 2) (1 / 2) := by positivity
        linarith
      · have h1 : 0 < min (δ / 2) (1 / 2) := by positivity
        have h2 := min_le_left (δ / 2) (1 / 2)
        rw [Real.dist_eq, show 1 - min (δ / 2) (1 / 2) - 1 = -min (δ / 2) (1 / 2) by ring, abs_neg,
          abs_of_pos h1]
        linarith
    obtain ⟨L, n, e⟩ := exists_detour I big x m1.1 m1.2
    refine ⟨L, n, ?_⟩
    have := ord (L.pow k) L₁ (by rw [(pow_val _ _).1, e, e1]; exact m2)
    rw [(pow_val _ _).2] at this
    exact lt_of_pow_lt_pow_left₀ k (Gpos L).le (hk.trans this)
  -- sequences of the same weight have the same value
  have same : ∀ {y z} (U : H.excl.Seq o y) (W : H.excl.Seq o z), H.pi U = H.pi W → G U ≤ G W := by
    intro y z U W e
    by_contra k
    push Not at k
    obtain ⟨L, n, hL⟩ := near y (η := G W / G U) ((div_lt_one (Gpos U)).2 k)
    rw [div_lt_iff₀ (Gpos U)] at hL
    have := ord W (U.app L) (by
      rw [pi_app, ← e]; exact mul_lt_of_lt_one_right (pi_pos I _) (pi_lt_one I L n))
    rw [Gapp] at this
    linarith
  have all : ∀ {y} (U : H.excl.Seq o y), Real.log (G U) = κ * Real.log (H.pi U) := by
    intro y U
    by_cases n : U.length = 0
    · cases U with
      | nil => show Real.log 1 = κ * Real.log 1; rw [Real.log_one, mul_zero]
      | cons _ _ _ S => exact absurd n (Nat.succ_ne_zero _)
    · obtain ⟨L, n', e⟩ := exists_detour I big o (pi_pos I U) (pi_lt_one I U n)
      rw [le_antisymm (same U L e.symm) (same L U e), returns L n', e]
  refine ⟨κ, κ0, fun {x y} h => ?_⟩
  obtain ⟨U⟩ := exists_seq (H := H) big o x
  have h1 := all (U.app (Seq.step h))
  rw [Gapp, Gstep, pi_app, pi_step I, Real.log_mul (Gpos U).ne' (pos h).ne',
    Real.log_mul (pi_pos I U).ne' (pr_pos I h).ne', all U] at h1
  have h2 : Real.log (g x y) = κ * Real.log (H.pr x y) := by linarith
  rw [Real.rpow_def_of_pos (pr_pos I h), mul_comm, ← h2, Real.exp_log (pos h)]

end Herm

end ChainLaw
