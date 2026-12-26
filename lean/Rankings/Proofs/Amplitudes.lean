import Rankings.Proofs.Cancel
import Rankings.Proofs.Group
import Rankings.Proofs.Ore

/-!
# Sequences with the same amplitude

`Rankings.returns_as_numbers`, `Rankings.amplitudes`, `Rankings.returns` and `Rankings.dimension_three`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open Excl

section ring

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] (H : Herm D V)

/-- any two states are joined by a sequence -/
theorem exists_ways (big : H.Big) (x y : Point (Submodule Dᵐᵒᵖ V)) : Nonempty (H.excl.Seq x y) := by
  by_cases h : H.excl.perp x y
  · obtain ⟨u, hu, rfl⟩ := exists_line x
    obtain ⟨v, hv, rfl⟩ := exists_line y
    rw [H.perp_line] at h
    have h1 : H.form u (u + v) ≠ 0 := by rw [H.add_right, h, add_zero]; exact H.q_ne hu
    have h2 : H.form (u + v) v ≠ 0 := by rw [H.add_left, h, zero_add]; exact H.q_ne hv
    exact ⟨(Seq.step (y := line D (u + v) (ne_left H h2)) (by rw [H.perp_line]; exact h1)).app
      (Seq.step (by rw [H.perp_line]; exact h2))⟩
  · exact ⟨Seq.step h⟩

variable {H} {r : Point (Submodule Dᵐᵒᵖ V) → V} (hr : Reps r)

omit [StarRing D] in
theorem Reps.ne (hr : Reps r) (x : Point (Submodule Dᵐᵒᵖ V)) : r x ≠ 0 := (hr x).2

theorem Reps.line (hr : Reps r) (x : Point (Submodule Dᵐᵒᵖ V)) : x = ChainLaw.line D (r x) (hr x).2 := by
  obtain ⟨v, hv, e⟩ := exists_line x
  obtain ⟨h1, h2⟩ := hr x
  have h1' : r x ∈ (ChainLaw.line D v hv).1 := by rw [← e]; exact h1
  obtain ⟨a, k⟩ := Submodule.mem_span_singleton.1 h1'
  have a0 : a.unop ≠ 0 := fun k' => h2 (by rw [← k, ← MulOpposite.op_unop a, k', smul_zero'])
  have h3 := line_smul (D := D) hv a0
  refine e.trans (h3.symm.trans ?_)
  congr 1

include hr

theorem Reps.form_ne {x y : Point (Submodule Dᵐᵒᵖ V)} (h : ¬ H.excl.perp x y) : H.form (r y) (r x) ≠ 0 := by
  rw [hr.line x, hr.line y, H.perp_line] at h
  exact fun k => h (H.symm0 k)

theorem amp_self (x : Point (Submodule Dᵐᵒᵖ V)) : H.co (r x) (r x) = 1 := H.co_self (hr.ne x)

/-- to pass through an implied state does not change the amplitude -/
theorem amp_implied {x z y : Point (Submodule Dᵐᵒᵖ V)} (i : H.excl.Implied x z y) :
    H.co (r y) (r z) * H.co (r z) (r x) = H.co (r y) (r x) := by
  rw [hr.line x, hr.line y, hr.line z, implied_iff] at i
  unfold co; rw [← i]; simp only [mul_assoc]

theorem amp_eqv {x y : Point (Submodule Dᵐᵒᵖ V)} {U W : H.excl.Seq x y} (h : Seq.Eqv U W) :
    H.amp r U = H.amp r W :=
  h.val _ (amp_self hr) fun _ _ _ i => amp_implied hr i

omit hr in
theorem amp_app {x y z : Point (Submodule Dᵐᵒᵖ V)} (U : H.excl.Seq x y) (W : H.excl.Seq y z) :
    H.amp r (U.app W) = H.amp r W * H.amp r U := Seq.val_app _ _ _

theorem amp_step {x y : Point (Submodule Dᵐᵒᵖ V)} (h : ¬ H.excl.perp x y) :
    H.amp r (Seq.step h) = H.co (r y) (r x) := Seq.val_step _ _ (amp_self hr)

theorem amp_ne {x y : Point (Submodule Dᵐᵒᵖ V)} (U : H.excl.Seq x y) : H.amp r U ≠ 0 := by
  induction U with
  | nil => exact one_ne_zero
  | cons x ne h S ih => exact mul_ne_zero ih (H.co_ne (hr.form_ne h))

/-- **the amplitude depends only on the vectors at the ends** -/
theorem amp_ends {r' : Point (Submodule Dᵐᵒᵖ V) → V} (hr' : Reps r') {x y : Point (Submodule Dᵐᵒᵖ V)}
    (U : H.excl.Seq x y) (ex : r x = r' x) (ey : r y = r' y) : H.amp r U = H.amp r' U := by
  -- the vectors of two choices differ by factors
  have f : ∀ x, ∃ a : D, a ≠ 0 ∧ r' x = r x <• a := fun x =>
    line_eq (hr'.ne x) (hr.ne x) ((hr'.line x).symm.trans (hr.line x))
  choose l l0 hl using f
  have key : ∀ {x y : Point (Submodule Dᵐᵒᵖ V)} (U : H.excl.Seq x y), H.amp r' U = (l y)⁻¹ * H.amp r U * l x := by
    intro x y U
    induction U with
    | nil x => show (1 : D) = (l x)⁻¹ * 1 * l x; rw [mul_one, inv_mul_cancel₀ (l0 x)]
    | cons x ne h S ih =>
      rename_i y z
      show H.amp r' S * H.co (r' y) (r' x) = (l z)⁻¹ * (H.amp r S * H.co (r y) (r x)) * l x
      have q := H.q_ne (hr.ne y)
      have s := star_ne_zero.2 (l0 y)
      rw [ih, hl y, hl x]
      unfold co
      rw [H.q_smul, H.smul_left, H.smul_right, mul_inv_rev, mul_inv_rev]
      have e : l y * ((l y)⁻¹ * ((H.q (r y))⁻¹ * (star (l y))⁻¹) * (star (l y) * (H.form (r y) (r x) * l x))) =
          (H.q (r y))⁻¹ * H.form (r y) (r x) * l x := by
        simp only [mul_assoc]
        rw [mul_inv_cancel_left₀ (l0 y), inv_mul_cancel_left₀ s]
      calc _ = (l z)⁻¹ * H.amp r S * (l y * ((l y)⁻¹ * ((H.q (r y))⁻¹ * (star (l y))⁻¹) *
            (star (l y) * (H.form (r y) (r x) * l x)))) := by simp only [mul_assoc]
        _ = _ := by rw [e]; simp only [mul_assoc]
  have hx : l x = 1 := by
    have := hl x
    rw [← ex] at this
    by_contra k
    have h1 : r x <• (l x - 1) = 0 := by
      rw [MulOpposite.op_sub, sub_smul, ← this, MulOpposite.op_one, one_smul, sub_self]
    exact smul_ne (hr.ne x) (sub_ne_zero.2 k) h1
  have hy : l y = 1 := by
    have := hl y
    rw [← ey] at this
    by_contra k
    have h1 : r y <• (l y - 1) = 0 := by
      rw [MulOpposite.op_sub, sub_smul, ← this, MulOpposite.op_one, one_smul, sub_self]
    exact smul_ne (hr.ne y) (sub_ne_zero.2 k) h1
  rw [key U, hx, hy, inv_one, one_mul, mul_one]

variable (big : H.Big)

include big

/-- **`Rankings.returns_as_numbers`**: every value of the returns that allows implied states to be inserted is a
    homomorphism of the amplitude. -/
theorem value_amp {a : Point (Submodule Dᵐᵒᵖ V)} {Γ : Type*} [Group Γ] (φ : H.excl.Seq a a → Γ)
    (mul : ∀ U W, φ (U.app W) = φ W * φ U) (eqv : ∀ {U W : H.excl.Seq a a}, Seq.Eqv U W → φ U = φ W) :
    ∃ c : D → Γ, (∀ s t, s ≠ 0 → t ≠ 0 → c (s * t) = c s * c t) ∧ ∀ U, φ U = c (H.amp r U) := by
  classical
  obtain ⟨ω, self, imp, val⟩ := exists_values φ mul eqv (H.exists_ways big) fun A B => H.ore big A B
  -- the values as a function of vectors
  let ω' : V → V → Γ := fun u v => if h : u ≠ 0 ∧ v ≠ 0 then ω (line D v h.2) (line D u h.1) else 1
  have hω : ∀ {u v : V} (hu : u ≠ 0) (hv : v ≠ 0), ω' u v = ω (line D v hv) (line D u hu) :=
    fun hu hv => dif_pos ⟨hu, hv⟩
  have hω0 : ∀ {u v : V}, ¬ (u ≠ 0 ∧ v ≠ 0) → ω' u v = 1 := fun h => dif_neg h
  have S : H.Steps ω' := by
    refine ⟨fun u v s hs => ?_, fun u v s hs => ?_, fun u hu => ?_, fun u f v h1 h2 h3 => ?_⟩
    · by_cases h : u ≠ 0 ∧ v ≠ 0
      · rw [hω (smul_ne h.1 hs) h.2, hω h.1 h.2, line_smul h.1 hs]
      · rw [hω0 h, hω0 fun k => h ⟨fun k' => k.1 (by rw [k']; exact smul_zero _), k.2⟩]
    · by_cases h : u ≠ 0 ∧ v ≠ 0
      · rw [hω h.1 (smul_ne h.2 hs), hω h.1 h.2, line_smul h.2 hs]
      · rw [hω0 h, hω0 fun k => h ⟨k.1, fun k' => k.2 (by rw [k']; exact smul_zero _)⟩]
    · rw [hω hu hu, self]
    · have u0 := H.ne_left h1
      have f0 := H.ne_right h1
      have e1 : H.form u v = H.form u f := by rw [H.sub_right] at h2; exact sub_eq_zero.1 h2
      have e2 : H.form f v = H.q f := by rw [H.sub_right] at h3; exact sub_eq_zero.1 h3
      have uv : H.form u v ≠ 0 := by rw [e1]; exact h1
      have fv : H.form f v ≠ 0 := by rw [e2]; exact H.q_ne f0
      have v0 := H.ne_right uv
      rw [hω u0 v0, hω u0 f0, hω f0 v0]
      refine (imp (ne_perp uv) (ne_perp fv) (ne_perp h1) ((implied_iff f0 v0 u0).2 ?_)).symm
      rw [e1, e2, mul_assoc, inv_mul_cancel₀ (H.q_ne f0), mul_one]
  obtain ⟨c, N, cmul, Nmul, -, -, hN⟩ := S.weights big (hr.ne a)
  have c1 : c 1 = 1 := by
    have := cmul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this; exact left_eq_mul.1 this
  -- along a sequence the weights cancel
  have along : ∀ {x y : Point (Submodule Dᵐᵒᵖ V)} (U : H.excl.Seq x y),
      U.val ω = N (r y) * c (H.amp r U) * (N (r x))⁻¹ := by
    intro x y U
    induction U with
    | nil x => show (1 : Γ) = N (r x) * c 1 * (N (r x))⁻¹; rw [c1, mul_one, mul_inv_cancel]
    | cons x ne h S ih =>
      rename_i y z
      have f := hr.form_ne h
      show S.val ω * ω x y = N (r z) * c (H.amp r S * H.co (r y) (r x)) * (N (r x))⁻¹
      have e : ω x y = N (r y) * c (H.co (r y) (r x)) * (N (r x))⁻¹ := by
        rw [← Nmul _ _ (hr.ne y) (H.co_ne f), ← hN _ _ f, hω (hr.ne y) (hr.ne x), ← hr.line, ← hr.line]
      rw [ih, e, cmul _ _ (amp_ne hr S) (H.co_ne f)]
      group
  -- conjugate by the weight at the base point
  refine ⟨fun s => N (r a) * c s * (N (r a))⁻¹, fun s t hs ht => ?_, fun U => ?_⟩
  · show N (r a) * c (s * t) * (N (r a))⁻¹ = N (r a) * c s * (N (r a))⁻¹ * (N (r a) * c t * (N (r a))⁻¹)
    rw [cmul s t hs ht]; group
  · rw [val U, along U]

/-- **Returns with the same amplitude are related** by every equivalence relation that allows implied
    states to be inserted and common parts to be cancelled. -/
theorem rel_of_amp {a : Point (Submodule Dᵐᵒᵖ V)} {R : H.excl.Seq a a → H.excl.Seq a a → Prop}
    (h : H.excl.Rel a R) {U W : H.excl.Seq a a} (e : H.amp r U = H.amp r W) : R U W := by
  have ore : ∀ U W : H.excl.Seq a a, ∃ A B : H.excl.Seq a a, Seq.Eqv (U.app A) (W.app B) := by
    intro U W
    obtain ⟨t, A, B, k⟩ := H.ore big U W
    obtain ⟨G⟩ := H.exists_ways big t a
    exact ⟨A.app G, B.app G, by rw [← Seq.app_assoc, ← Seq.app_assoc]; exact k.right G⟩
  obtain ⟨Γ, _, φ, mul, sep⟩ := h.exists_group ore
  obtain ⟨c, -, hc⟩ := value_amp hr big φ mul fun k => (sep _ _).2 (h.of_eqv k)
  rw [← sep, hc, hc, e]

omit big in
/-- the relation "the same amplitude" allows both -/
theorem amp_rel (a : Point (Submodule Dᵐᵒᵖ V)) :
    H.excl.Rel a fun U W => H.amp r U = H.amp r W where
  refl _ := rfl
  symm h := h.symm
  trans h h' := h.trans h'
  ins P S xy xz zy i := amp_eqv hr (.ins P S xy xz zy i)
  right U V W := by rw [amp_app, amp_app]; exact (mul_right_inj' (amp_ne hr W)).symm
  left U V W := by rw [amp_app, amp_app]; exact (mul_left_inj' (amp_ne hr W)).symm

/-- **`Rankings.dimension_three`**: over every division ring and in dimension at least three, returns
    have the same amplitude if and only if they are related by the smallest equivalence relation that
    allows implied states to be inserted and common parts to be cancelled. -/
theorem amp_iff_least (a : Point (Submodule Dᵐᵒᵖ V)) (U W : H.excl.Seq a a) :
    H.amp r U = H.amp r W ↔ ∀ R, H.excl.Rel a R → R U W :=
  ⟨fun e _ h => rel_of_amp hr big h e, fun h => h _ (amp_rel hr a)⟩

end ring

/-! ### Real, complex and quaternionic amplitudes -/

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} (I : H.Inner)

omit [Scalars K] [NormedAlgebra ℝ K] in
theorem Units.reps {r : Point (Submodule Kᵐᵒᵖ V) → V} (h : H.Units r) : Reps r := fun x =>
  ⟨(h x).1, fun k => by have := (h x).2; rw [k, H.zero_right] at this; exact zero_ne_one this⟩

include I in
theorem exists_units : ∃ r : Point (Submodule Kᵐᵒᵖ V) → V, H.Units r := by
  have : ∀ x : Point (Submodule Kᵐᵒᵖ V), ∃ u, u ∈ x.1 ∧ H.form u u = 1 := fun x => by
    obtain ⟨u, hu, h1, rfl⟩ := exists_uline I x
    exact ⟨u, Submodule.mem_span_singleton_self _, h1⟩
  choose r hr using this
  exact ⟨r, hr⟩

variable {r : Point (Submodule Kᵐᵒᵖ V) → V} (hr : H.Units r)

include hr

omit [Scalars K] [NormedAlgebra ℝ K] in
/-- for unit vectors the amplitude is a product of inner products -/
theorem amp_units {x y : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) :
    H.amp r U = U.val fun x y => H.form (r y) (r x) := by
  have : (fun x y => H.co (r y) (r x)) = fun x y => H.form (r y) (r x) := by
    funext x y
    unfold co; rw [show H.q (r y) = 1 from (hr y).2, inv_one, one_mul]
  unfold amp; rw [this]

/-- **`π(U) = |τ_U|²`** -/
theorem pi_amp {x y : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) : H.pi U = ‖H.amp r U‖ ^ 2 := by
  rw [amp_units hr]
  induction U with
  | nil => show (1 : ℝ) = ‖(1 : K)‖ ^ 2; rw [norm_one, one_pow]
  | cons x ne h S ih =>
    rename_i y z
    show H.pi S * H.pr x y = ‖S.val _ * H.form (r y) (r x)‖ ^ 2
    rw [norm_mul, mul_pow, ih]
    congr 1
    conv_lhs => rw [hr.reps.line x, hr.reps.line y]
    rw [pr_comm, pr_line, wt_unit (hr y).2 (hr x).2]

omit [NormedAlgebra ℝ K] [Scalars K] in
/-- the amplitude of a sequence read backwards -/
theorem amp_rev {x y : Point (Submodule Kᵐᵒᵖ V)} (U : H.excl.Seq x y) : H.amp r U.rev = star (H.amp r U) := by
  induction U with
  | nil => exact (star_one K).symm
  | cons x ne h S ih =>
    rename_i y z
    have h' : ¬ H.excl.perp y x := fun k => h (H.excl.symm k)
    have e1 : (Seq.cons x ne h S).rev = S.rev.app (Seq.step h') := by rw [Seq.step_ne h' ne.symm]; rfl
    have e2 : ∀ x y, H.co (r y) (r x) = H.form (r y) (r x) := fun x y => by
      unfold co; rw [show H.q (r y) = 1 from (hr y).2, inv_one, one_mul]
    rw [e1, amp_app, ih, amp_step hr.reps, e2]
    show _ = star (H.amp r S * H.co (r y) (r x))
    rw [star_mul, e2, ← H.symm]

variable (big : H.Big4)

include I big

/-- **`Rankings.amplitudes`**: in dimension at least four, two sequences with the same ends have the same amplitude if
    and only if one turns into the other by inserting and deleting implied states. -/
theorem same_amplitude {x y : Point (Submodule Kᵐᵒᵖ V)} (U W : H.excl.Seq x y) :
    H.amp r U = H.amp r W ↔ Seq.Eqv U W := by
  refine ⟨fun e => ?_, amp_eqv hr.reps⟩
  obtain ⟨R⟩ := exists_seq (H := H) big.big y x
  have h : H.excl.Rel x Seq.Eqv :=
    { refl := .refl
      symm := .symm
      trans := .trans
      ins := .ins
      right := fun _ _ W => ⟨fun k => k.right W, cancel_right I big W⟩
      left := fun _ _ W => ⟨fun k => k.left W, cancel_left I big W⟩ }
  refine cancel_right I big R (rel_of_amp hr.reps big.big h ?_)
  rw [amp_app, amp_app, e]

omit big in
/-- vectors `e + s` in all states that are not orthogonal to `e` -/
theorem exists_affine (a : Point (Submodule Kᵐᵒᵖ V)) : ∃ (r' : Point (Submodule Kᵐᵒᵖ V) → V), Reps r' ∧
    r' a = r a ∧ ∀ s (_ : H.form (r a) s = 0) (n : r a + s ≠ 0), r' (line K (r a + s) n) = r a + s := by
  classical
  set e := r a with he
  have ee : H.form e e = 1 := (hr a).2
  have uniq : ∀ {x : Point (Submodule Kᵐᵒᵖ V)} {s t : V}, H.form e s = 0 → H.form e t = 0 → e + s ≠ 0 →
      e + t ≠ 0 → e + s ∈ x.1 → e + t ∈ x.1 → s = t := by
    intro x s t es et n1 n2 h1 h2
    obtain ⟨l, l0, h5⟩ := line_eq n2 n1 ((line_of_mem n2 h2).symm.trans (line_of_mem n1 h1))
    have h6 := congrArg (H.form e) h5
    rw [H.add_right, H.smul_right, H.add_right, ee, es, et, add_zero, one_mul] at h6
    rw [← h6, smul_one'] at h5
    exact (add_left_cancel h5).symm
  let P : Point (Submodule Kᵐᵒᵖ V) → Prop := fun x => ∃ s, H.form e s = 0 ∧ e + s ≠ 0 ∧ e + s ∈ x.1
  let r' : Point (Submodule Kᵐᵒᵖ V) → V := fun x => if h : P x then e + h.choose else r x
  have key : ∀ {x : Point (Submodule Kᵐᵒᵖ V)} {s : V}, H.form e s = 0 → e + s ≠ 0 → e + s ∈ x.1 →
      r' x = e + s := by
    intro x s es n h
    have hp : P x := ⟨s, es, n, h⟩
    show dite _ _ _ = _
    rw [dif_pos hp]
    obtain ⟨h1, h2, h3⟩ := hp.choose_spec
    rw [uniq h1 es h2 n h3 h]
  refine ⟨r', fun x => ?_, ?_, fun s es n => key es n (Submodule.mem_span_singleton_self _)⟩
  · by_cases h : P x
    · show dite _ _ _ ∈ x.1 ∧ dite _ _ _ ≠ 0
      rw [dif_pos h]
      exact ⟨h.choose_spec.2.2, h.choose_spec.2.1⟩
    · show dite _ _ _ ∈ x.1 ∧ dite _ _ _ ≠ 0
      rw [dif_neg h]; exact hr.reps x
  · have := key (x := a) (H.zero_right e) (by rw [add_zero]; exact hr.reps.ne a) (by rw [add_zero]; exact (hr a).1)
    rw [this, add_zero]

/-- **The return `(e, e + s, e + t, e)` has the amplitude `(1 + ⟨t, s⟩) / ((1 + |s|²)(1 + |t|²))`**, and
    `1 + ⟨t, s⟩` can be every scalar but `0`. -/
theorem exists_return (a : Point (Submodule Kᵐᵒᵖ V)) {z : K} (hz : z ≠ 0) :
    ∃ (U : H.excl.Seq a a) (ρ : ℝ), 0 < ρ ∧ H.amp r U = rk ρ * z := by
  obtain ⟨r', hr', ha, haff⟩ := exists_affine I hr a
  set e := r a with he
  have ee : H.form e e = 1 := (hr a).2
  have e0 : e ≠ 0 := hr.reps.ne a
  obtain ⟨c, cc, ec, -, -⟩ := exists_unit3 I big e e e
  set t := c <• star (z - 1) with ht
  have ts : H.form t c = z - 1 := by rw [ht, H.smul_left, cc, mul_one, star_star]
  have et : H.form e t = 0 := by rw [ht, H.smul_right, ec, zero_mul]
  have f1 : H.form (e + c) e = 1 := from_e ee ec
  have f2 : H.form (e + t) (e + c) = z := by
    rw [H.add_left, H.add_right, H.add_right, ee, ec, H.symm0 et, ts, add_zero, zero_add, add_sub_cancel]
  have f3 : H.form e (e + t) = 1 := by rw [H.add_right, ee, et, add_zero]
  have h1 : H.form (e + c) e ≠ 0 := by rw [f1]; exact one_ne_zero
  have h2 : H.form (e + t) (e + c) ≠ 0 := by rw [f2]; exact hz
  have h3 : H.form e (e + t) ≠ 0 := by rw [f3]; exact one_ne_zero
  have qs : ∀ {s : V}, H.form e s = 0 → H.q (e + s) = rk (1 + H.len s ^ 2) := by
    intro s es
    rw [H.q_add es, show H.q e = 1 from ee, q_eq I s]
    show 1 + algebraMap ℝ K _ = algebraMap ℝ K _
    rw [map_add, map_one]
  have ea : a = line K e e0 := hr.reps.line a
  have key : ∀ {a' : Point (Submodule Kᵐᵒᵖ V)}, a' = a → ∀ (h : a' = line K e e0), ∃ (U : H.excl.Seq a' a') (ρ : ℝ),
      0 < ρ ∧ H.amp r U = rk ρ * z := by
    rintro a' k rfl
    refine ⟨((stp h1).app (stp h2)).app (stp h3), (1 + H.len t ^ 2)⁻¹ * (1 + H.len c ^ 2)⁻¹,
      by positivity, ?_⟩
    have b1 : r' (line K e e0) = r (line K e e0) := by rw [k]; exact ha
    have b2 : r (line K e e0) = e := by rw [k]
    rw [amp_ends hr.reps hr' _ b1.symm b1.symm, amp_app, amp_app]
    unfold stp
    rw [amp_step hr', amp_step hr', amp_step hr', haff c ec (ne_left H h1), haff t et (ne_left H h2), b1, b2]
    unfold co
    rw [f1, f2, f3, show H.q e = 1 from ee, qs ec, qs et, inv_one, one_mul, one_mul, mul_one, rk_mul]
    have inv : ∀ x : ℝ, (rk x : K)⁻¹ = rk x⁻¹ := fun x => (map_inv₀ (algebraMap ℝ K) x).symm
    rw [inv, inv, mul_assoc, ← rk_comm, ← mul_assoc]
  exact key rfl ea

/-- **Returns can be exchanged** (`Rankings.returns`): any two returns can be exchanged if and only if the
    scalars commute. -/
theorem exchange_iff (a : Point (Submodule Kᵐᵒᵖ V)) :
    (∀ U W : H.excl.Seq a a, Seq.Eqv (U.app W) (W.app U)) ↔ ∀ x y : K, x * y = y * x := by
  constructor
  · intro h x y
    by_cases x0 : x = 0
    · rw [x0, zero_mul, mul_zero]
    by_cases y0 : y = 0
    · rw [y0, zero_mul, mul_zero]
    obtain ⟨U, ρ, ρ0, e1⟩ := exists_return I hr big a x0
    obtain ⟨W, σ, σ0, e2⟩ := exists_return I hr big a y0
    have := (same_amplitude I hr big _ _).2 (h W U)
    rw [amp_app, amp_app, e1, e2] at this
    have m : ∀ (ρ σ : ℝ) (x y : K), rk ρ * x * (rk σ * y) = rk (ρ * σ) * (x * y) := by
      intro ρ σ x y
      rw [rk_mul, mul_assoc, ← mul_assoc x, ← rk_comm σ x]; simp only [mul_assoc]
    rw [m, m, mul_comm σ ρ] at this
    exact mul_left_cancel₀ (rk_ne (mul_pos ρ0 σ0).ne') this
  · intro h U W
    rw [← same_amplitude I hr big, amp_app, amp_app, h]

/-- **Returns can be read backwards** (`Rankings.returns`): some return cannot be turned into itself read
    backwards if and only if the conjugation is not trivial. -/
theorem sense_iff (a : Point (Submodule Kᵐᵒᵖ V)) :
    (∃ U : H.excl.Seq a a, ¬ Seq.Eqv U U.rev) ↔ ∃ z : K, star z ≠ z := by
  constructor
  · rintro ⟨U, h⟩
    rw [← same_amplitude I hr big, amp_rev hr] at h
    exact ⟨_, Ne.symm h⟩
  · rintro ⟨z, hz⟩
    have z0 : z ≠ 0 := by rintro rfl; exact hz (star_zero K)
    obtain ⟨U, ρ, ρ0, e⟩ := exists_return I hr big a z0
    refine ⟨U, fun k => hz ?_⟩
    rw [← same_amplitude I hr big, amp_rev hr, e, star_mul, star_rk, ← rk_comm] at k
    exact (mul_left_cancel₀ (rk_ne ρ0.ne') k).symm

end ChainLaw.Herm
