import Rankings.Proofs.Amplitudes
import Rankings.Proofs.Spaces

/-!
# Which numbers the amplitudes are, when the states are only dense in the rays

`Rankings.dense_states`.  What `Rankings.returns` says holds as well for the states of `Rankings.hilbert_space`,
if common parts may be cancelled: any two returns can be exchanged exactly if `K` is commutative, and some
return is not related to itself read backwards exactly if `K` is not real.  Here the states are the rays of a
Hermitian space of dimension at least three over a division ring `D` with a homomorphism onto a dense subring of
`K = ℝ, ℂ, ℍ`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open Excl

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Herm D V} {r : Point (Submodule Dᵐᵒᵖ V) → V} (hr : Reps r)

/-- **related by inserting and deleting implied states and cancelling common parts**: the smallest relation that
    allows both -/
def Least (H : Herm D V) {a : Point (Submodule Dᵐᵒᵖ V)} (U W : H.excl.Seq a a) : Prop := ∀ R, H.excl.Rel a R → R U W

include hr

/-- the amplitude of a sequence read backwards -/
theorem amp_rev' {x y : Point (Submodule Dᵐᵒᵖ V)} (U : H.excl.Seq x y) : H.amp r U.rev = (H.q (r x))⁻¹ * star (H.amp r U) * H.q (r y) := by
  induction U with
  | nil x =>
    show (1 : D) = _ * star (1 : D) * _
    rw [star_one, mul_one, inv_mul_cancel₀ (H.q_ne (hr.ne x))]
  | cons x ne h P ih =>
    rename_i y z
    show H.amp r (P.rev.app (Seq.cons y ne.symm (fun k => h (H.excl.symm k)) (Seq.nil x))) = (H.q (r x))⁻¹ * star (H.amp r P * H.co (r y) (r x)) * H.q (r z)
    rw [amp_app, ih]
    show (1 * H.co (r x) (r y)) * _ = _
    have q := H.q_ne (hr.ne y)
    have e : star (H.co (r y) (r x)) = H.form (r x) (r y) * (H.q (r y))⁻¹ := by
      unfold co; rw [star_mul, ← H.symm, star_inv₀, H.q_star]
    rw [star_mul, e, one_mul]
    unfold co
    simp only [mul_assoc]

/-- vectors `e + s` in all states that are not orthogonal to `e` -/
theorem exists_affine' (a : Point (Submodule Dᵐᵒᵖ V)) : ∃ (r' : Point (Submodule Dᵐᵒᵖ V) → V), Reps r' ∧
    r' a = r a ∧ ∀ s (_ : H.form (r a) s = 0) (n : r a + s ≠ 0), r' (line D (r a + s) n) = r a + s := by
  classical
  set e := r a with he
  have q0 := H.q_ne (hr.ne a)
  have uniq : ∀ {x : Point (Submodule Dᵐᵒᵖ V)} {s t : V}, H.form e s = 0 → H.form e t = 0 → e + s ≠ 0 →
      e + t ≠ 0 → e + s ∈ x.1 → e + t ∈ x.1 → s = t := by
    intro x s t es et n1 n2 h1 h2
    obtain ⟨l, l0, h5⟩ := line_eq n2 n1 ((point_eq_line h2 n2).symm.trans (point_eq_line h1 n1))
    have h6 := congrArg (H.form e) h5
    rw [H.add_right, H.smul_right, H.add_right, es, et, add_zero] at h6
    have l1 : l = 1 := (mul_left_cancel₀ q0 ((mul_one _).trans h6)).symm
    rw [l1, MulOpposite.op_one, one_smul] at h5
    exact (add_left_cancel h5).symm
  let P : Point (Submodule Dᵐᵒᵖ V) → Prop := fun x => ∃ s, H.form e s = 0 ∧ e + s ≠ 0 ∧ e + s ∈ x.1
  let r' : Point (Submodule Dᵐᵒᵖ V) → V := fun x => if h : P x then e + h.choose else r x
  have key : ∀ {x : Point (Submodule Dᵐᵒᵖ V)} {s : V}, H.form e s = 0 → e + s ≠ 0 → e + s ∈ x.1 →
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
      rw [dif_neg h]; exact hr x
  · have := key (x := a) (H.zero_right e) (by rw [add_zero]; exact hr.ne a) (by rw [add_zero]; exact (hr a).1)
    rw [this, add_zero]

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {φ : D →+* K} (pos : H.Positive φ) (big : H.Big)

include pos big

/-- **the amplitudes of triangles**: up to positive numbers they are the numbers `1 + ρ φ(l)`, `l ∈ D` -/
theorem exists_triangles (a : Point (Submodule Dᵐᵒᵖ V)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ l : D, 1 + algebraMap ℝ K ρ * φ l ≠ 0 → ∃ (U : H.excl.Seq a a) (κ : ℝ), 0 < κ ∧ φ (H.amp r U) = algebraMap ℝ K κ * (1 + algebraMap ℝ K ρ * φ l) := by
  obtain ⟨r', hr', ha, haff⟩ := exists_affine' hr a
  set e := r a with he
  have e0 : e ≠ 0 := hr.ne a
  have q0 := H.q_ne e0
  obtain ⟨w, w0, ew, -⟩ := big e e
  obtain ⟨ρ, ρ0, hρ⟩ := pos w e w0 e0
  refine ⟨ρ, ρ0, fun l hl => ?_⟩
  -- the vector `t` with `q(e)⁻¹⟨t, w⟩ = l q(e)⁻¹ q(w)`
  set t := w <• star (H.q e * l * (H.q e)⁻¹) with ht
  have et : H.form e t = 0 := by rw [ht, H.smul_right, ew, zero_mul]
  have tw : (H.q e)⁻¹ * H.form t w = l * ((H.q e)⁻¹ * H.q w) := by
    rw [ht, H.smul_left, star_star]
    show (H.q e)⁻¹ * (H.q e * l * (H.q e)⁻¹ * H.q w) = _
    simp only [mul_assoc]; rw [inv_mul_cancel_left₀ q0]
  have f1 : H.form (e + w) e = H.q e := by rw [H.add_left, H.symm0 ew, add_zero]; rfl
  have f3 : H.form e (e + t) = H.q e := by rw [H.add_right, et, add_zero]; rfl
  have f2 : (H.q e)⁻¹ * H.form (e + t) (e + w) = 1 + l * ((H.q e)⁻¹ * H.q w) := by
    have : H.form (e + t) (e + w) = H.q e + H.form t w := by
      rw [H.add_left, H.add_right, H.add_right, ew, H.symm0 et, add_zero, zero_add]; rfl
    rw [this, mul_add, inv_mul_cancel₀ q0, tw]
  have φ2 : φ ((H.q e)⁻¹ * H.form (e + t) (e + w)) = 1 + algebraMap ℝ K ρ * φ l := by
    rw [f2, map_add, map_one, map_mul, hρ, Algebra.commutes]
  have h2 : H.form (e + t) (e + w) ≠ 0 := fun k => hl (by rw [← φ2, k, mul_zero, map_zero])
  have h1 : H.form (e + w) e ≠ 0 := by rw [f1]; exact q0
  have h3 : H.form e (e + t) ≠ 0 := by rw [f3]; exact q0
  have nw := ne_left H h1
  have nt := ne_left H h2
  obtain ⟨κ₁, κ₁0, hκ₁⟩ := pos _ e nw e0
  obtain ⟨κ₂, κ₂0, hκ₂⟩ := pos _ e nt e0
  have ea : a = line D e e0 := hr.line a
  have key : ∀ {a' : Point (Submodule Dᵐᵒᵖ V)}, a' = a → ∀ (h : a' = line D e e0), ∃ (U : H.excl.Seq a' a') (κ : ℝ),
      0 < κ ∧ φ (H.amp r U) = algebraMap ℝ K κ * (1 + algebraMap ℝ K ρ * φ l) := by
    rintro a' k rfl
    refine ⟨((stp h1).app (stp h2)).app (stp h3), κ₂⁻¹ * κ₁⁻¹, by positivity, ?_⟩
    have b1 : r' (line D e e0) = r (line D e e0) := by rw [k]; exact ha
    have b2 : r (line D e e0) = e := by rw [k]
    rw [amp_ends hr hr' _ b1.symm b1.symm, amp_app, amp_app]
    unfold stp
    rw [amp_step hr', amp_step hr', amp_step hr', haff w ew nw, haff t et nt, b1, b2]
    unfold co
    rw [f1, f3, inv_mul_cancel₀ q0, one_mul]
    have qw := H.q_ne nw
    have qt := H.q_ne nt
    have e1 : (H.q (e + t))⁻¹ * H.form (e + t) (e + w) * ((H.q (e + w))⁻¹ * H.q e) =
        ((H.q e)⁻¹ * H.q (e + t))⁻¹ * ((H.q e)⁻¹ * H.form (e + t) (e + w)) * ((H.q e)⁻¹ * H.q (e + w))⁻¹ := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv]
      simp only [mul_assoc]; rw [mul_inv_cancel_left₀ q0]
    rw [e1, map_mul, map_mul, map_inv₀, map_inv₀, hκ₁, hκ₂, φ2, ← map_inv₀, ← map_inv₀, mul_assoc, ← Algebra.commutes, ← mul_assoc, ← map_mul]
  exact key rfl ea

/-- **`Rankings.dense_states`**: any two returns can be exchanged, if common parts may be cancelled, if
    and only if `K` is commutative. -/
theorem exchange_dense (dense : DenseRange φ) (a : Point (Submodule Dᵐᵒᵖ V)) :
    (∀ U W : H.excl.Seq a a, H.Least (U.app W) (W.app U)) ↔ ∀ x y : K, x * y = y * x := by
  constructor
  · intro h
    obtain ⟨ρ, ρ0, tri⟩ := exists_triangles hr pos big a
    have ρ1 : (algebraMap ℝ K ρ) ≠ 0 := fun k => ρ0.ne' (Scalars.real_inj (K := K) (k.trans (map_zero _).symm))
    -- the amplitudes commute
    have com : ∀ l m : D, 1 + algebraMap ℝ K ρ * φ l ≠ 0 → 1 + algebraMap ℝ K ρ * φ m ≠ 0 → φ l * φ m = φ m * φ l := by
      intro l m hl hm
      obtain ⟨U, κ, κ0, e1⟩ := tri l hl
      obtain ⟨W, σ, σ0, e2⟩ := tri m hm
      have := congrArg φ ((amp_iff_least hr big a _ _).2 (h W U))
      rw [amp_app, amp_app, map_mul, map_mul, e1, e2] at this
      have c : ∀ (κ σ : ℝ) (x y : K), algebraMap ℝ K κ * x * (algebraMap ℝ K σ * y) = algebraMap ℝ K (κ * σ) * (x * y) := by
        intro κ σ x y
        rw [map_mul, mul_assoc, ← mul_assoc x, ← Algebra.commutes σ x]; simp only [mul_assoc]
      rw [c, c, mul_comm σ κ] at this
      have := mul_left_cancel₀ (fun k => (mul_pos κ0 σ0).ne' (Scalars.real_inj (K := K) (k.trans (map_zero _).symm))) this
      have e3 : algebraMap ℝ K ρ * φ l * (algebraMap ℝ K ρ * φ m) = algebraMap ℝ K ρ * φ m * (algebraMap ℝ K ρ * φ l) := by
        have h1 : ∀ x y : K, (1 + x) * (1 + y) = 1 + x + y + x * y := fun x y => by noncomm_ring
        rw [h1, h1] at this
        have h2 : (1 : K) + algebraMap ℝ K ρ * φ l + algebraMap ℝ K ρ * φ m = 1 + algebraMap ℝ K ρ * φ m + algebraMap ℝ K ρ * φ l := by abel
        rw [h2] at this
        exact add_left_cancel this
      rw [c, c] at e3
      exact mul_left_cancel₀ (fun k => (mul_pos ρ0 ρ0).ne' (Scalars.real_inj (K := K) (k.trans (map_zero _).symm))) e3
    -- also for the numbers that are left out
    have com' : ∀ l m : D, φ l * φ m = φ m * φ l := by
      have shift : ∀ l : D, ∃ n : ℕ, 1 + algebraMap ℝ K ρ * φ (l + n) ≠ 0 := by
        intro l
        by_contra k
        push Not at k
        have k0 := k 0
        have k1 := k 1
        rw [Nat.cast_zero, add_zero] at k0
        rw [Nat.cast_one, map_add, map_one, mul_add, mul_one, ← add_assoc, k0, zero_add] at k1
        exact ρ1 k1
      intro l m
      obtain ⟨i, hi⟩ := shift l
      obtain ⟨j, hj⟩ := shift m
      have := com _ _ hi hj
      rw [map_add, map_add, map_natCast, map_natCast] at this
      have ci := Nat.cast_commute i (φ m)
      have cj := Nat.cast_commute j (φ l)
      have cij := Nat.cast_commute i ((j : K))
      have h1 : (φ l + (i : K)) * (φ m + (j : K)) = φ l * φ m + φ l * j + i * φ m + i * j := by noncomm_ring
      have h2 : (φ m + (j : K)) * (φ l + (i : K)) = φ m * φ l + φ m * i + j * φ l + j * i := by noncomm_ring
      rw [h1, h2, ← ci.eq, cj.eq, cij.eq] at this
      have h3 : φ l * φ m + (φ l * j + i * φ m + j * i) = φ m * φ l + (φ l * j + i * φ m + j * i) := by
        calc _ = φ l * φ m + φ l * j + i * φ m + j * i := by abel
          _ = φ m * φ l + i * φ m + φ l * j + j * i := this
          _ = _ := by abel
      exact add_right_cancel h3
    -- and in the closure
    intro x y
    have cl1 : ∀ m : D, ∀ x : K, x * φ m = φ m * x := fun m x =>
      dense.induction_on (p := fun x => x * φ m = φ m * x) x (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)) fun l => com' l m
    exact dense.induction_on (p := fun y => x * y = y * x) y (isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const)) fun m => cl1 m x
  · intro h U W
    refine (amp_iff_least hr big a _ _).1 (φ.injective ?_)
    rw [amp_app, amp_app, map_mul, map_mul, h]

/-- **`Rankings.dense_states`**: some return is not related to itself read backwards if and only if the
    conjugation of `K` is not trivial. -/
theorem sense_dense (dense : DenseRange φ) (a : Point (Submodule Dᵐᵒᵖ V)) :
    (∃ U : H.excl.Seq a a, ¬ H.Least U U.rev) ↔ ∃ z : K, star z ≠ z := by
  have rev : ∀ U : H.excl.Seq a a, φ (H.amp r U.rev) = star (φ (H.amp r U)) := fun U => by
    rw [amp_rev' hr, pos.star_eq (hr.ne a)]
  constructor
  · rintro ⟨U, h⟩
    refine ⟨φ (H.amp r U), fun k => h ((amp_iff_least hr big a _ _).1 (φ.injective ?_))⟩
    rw [rev, k]
  · rintro ⟨z, hz⟩
    obtain ⟨ρ, ρ0, tri⟩ := exists_triangles hr pos big a
    -- some number of `D` is not fixed
    obtain ⟨l, hl⟩ : ∃ l : D, star (φ l) ≠ φ l := by
      by_contra k
      push Not at k
      have cs : Continuous (star : K → K) := Scalars.star_cont
      exact hz (dense.induction_on (p := fun x => star x = x) z (isClosed_eq cs continuous_id) k)
    have hx : star (1 + algebraMap ℝ K ρ * φ l) ≠ 1 + algebraMap ℝ K ρ * φ l := by
      intro k
      rw [star_add, star_one, StarMul.star_mul, Scalars.star_real, ← Algebra.commutes] at k
      exact hl (mul_left_cancel₀ (fun k => ρ0.ne' (Scalars.real_inj (K := K) (k.trans (map_zero _).symm))) (add_left_cancel k))
    obtain ⟨U, κ, κ0, e⟩ := tri l fun k => hx (by rw [k, star_zero])
    refine ⟨U, fun k => hx ?_⟩
    have := congrArg φ ((amp_iff_least hr big a _ _).2 k)
    rw [rev, e, StarMul.star_mul, Scalars.star_real, ← Algebra.commutes] at this
    exact (mul_left_cancel₀ (fun k => κ0.ne' (Scalars.real_inj (K := K) (k.trans (map_zero _).symm))) this).symm

end ChainLaw.Herm
