import Rankings.Proofs.Amplitudes

/-!
# The way through a third corner

`Rankings.triangle`: let `u`, `k`, `v` be unit vectors with positive inner products, and
`ρ = ⟨v, k⟩⟨k, u⟩/⟨v, u⟩`.  Then `(u, k, v) ≈ f_ρ (u, v)` for `ρ ≤ 1`, and `(u, v) ≈ f_{1/ρ} (u, k, v)` for
`ρ ≥ 1`, where `f_p` is any detour `(u, y, u)` of the size `p = p(u, y)`.  It is read off from
`Rankings.amplitudes`, whose proof uses the form of the lemma in `Rankings/Proofs/Compare.lean`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open Excl

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} (I : H.Inner)

omit [NormedAlgebra ℝ K] [Scalars K] in
/-- the chosen unit vector is a multiple of a given one -/
theorem Units.multiple {r : Point (Submodule Kᵐᵒᵖ V) → V} (hr : H.Units r) {u : V} (u0 : u ≠ 0) : ∃ α : K, r (line K u u0) = u <• α := by
  obtain ⟨α, h⟩ := Submodule.mem_span_singleton.1 (hr (line K u u0)).1
  exact ⟨α.unop, h.symm⟩

include I

/-- the amplitude of a detour is its size -/
theorem amp_back {r : Point (Submodule Kᵐᵒᵖ V) → V} (hr : H.Units r) {x y : Point (Submodule Kᵐᵒᵖ V)} (h : ¬ H.excl.perp x y) : H.amp r (Seq.back h) = rk (H.pr x y) := by
  have q1 : ∀ x, H.q (r x) = 1 := fun x => (hr x).2
  have e : H.pr x y = ‖H.form (r y) (r x)‖ ^ 2 := by
    rw [← pi_step I h, pi_amp hr, amp_step hr.reps]; unfold co; rw [q1, inv_one, one_mul]
  unfold Seq.back
  rw [amp_app, amp_step hr.reps, amp_step hr.reps, e]
  unfold co
  rw [q1, q1, inv_one, one_mul, one_mul, H.symm (r y) (r x), star_mul_self]

variable (big : H.Big4)

include big

/-- **`Rankings.triangle`** -/
theorem triangle_exact {u k v : V} (uu : H.form u u = 1) (kk : H.form k k = 1) (vv : H.form v v = 1) {a b c : ℝ} (ku : H.form k u = rk a) (vk : H.form v k = rk b) (vu : H.form v u = rk c)
    (a0 : 0 < a) (b0 : 0 < b) (c0 : 0 < c) (h1 : H.form k u ≠ 0) (h2 : H.form v k ≠ 0) (h3 : H.form v u ≠ 0) :
    (∀ {y} (hy : ¬ H.excl.perp (line K u (ne_right H h1)) y), H.pr (line K u (ne_right H h1)) y = b * a / c → Seq.Eqv ((stp h1).app (stp h2)) ((Seq.back hy).app (stp h3))) ∧
    ∀ {y} (hy : ¬ H.excl.perp (line K u (ne_right H h1)) y), H.pr (line K u (ne_right H h1)) y = c / (b * a) → Seq.Eqv (stp h3) ((Seq.back hy).app ((stp h1).app (stp h2))) := by
  obtain ⟨r, hr⟩ := exists_units I
  have q1 : ∀ x, H.q (r x) = 1 := fun x => (hr x).2
  obtain ⟨α, eu⟩ := hr.multiple (ne_right H h1)
  obtain ⟨β, ek⟩ := hr.multiple (ne_left H h1)
  obtain ⟨γ, ev⟩ := hr.multiple (ne_left H h2)
  -- `β` has the length one
  have hβ : β * star β = 1 := by
    have := (hr (line K k (ne_left H h1))).2
    rw [ek, H.smul_left, H.smul_right, kk, one_mul, star_mul_self, ← map_one (algebraMap ℝ K)] at this
    rw [mul_star_self]
    exact this.trans (map_one _)
  have st : ∀ {x y : Point (Submodule Kᵐᵒᵖ V)} (h : ¬ H.excl.perp x y), H.amp r (Seq.step h) = H.form (r y) (r x) := fun h => by
    rw [amp_step hr.reps]; unfold co; rw [q1, inv_one, one_mul]
  have e1 : H.amp r (stp h1) = star β * rk a * α := by
    unfold stp; rw [st, ek, eu, H.smul_left, H.smul_right, ku, mul_assoc]
  have e2 : H.amp r (stp h2) = star γ * rk b * β := by
    have ek' : r (line K k (ne_right H h2)) = k <• β := ek
    unfold stp; rw [st, ev, ek', H.smul_left, H.smul_right, vk, mul_assoc]
  have e3 : H.amp r (stp h3) = star γ * rk c * α := by
    have ev' : r (line K v (ne_left H h3)) = v <• γ := ev
    have eu' : r (line K u (ne_right H h3)) = u <• α := eu
    unfold stp; rw [st, ev', eu', H.smul_left, H.smul_right, vu, mul_assoc]
  have e12 : H.amp r ((stp h1).app (stp h2)) = star γ * rk (b * a) * α := by
    rw [amp_app, e1, e2]
    calc star γ * rk b * β * (star β * rk a * α) = star γ * rk b * (β * star β) * rk a * α := by noncomm_ring
      _ = star γ * rk (b * a) * α := by rw [hβ, mul_one, rk_mul]; noncomm_ring
  constructor
  · intro y hy e
    refine (same_amplitude I hr big _ _).1 ?_
    rw [e12, amp_app, amp_back I hr hy, e, ]
    have : star γ * rk c * α * rk (b * a / c) = star γ * (rk c * rk (b * a / c)) * α := by
      rw [mul_assoc (star γ * rk c), ← rk_comm (b * a / c) α]; simp only [mul_assoc]
    show _ = H.amp r (stp h3) * _
    rw [e3, this, ← rk_mul, mul_div_cancel₀ _ c0.ne']
  · intro y hy e
    refine (same_amplitude I hr big _ _).1 ?_
    rw [amp_app, amp_back I hr hy, e]
    show _ = H.amp r ((stp h1).app (stp h2)) * _
    rw [e12]
    have : star γ * rk (b * a) * α * rk (c / (b * a)) = star γ * (rk (b * a) * rk (c / (b * a))) * α := by
      rw [mul_assoc (star γ * rk (b * a)), ← rk_comm (c / (b * a)) α]; simp only [mul_assoc]
    rw [this, ← rk_mul, mul_div_cancel₀ _ (mul_pos b0 a0).ne']
    exact e3

end ChainLaw.Herm
