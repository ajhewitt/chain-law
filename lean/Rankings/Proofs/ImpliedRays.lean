import Rankings.Proofs.Sequences
import Shared.Space.Rays

/-!
# Implied states on a Hermitian space

`Rankings.implied_rays`, over every division ring with involution.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open Excl

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] (H : Herm D V)

/-- the rays of vectors -/
theorem perp_line {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    H.excl.perp (line D u hu) (line D v hv) ↔ H.form u v = 0 := by
  constructor
  · intro h
    exact h u (Submodule.mem_span_singleton_self u) v (Submodule.mem_span_singleton_self v)
  · intro h x hx y hy
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have h1 := H.smul_left u (b • v) a.unop
    have h2 := H.smul_right u v b.unop
    rw [MulOpposite.op_unop] at h1 h2
    rw [h1, h2, h, zero_mul, mul_zero]

variable {H}

theorem ne_perp {u v : V} (h : H.form u v ≠ 0) : ¬ H.excl.perp (line D v (ne_right H h)) (line D u (ne_left H h)) :=
  fun k => h (H.symm0 ((H.perp_line _ _).1 k))

/-- **the exclusion of a ray leaves the ray of the projection** -/
theorem leaves_rest {z v : V} (hz : z ≠ 0) (hv : v ≠ 0) (hr : H.rest z v ≠ 0) :
    H.excl.Leaves (line D v hv) (line D z hz) (line D (H.rest z v) hr) := by
  have hzr := H.form_rest hz v
  refine ⟨(H.perp_line _ _).2 (H.symm0 hzr), fun k => hr ?_, fun y hy => ?_⟩
  · -- `v = rest + z a`
    have k := (H.perp_line _ _).1 k
    apply H.aniso
    have : H.form (H.rest z v) (H.rest z v) = H.form v (H.rest z v) -
        H.form (z <• H.co z v) (H.rest z v) := H.sub_left _ _ _
    rw [this, k, H.smul_left, hzr, mul_zero, sub_zero]
  · obtain ⟨y, hy0, rfl⟩ := exists_line y
    rw [H.perp_line] at hy
    rw [H.perp_line, H.perp_line]
    constructor
    · intro k; have := H.symm0 k; rw [form_rest_of hy] at this; exact H.symm0 this
    · intro k; apply H.symm0; rw [form_rest_of hy]; exact H.symm0 k

/-- and nothing else -/
theorem leaves_unique {z v w : V} (hz : z ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (ne : line D z hz ≠ line D v hv) (h : H.excl.Leaves (line D v hv) (line D z hz) (line D w hw)) :
    ∃ a : D, a ≠ 0 ∧ w = H.rest z v <• a := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [H.perp_line] at h1 h2
  have hr := H.rest_ne hz hv ne
  -- the difference is orthogonal to `z` and to `v`, so to `w`
  set r := H.rest z v with hrdef
  have zr : H.form z r = 0 := H.form_rest hz v
  set t := H.rest r w with ht
  have rt : H.form r t = 0 := H.form_rest hr w
  have zt : H.form z t = 0 := by rw [ht, form_rest_of zr]; exact H.symm0 h1
  have vt : H.form v t = 0 := by
    have : v = r + z <• H.co z v := by rw [hrdef]; unfold rest; rw [sub_add_cancel]
    rw [this, H.add_left, rt, H.smul_left, zt, mul_zero, add_zero]
  have t0 : t = 0 := by
    by_contra t0
    have := (h3 (line D t t0) ((H.perp_line _ _).2 (H.symm0 zt))).2 ((H.perp_line _ _).2 vt)
    rw [H.perp_line] at this
    apply t0; apply H.aniso
    have e : H.form t t = H.form w t - H.form (r <• H.co r w) t := H.sub_left _ _ _
    rw [e, this, H.smul_left, rt, mul_zero, sub_zero]
  have e : w = r <• H.co r w := sub_eq_zero.1 t0
  exact ⟨H.co r w, fun k => hw (by rw [e, k, smul_zero']), e⟩

/-- **`Rankings.implied_rays`**, over any division ring -/
theorem implied_iff {z v u : V} (hz : z ≠ 0) (hv : v ≠ 0) (hu : u ≠ 0) :
    H.excl.Implied (line D v hv) (line D z hz) (line D u hu) ↔
      H.form u z * (H.q z)⁻¹ * H.form z v = H.form u v := by
  have key : H.form u z * (H.q z)⁻¹ * H.form z v = H.form u v ↔ H.form u (H.rest z v) = 0 := by
    rw [form_rest', sub_eq_zero, eq_comm]
  rw [key]
  by_cases ne : line D z hz = line D v hv
  · refine iff_of_true (Or.inl ne) ?_
    obtain ⟨a, a0, e⟩ := line_eq hv hz ne.symm
    have : H.rest z v = 0 := by
      unfold rest; rw [e, H.co_smul_right, H.co_self hz, one_mul, sub_self]
    rw [this, H.zero_right]
  · have hr := H.rest_ne hz hv ne
    constructor
    · rintro (e | ⟨-, w, hw, uw⟩)
      · exact absurd e ne
      · obtain ⟨w, w0, rfl⟩ := exists_line w
        obtain ⟨a, a0, rfl⟩ := H.leaves_unique hz hv w0 ne hw
        rw [H.perp_line, H.smul_right] at uw
        exact (mul_eq_zero.1 uw).resolve_right a0
    · intro h
      exact Or.inr ⟨ne, _, H.leaves_rest hz hv hr, (H.perp_line _ _).2 h⟩

/-- implied states are implied in the other direction too -/
theorem implied_symm {x z y : Point (Submodule Dᵐᵒᵖ V)} (h : H.excl.Implied x z y) : H.excl.Implied y z x := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨w, hw, rfl⟩ := exists_line z
  obtain ⟨u, hu, rfl⟩ := exists_line y
  rw [implied_iff] at h ⊢
  have := congrArg star h
  rw [star_mul, star_mul, star_inv₀, H.q_star, ← H.symm u w, ← H.symm w v, ← H.symm u v] at this
  rw [← this, mul_assoc]

/-! ### Steps between vectors -/

/-- the step from the ray of `v` to the ray of `u` -/
def stp {v u : V} (h : H.form u v ≠ 0) :
    H.excl.Seq (line D v (ne_right H h)) (line D u (ne_left H h)) := Seq.step (ne_perp h)

/-- **a state can be inserted or deleted** if the formula holds -/
theorem stp_ins {v z u : V} (h : H.form u v ≠ 0) (h1 : H.form z v ≠ 0) (h2 : H.form u z ≠ 0)
    (e : H.form u z * (H.q z)⁻¹ * H.form z v = H.form u v) :
    Seq.Eqv (stp h) ((stp h1).app (stp h2)) :=
  Seq.Eqv.one (ne_perp h) (ne_perp h1) (ne_perp h2)
    ((implied_iff (ne_left H h1) (ne_right H h) (ne_left H h)).2 e)

theorem Eqv_rev {x y : Point (Submodule Dᵐᵒᵖ V)} {U W : H.excl.Seq x y} (h : Seq.Eqv U W) :
    Seq.Eqv U.rev W.rev := h.rev fun _ _ _ => implied_symm

end ChainLaw.Herm
