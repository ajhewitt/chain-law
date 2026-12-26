import Rankings.Proofs.SameWeight

/-!
# Two spaces with the same Born weights

`Rankings.unique`: if the states are the rays of two spaces and the
Born weights agree, there is an isometry of the spaces, semilinear over an isometry of the scalars, that
fixes every state.  This is a form of Wigner's theorem for dense sets of rays; it is proved here from the
inner products.
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped RightActions

namespace ChainLaw.Excl

open Herm RightMul

variable {X : Type u} {E : Excl X}

/-! ### One space, seen from one state -/

section frame

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} {C : Subfield K} {H₀ : AddSubgroup V} {φ : X → V}
  (M : E.IsSpace H C H₀ φ)

variable (H) in
/-- a unit vector `e` on the ray of `a`, and the vector `w x ⊥ e` with `e + w x` on the ray of `x` -/
structure Frame (φ : X → V) (a : X) (e : V) (w : X → V) : Prop where
  unit : H.form e e = 1
  base : ∃ q : K, q ≠ 0 ∧ e = φ a <• q
  orth : ∀ {x}, ¬ E.perp a x → H.form e (w x) = 0
  on : ∀ {x}, ¬ E.perp a x → ∃ q : K, q ≠ 0 ∧ e + w x = φ x <• q

variable (H φ) in
/-- unit vectors on the rays of the states -/
def nv (x : X) : V := φ x <• (rk (H.len (φ x))⁻¹ : K)

include M in
theorem IsSpace.nv_one (x : X) : H.form (nv H φ x) (nv H φ x) = 1 := by
  have I := M.inner
  have l0 := len_pos I (M.mem x).2
  apply unit_form I
  unfold nv
  rw [len_smul I, rk_norm, abs_of_pos (by positivity), mul_inv_cancel₀ l0.ne']

include M in
theorem IsSpace.nv_num (x y : X) : ‖H.form (nv H φ x) (nv H φ y)‖ ^ 2 = bw H φ x y := by
  have I := M.inner
  have l0 := len_pos I (M.mem x).2
  have l1 := len_pos I (M.mem y).2
  rw [← wt_unit (M.nv_one x) (M.nv_one y)]
  exact wt_smul (rk_ne (by positivity)) (rk_ne (by positivity))

include M in
theorem IsSpace.exists_frame (a : X) : ∃ w, Frame (E := E) H φ a (nv H φ a) w := by
  classical
  have I := M.inner
  have l0 := len_pos I (M.mem a).2
  set e := nv H φ a with he
  have ee : H.form e e = 1 := M.nv_one a
  have n : ∀ {x}, ¬ E.perp a x → H.form e (φ x) ≠ 0 := fun {x} h k => h ((M.perp a x).2 (by
    rw [he, nv, H.smul_left] at k
    exact (mul_eq_zero.1 k).resolve_left (star_ne_zero.2 (rk_ne (by positivity)))))
  refine ⟨fun x => φ x <• (H.form e (φ x))⁻¹ - e, ee, ⟨_, rk_ne (by positivity), he⟩, fun {x} h => ?_, fun {x} h => ?_⟩
  · rw [H.sub_right, H.smul_right, ee, mul_inv_cancel₀ (n h), sub_self]
  · exact ⟨_, inv_ne_zero (n h), by abel⟩

variable {a : X} {e : V} {w : X → V} (F : Frame (E := E) H φ a e w)

include M F

theorem IsSpace.len_w {x : X} (h : ¬ E.perp a x) : bw H φ a x = (1 + H.len (w x) ^ 2)⁻¹ := by
  obtain ⟨q, q0, e1⟩ := F.base
  obtain ⟨r, r0, e2⟩ := F.on h
  have := wt_smul (H := H) (u := φ a) (v := φ x) q0 r0
  rw [← e1, ← e2] at this
  show H.wt _ _ = _
  rw [← this]
  have h1 : H.form e (e + w x) = 1 := by rw [H.add_right, F.unit, F.orth h, add_zero]
  unfold wt
  rw [h1, H.q_add (F.orth h), show H.q e = 1 from F.unit, q_eq M.inner]
  have : (1 : K) + rk (H.len (w x) ^ 2) = rk (1 + H.len (w x) ^ 2) := by
    show 1 + algebraMap ℝ K _ = algebraMap ℝ K _; rw [map_add, map_one]
  rw [this, rk_norm, abs_of_pos (by positivity), norm_one, one_pow, one_mul, one_div]

theorem IsSpace.form_w {x y : X} (h : ¬ E.perp a x) (h' : ¬ E.perp a y) :
    ‖1 + H.form (w x) (w y)‖ ^ 2 = bw H φ x y * ((1 + H.len (w x) ^ 2) * (1 + H.len (w y) ^ 2)) := by
  obtain ⟨q, q0, e1⟩ := F.on h
  obtain ⟨r, r0, e2⟩ := F.on h'
  have := wt_smul (H := H) (u := φ x) (v := φ y) q0 r0
  rw [← e1, ← e2] at this
  show _ = H.wt _ _ * _
  rw [← this]
  have h1 : H.form (e + w x) (e + w y) = 1 + H.form (w x) (w y) := by
    rw [H.add_left, H.add_right, H.add_right, F.unit, F.orth h', H.symm0 (F.orth h), add_zero, zero_add]
  have qs : ∀ {x}, ¬ E.perp a x → ‖H.q (e + w x)‖ = 1 + H.len (w x) ^ 2 := by
    intro x h
    rw [H.q_add (F.orth h), show H.q e = 1 from F.unit, q_eq M.inner]
    have : (1 : K) + rk (H.len (w x) ^ 2) = rk (1 + H.len (w x) ^ 2) := by
      show 1 + algebraMap ℝ K _ = algebraMap ℝ K _; rw [map_add, map_one]
    rw [this, rk_norm, abs_of_pos (by positivity)]
  unfold wt
  rw [h1, qs h, qs h']
  field_simp

/-- the direction of `w x` is the state that the exclusion of `a` leaves of `x` -/
theorem IsSpace.dir {x z : X} (ax : x ≠ a) (h : ¬ E.perp a x) (hz : E.Leaves x a z) :
    ∃ q : K, q ≠ 0 ∧ w x = φ z <• q := by
  obtain ⟨c, c0, e1⟩ := M.leaves_vec ax hz
  obtain ⟨q, q0, e2⟩ := F.base
  obtain ⟨r, r0, e3⟩ := F.on h
  have hw : H.rest (φ a) (φ x <• r) = w x := by
    have : H.co (φ a) (φ x <• r) = q := by
      apply H.co_of (M.mem a).2
      rw [← e2, ← e3, add_sub_cancel_left]
      have := F.orth h
      rw [e2, H.smul_left] at this
      exact (mul_eq_zero.1 this).resolve_left (star_ne_zero.2 q0)
    unfold Herm.rest; rw [this, ← e2, ← e3, add_sub_cancel_left]
  refine ⟨c * r, mul_ne_zero c0 r0, ?_⟩
  have h1 : H.rest (φ a) (φ x <• r) = H.rest (φ a) (φ x) <• r := by
    unfold Herm.rest; rw [H.co_smul_right, smul_sub, smul_mul]
  rw [← hw, h1, e1, smul_mul]

/-- the only state with `w x = 0` is `a` -/
theorem IsSpace.w_zero {x : X} (h : ¬ E.perp a x) : w x = 0 ↔ x = a := by
  obtain ⟨q, q0, e2⟩ := F.base
  obtain ⟨r, r0, e3⟩ := F.on h
  constructor
  · intro k
    rw [k, add_zero, e2] at e3
    refine (M.inj a x (r * q⁻¹) ?_).symm
    rw [smul_mul, ← e3, ← smul_mul, mul_inv_cancel₀ q0, smul_one']
  · rintro rfl
    have := F.orth h
    have h2 : w x = φ x <• (r - q) := by
      have := e3; rw [e2] at this
      have h3 : w x = φ x <• r - φ x <• q := by rw [← this, add_sub_cancel_left]
      rw [h3, MulOpposite.op_sub, sub_smul]
    rw [e2, h2, H.smul_left, H.smul_right] at this
    have h4 := (mul_eq_zero.1 this).resolve_left (star_ne_zero.2 q0)
    rw [h2, (mul_eq_zero.1 h4).resolve_left (H.q_ne (M.mem x).2), smul_zero']

/-! ### The table and the closed set of rays of a space -/

omit F in
/-- **the Born weights as a table** -/
def IsSpace.table (rich : E.Rich) (a : X) : Table X := by
  classical
  exact
  { p := bw H φ
    nonneg := fun x y => by
      show 0 ≤ H.wt _ _
      unfold wt; positivity
    le_one := M.bw_le_one
    self := M.bw_self
    eq_of_one := fun {x y} e => by by_contra n; exact (M.bw_lt_one n).ne e
    symm0 := fun {x y} e => by rw [M.bw_comm]; exact e
    lv := fun b x => if e : x = b then b else (rich.leaves e).choose
    lv_self := fun b => dif_pos rfl
    lv_perp := fun {b x} xb => by
      rw [dif_neg xb]
      have := (rich.leaves xb).choose_spec.1
      by_contra k
      have h := M.nv_num (rich.leaves xb).choose b
      have o := (M.perp _ _).1 this
      have : H.form (nv H φ (rich.leaves xb).choose) (nv H φ b) = 0 := by
        unfold nv; rw [H.smul_left, H.smul_right, o, zero_mul, mul_zero]
      rw [this, norm_zero, zero_pow two_ne_zero] at h
      exact k h.symm
    p_lv := fun {b x} xb => by
      rw [dif_neg xb]
      have := M.bw_leaves xb (rich.leaves xb).choose_spec
      linarith
    single := fun {b x y} xb hy => by
      rw [dif_neg xb]
      set z := (rich.leaves xb).choose with hz
      have h := (rich.leaves xb).choose_spec
      rw [← hz] at h
      have zero : ∀ {x y}, bw H φ x y = 0 → E.perp x y := fun {x y} e => by
        by_contra k; exact (M.bw_pos k).ne' e
      have zero' : ∀ {x y}, E.perp x y → bw H φ x y = 0 := fun {x y} e => by
        show H.wt _ _ = 0
        unfold wt; rw [(M.perp x y).1 e, norm_zero, zero_pow two_ne_zero, zero_div]
      have yb := zero hy
      have s := M.bw_leaves xb h
      have e1 : 1 - bw H φ x b = bw H φ x z := by linarith
      rw [e1]
      by_cases xy : E.perp x y
      · rw [zero' xy, zero' ((h.2.2 y yb).2 xy), mul_zero]
      · rw [mul_comm]; exact (M.bw_chain (h.implied xb rich.leaves yb)).symm
    own := a
    reach := fun x => by
      obtain ⟨U⟩ := rich.conn a x
      induction U with
      | nil => exact .refl
      | cons x ne h S ih => exact Relation.ReflTransGen.head (M.bw_pos h).ne' ih }

omit F in
theorem IsSpace.table_zero (rich : E.Rich) (a : X) (x y : X) : (M.table rich a).p x y = 0 ↔ E.perp x y := by
  constructor
  · intro e; by_contra k; exact (M.bw_pos k).ne' e
  · intro e
    show H.wt _ _ = 0
    unfold wt; rw [(M.perp x y).1 e, norm_zero, zero_pow two_ne_zero, zero_div]

end frame

end ChainLaw.Excl
