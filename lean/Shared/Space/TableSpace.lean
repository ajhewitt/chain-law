import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Subadditive
import Shared.Space.Coordinates
import Shared.Space.RightHerm
import Shared.Space.UnitVectors

/-!
# From a table to a space

The points of a table over `ℝ`, `ℂ` or `ℍ` with three points that exclude one another are the rays of a dense part of a
space, `IsSpaceOf` of `Shared/Words/Spaces.lean`.
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped RightActions Quaternion

namespace ChainLaw

open Herm

section vectors

variable {X : Type u} {T : Table X} {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} {ψ : X → V}

/-- the vectors on the rays of the states -/
def Table.raySet (K : Type*) {V : Type*} [NormedDivisionRing K] [AddCommGroup V] [Module Kᵐᵒᵖ V] (ψ : X → V) : Set V :=
  {v | ∃ x, ∃ q : K, v = ψ x <• q}

variable (I : H.Inner) (one : ∀ x, H.form (ψ x) (ψ x) = 1) (num : ∀ x y, ‖H.form (ψ x) (ψ y)‖ ^ 2 = T.p x y)

omit [Scalars K] [NormedAlgebra ℝ K] in
include one in
theorem Table.vec_ne (x : X) : ψ x ≠ 0 := fun k => by
  have := one x; rw [k, H.zero_right] at this; exact zero_ne_one this

omit [Scalars K] [NormedAlgebra ℝ K] in
include num in
theorem Table.vec_zero {x y : X} (h : T.p x y = 0) : H.form (ψ x) (ψ y) = 0 := by
  have := num x y
  rw [h, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at this; exact this

include I one num in
/-- **the exclusion of a state leaves the vector of a state** -/
theorem Table.vec_rest {x b : X} (xb : x ≠ b) :
    H.rest (ψ b) (ψ x) = ψ (T.lv b x) <• H.co (ψ (T.lv b x)) (ψ x) := by
  set z := T.lv b x with hz
  have zb : H.form (ψ z) (ψ b) = 0 := T.vec_zero num (T.lv_perp xb)
  have c1 : H.co (ψ b) (ψ x) = H.form (ψ b) (ψ x) := by unfold co; rw [show H.q (ψ b) = 1 from one b, inv_one, one_mul]
  have c2 : H.co (ψ z) (ψ x) = H.form (ψ z) (ψ x) := by unfold co; rw [show H.q (ψ z) = 1 from one z, inv_one, one_mul]
  have e1 : H.form (H.rest (ψ b) (ψ x)) (H.rest (ψ b) (ψ x)) = rk (1 - ‖H.form (ψ b) (ψ x)‖ ^ 2) := by
    have := rest_unit (H := H) (one b) (one x)
    unfold Herm.rest; rw [c1]; exact this
  have e2 : H.form (ψ z) (H.rest (ψ b) (ψ x)) = H.form (ψ z) (ψ x) := form_rest_of zb
  -- what is left has the component along `ψ z` and nothing else
  apply sub_eq_zero.1
  apply H.aniso
  set r := H.rest (ψ b) (ψ x) with hr
  set c := H.form (ψ z) (ψ x) with hc
  have e3 : H.form r (ψ z) = star c := by rw [H.symm (ψ z) r, e2]
  rw [c2, H.sub_left, H.sub_right, H.sub_right, e1, H.smul_left, H.smul_left, H.smul_right, H.smul_right, e2, e3,
    one z, one_mul]
  rw [star_mul_self, sub_self, sub_zero]
  show algebraMap ℝ K _ - algebraMap ℝ K _ = 0
  rw [← map_sub, num, hc, num]
  have h1 := T.p_lv xb
  have s1 : T.p b x = T.p x b := by
    rw [← num, ← num, H.symm (ψ x) (ψ b), Herm.norm_star]
  have s2 : T.p z x = T.p x z := by
    rw [← num, ← num, H.symm (ψ x) (ψ z), Herm.norm_star]
  rw [s1, s2, hz, h1]
  have : 1 - T.p x b - (1 - T.p x b) = 0 := by ring
  rw [this, map_zero]

include I one num in
/-- **The rays of the states are closed under exclusion.** -/
theorem Table.rayed : H.Rayed (Table.raySet K ψ) where
  smul := by
    rintro _ ⟨x, q, rfl⟩ k
    exact ⟨x, q * k, (smul_mul _ _ _).symm⟩
  rest := by
    rintro _ ⟨x, q, rfl⟩ _ ⟨b, k, rfl⟩ h0
    have k0 : k ≠ 0 := fun h => h0 (by rw [h, smul_zero'])
    have n := Table.vec_ne one b
    -- a multiple of `ψ b` gives the same
    have e1 : H.rest (ψ b <• k) (ψ x <• q) = H.rest (ψ b) (ψ x) <• q := by
      unfold Herm.rest co
      rw [H.smul_left, H.smul_right, H.q_smul, smul_sub, ← smul_mul, ← smul_mul]
      congr 3
      have q1 : H.q (ψ b) = 1 := one b
      rw [q1, inv_one, mul_one, one_mul, mul_inv_rev]
      simp only [mul_assoc]
      rw [inv_mul_cancel_left₀ (star_ne_zero.2 k0), mul_inv_cancel_left₀ k0]
    rw [e1]
    by_cases xb : x = b
    · subst xb
      refine ⟨x, 0, ?_⟩
      have : H.rest (ψ x) (ψ x) = 0 := by unfold Herm.rest; rw [H.co_self n, smul_one', sub_self]
      rw [this, smul_zero, smul_zero']
    · rw [T.vec_rest I one num xb]
      exact ⟨_, _, (smul_mul _ _ _).symm⟩

end vectors

section space

variable {X : Type u}

/-- four states exclude one another: some state excludes any three that exclude one another -/
theorem _root_.ChainLaw.Table.fourth {T : Table X} (sym : ∀ x y, T.p x y = T.p y x) {b c d e : X} (bc : T.p b c = 0) (bd : T.p b d = 0)
    (be : T.p b e = 0) (cd : T.p c d = 0) (ce : T.p c e = 0) (de : T.p d e = 0) {x y z : X} (xy : T.p x y = 0)
    (xz : T.p x z = 0) (yz : T.p y z = 0) : ∃ w, T.p w x = 0 ∧ T.p w y = 0 ∧ T.p w z = 0 := by
  have hl : [x, y, z].Pairwise (fun a b => T.p a b = 0) := by simp [xy, xz, yz]
  by_contra no
  push Not at no
  have full : ∀ w, T.sum w [x, y, z] = 1 := by
    intro w
    refine (T.on_iff hl w).2 fun s hs => ?_
    exact absurd (hs z (by simp)) (no s (hs x (by simp)) (hs y (by simp)))
  have hm : [b, c, d, e].Pairwise (fun a b => T.p a b = 0) := by simp [bc, bd, be, cd, ce, de]
  have le : ∀ w, T.sum w [b, c, d, e] ≤ 1 := fun w => (T.rem w _ hm).1
  have f1 := full b; have f2 := full c; have f3 := full d; have f4 := full e
  have l1 := le x; have l2 := le y; have l3 := le z
  simp only [Table.sum_cons, Table.sum_nil, add_zero] at f1 f2 f3 f4 l1 l2 l3
  rw [sym x b, sym x c, sym x d, sym x e] at l1
  rw [sym y b, sym y c, sym y d, sym y e] at l2
  rw [sym z b, sym z c, sym z d, sym z e] at l3
  linarith

section facts

variable {T : Table X} (sym : ∀ x y, T.p x y = T.p y x) (a : X) {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K]
  [StarRing K] [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} {ψ : X → V} (I : H.Inner)
  (one : ∀ x, H.form (ψ x) (ψ x) = 1) (num : ∀ x y, ‖H.form (ψ x) (ψ y)‖ ^ 2 = T.p x y)

omit [Scalars K] [NormedAlgebra ℝ K] in
theorem _root_.ChainLaw.Table.raySet_mem (x : X) : ψ x ∈ Table.raySet K ψ := ⟨x, 1, (smul_one' _).symm⟩

include sym in
/-- **every ray of a state that excludes `a` has a vector in `W`** -/
theorem _root_.ChainLaw.Table.third_vec : ∀ x ∈ Table.raySet K ψ, x ≠ 0 → H.form (ψ a) x = 0 →
    ∃ k : K, k ≠ 0 ∧ x <• k ∈ (T.rayed I one num).W (Table.raySet K ψ) (ψ a) := by
  rintro _ ⟨y, q, rfl⟩ x0 ax
  have q0 : q ≠ 0 := fun h => x0 (by rw [h, smul_zero'])
  rw [H.smul_right] at ax
  have ay : H.form (ψ a) (ψ y) = 0 := (mul_eq_zero.1 ax).resolve_right q0
  have pay : T.p a y = 0 := by rw [← num, ay, norm_zero]; ring
  obtain ⟨v, v1, v2, v3⟩ := T.third pay
  -- `ψ v = ψ a α + ψ y β`
  set α := H.form (ψ a) (ψ v) with hα
  set β := H.form (ψ y) (ψ v) with hβ
  have α0 : α ≠ 0 := fun h => v2 (by rw [sym, ← num, ← hα, h, norm_zero]; ring)
  have β0 : β ≠ 0 := fun h => v3 (by rw [sym, ← num, ← hβ, h, norm_zero]; ring)
  have e1 : ψ v = ψ a <• α + ψ y <• β := by
    apply sub_eq_zero.1
    apply H.aniso
    have ya := H.symm0 ay
    have s1 : H.form (ψ v) (ψ a) = star α := H.symm _ _
    have s2 : H.form (ψ v) (ψ y) = star β := H.symm _ _
    have this : star α * α + star β * β = 1 := by
      rw [star_mul_self, star_mul_self]
      show algebraMap ℝ K _ + algebraMap ℝ K _ = 1
      rw [← map_add, hα, hβ, num, num, sym a v, sym y v, v1, map_one]
    have f2 : H.form (ψ v) (ψ a <• α + ψ y <• β) = 1 := by
      rw [H.add_right, H.smul_right, H.smul_right, s1, s2, this]
    have f3 : H.form (ψ a <• α + ψ y <• β) (ψ v) = 1 := by
      rw [H.add_left, H.smul_left, H.smul_left, ← hα, ← hβ, this]
    have f4 : H.form (ψ a <• α + ψ y <• β) (ψ a <• α + ψ y <• β) = 1 := by
      rw [H.add_left, H.add_right, H.add_right, H.smul_left, H.smul_left, H.smul_left, H.smul_left, H.smul_right,
        H.smul_right, H.smul_right, H.smul_right, one, one, ay, ya, one_mul, one_mul, zero_mul, zero_mul, mul_zero,
        mul_zero, add_zero, zero_add, this]
    rw [H.sub_left, H.sub_right, H.sub_right, one, f2, f3, f4, sub_self]
  refine ⟨q⁻¹ * (β * α⁻¹), mul_ne_zero (inv_ne_zero q0) (mul_ne_zero β0 (inv_ne_zero α0)), ?_, ?_⟩
  · rw [H.smul_right, H.smul_right, ay, zero_mul, zero_mul]
  · refine ⟨v, α⁻¹, ?_⟩
    rw [e1, smul_add, ← smul_mul, ← smul_mul, ← smul_mul, mul_inv_cancel_left₀ q0, mul_inv_cancel₀ α0, smul_one']

include sym in
/-- **some vector of `W` is orthogonal to a given one**, if three states exclude one another -/
theorem _root_.ChainLaw.Table.orth_vec {b c d : X} (bc : T.p b c = 0) (bd : T.p b d = 0) (cd : T.p c d = 0) :
    ∀ u ∈ (T.rayed I one num).W (Table.raySet K ψ) (ψ a), ∃ w ∈ (T.rayed I one num).W (Table.raySet K ψ) (ψ a),
      w ≠ 0 ∧ H.form u w = 0 := by
  have he : ψ a ∈ Table.raySet K ψ := Table.raySet_mem a
  have vne := Table.vec_ne one
  intro u hu
  -- a state `y` that excludes `a`, with `u` on its ray
  obtain ⟨y, ay, q, rfl⟩ : ∃ y, T.p a y = 0 ∧ ∃ q : K, u = ψ y <• q := by
    by_cases u0 : u = 0
    · obtain ⟨y, h1⟩ : ∃ y, T.p a y = 0 := by
        by_cases k : T.p a b = 0
        · exact ⟨b, k⟩
        · by_cases h : b = a
          · exact ⟨c, by rw [← h]; exact bc⟩
          · exact ⟨T.lv a b, T.symm0 (T.lv_perp h)⟩
      exact ⟨y, h1, 0, by rw [u0, smul_zero']⟩
    · obtain ⟨y, q, rfl⟩ := (T.rayed I one num).W_mem (one a) he hu
      have q0 : q ≠ 0 := fun h => u0 (by rw [h, smul_zero'])
      have := hu.1
      rw [H.smul_right] at this
      exact ⟨y, by rw [← num, (mul_eq_zero.1 this).resolve_right q0, norm_zero]; ring, q, rfl⟩
  -- a state that excludes both
  obtain ⟨z, az, yz⟩ : ∃ z, T.p a z = 0 ∧ T.p y z = 0 := by
    have hl : [a, y].Pairwise (fun a b => T.p a b = 0) := by simp [ay]
    by_contra no
    push Not at no
    have full : ∀ w, T.sum w [a, y] = 1 := fun w => (T.on_iff hl w).2 fun s hs => by
      have h1 := hs a (by simp); have h2 := hs y (by simp)
      exact absurd (T.symm0 h2) (no s (T.symm0 h1))
    have hm : [b, c, d].Pairwise (fun a b => T.p a b = 0) := by simp [bc, bd, cd]
    have f1 := full b; have f2 := full c; have f3 := full d
    have l1 := (T.rem a _ hm).1; have l2 := (T.rem y _ hm).1
    simp only [Table.sum_cons, Table.sum_nil, add_zero] at f1 f2 f3 l1 l2
    rw [sym a b, sym a c, sym a d] at l1
    rw [sym y b, sym y c, sym y d] at l2
    linarith
  obtain ⟨k, k0, h4⟩ := Table.third_vec sym a I one num (ψ z) ⟨z, 1, (smul_one' _).symm⟩ (vne z) (T.vec_zero num az)
  exact ⟨_, h4, smul_ne (vne z) k0, by rw [H.smul_right, H.smul_left, T.vec_zero num yz, mul_zero, zero_mul]⟩

include sym in
/-- **some vector of `W` is orthogonal to two given ones**, if four states exclude one another -/
theorem _root_.ChainLaw.Table.big_vec {b c d e : X} (bc : T.p b c = 0) (bd : T.p b d = 0) (be : T.p b e = 0) (cd : T.p c d = 0)
    (ce : T.p c e = 0) (de : T.p d e = 0) : ∀ u ∈ (T.rayed I one num).W (Table.raySet K ψ) (ψ a),
    ∀ v ∈ (T.rayed I one num).W (Table.raySet K ψ) (ψ a), ∃ w ∈ (T.rayed I one num).W (Table.raySet K ψ) (ψ a),
      w ≠ 0 ∧ H.form u w = 0 ∧ H.form v w = 0 := by
  have third := Table.third_vec sym a I one num
  have he : ψ a ∈ Table.raySet K ψ := Table.raySet_mem a
  have vz := fun {x y} => T.vec_zero (x := x) (y := y) num
  have vne := Table.vec_ne one
  set S := Table.raySet K ψ with hS
  set Ry := T.rayed I one num
  intro u hu v hv
  -- two states whose span contains `u` and `v`
  have span : ∃ y z, T.p a y = 0 ∧ T.p a z = 0 ∧ T.p y z = 0 ∧ ∀ s, T.p s y = 0 → T.p s z = 0 →
      H.form u (ψ s) = 0 ∧ H.form v (ψ s) = 0 := by
    -- states that exclude `a`
    have st : ∀ u ∈ Ry.W S (ψ a), ∃ y, T.p a y = 0 ∧ ∃ q : K, u = ψ y <• q := by
      intro u hu
      by_cases u0 : u = 0
      · obtain ⟨y, h1, -⟩ : ∃ y, T.p a y = 0 ∧ True := by
          by_cases k : T.p a b = 0
          · exact ⟨b, k, trivial⟩
          · have ab : b ≠ a ∨ b = a := by tauto
            rcases ab with h | h
            · exact ⟨T.lv a b, T.symm0 (T.lv_perp h), trivial⟩
            · exact ⟨c, by rw [← h]; exact bc, trivial⟩
        exact ⟨y, h1, 0, by rw [u0, smul_zero']⟩
      · obtain ⟨y, q, rfl⟩ := Ry.W_mem (one a) he hu
        have q0 : q ≠ 0 := fun h => u0 (by rw [h, smul_zero'])
        have := hu.1
        rw [H.smul_right] at this
        exact ⟨y, by rw [← num, (mul_eq_zero.1 this).resolve_right q0, norm_zero]; ring, q, rfl⟩
    obtain ⟨y, ay, q, rfl⟩ := st u hu
    obtain ⟨x, ax, r, rfl⟩ := st v hv
    by_cases xy : x = y
    · subst xy
      -- any state that excludes both
      obtain ⟨z, az, xz⟩ : ∃ z, T.p a z = 0 ∧ T.p x z = 0 := by
        have hl : [a, x].Pairwise (fun a b => T.p a b = 0) := by simp [ay]
        by_contra no
        push Not at no
        have full : ∀ w, T.sum w [a, x] = 1 := fun w => (T.on_iff hl w).2 fun s hs => by
          have h1 := hs a (by simp); have h2 := hs x (by simp)
          exact absurd (T.symm0 h2) (no s (T.symm0 h1))
        have hm : [b, c, d].Pairwise (fun a b => T.p a b = 0) := by simp [bc, bd, cd]
        have f1 := full b; have f2 := full c; have f3 := full d
        have l1 := (T.rem a _ hm).1; have l2 := (T.rem x _ hm).1
        simp only [Table.sum_cons, Table.sum_nil, add_zero] at f1 f2 f3 l1 l2
        rw [sym a b, sym a c, sym a d] at l1
        rw [sym x b, sym x c, sym x d] at l2
        linarith
      exact ⟨x, z, ay, az, xz, fun s h1 _ => by
        have := vz (T.symm0 h1)
        exact ⟨by rw [H.smul_left, this, mul_zero], by rw [H.smul_left, this, mul_zero]⟩⟩
    · refine ⟨y, T.lv y x, ay, ?_, T.symm0 (T.lv_perp xy), fun s h1 h2 => ?_⟩
      · have := T.no_eq (b := y) (x := x) (T.symm0 (T.symm0 ay))
        have h1 : T.p x a = 0 := T.symm0 ax
        rw [this] at h1
        have n : 1 - T.p x y ≠ 0 := by have := T.lt_one xy; linarith
        exact T.symm0 ((mul_eq_zero.1 h1).resolve_left n)
      · have k1 := vz (T.symm0 h1)
        have k2 : T.p x s = 0 := by rw [T.no_eq h1, T.symm0 h2, mul_zero]
        have k2 := vz k2
        exact ⟨by rw [H.smul_left, k1, mul_zero], by rw [H.smul_left, k2, mul_zero]⟩
  obtain ⟨y, z, ay, az, yz, h1⟩ := span
  obtain ⟨w, wa, wy, wz⟩ := T.fourth sym bc bd be cd ce de ay az yz
  obtain ⟨h2, h3⟩ := h1 w wy wz
  obtain ⟨k, k0, h4⟩ := third (ψ w) ⟨w, 1, (smul_one' _).symm⟩ (vne w) (vz (T.symm0 wa))
  exact ⟨_, h4, smul_ne (vne w) k0, by rw [H.smul_right, h2, zero_mul], by rw [H.smul_right, h3, zero_mul]⟩

end facts

/-- the states of a table over `K` are the rays of a space -/
theorem _root_.ChainLaw.Table.exists_space {T : Table X} {perp : X → X → Prop} (zero : ∀ x y, T.p x y = 0 ↔ perp x y)
    (sym : ∀ x y, T.p x y = T.p y x)
    (three : ∃ a b c, perp a b ∧ perp a c ∧ perp b c) (a : X) {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    [FiniteDimensional ℝ K] (h : T.Rays K) :
    ∃ (V : Type u) (_ : AddCommGroup V) (_ : Module Kᵐᵒᵖ V) (H : Herm K V) (C : Subfield K) (H₀ : AddSubgroup V)
      (φ : X → V), IsSpaceOf perp H C H₀ φ ∧ ∀ x y, H.wt (φ x) (φ y) = T.p x y := by
  obtain ⟨V, i1, i2, H, ψ, I, com, one, num, dense⟩ := h.vectors
  refine ⟨V, i1, i2, H, ?_⟩
  have Ry := T.rayed I one num
  set S := Table.raySet K ψ with hS
  have he : ψ a ∈ S := ⟨a, 1, (smul_one' _).symm⟩
  have vz := fun {x y} => T.vec_zero (x := x) (y := y) num
  have vne := Table.vec_ne one
  obtain ⟨b, c, d, bc, bd, cd⟩ := three
  rw [← zero] at bc bd cd
  have third := Table.third_vec sym a I one num
  have big := Table.orth_vec sym a I one num bc bd cd
  have dense' : ∀ v, ∀ ε > 0, ∃ u ∈ S, H.len (v - u) < ε := fun v ε hε => by
    obtain ⟨x, q, h1⟩ := dense v ε hε; exact ⟨_, ⟨x, q, rfl⟩, h1⟩
  obtain ⟨w₀, h0, n0, -⟩ := big 0 (Ry.W_zero he)
  set C := Ry.C I (one a) he big h0 n0
  set H₀ := Ry.space I (one a) he big h0 n0
  have ex : ∀ x, ∃ h ∈ H₀, ∃ k : K, ψ x = h <• k := fun x =>
    Ry.exists_space I (one a) he big h0 n0 third ⟨x, 1, (smul_one' _).symm⟩
  choose φ hφ k hk using ex
  have k0 : ∀ x, k x ≠ 0 := fun x h => vne x (by rw [hk, h, smul_zero'])
  have φ0 : ∀ x, φ x ≠ 0 := fun x h => vne x (by rw [hk, h, smul_zero])
  have wte : ∀ x y, H.wt (φ x) (φ y) = T.p x y := by
    intro x y
    rw [← wt_smul (H := H) (u := φ x) (v := φ y) (k0 x) (k0 y), ← hk, ← hk, wt_unit (one x) (one y), num]
  refine ⟨C, H₀, φ,
    { inner := I
      complete := com
      star_mem := fun c hc => Ry.C_star I (one a) he big h0 n0 hc
      dense_C := fun z ε hε => Ry.C_dense I (one a) he big h0 n0 dense' z hε
      smul_mem := fun h hh c hc => Ry.space_smul I (one a) he big h0 n0 hh hc
      form_mem := fun u hu v hv => Ry.space_form I (one a) he big h0 n0 hu hv
      dense := fun v ε hε => Ry.space_dense I (one a) he big h0 n0 third dense' v hε
      mem := fun x => ⟨hφ x, φ0 x⟩
      ray := fun h hh hne => ?_
      inj := fun x y c e => ?_
      perp := fun x y => ?_ }, wte⟩
  · obtain ⟨x, q, e1⟩ := Ry.space_mem I (one a) he big h0 n0 hh
    have e2 : h = φ x <• (k x * q) := by rw [e1, hk x, ← smul_mul]
    refine ⟨x, k x * q, ?_, e2⟩
    have h1 := Ry.space_form I (one a) he big h0 n0 (hφ x) hh
    have h2 := Ry.space_form I (one a) he big h0 n0 (hφ x) (hφ x)
    rw [e2, H.smul_right] at h1
    have := mul_mem (inv_mem h2) h1
    rwa [inv_mul_cancel_left₀ (show H.form (φ x) (φ x) ≠ 0 from H.q_ne (φ0 x))] at this
  · have c0 : c ≠ 0 := fun h => φ0 x (by rw [e, h, smul_zero'])
    apply T.eq_of_one
    rw [← wte, e]
    have := wt_smul (H := H) (u := φ y) (v := φ y) c0 one_ne_zero
    rw [smul_one'] at this
    rw [this, wte, T.self]
  · rw [← zero, ← num, pow_eq_zero_iff two_ne_zero, norm_eq_zero, hk x, hk y, H.smul_left, H.smul_right]
    constructor
    · intro h
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (star_ne_zero.2 (k0 x)))).resolve_right (k0 y)
    · intro h; rw [h, zero_mul, mul_zero]

end space

end ChainLaw
