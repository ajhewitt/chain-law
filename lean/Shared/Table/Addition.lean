import Shared.Table.Changes
import Shared.Table.Planes

/-!
# Changes can be added

What happens when one goes once round (`Round.go_round`); three ways interfere only in pairs (`Tri.three_ways`);
and the changes form an additive group, on whose span the form is positive definite.
-/

set_option autoImplicit false

open Filter Topology

namespace ChainLaw.Table

variable {X : Type*} {T : Table X}

namespace Round

variable {c u t v v' : X}

theorem swap (R : T.Round c u t v v') : T.Round c u t v' v :=
  ⟨R.cu, R.ct, R.ut, T.symm0 R.vv, fun w => (R.same w).trans and_comm,
    fun z => by rw [add_comm]; exact R.on z⟩

theorem inv_half (R : T.Round c u t v v') {x : X} (hx : T.p x c + T.p x u = 1)
    (hxc : T.p x c ≠ 0) :
    (T.p (T.lv v' x) c)⁻¹ - 1 = T.p u v * ((T.p x c)⁻¹ - 1) := by
  obtain ⟨_, a1, a2, a3, a4⟩ := R.half hx hxc
  have e : T.p (T.lv v' x) v * T.p x c = T.p (T.lv v' x) c * (T.p x u * T.p u v) := by
    rw [a1, a2]; ring
  have e1 : T.p (T.lv v' x) v = 1 - T.p (T.lv v' x) c := by linarith
  have e2 : T.p x u = 1 - T.p x c := by linarith
  rw [e1, e2] at e
  field_simp
  linear_combination e

/-- Half a round multiplies the squares of all lengths by `p u v`. -/
theorem pair_half (h : T.Three) (R : T.Round c u t v v') {x y : X}
    (hx : T.p x c + T.p x u = 1) (hxc : T.p x c ≠ 0)
    (hy : T.p y c + T.p y u = 1) (hyc : T.p y c ≠ 0) :
    h.pair (h.nu c (T.lv v' x)) (h.nu c (T.lv v' y)) =
      T.p u v * h.pair (h.nu c x) (h.nu c y) := by
  obtain ⟨_, a1, _, a3, a4⟩ := R.half hx hxc
  obtain ⟨_, b1, _, b3, b4⟩ := R.half hy hyc
  have k1 := h.pair_nu_line (T.symm0 R.cu) hx hxc hy hyc
  have k2 := h.pair_nu_line (T.symm0 R.cv) a3 a4 b3 b4
  have f := R.foc hx hxc hy hyc
  rw [R.inv_half hx hxc, R.inv_half hy hyc] at k2
  have g : (1 - T.p (T.lv v' x) (T.lv v' y)) / (T.p (T.lv v' x) c * T.p (T.lv v' y) c) =
      T.p u v * ((1 - T.p x y) / (T.p x c * T.p y c)) := by
    rw [← mul_div_assoc, div_eq_div_iff (mul_ne_zero a4 b4) (mul_ne_zero hxc hyc), ← f, a1, b1]
    ring
  rw [g] at k2
  linear_combination k2 / 2 - T.p u v / 2 * k1

/-- Once round multiplies every change on the line by `p u v`. -/
theorem go_round (h : T.Three) (R : T.Round c u t v v') {x : X}
    (hx : T.p x c + T.p x u = 1) (hxc : T.p x c ≠ 0) :
    h.no t (h.no v' (h.nu c x)) = T.p u v • h.nu c x := by
  have tc := T.symm0 R.ct
  have v'c := T.symm0 R.cv'
  obtain ⟨⟨hz, hzc⟩, _⟩ := R.go_on hx hxc
  have e : h.no t (h.no v' (h.nu c x)) = h.nu c (R.go x) := by
    rw [h.no_nu v'c, h.no_nu tc]; rfl
  rw [e, ← sub_eq_zero]
  set η := h.nu c (R.go x) - T.p u v • h.nu c x with hη
  have h1 : h.no c η = 0 := by
    rw [hη, map_sub, map_smul, h.no_nu_self, h.no_nu_self, smul_zero, sub_zero]
  have h2 : ∀ y, T.p y c = 0 → (η : X → ℝ) y = 0 := by
    intro y hy
    show (h.nu c (R.go x) : X → ℝ) y - T.p u v * (h.nu c x : X → ℝ) y = 0
    rw [h.nu_apply_perp _ hy, h.nu_apply_perp _ hy]; ring
  have h3 : (η : X → ℝ) c = 0 := by
    show (h.nu c (R.go x) : X → ℝ) c - T.p u v * (h.nu c x : X → ℝ) c = 0
    rw [h.nu_at, h.nu_at]; ring
  -- on the line of `c` and `u`
  have h4 : ∀ y, T.p y c + T.p y u = 1 → (η : X → ℝ) y = 0 := by
    intro y hy
    by_cases hyc : T.p y c = 0
    · exact h2 y hyc
    have k := h.pair_nu h1 h3 y
    have hyt : T.p y t = 0 := (R.tri.of_line hy).1
    have k2 : h.pair η (h.nu c y) = 0 := by
      rw [hη, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, ← e, h.pair_no,
        h.no_nu tc y, T.lv_of_perp hyt, ← h.no_no v', h.pair_no, h.no_nu v'c, h.no_nu v'c,
        R.pair_half h hx hxc hy hyc]
      simp
    rw [k2] at k
    have : (T.p y c)⁻¹ ≠ 0 := inv_ne_zero hyc
    have k3 : (T.p y c)⁻¹ * (η : X → ℝ) y = 0 := by linarith
    exact (mul_eq_zero.1 k3).resolve_left this
  apply F_eq
  intro y
  show (η : X → ℝ) y = 0
  by_cases hy : T.p y c + T.p y u = 1
  · exact h4 y hy
  by_cases hyc : T.p y c = 0
  · exact h2 y hyc
  -- elsewhere the no to what is left of `y` leads to the line
  obtain ⟨s, sc, su, hs, hlt, _⟩ := T.line_rem R.cu hy
  have hys : y ≠ s := T.ne_of_ne hyc sc
  have fix : ∀ z, T.p z c + T.p z u = 1 → h.no s (h.nu c z) = h.nu c z := by
    intro z hz
    have : T.p z s = 0 := T.symm0 ((T.line_iff R.cu z).1 hz s sc su)
    rw [h.no_nu sc, T.lv_of_perp this]
  have h5 : h.no s η = η := by rw [hη, map_sub, map_smul, fix _ hz, fix _ hx]
  have k1 := T.single hys (T.symm0 sc)
  have k2 := T.single hys (T.symm0 su)
  have pos : 1 - T.p y s ≠ 0 := by have := T.lt_one hys; intro k; linarith
  have on : T.p (T.lv s y) c + T.p (T.lv s y) u = 1 := by
    refine mul_left_cancel₀ pos ?_
    rw [mul_add, ← k1, ← k2, hs]; ring
  have := congrArg (fun g : T.F => (g : X → ℝ) y) h5
  simp only [h.no_apply] at this
  rw [← this, h4 _ on, mul_zero]

end Round

/-- The opening step of `Answers.three_ways`: for a fixed `x_u` the change depends linearly on that at `x_t`. -/
theorem Tri.left {c u t x q : X} (H : T.Tri c u t) (h : T.Three) (hx : T.On3 c u t x)
    (hxc : T.p x c ≠ 0) (R : T.Round u (T.lv u x) q c t) :
    h.nu c x - h.nu c (T.lv u x) =
      (T.p (T.lv u x) c)⁻¹ • h.D c (h.no q (h.nu c (T.lv t x))) := by
  have uc := T.symm0 H.ab
  have tc := T.symm0 H.ac
  have xu : x ≠ u := T.ne_of_ne hxc uc
  have xt : x ≠ t := T.ne_of_ne hxc tc
  have onu : T.On3 c u t u := by unfold On3; rw [T.self, uc, H.bc]; norm_num
  have ont : T.On3 c u t t := by unfold On3; rw [T.self, tc, T.symm0 H.bc]; norm_num
  have x2c := T.single xu H.ab
  have x1c := T.single xt H.ac
  have x1u := T.single xt H.bc
  have x2on := H.lv_on3 hx onu xu
  have x2u : T.p (T.lv u x) u = 0 := T.lv_perp xu
  have x1on := H.lv_on3 hx ont xt
  have x1t : T.p (T.lv t x) t = 0 := T.lv_perp xt
  unfold On3 at x2on x1on
  set x₂ := T.lv u x with hx2
  set x₁ := T.lv t x with hx1
  have a2 : T.p x₂ c ≠ 0 := fun k => hxc (by rw [x2c, k, mul_zero])
  have a1 : T.p x₁ c ≠ 0 := fun k => hxc (by rw [x1c, k, mul_zero])
  have b2 : 1 - T.p x u ≠ 0 := by have := T.lt_one xu; intro k; linarith
  have b1 : 1 - T.p x t ≠ 0 := by have := T.lt_one xt; intro k; linarith
  set φ := (T.p x c)⁻¹ • T.f x with hφ
  set n := h.D u φ with hn
  have φu : (φ : X → ℝ) u = (T.p x₁ c)⁻¹ * T.p x₁ u := by
    show (T.p x c)⁻¹ * T.p x u = _
    rw [x1c, x1u]; field_simp
  have noφ : h.no u φ = (T.p x₂ c)⁻¹ • T.f x₂ := by
    rw [hφ, map_smul, h.no_f, smul_smul, x2c]
    congr 1; field_simp
  have n_eq : n = φ - (T.p x₂ c)⁻¹ • T.f x₂ - (φ : X → ℝ) u • T.f u := by
    rw [hn, h.D_apply, noφ]
  have e1 : h.D c n = h.nu c x - h.nu c x₂ := by
    rw [n_eq, map_sub, map_sub, LinearMap.map_smul (h.D c) _ (T.f x₂),
      LinearMap.map_smul (h.D c) _ (T.f u), h.D_perp uc, smul_zero, sub_zero, hφ, map_smul]
    rfl
  have e2 : h.no t n = h.nu c x₁ := by
    have t1 : h.no t φ = (T.p x₁ c)⁻¹ • T.f x₁ := by
      rw [hφ, map_smul, h.no_f, smul_smul, x1c]
      congr 1; field_simp
    have t2 : h.no t (T.f x₂) = T.p x₂ c • T.f c := by
      have : T.lv t x₂ = c := T.lv_line H.ac (by linarith) (T.ne_of_ne a2 tc)
      rw [h.no_f, this]; congr 1; linarith
    have t3 : h.no t (T.f u) = T.f u := by
      rw [h.no_f, H.bc, T.lv_of_perp H.bc]; simp
    have t4 : (1 - T.p x₁ c) • T.f (T.lv c x₁) = T.p x₁ u • T.f u := by
      by_cases hc : x₁ = c
      · rw [hc, T.self, H.ab]; simp
      · rw [T.lv_line uc (by linarith) hc]; congr 1; linarith
    rw [n_eq, map_sub, map_sub, LinearMap.map_smul (h.no t) _ (T.f x₂),
      LinearMap.map_smul (h.no t) _ (T.f u), t1, t2, t3, φu]
    unfold Three.nu
    rw [h.D_apply, h.no_f, t4, f_apply, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul,
      inv_mul_cancel₀ a2, inv_mul_cancel₀ a1]
    abel
  have e3 : h.no q (h.no t n) = T.p x₂ c • n := by
    by_cases hxu : T.p x u = 0
    · have : n = 0 := by rw [hn, hφ, map_smul, h.D_perp hxu, smul_zero]
      rw [this]; simp
    · have k : n = ((T.p x c)⁻¹ * T.p x u) • h.nu u x := by
        rw [hn, hφ, map_smul]; unfold Three.nu
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ hxu, mul_one]
      have on : T.p x u + T.p x x₂ = 1 := by rw [hx2, T.p_lv xu]; ring
      rw [k, map_smul, map_smul, R.go_round h on hxu, smul_comm]
  rw [← e2, e3, map_smul, smul_smul, inv_mul_cancel₀ a2, one_smul, e1]

/-- **`Answers.three_ways`: three ways interfere only in pairs.** -/
theorem Tri.three_ways {c u t x : X} (H : T.Tri c u t) (h : T.Three) (hx : T.On3 c u t x)
    (hxc : T.p x c ≠ 0) : h.nu c x = h.nu c (T.lv t x) + h.nu c (T.lv u x) := by
  have uc := T.symm0 H.ab
  have tc := T.symm0 H.ac
  have H' : T.Tri c t u := ⟨H.ac, H.ab, T.symm0 H.bc⟩
  by_cases hne : x = c
  · subst hne
    rw [T.lv_of_perp H.ac, T.lv_of_perp H.ab, h.nu_self, add_zero]
  -- a change on the line of `c` and `x` that is shorter by a factor
  have u0c : T.p (T.lv c x) c = 0 := T.lv_perp hne
  obtain ⟨t0, t0c, t0u⟩ := h.apart (T.ne_of_zero u0c).symm
  obtain ⟨v, v', R, vu, vt⟩ := Round.ofThird
    (⟨T.symm0 u0c, T.symm0 t0c, T.symm0 t0u⟩ : T.Tri c (T.lv c x) t0)
  have xon : T.p x c + T.p x (T.lv c x) = 1 := by rw [T.p_lv hne]; ring
  set κ := T.p (T.lv c x) v with hκ
  have κ0 : κ ≠ 0 := fun k => vu (T.symm0 k)
  have κ1 : κ < 1 := T.lt_one (T.ne_of_ne vt (T.symm0 t0u)).symm
  obtain ⟨⟨zon, zc⟩, _⟩ := R.go_on xon hxc
  have hz : h.nu c (R.go x) = κ • h.nu c x := by
    rw [← R.go_round h xon hxc, h.no_nu (T.symm0 R.cv'), h.no_nu t0c]; rfl
  set z := R.go x with hzdef
  have onc : T.On3 c u t c := by unfold On3; rw [T.self, H.ab, H.ac]; norm_num
  have z3 : T.On3 c u t z := by
    refine (H.on3_iff z).2 fun w wc wu wt => ?_
    have w1 := (H.on3_iff _).1 (H.lv_on3 hx onc hne) w wc wu wt
    exact (T.line_iff R.cu z).1 zon w wc w1
  have onu : T.On3 c u t u := by unfold On3; rw [T.self, uc, H.bc]; norm_num
  have ont : T.On3 c u t t := by unfold On3; rw [T.self, tc, T.symm0 H.bc]; norm_num
  have facts : ∀ x, T.On3 c u t x → T.p x c ≠ 0 →
      (T.p (T.lv t x) c + T.p (T.lv t x) u = 1 ∧ T.p (T.lv t x) c ≠ 0) ∧
      (T.p (T.lv u x) c + T.p (T.lv u x) t = 1 ∧ T.p (T.lv u x) c ≠ 0) := by
    intro x hx hxc
    have xu : x ≠ u := T.ne_of_ne hxc uc
    have xt : x ≠ t := T.ne_of_ne hxc tc
    have k1 := H.lv_on3 hx ont xt
    have k2 := H.lv_on3 hx onu xu
    have k3 : T.p (T.lv t x) t = 0 := T.lv_perp xt
    have k4 : T.p (T.lv u x) u = 0 := T.lv_perp xu
    unfold On3 at k1 k2
    refine ⟨⟨by linarith, fun k => hxc ?_⟩, ⟨by linarith, fun k => hxc ?_⟩⟩
    · rw [T.single xt H.ac, k, mul_zero]
    · rw [T.single xu H.ab, k, mul_zero]
  obtain ⟨⟨x1on, x1c⟩, ⟨x2on, x2c⟩⟩ := facts x hx hxc
  obtain ⟨⟨z1on, z1c⟩, ⟨z2on, z2c⟩⟩ := facts z z3 zc
  obtain ⟨y, y3, yc, _, _, y1, y2⟩ := H.join z1on z1c x2on x2c
  -- the part of the change that `Answers.three_ways` denies
  let i : T.F → T.F := fun g => g - h.no t g - h.no u g
  have i_nu : ∀ x, i (h.nu c x) = h.nu c x - h.nu c (T.lv t x) - h.nu c (T.lv u x) := by
    intro x; simp only [i]; rw [h.no_nu tc, h.no_nu uc]
  have i_smul : ∀ (a : ℝ) g, i (a • g) = a • i g := by
    intro a g; simp only [i]; rw [map_smul, map_smul, smul_sub, smul_sub]
  have n1 : h.nu c (T.lv t z) = κ • h.nu c (T.lv t x) := by
    rw [← h.no_nu tc, hz, map_smul, h.no_nu tc]
  have n2 : h.nu c (T.lv u z) = κ • h.nu c (T.lv u x) := by
    rw [← h.no_nu uc, hz, map_smul, h.no_nu uc]
  -- linear in the one part
  have s1 : i (h.nu c y) = κ • i (h.nu c x) := by
    have x2u : T.p (T.lv u x) u = 0 := T.lv_perp (T.ne_of_ne hxc uc)
    obtain ⟨q, Q⟩ := Round.of (c := u) (T.symm0 H.ab) H.bc H.ac x2on
    have k1 := H.left h hx hxc Q.symm
    have k2 := H.left h y3 yc (by rw [y2]; exact Q.symm)
    rw [y1, y2, n1, map_smul, map_smul, smul_comm] at k2
    rw [i_nu, i_nu, y1, y2, n1]
    calc h.nu c y - κ • h.nu c (T.lv t x) - h.nu c (T.lv u x)
        = (h.nu c y - h.nu c (T.lv u x)) - κ • h.nu c (T.lv t x) := by abel
      _ = κ • ((h.nu c x - h.nu c (T.lv u x)) - h.nu c (T.lv t x)) := by
          rw [k2, k1]; exact (smul_sub _ _ _).symm
      _ = _ := by congr 1; abel
  -- linear in the other
  have s2 : i (h.nu c z) = κ • i (h.nu c y) := by
    have z1t : T.p (T.lv t z) t = 0 := T.lv_perp (T.ne_of_ne zc tc)
    obtain ⟨q, Q⟩ := Round.of (c := t) (T.symm0 H.ac) (T.symm0 H.bc) H.ab z1on
    have z3' : T.On3 c t u z := by unfold On3 at *; linarith
    have y3' : T.On3 c t u y := by unfold On3 at *; linarith
    have k1 := H'.left h z3' zc Q.symm
    have k2 := H'.left h y3' yc (by rw [y1]; exact Q.symm)
    rw [n2, map_smul, map_smul, smul_comm] at k1
    rw [y1, y2] at k2
    rw [i_nu, i_nu, y1, y2, n2]
    calc h.nu c z - h.nu c (T.lv t z) - κ • h.nu c (T.lv u x)
        = κ • ((h.nu c y - h.nu c (T.lv t z)) - h.nu c (T.lv u x)) := by
          rw [k1, k2]; exact (smul_sub _ _ _).symm
      _ = _ := rfl
  have s3 : i (h.nu c x) = 0 := by
    have k : κ • i (h.nu c x) = κ • (κ • i (h.nu c x)) := by
      have e := i_smul κ (h.nu c x)
      rw [← hz, s2, s1] at e
      exact e.symm
    have k2 : (κ * (1 - κ)) • i (h.nu c x) = 0 := by
      have e : (κ * (1 - κ)) • i (h.nu c x) =
          κ • i (h.nu c x) - κ • (κ • i (h.nu c x)) := by module
      rw [e, ← k, sub_self]
    exact (smul_eq_zero.1 k2).resolve_left (mul_ne_zero κ0 (by intro q; linarith))
  rw [i_nu] at s3
  rw [sub_sub, sub_eq_zero] at s3
  exact s3

/-! ### The group of the changes -/

namespace Three

theorem add_line (h : T.Three) {c v y z : X} (vc : T.p v c = 0)
    (hy : T.p y c + T.p y v = 1) (hyc : T.p y c ≠ 0)
    (hz : T.p z c + T.p z v = 1) (hzc : T.p z c ≠ 0) :
    ∃ w, T.p w c + T.p w v = 1 ∧ T.p w c ≠ 0 ∧ h.nu c w = h.nu c y + h.nu c z := by
  obtain ⟨t, tc, tv⟩ := h.apart (T.ne_of_zero vc).symm
  have H : T.Tri c v t := ⟨T.symm0 vc, T.symm0 tc, T.symm0 tv⟩
  obtain ⟨u, s, R, uv, ut⟩ := Round.ofThird H
  have sv : T.p s v ≠ 0 := by
    intro k
    have := R.swap.symm.uv
    have h2 := (R.on s).1 (by rw [T.self, T.symm0 R.vv, zero_add])
    rw [k, zero_add] at h2
    have := T.eq_of_one h2
    subst this
    exact ut R.vv
  obtain ⟨x1, x1on, x1c, x1t⟩ := R.lift uv hy hyc
  obtain ⟨x2, x2on, x2c, x2t⟩ := R.swap.lift sv hz hzc
  have K : T.Tri c u s := R.symm.tri
  obtain ⟨x, x3, xc, _, _, xs, xu⟩ := K.join x1on x1c x2on x2c
  have e := K.three_ways h x3 xc
  rw [xs, xu] at e
  have xt : x ≠ t := T.ne_of_ne xc tc
  have ont : T.On3 c v t t := by
    unfold On3; rw [T.self, tc, tv]; norm_num
  refine ⟨T.lv t x, Tri.on_line (H.lv_on3 ((R.on3 x).1 x3) ont xt) (T.lv_perp xt), ?_, ?_⟩
  · intro k; exact xc (by rw [T.single xt H.ac, k, mul_zero])
  · rw [← h.no_nu tc, e, map_add, h.no_nu tc, h.no_nu tc, x1t, x2t]

theorem neg_line (h : T.Three) {c v y : X} (vc : T.p v c = 0)
    (hy : T.p y c + T.p y v = 1) (hyc : T.p y c ≠ 0) :
    ∃ w, T.p w c + T.p w v = 1 ∧ T.p w c ≠ 0 ∧ h.nu c w = -h.nu c y := by
  obtain ⟨t, tc, tv⟩ := h.apart (T.ne_of_zero vc).symm
  have H : T.Tri c v t := ⟨T.symm0 vc, T.symm0 tc, T.symm0 tv⟩
  obtain ⟨u, s, R, uv, ut⟩ := Round.ofThird H
  obtain ⟨x1, x1on, x1c, x1t⟩ := R.lift uv hy hyc
  have K : T.Tri c u s := R.symm.tri
  obtain ⟨x, xon, xc, xs⟩ := R.symm.swap.lift (fun k => ut (T.symm0 k)) x1on x1c
  have x3' : T.On3 c v t x := by
    have := ((⟨T.symm0 tc, T.symm0 vc, tv⟩ : T.Tri c t v).of_line xon).2
    unfold On3 at *; linarith
  have x3 : T.On3 c u s x := (R.on3 x).2 x3'
  have e := K.three_ways h x3 xc
  rw [xs] at e
  have uc : T.p u c = 0 := T.symm0 R.cv
  have xu : x ≠ u := T.ne_of_ne xc uc
  have xt : x ≠ t := T.ne_of_ne xc tc
  have lt : T.lv t x = c := T.lv_line H.ac (by linarith) xt
  have e2 := congrArg (h.no t) e
  rw [map_add, h.no_nu tc, h.no_nu tc, h.no_nu tc, x1t, lt, h.nu_self] at e2
  have w3 : T.On3 c u s (T.lv u x) := by
    refine K.lv_on3 x3 ?_ xu
    unfold On3; rw [T.self, uc, K.bc]; norm_num
  have wc : T.p (T.lv u x) c ≠ 0 := by
    intro k; exact xc (by rw [T.single xu K.ab, k, mul_zero])
  have wt : T.lv u x ≠ t := T.ne_of_ne wc tc
  have ont : T.On3 c v t t := by
    unfold On3; rw [T.self, tc, tv]; norm_num
  refine ⟨T.lv t (T.lv u x),
    Tri.on_line (H.lv_on3 ((R.on3 _).1 w3) ont wt) (T.lv_perp wt), ?_, ?_⟩
  · intro k; exact wc (by rw [T.single wt H.ac, k, mul_zero])
  · exact eq_neg_of_add_eq_zero_right e2.symm

/-- **The changes form an additive group.** -/
noncomputable def G (h : T.Three) (c : X) : AddSubgroup T.F where
  carrier := {g | ∃ x, T.p x c ≠ 0 ∧ h.nu c x = g}
  zero_mem' := ⟨c, by rw [T.self]; exact one_ne_zero, h.nu_self c⟩
  neg_mem' := by
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyc : y = c
    · subst hyc; exact ⟨y, hy, by rw [h.nu_self, neg_zero]⟩
    · obtain ⟨w, _, h2, h3⟩ := h.neg_line (T.lv_perp hyc)
        (by rw [T.p_lv hyc]; ring : T.p y c + T.p y (T.lv c y) = 1) hy
      exact ⟨w, h2, h3⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    by_cases hxc : x = c
    · subst hxc; exact ⟨y, hy, by rw [h.nu_self, zero_add]⟩
    by_cases hyc : y = c
    · subst hyc; exact ⟨x, hx, by rw [h.nu_self, add_zero]⟩
    have xon : T.p x c + T.p x (T.lv c x) = 1 := by rw [T.p_lv hxc]; ring
    have yon : T.p y c + T.p y (T.lv c y) = 1 := by rw [T.p_lv hyc]; ring
    have uc : T.p (T.lv c x) c = 0 := T.lv_perp hxc
    have wc : T.p (T.lv c y) c = 0 := T.lv_perp hyc
    by_cases huw : T.lv c y = T.lv c x
    · rw [huw] at yon
      obtain ⟨w, _, h2, h3⟩ := h.add_line uc xon hx yon hy
      exact ⟨w, h2, h3⟩
    set u := T.lv c x with hu
    set w := T.lv c y with hw
    set t := T.lv u w with ht
    have tu : T.p t u = 0 := T.lv_perp huw
    have tc : T.p t c = 0 := T.perp_lv huw (T.symm0 uc) wc
    have H : T.Tri c u t := ⟨T.symm0 uc, T.symm0 tc, T.symm0 tu⟩
    have y3 : T.On3 c u t y := by
      refine (H.on3_iff y).2 fun s sc su st => ?_
      have k : T.p s w = 0 := T.symm0 (by rw [T.single huw su, ← ht, T.symm0 st, mul_zero])
      exact (T.line_iff (T.symm0 wc) y).1 yon s sc k
    have yu : y ≠ u := T.ne_of_ne hy uc
    have yt : y ≠ t := T.ne_of_ne hy tc
    have onu : T.On3 c u t u := by unfold On3; rw [T.self, uc, H.bc]; norm_num
    have ont : T.On3 c u t t := by unfold On3; rw [T.self, tc, tu]; norm_num
    have y1on := Tri.on_line (H.lv_on3 y3 ont yt) (T.lv_perp yt)
    have y1c : T.p (T.lv t y) c ≠ 0 := by
      intro k; exact hy (by rw [T.single yt H.ac, k, mul_zero])
    have y2c : T.p (T.lv u y) c ≠ 0 := by
      intro k; exact hy (by rw [T.single yu H.ab, k, mul_zero])
    have y2on : T.p (T.lv u y) c + T.p (T.lv u y) t = 1 := by
      have k1 := H.lv_on3 y3 onu yu
      have k2 : T.p (T.lv u y) u = 0 := T.lv_perp yu
      unfold On3 at k1; linarith
    obtain ⟨a, a1, a2, a3⟩ := h.add_line uc xon hx y1on y1c
    obtain ⟨b, b1, b2, _, _, b3, b4⟩ := H.join a1 a2 y2on y2c
    refine ⟨b, b2, ?_⟩
    rw [H.three_ways h b1 b2, b3, b4, a3, H.three_ways h y3 hy, add_assoc]

theorem nu_mem (h : T.Three) {c x : X} (hx : T.p x c ≠ 0) : h.nu c x ∈ h.G c := ⟨x, hx, rfl⟩

/-- With a change the group contains arbitrarily short multiples of it. -/
theorem scale (h : T.Three) {c x : X} (hx : T.p x c ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ n : ℕ, κ ^ n • h.nu c x ∈ h.G c := by
  by_cases hne : x = c
  · subst hne
    exact ⟨1 / 2, by norm_num, by norm_num, fun n => by
      rw [h.nu_self, smul_zero]; exact (h.G x).zero_mem⟩
  have u0c : T.p (T.lv c x) c = 0 := T.lv_perp hne
  obtain ⟨t0, t0c, t0u⟩ := h.apart (T.ne_of_zero u0c).symm
  obtain ⟨v, v', R, vu, vt⟩ := Round.ofThird
    (⟨T.symm0 u0c, T.symm0 t0c, T.symm0 t0u⟩ : T.Tri c (T.lv c x) t0)
  have xon : T.p x c + T.p x (T.lv c x) = 1 := by rw [T.p_lv hne]; ring
  refine ⟨T.p (T.lv c x) v, lt_of_le_of_ne (T.nonneg _ _) fun k => vu (T.symm0 k.symm),
    T.lt_one (T.ne_of_ne vt (T.symm0 t0u)).symm, fun n => ?_⟩
  refine ⟨R.go^[n] x, (R.iter_on xon hx n).2, ?_⟩
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i1, i2⟩ := R.iter_on xon hx n
    rw [Function.iterate_succ_apply', pow_succ', mul_smul, ← ih, ← R.go_round h i1 i2,
      h.no_nu (T.symm0 R.cv'), h.no_nu t0c]
    rfl

/-- The space of the changes. -/
def N (h : T.Three) (c : X) : Submodule ℝ T.F := LinearMap.range (h.D c)

theorem mem_N (h : T.Three) {c : X} {g : T.F} :
    g ∈ h.N c ↔ h.no c g = 0 ∧ (g : X → ℝ) c = 0 := by
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨h.no_D c g, h.D_at c g⟩
  · rintro ⟨h1, h2⟩; exact ⟨g, by rw [h.D_apply, h1, h2]; simp⟩

theorem nu_mem_N (h : T.Three) (c x : X) : h.nu c x ∈ h.N c :=
  h.mem_N.2 ⟨h.no_nu_self c x, h.nu_at c x⟩

theorem N_eq (h : T.Three) (c : X) : h.N c = Submodule.span ℝ (h.G c : Set T.F) := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    refine F_ind (P := fun g => h.D c g ∈ Submodule.span ℝ (h.G c : Set T.F)) ?_ ?_ ?_ ?_ g
    · intro x
      by_cases hx : T.p x c = 0
      · rw [h.D_perp hx]; exact Submodule.zero_mem _
      · have : h.D c (T.f x) = T.p x c • h.nu c x := by
          unfold nu; rw [smul_smul, mul_inv_cancel₀ hx, one_smul]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (h.nu_mem hx))
    · rw [map_zero]; exact Submodule.zero_mem _
    · intro a b h1 h2; rw [map_add]; exact Submodule.add_mem _ h1 h2
    · intro a b h1; rw [map_smul]; exact Submodule.smul_mem _ _ h1
  · rw [Submodule.span_le]
    rintro _ ⟨x, _, rfl⟩; exact h.nu_mem_N c x

/-- A form that is not negative on a group is not negative on its real span. -/
theorem span_nonneg {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (G : AddSubgroup V) (hG : ∀ g ∈ G, 0 ≤ B g g) {v : V}
    (hv : v ∈ Submodule.span ℝ (G : Set V)) : 0 ≤ B v v := by
  obtain ⟨n, a, g, rfl⟩ := Submodule.mem_span_set'.1 hv
  let r : ℕ → Fin n → ℝ := fun m i => (⌊(m + 1 : ℝ) * a i⌋ : ℝ) / (m + 1)
  have hr : ∀ i, Tendsto (fun m => r m i) atTop (𝓝 (a i)) := by
    intro i
    have h0 : Tendsto (fun m : ℕ => (1 : ℝ) / (m + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Tendsto (fun m : ℕ => a i - 1 / ((m : ℝ) + 1)) atTop (𝓝 (a i)) := by
      simpa using tendsto_const_nhds.sub h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds ?_ ?_
    · intro m
      have p : (0 : ℝ) < m + 1 := by positivity
      have := Int.lt_floor_add_one ((m + 1 : ℝ) * a i)
      show a i - 1 / ((m : ℝ) + 1) ≤ _ / _
      rw [le_div_iff₀ p, sub_mul, one_div_mul_cancel p.ne']
      linarith
    · intro m
      have p : (0 : ℝ) < m + 1 := by positivity
      have := Int.floor_le ((m + 1 : ℝ) * a i)
      show _ / _ ≤ _
      rw [div_le_iff₀ p]; linarith
  have expand : ∀ b : Fin n → ℝ, B (∑ i, b i • (g i : V)) (∑ i, b i • (g i : V)) =
      ∑ i, ∑ j, b i * (b j * B (g i) (g j)) := by
    intro b
    have left : ∀ y, B (∑ i, b i • (g i : V)) y = ∑ i, b i * B (g i) y := by
      intro y
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
  have lim : Tendsto (fun m => ∑ i, ∑ j, r m i * (r m j * B (g i) (g j))) atTop
      (𝓝 (∑ i, ∑ j, a i * (a j * B (g i) (g j)))) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (hr i).mul ((hr j).mul_const _)
  rw [expand]
  refine ge_of_tendsto' lim fun m => ?_
  rw [← expand]
  have p : (0 : ℝ) < m + 1 := by positivity
  have e : ∑ i, r m i • (g i : V) =
      ((m : ℝ) + 1)⁻¹ • ∑ i, (⌊(m + 1 : ℝ) * a i⌋) • (g i : V) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show ((⌊(m + 1 : ℝ) * a i⌋ : ℝ) / (m + 1)) • (g i : V) = _
    rw [div_eq_inv_mul, mul_smul, Int.cast_smul_eq_zsmul]
  rw [e]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  have := hG _ (G.sum_mem fun i _ => G.zsmul_mem (g i).2 (⌊(m + 1 : ℝ) * a i⌋) :
    ∑ i, (⌊(m + 1 : ℝ) * a i⌋) • (g i : V) ∈ G)
  positivity

theorem pair_nonneg (h : T.Three) {c : X} {g : T.F} (hg : g ∈ h.N c) : 0 ≤ h.pair g g := by
  rw [h.N_eq] at hg
  refine span_nonneg h.pair (h.G c) ?_ hg
  rintro _ ⟨x, hx, rfl⟩
  rw [h.pair_nu_self hx, sub_nonneg]
  exact (one_le_inv₀ (lt_of_le_of_ne (T.nonneg _ _) hx.symm)).2 (T.le_one _ _)

/-- **The form is positive definite on the changes.** -/
theorem pair_definite (h : T.Three) {c : X} {g : T.F} (hg : g ∈ h.N c)
    (h0 : h.pair g g = 0) : g = 0 := by
  have orth : ∀ g' ∈ h.N c, h.pair g g' = 0 := by
    intro g' hg'
    by_contra hne
    have q := h.pair_nonneg hg'
    have key : ∀ s : ℝ, 0 ≤ 2 * s * h.pair g g' + s ^ 2 * h.pair g' g' := by
      intro s
      have := h.pair_nonneg (Submodule.add_mem _ hg (Submodule.smul_mem _ s hg'))
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
        h0, h.pair_symm g' g] at this
      nlinarith
    have k := key (-(h.pair g g') / (h.pair g' g' + 1))
    have p : 0 < h.pair g' g' + 1 := by linarith
    have p2 : 0 < h.pair g g' ^ 2 := by positivity
    have e : 2 * (-(h.pair g g') / (h.pair g' g' + 1)) * h.pair g g' +
        (-(h.pair g g') / (h.pair g' g' + 1)) ^ 2 * h.pair g' g' =
        -(h.pair g g' ^ 2 * (h.pair g' g' + 2)) / (h.pair g' g' + 1) ^ 2 := by
      field_simp; ring
    rw [e] at k
    have : -(h.pair g g' ^ 2 * (h.pair g' g' + 2)) / (h.pair g' g' + 1) ^ 2 < 0 := by
      apply div_neg_of_neg_of_pos <;> [nlinarith; positivity]
    linarith
  obtain ⟨h1, h2⟩ := h.mem_N.1 hg
  apply F_eq
  intro y
  show (g : X → ℝ) y = 0
  by_cases hy : T.p y c = 0
  · -- what excludes `c`
    rw [h.N_eq] at hg
    refine Submodule.span_induction (M := T.F) (p := fun (g : T.F) _ => (g : X → ℝ) y = 0)
      ?_ rfl ?_ ?_ hg
    · rintro _ ⟨x, _, rfl⟩; exact h.nu_apply_perp x hy
    · intro a b _ _ ha hb
      show (a : X → ℝ) y + (b : X → ℝ) y = 0
      rw [ha, hb, add_zero]
    · intro r a _ ha
      show r * (a : X → ℝ) y = 0
      rw [ha, mul_zero]
  · have k := h.pair_nu h1 h2 y
    rw [orth _ (h.nu_mem_N c y)] at k
    have k3 : (T.p y c)⁻¹ * (g : X → ℝ) y = 0 := by linarith
    exact (mul_eq_zero.1 k3).resolve_left (inv_ne_zero hy)

end Three

end ChainLaw.Table
