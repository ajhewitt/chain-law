import Shared.Space.Basic

/-!
# Weights of steps

The main step for numbers on spaces and for rankings.  To every pair of vectors that are not orthogonal let an element
`ω(u, v)` of a group belong that depends only on the lines and obeys the chain law
`ω(u, v) = ω(u, f) ω(f, v)` when `v - f` is orthogonal to `u` and to `f`.  Then
`ω(u, v) = N(u) c(q(u)⁻¹⟨u, v⟩) N(v)⁻¹` with a homomorphism `c` of the scalars into the group and a
weight `N` with `N(v a) = N(v) c(a)` (`Steps.weights`).

This is `Rankings.returns_as_numbers`, for any group, and with the positive real
numbers as the group it is `Geometry.map_has_size`.  The division ring and its involution are arbitrary.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw.Herm

variable {D V Γ : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] [Group Γ]
variable (H : Herm D V)

/-- What is asked of the numbers `ω(u, v)` of the steps from the line of `v` to the line of `u`. -/
structure Steps (ω : V → V → Γ) : Prop where
  left : ∀ u v (a : D), a ≠ 0 → ω (u <• a) v = ω u v
  right : ∀ u v (a : D), a ≠ 0 → ω u (v <• a) = ω u v
  self : ∀ u, u ≠ 0 → ω u u = 1
  mid : ∀ u f v, H.form u f ≠ 0 → H.form u (v - f) = 0 → H.form f (v - f) = 0 →
    ω u v = ω u f * ω f v

namespace Steps

variable {H} {ω : V → V → Γ} (S : H.Steps ω)

/-- The odds of `u` against `w` -/
def odds (_ : H.Steps ω) (u w : V) : Γ := ω u (u + w) * (ω w (u + w))⁻¹

theorem odds_inv (u w : V) : S.odds w u = (S.odds u w)⁻¹ := by
  unfold odds; rw [mul_inv_rev, inv_inv, add_comm w u]

/-- the odds can be read off from every vector whose projection on the plane is `u + w` -/
theorem odds_eq {u w v : V} (hu : u ≠ 0) (hw : w ≠ 0) (uw : H.form u w = 0)
    (h1 : H.form u (v - (u + w)) = 0) (h2 : H.form w (v - (u + w)) = 0) :
    ω u v * (ω w v)⁻¹ = S.odds u w := by
  have h3 : H.form (u + w) (v - (u + w)) = 0 := by rw [H.add_left, h1, h2, add_zero]
  have n1 : H.form u (u + w) ≠ 0 := by rw [H.add_right, uw, add_zero]; exact H.q_ne hu
  have n2 : H.form w (u + w) ≠ 0 := by rw [H.add_right, H.symm0 uw, zero_add]; exact H.q_ne hw
  rw [S.mid u (u + w) v n1 h1 h3, S.mid w (u + w) v n2 h2 h3, odds]
  group

theorem odds_smul (u w : V) {a : D} (ha : a ≠ 0) : S.odds (u <• a) (w <• a) = S.odds u w := by
  unfold odds; rw [← smul_add, S.left _ _ a ha, S.left _ _ a ha, S.right _ _ a ha, S.right _ _ a ha]

/-- three vectors that are orthogonal -/
theorem odds_mul {u w t : V} (hu : u ≠ 0) (hw : w ≠ 0) (ht : t ≠ 0) (uw : H.form u w = 0)
    (ut : H.form u t = 0) (wt : H.form w t = 0) : S.odds u w * S.odds w t = S.odds u t := by
  have wu := H.symm0 uw
  have tu := H.symm0 ut
  have tw := H.symm0 wt
  have e1 : (u + w + t) - (u + w) = t := by abel
  have e2 : (u + w + t) - (w + t) = u := by abel
  have e3 : (u + w + t) - (u + t) = w := by abel
  rw [← S.odds_eq (v := u + w + t) hu hw uw (by rw [e1, ut]) (by rw [e1, wt]),
    ← S.odds_eq (v := u + w + t) hw ht wt (by rw [e2, wu]) (by rw [e2, tu]),
    ← S.odds_eq (v := u + w + t) hu ht ut (by rw [e3, uw]) (by rw [e3, tw])]
  group

/-- A step in terms of the odds against a third vector -/
theorem star_eq {u v t : V} (huv : H.form u v ≠ 0) (ht : t ≠ 0) (ut : H.form u t = 0)
    (vt : H.form v t = 0) : ω u v = S.odds (u <• H.co u v) t * (S.odds v t)⁻¹ := by
  have hu := H.ne_left huv
  have hv := H.ne_right huv
  have co := H.co_ne huv
  have tv := H.symm0 vt
  have e1 : v + t - v = t := by abel
  have m := S.mid u v (v + t) huv (by rw [e1, ut]) (by rw [e1, vt])
  have hu' : u <• H.co u v ≠ 0 := smul_ne hu co
  have o1 : ω (u <• H.co u v) (v + t) * (ω t (v + t))⁻¹ = S.odds (u <• H.co u v) t := by
    have e : v + t - (u <• H.co u v + t) = v - u <• H.co u v := by abel
    refine S.odds_eq hu' ht (by rw [H.smul_left, ut, mul_zero]) ?_ ?_
    · rw [e, H.smul_left, H.form_co hu, mul_zero]
    · rw [e, H.sub_right, tv, H.smul_right, H.symm0 ut, zero_mul, sub_zero]
  rw [S.left _ _ _ co, m] at o1
  rw [← o1, odds]
  group

/-- a step backwards, that adds a part orthogonal to both -/
theorem odds_add {u w t : V} (hu : u ≠ 0) (hw : w ≠ 0) (uw : H.form u w = 0)
    (ut : H.form u t = 0) (wt : H.form w t = 0) :
    S.odds u (w + t) = S.odds u w * ω w (w + t) := by
  have wu := H.symm0 uw
  have tu := H.symm0 ut
  have n : H.form w (w + t) ≠ 0 := by rw [H.add_right, wt, add_zero]; exact H.q_ne hw
  have e1 : u + (w + t) - (w + t) = u := by abel
  have e2 : u + (w + t) - (u + w) = t := by abel
  have m := S.mid w (w + t) (u + (w + t)) n (by rw [e1, wu]) (by rw [e1, H.add_left, wu, tu, add_zero])
  rw [← S.odds_eq (v := u + (w + t)) hu hw uw (by rw [e2, ut]) (by rw [e2, wt]), m, odds]
  group

variable (big : H.Big)

include big in
/-- how the odds of `u` change when `u` is multiplied by `a` -/
theorem ratio {u w w' : V} (hu : u ≠ 0) (hw : w ≠ 0) (hw' : w' ≠ 0)
    (uw : H.form u w = 0) (uw' : H.form u w' = 0) {a : D} (ha : a ≠ 0) :
    S.odds (u <• a) w * (S.odds u w)⁻¹ = S.odds (u <• a) w' * (S.odds u w')⁻¹ := by
  have hua := smul_ne hu ha
  -- orthogonal vectors give the same
  have perp : ∀ {w t : V}, w ≠ 0 → t ≠ 0 → H.form u w = 0 → H.form u t = 0 → H.form w t = 0 →
      S.odds (u <• a) w * (S.odds u w)⁻¹ = S.odds (u <• a) t * (S.odds u t)⁻¹ := by
    intro w t hw ht uw ut wt
    have h1 := S.odds_mul hu hw ht uw ut wt
    have h2 := S.odds_mul hua hw ht (by rw [H.smul_left, uw, mul_zero])
      (by rw [H.smul_left, ut, mul_zero]) wt
    rw [← h1, ← h2]; group
  -- so do vectors of one line
  have ray : ∀ {w : V}, w ≠ 0 → H.form u w = 0 → ∀ {b : D}, b ≠ 0 →
      S.odds (u <• a) (w <• b) * (S.odds u (w <• b))⁻¹ = S.odds (u <• a) w * (S.odds u w)⁻¹ := by
    intro w hw uw b hb
    obtain ⟨t, ht, ut, wt⟩ := big u w
    rw [perp (smul_ne hw hb) ht (by rw [H.smul_right, uw, zero_mul]) ut
      (by rw [H.smul_left, wt, mul_zero]), perp hw ht uw ut wt]
  set b := H.co w w' with hb
  set t := w' - w <• b with ht
  have wt : H.form w t = 0 := H.form_co hw w'
  have ut : H.form u t = 0 := by rw [ht, H.sub_right, uw', H.smul_right, uw, zero_mul, sub_zero]
  have e : w' = w <• b + t := by rw [ht]; abel
  by_cases b0 : b = 0
  · have : w' = t := by rw [e, b0, smul_zero', zero_add]
    rw [this] at hw' ⊢
    exact perp hw hw' uw ut wt
  · have hwb := smul_ne hw b0
    have uwb : H.form u (w <• b) = 0 := by rw [H.smul_right, uw, zero_mul]
    have wbt : H.form (w <• b) t = 0 := by rw [H.smul_left, wt, mul_zero]
    have uawb : H.form (u <• a) (w <• b) = 0 := by rw [H.smul_left, uwb, mul_zero]
    have uat : H.form (u <• a) t = 0 := by rw [H.smul_left, ut, mul_zero]
    rw [e, S.odds_add hu hwb uwb ut wbt, S.odds_add hua hwb uawb uat wbt, mul_inv_rev,
      ← ray hw uw b0]
    group

open Classical in
/-- how the odds of `u` change when `u` is multiplied by `a` -/
noncomputable def ch (u : V) (a : D) : Γ :=
  S.odds (u <• a) (big u u).choose * (S.odds u (big u u).choose)⁻¹

theorem ch_eq {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) (uw : H.form u w = 0) {a : D} (ha : a ≠ 0) :
    S.odds (u <• a) w = S.ch big u a * S.odds u w := by
  have h := (big u u).choose_spec
  have := S.ratio big hu hw h.1 uw h.2.1 ha
  unfold ch
  rw [← this]; group

theorem ch_mul {u : V} (hu : u ≠ 0) {a b : D} (ha : a ≠ 0) (hb : b ≠ 0) :
    S.ch big u (a * b) = S.ch big (u <• a) b * S.ch big u a := by
  obtain ⟨w, hw, uw, -⟩ := big u u
  have uaw : H.form (u <• a) w = 0 := by rw [H.smul_left, uw, mul_zero]
  have h1 := S.ch_eq big hu hw uw (mul_ne_zero ha hb)
  have h2 := S.ch_eq big (smul_ne hu ha) hw uaw hb
  have h3 := S.ch_eq big hu hw uw ha
  rw [smul_mul, h2, h3, ← mul_assoc] at h1
  exact (mul_right_cancel h1).symm

theorem ch_perp {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) (uw : H.form u w = 0) {a : D} (ha : a ≠ 0) :
    S.ch big u a = S.odds u w * S.ch big w a * (S.odds u w)⁻¹ := by
  have h1 := S.ch_eq big hu (smul_ne hw ha) (by rw [H.smul_right, uw, zero_mul]) ha
  have h2 := S.ch_eq big hw hu (H.symm0 uw) ha
  rw [S.odds_smul _ _ ha, S.odds_inv (w <• a) u, h2, S.odds_inv u w] at h1
  rw [eq_mul_inv_iff_mul_eq]
  calc S.ch big u a * S.odds u w = S.ch big u a * (S.ch big w a * (S.odds u w)⁻¹)⁻¹ *
        S.ch big w a := by group
    _ = _ := by rw [← h1]

/-- **The weights.** -/
theorem weights (big : H.Big) {e : V} (he : e ≠ 0) : ∃ (c : D → Γ) (N : V → Γ),
    (∀ a b, a ≠ 0 → b ≠ 0 → c (a * b) = c a * c b) ∧
    (∀ v a, v ≠ 0 → a ≠ 0 → N (v <• a) = N v * c a) ∧ N e = 1 ∧
    (∀ u v, u ≠ 0 → v ≠ 0 → H.form u v = 0 → S.odds u v = N u * (N v)⁻¹) ∧
    ∀ u v, H.form u v ≠ 0 → ω u v = N (u <• H.co u v) * (N v)⁻¹ := by
  classical
  obtain ⟨w₀, hw₀, ew₀, -⟩ := big e e
  let c := S.ch big e
  -- `c` is multiplicative
  have cmul : ∀ a b, a ≠ 0 → b ≠ 0 → c (a * b) = c a * c b := by
    intro a b ha hb
    have h1 := S.ch_mul big he ha hb
    have h2 := S.ch_perp big (smul_ne he ha) hw₀ (by rw [H.smul_left, ew₀, mul_zero]) hb
    have h3 := S.ch_perp big he hw₀ ew₀ hb
    have h4 := S.ch_eq big he hw₀ ew₀ ha
    show S.ch big e (a * b) = S.ch big e a * S.ch big e b
    rw [h1, h2, h4, h3]; group
  let N : V → Γ := fun v => if H.form e v = 0 then S.odds v e else (ω e v)⁻¹ * c (H.co e v)
  have N0 : ∀ {v}, H.form e v = 0 → N v = S.odds v e := fun h => if_pos h
  have N1 : ∀ {v}, H.form e v ≠ 0 → N v = (ω e v)⁻¹ * c (H.co e v) := fun h => if_neg h
  have c1 : c 1 = 1 := by
    have := cmul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this
    exact (mul_eq_left.1 this.symm)
  have Ne : N e = 1 := by
    rw [N1 (H.q_ne he), S.self e he, H.co_self he, c1, inv_one, one_mul]
  have Nmul : ∀ v a, v ≠ 0 → a ≠ 0 → N (v <• a) = N v * c a := by
    intro v a hv ha
    by_cases h : H.form e v = 0
    · have h' : H.form e (v <• a) = 0 := by rw [H.smul_right, h, zero_mul]
      rw [N0 h, N0 h', S.ch_eq big hv he (H.symm0 h) ha, S.ch_perp big hv he (H.symm0 h) ha]
      show S.odds v e * c a * _ * _ = _
      group
    · have h' : H.form e (v <• a) ≠ 0 := by rw [H.smul_right]; exact mul_ne_zero h ha
      rw [N1 h, N1 h', S.right _ _ a ha, H.co_smul_right, cmul _ _ (H.co_ne h) ha, mul_assoc]
  -- the odds are the quotients of the weights
  have odds2 : ∀ {u w}, H.form e u ≠ 0 → w ≠ 0 → H.form e w = 0 → H.form u w = 0 →
      S.odds u w = N u * (N w)⁻¹ := by
    intro u w hu hw ew uw
    have h1 := S.star_eq hu hw ew uw
    have h2 := S.ch_eq big he hw ew (H.co_ne hu)
    rw [N1 hu, N0 ew, S.odds_inv e w, inv_inv, h1, h2]
    show _ = _ * c _ * _
    show _ = (c _ * _ * _)⁻¹ * c _ * _
    group
  have cu : ∀ {u}, H.form e u ≠ 0 → ∀ {a : D}, a ≠ 0 → S.ch big u a = N u * c a * (N u)⁻¹ := by
    intro u hu a ha
    have u0 := H.ne_right hu
    obtain ⟨t, ht, et, ut⟩ := big e u
    have hua : H.form e (u <• a) ≠ 0 := by rw [H.smul_right]; exact mul_ne_zero hu ha
    have h1 := S.ch_eq big u0 ht ut ha
    rw [odds2 hu ht et ut, odds2 hua ht et (by rw [H.smul_left, ut, mul_zero]), Nmul u a u0 ha] at h1
    rw [eq_mul_inv_iff_mul_eq]
    refine mul_right_cancel (b := (N t)⁻¹) ?_
    rw [h1, mul_assoc]
  have odds : ∀ u v, u ≠ 0 → v ≠ 0 → H.form u v = 0 → S.odds u v = N u * (N v)⁻¹ := by
    intro u w hu hw uw
    by_cases eu : H.form e u = 0
    · by_cases ew : H.form e w = 0
      · rw [N0 eu, N0 ew, ← S.odds_inv w e, S.odds_mul hu he hw (H.symm0 eu) uw ew]
      · rw [S.odds_inv w u, odds2 ew hu eu (H.symm0 uw)]; group
    · by_cases ew : H.form e w = 0
      · exact odds2 eu hw ew uw
      · -- neither is orthogonal to `e`
        have ue := H.symm_ne eu
        have we := H.symm_ne ew
        have ca := H.co_ne ue
        have cb := H.co_ne we
        have full : ∀ {u}, H.form e u ≠ 0 → ω u e = N (u <• H.co u e) := by
          intro u eu
          have ue := H.symm_ne eu
          have u0 := H.ne_left ue
          obtain ⟨t, ht, et, ut⟩ := big e u
          have hua : H.form e (u <• H.co u e) ≠ 0 := by
            rw [H.smul_right]; exact mul_ne_zero eu (H.co_ne ue)
          rw [S.star_eq ue ht ut et, odds2 hua ht et (by rw [H.smul_left, ut, mul_zero]),
            odds2 (H.q_ne he) ht et et, Ne]
          group
        have ab : H.form (u <• H.co u e) (w <• H.co w e) = 0 := by
          rw [H.smul_left, H.smul_right, uw, zero_mul, mul_zero]
        have wu := H.symm0 uw
        have o := S.odds_eq (v := e) (smul_ne hu ca) (smul_ne hw cb) ab
          (by
            have e1 : e - (u <• H.co u e + w <• H.co w e) = (e - u <• H.co u e) - w <• H.co w e := by
              abel
            rw [e1, H.sub_right, H.smul_left, H.form_co hu, mul_zero, ab, sub_zero])
          (by
            have e1 : e - (u <• H.co u e + w <• H.co w e) = (e - w <• H.co w e) - u <• H.co u e := by
              abel
            rw [e1, H.sub_right, H.smul_left, H.form_co hw, mul_zero, H.symm0 ab, sub_zero])
        rw [S.left _ _ _ ca, S.left _ _ _ cb, full eu, full ew, Nmul _ _ hu ca, Nmul _ _ hw cb,
          S.ch_eq big hu (smul_ne hw cb) (by rw [H.smul_right, uw, zero_mul]) ca,
          S.odds_inv (w <• H.co w e) u, S.ch_eq big hw hu wu cb, S.odds_inv u w, cu eu ca,
          cu ew cb] at o
        have o' : N u * c (H.co u e) * (c (H.co w e))⁻¹ * (N w)⁻¹ =
            N u * c (H.co u e) * (N u)⁻¹ * S.odds u w * N w * (c (H.co w e))⁻¹ * (N w)⁻¹ := by
          calc _ = N u * c (H.co u e) * (N w * c (H.co w e))⁻¹ := by group
            _ = _ := o
            _ = _ := by group
        have o2 := mul_right_cancel (mul_right_cancel o')
        rw [mul_assoc, mul_assoc (N u * c (H.co u e))] at o2
        have o3 : (1 : Γ) = (N u)⁻¹ * (S.odds u w * N w) := by
          refine mul_left_cancel (a := N u * c (H.co u e)) ?_
          rw [mul_one]; exact o2
        rw [eq_mul_inv_iff_mul_eq]
        exact (mul_left_cancel (a := (N u)⁻¹) (by rw [← o3]; group)).symm.symm
  refine ⟨c, N, cmul, Nmul, Ne, odds, fun u v h => ?_⟩
  obtain ⟨t, ht, ut, vt⟩ := big u v
  rw [S.star_eq h ht ut vt, odds _ _ (smul_ne (H.ne_left h) (H.co_ne h)) ht
    (by rw [H.smul_left, ut, mul_zero]), odds _ _ (H.ne_right h) ht vt]
  group

end Steps

end ChainLaw.Herm
