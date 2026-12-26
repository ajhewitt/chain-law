import Shared.Plane.Emb
import Shared.Table.Table

/-!
# A table of rank three is a transition probability on a plane

The converse of `TableOf`: a table with single exclusion that has three points that exclude one another,
but not four, is a transition probability on the plane of its points.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

namespace Table

variable {X : Type*} (T : Table X)

/-- Two points that exclude one another leave room for only one more. -/
def Rank3 : Prop := ∀ {a b c d : X}, T.p a b = 0 → T.p c a = 0 → T.p c b = 0 → T.p d a = 0 →
  T.p d b = 0 → c = d

variable {T}

theorem perp_lv' {x y z : X} (xy : y ≠ x) (h1 : T.p z x = 0) (h2 : T.p z y = 0) :
    T.p z (T.lv x y) = 0 := T.symm0 (T.perp_lv xy h1 (T.symm0 h2))

theorem Rank3.unique (r : T.Rank3) {x y z z' : X} (xy : x ≠ y) (h1 : T.p z x = 0) (h2 : T.p z y = 0)
    (h1' : T.p z' x = 0) (h2' : T.p z' y = 0) : z = z' :=
  r (T.symm0 (T.lv_perp (Ne.symm xy))) h1 (perp_lv' (Ne.symm xy) h1 h2) h1'
    (perp_lv' (Ne.symm xy) h1' h2')

open Classical in
/-- **The plane of a table of rank three** -/
def plane (h : T.Three) (r : T.Rank3) : PointPlane X where
  orth x y := T.p x y = 0
  symm h := T.symm0 h
  irrefl x h := by rw [T.self] at h; exact one_ne_zero h
  pole x y := if xy : x ≠ y then (h.apart xy).choose else x
  left {x y} xy := by rw [dif_pos xy]; exact (h.apart xy).choose_spec.1
  right {x y} xy := by rw [dif_pos xy]; exact (h.apart xy).choose_spec.2
  unique {x y z} xy h1 h2 := by
    rw [dif_pos xy]
    exact r.unique xy h1 h2 (h.apart xy).choose_spec.1 (h.apart xy).choose_spec.2
  quad := by
    obtain ⟨a, b, c, ab, ac, bc⟩ := h
    have h : T.Three := ⟨a, b, c, ab, ac, bc⟩
    -- a point that excludes none of the three
    obtain ⟨v, hv, va, vb⟩ := T.third ab
    have vc : T.p v c = 0 := by
      by_contra k
      have hne : v ≠ c := fun e => va (by rw [e]; exact T.symm0 ac)
      have h1 := T.single hne ac
      have h2 := T.single hne bc
      have h3 : T.p (T.lv c v) a + T.p (T.lv c v) b ≤ 1 := by
        have := (T.line_iff ab (T.lv c v)).2
        by_contra k3
        push Not at k3
        obtain ⟨s, sa, sb, hs, -⟩ := T.line_rem ab (z := T.lv c v) (fun e => k3.ne' e)
        have := T.nonneg (T.lv c v) s
        linarith
      have h4 : 0 < T.p v c := lt_of_le_of_ne (T.nonneg _ _) (Ne.symm k)
      have h5 := T.le_one v c
      nlinarith
    obtain ⟨w, hw, wv, wc⟩ := T.third vc
    have wne : w ≠ c := fun e => wv (by rw [e]; exact T.symm0 vc)
    have lw : T.lv c w = v := by
      have := T.lv_line vc (by linarith) wne
      exact this
    have wa : T.p w a ≠ 0 := by
      rw [T.single wne ac, lw]
      exact mul_ne_zero (sub_ne_zero.2 (T.lt_one wne).ne') va
    have wb : T.p w b ≠ 0 := by
      rw [T.single wne bc, lw]
      exact mul_ne_zero (sub_ne_zero.2 (T.lt_one wne).ne') vb
    have nab : a ≠ b := T.ne_of_zero ab
    have nac : a ≠ c := T.ne_of_zero ac
    have nbc : b ≠ c := T.ne_of_zero bc
    have pole : ∀ {x y z : X} (xy : x ≠ y), T.p z x = 0 → T.p z y = 0 →
        (if xy : x ≠ y then (h.apart xy).choose else x) = z := fun xy h1 h2 => by
      rw [dif_pos xy]
      exact r.unique xy (h.apart xy).choose_spec.1 (h.apart xy).choose_spec.2 h1 h2
    refine ⟨a, b, c, w, nab, nac, nbc, ?_, ?_, ?_, ?_⟩
    · rw [pole nab (T.symm0 ac) (T.symm0 bc), T.self]; exact one_ne_zero
    · rw [pole nab (T.symm0 ac) (T.symm0 bc)]; exact wc
    · rw [pole nac (T.symm0 ab) bc]; exact wb
    · rw [pole nbc ab ac]; exact wa

theorem plane_orth (h : T.Three) (r : T.Rank3) (x y : X) :
    (T.plane h r).orth x y ↔ T.p x y = 0 := Iff.rfl

end Table

namespace PointPlane

variable {X : Type*} (G : PointPlane X)

/-- The numbers of a table, on the elements of the plane -/
def prob (T : Table X) (x : Point G.Lat) (P : G.Lat) : ℝ :=
  match P with
  | .bot => 0
  | .pt y => T.p (G.pointEquiv.symm x) y
  | .ln y => 1 - T.p (G.pointEquiv.symm x) y
  | .top => 1

variable {G}

theorem exists_pt (x : Point G.Lat) : ∃ a, x = ⟨.pt a, G.isAtom_pt a⟩ := by
  obtain ⟨a, ha⟩ := G.isAtom_iff.1 x.2
  exact ⟨a, Subtype.ext ha⟩

theorem symm_pt (a : X) : G.pointEquiv.symm ⟨.pt a, G.isAtom_pt a⟩ = a :=
  G.pointEquiv.symm_apply_apply a

/-- **It is a transition probability.** -/
theorem prob_transition {T : Table X} (h : ∀ x y, G.orth x y ↔ T.p x y = 0) :
    G.lat.IsTransition (G.prob T) := by
  have T2 : ∀ x P, G.prob T x P + G.prob T x (G.lat.perp P) = 1 := by
    intro x P
    cases P with
    | bot => exact zero_add _
    | pt y => show T.p _ y + (1 - T.p _ y) = 1; ring
    | ln y => show (1 - T.p _ y) + T.p _ y = 1; ring
    | top => exact add_zero _
  have non : ∀ x P, 0 ≤ G.prob T x P := by
    intro x P
    cases P with
    | bot => exact le_rfl
    | pt y => exact T.nonneg _ _
    | ln y => have := T.le_one (G.pointEquiv.symm x) y; show 0 ≤ 1 - _; linarith
    | top => exact zero_le_one
  have zero : ∀ x P, G.prob T x P = 0 ↔ x.1 ≤ G.lat.perp P := by
    intro x P
    obtain ⟨a, rfl⟩ := exists_pt x
    cases P with
    | bot => exact iff_of_true rfl (G.le_top' _)
    | pt y => show T.p (G.pointEquiv.symm _) y = 0 ↔ _; rw [symm_pt]; exact (h a y).symm
    | ln y =>
      show 1 - T.p (G.pointEquiv.symm _) y = 0 ↔ _
      rw [symm_pt]
      constructor
      · intro k; exact T.eq_of_one (by linarith)
      · intro k
        have k : a = y := k
        rw [k, T.self, sub_self]
    | top => exact iff_of_false one_ne_zero id
  refine ⟨non, fun x P => ?_, fun x P => ?_, zero, T2, ?_⟩
  · have := T2 x P; have := non x (G.lat.perp P); linarith
  · have h1 := zero x (G.lat.perp P)
    rw [G.lat.invol] at h1
    rw [← h1]
    have := T2 x P
    constructor <;> intro k <;> linarith
  · intro x P Q hQ hx y hy
    obtain ⟨a, rfl⟩ := exists_pt x
    obtain ⟨c, rfl⟩ := exists_pt y
    have top : ∀ Q, Q = Lat.top → G.prob T ⟨.pt c, G.isAtom_pt c⟩ Q = 1 := by rintro _ rfl; rfl
    cases P with
    | bot =>
      cases Q with
      | bot => exact (zero_mul _).symm
      | pt y => exact absurd hQ id
      | ln y => exact absurd hQ id
      | top => exact absurd hQ id
    | pt b =>
      have cb : c = b := by
        have : (Lat.pt c : G.Lat) ≤ .pt b := by
          have : (Lat.pt c : G.Lat) = _ := hy
          rw [this]; exact inf_le_right
        exact this
      cases Q with
      | bot => exact (mul_zero _).symm
      | pt y =>
        have hQ : y = b := hQ
        show _ = _ * T.p (G.pointEquiv.symm _) y
        rw [symm_pt, cb, hQ, T.self, mul_one]
      | ln y => exact absurd hQ id
      | top => exact absurd hQ id
    | ln b =>
      have ab : a ≠ b := hx
      have cb : G.orth c b := by
        have : (Lat.pt c : G.Lat) ≤ .ln b := by
          have : (Lat.pt c : G.Lat) = _ := hy
          rw [this]; exact inf_le_right
        exact this
      -- the foot is what the no leaves
      have cl : c = T.lv b a := by
        have h1 : (Lat.pt c : G.Lat) ≤ .ln (G.pole a b) := by
          have e : (Lat.pt c : G.Lat) = (.pt a ⊔ .pt b) ⊓ .ln b := hy
          rw [e, G.sup_pt ab]; exact inf_le_left
        have h1 : G.orth c (G.pole a b) := h1
        have lb : G.orth (T.lv b a) b := (h _ _).2 (T.lv_perp ab)
        have lp : G.orth (T.lv b a) (G.pole a b) := (h _ _).2
          (T.perp_lv ab ((h _ _).1 (G.right ab)) (T.symm0 ((h _ _).1 (G.left ab))))
        have ne : b ≠ G.pole a b := (G.ne_of_orth (G.right ab)).symm
        exact (G.unique ne cb h1).trans (G.unique ne lb lp).symm
      cases Q with
      | bot => exact (mul_zero _).symm
      | pt y =>
        have hQ : G.orth y b := hQ
        show T.p (G.pointEquiv.symm _) y = (1 - T.p (G.pointEquiv.symm _) b) *
          T.p (G.pointEquiv.symm _) y
        rw [symm_pt, symm_pt, cl]
        exact T.single ab ((h _ _).1 hQ)
      | ln y =>
        have hQ : y = b := hQ
        show 1 - T.p _ y = (1 - T.p _ b) * (1 - T.p (G.pointEquiv.symm _) y)
        rw [symm_pt c, hQ, (h c b).1 cb, sub_zero, mul_one]
      | top => exact absurd hQ id
    | top =>
      have ca : c = a := by
        have e : (Lat.pt c : G.Lat) = (.pt a ⊔ ⊥) ⊓ ⊤ := hy
        rw [inf_top_eq, sup_bot_eq] at e
        exact Lat.pt.inj e
      rw [ca]; exact (one_mul _).symm

end PointPlane

end ChainLaw
