import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Subadditive
import Shared.Grade.Tables

/-!
# The two cases that the rules exclude

A table of a ranking with (R1)–(R6) is in the case of the sum: rule (R2) excludes the case of the maximum,
and rule (R6) the case in which readings vanish.  Then a power of the table has single exclusion with the
sum rule, and the ranking is the one by the products of its numbers.
-/

set_option autoImplicit false

noncomputable section

universe u

open ChainLaw.PointPlane ChainLaw.OSpace

namespace ChainLaw

variable {X : Type u}

/-- an element of the line of `p` and `q` that is orthogonal to `p` is `q` -/
theorem OSpace.on_line_orth {S : OSpace X} {p q z : X} (pq : S.orth p q) (hz : S.Span2 p q z) (zp : S.orth z p) :
    z = q := by
  by_contra ne
  obtain ⟨s, s1, s2⟩ := S.ex ne
  have ps : S.orth p s := (s2 p pq).1 (S.symm zp)
  exact S.irrefl s ((s2 s s1).1 (hz s (S.symm ps) s1))

namespace IsGTable

variable {g : X → X → ℝ} (h : IsGTable g)

/-- **In the case of the maximum some detour costs nothing.** -/
theorem free_detour (k : ∀ {a b c : X} (T : h.space.Tri a b c), (plane T).lat.CaseM (h.ext T)) :
    ∃ u v, u ≠ v ∧ g u v = 1 ∧ g v u = 1 := by
  obtain ⟨a, b, c, T⟩ := h.exists_tri
  obtain ⟨f, hf, fa, fb⟩ := exists_mid T.ab
  let A : h.space.Pl a b c := ⟨a, fun _ k _ _ => k⟩
  let B : h.space.Pl a b c := ⟨b, fun _ _ k _ => k⟩
  let C : h.space.Pl a b c := ⟨c, fun _ _ _ k => k⟩
  let F : h.space.Pl a b c := ⟨f, fun t t1 t2 _ => hf t t1 t2⟩
  let P := plane T
  have ha : P.orth A C := T.ac
  have hb : P.orth B C := T.bc
  have ab : P.orth A B := T.ab
  have hF : P.orth F C := by
    have := hf c (h.space.symm T.ac) (h.space.symm T.bc)
    exact h.space.symm this
  let F' := P.pole F C
  have hF' : P.orth F' C := partner_on hF
  have FF' : P.orth F F' := P.symm (partner_orth hF)
  have G := h.onPlane T
  have AF : A ≠ F := fun e => by
    have : a = f := congrArg Subtype.val e
    exact fb (this ▸ T.ab)
  have BF : B ≠ F := fun e => by
    have : b = f := congrArg Subtype.val e
    exact fa (this ▸ h.space.symm T.ab)
  have AF' : A ≠ F' := fun e => fa (by
    have : P.orth F A := by rw [e]; exact FF'
    exact this)
  have BF' : B ≠ F' := fun e => fb (by
    have : P.orth F B := by rw [e]; exact FF'
    exact this)
  -- all points of the line, on both pairs
  have line : ∀ {x y z : h.space.Pl a b c}, P.orth x y → P.orth x C → P.orth y C → P.orth z C →
      max (g z.1 x.1) (g z.1 y.1) = 1 := by
    intro x y z xy hx hy hz
    refine line_max (T := T) x.2 y.2 xy (k T) z.1 ?_
    exact (span2_iff T (x := x) (y := y) xy z).1 (by
      rw [show (plane T).pole x y = C from pole_line hx hy (P.ne_of_orth xy)]; exact hz)
  have m1 := line ab ha hb hF
  have m2 := line ab ha hb hF'
  have m3 := line FF' hF hF' ha
  have m4 := line FF' hF hF' hb
  -- the identity of the four points
  have id : g f b * g b F'.1 = g f a * g a F'.1 := by
    have e := (h.onPlane T).q_symm hb hF ha (Ne.symm BF) (P.ne_of_orth ab)
    rw [PGrade.q_xa ha hb ab, PGrade.q_ax ha hb ab] at e
    have p1 : (h.onPlane T).g F A ≠ 0 := fun k => fa k
    have p2 : (h.onPlane T).D C B F ≠ 0 := ((h.onPlane T).D_pos hb hF BF).ne'
    rw [div_eq_div_iff p1 p2] at e
    have e : g f b * g b F'.1 = g a F'.1 * g f a := e
    rw [e, mul_comm]
  have le := h.le_one
  have nn := h.nonneg
  have one : ∀ {x y : ℝ}, max x y = 1 → x = 1 ∨ y = 1 := fun {x y} e => by
    rcases max_choice x y with m | m
    · exact Or.inl (m.symm.trans e)
    · exact Or.inr (m.symm.trans e)
  have lt : ∀ {x y : X}, g x y ≠ 1 → g x y < 1 := fun k => lt_of_le_of_ne (le _ _) k
  have ne : ∀ {x y : h.space.Pl a b c}, x ≠ y → x.1 ≠ y.1 := fun k e => k (Subtype.ext e)
  by_contra no
  push Not at no
  have n1 := no f a (Ne.symm (ne AF))
  have n2 := no f b (Ne.symm (ne BF))
  have n3 := no F'.1 a (Ne.symm (ne AF'))
  have n4 := no F'.1 b (Ne.symm (ne BF'))
  by_cases c1 : g f a = 1
  · have c2 : g a F'.1 = 1 := (one m3).resolve_left (n1 c1)
    have c3 : g F'.1 b = 1 := (one m2).resolve_left fun k => n3 k c2
    have c4 : g b f = 1 := (one m4).resolve_right (n4 c3)
    have c5 := lt fun k => n2 k c4
    rw [c1, c2] at id
    nlinarith [nn f b, nn b F'.1, le b F'.1]
  · have c2 : g f b = 1 := (one m1).resolve_left c1
    have c3 : g b F'.1 = 1 := (one m4).resolve_left (n2 c2)
    have c4 : g F'.1 a = 1 := (one m2).resolve_right fun k => n4 k c3
    have c6 := lt c1
    rw [c2, c3] at id
    nlinarith [nn f a, nn a F'.1, le a F'.1]

section sum

variable {α : ℝ} (k : ∀ {a b c : X} (T : h.space.Tri a b c), (plane T).lat.CaseA (h.ext T) α)

/-- **The table of the powers**, with single exclusion and the sum rule -/
def table (own : X) : Table X :=
  have α0 : 0 < α := (k h.exists_tri.choose_spec.choose_spec.choose_spec).pos
  { p := fun x y => g x y ^ α
    nonneg := fun x y => Real.rpow_nonneg (h.nonneg x y) α
    le_one := fun x y => Real.rpow_le_one (h.nonneg x y) (h.le_one x y) α0.le
    self := fun x => by rw [h.self, Real.one_rpow]
    eq_of_one := fun {x y} e => h.strict k (by
      have := congrArg (fun r => r ^ α⁻¹) e
      rw [Real.rpow_rpow_inv (h.nonneg x y) α0.ne', Real.one_rpow] at this
      exact this)
    symm0 := fun {x y} e => by
      rw [Real.rpow_eq_zero (h.nonneg _ _) α0.ne'] at e ⊢
      exact h.symm0 _ _ e
    lv := fun b x => by classical exact if e : x = b then b else (h.single x b e).choose
    lv_self := fun b => dif_pos rfl
    lv_perp := fun {b x} xb => by
      rw [dif_neg xb, (h.single x b xb).choose_spec.1, Real.zero_rpow α0.ne']
    p_lv := fun {b x} xb => by
      obtain ⟨z1, z2, z3⟩ := (h.single x b xb).choose_spec
      have := h.single_sum k xb z1 z2 z3 z1
      rw [h.self, Real.one_rpow, mul_one] at this
      rw [dif_neg xb]; exact this
    single := fun {b x y} xb hy => by
      obtain ⟨z1, z2, z3⟩ := (h.single x b xb).choose_spec
      rw [Real.rpow_eq_zero (h.nonneg _ _) α0.ne'] at hy
      rw [dif_neg xb]
      exact h.single_sum k xb z1 z2 z3 hy
    own := own
    reach := fun x => Relation.ReflTransGen.mono (fun x y e k => e (by
      rwa [Real.rpow_eq_zero (h.nonneg _ _) α0.ne'] at k)) _ _ (h.conn own x) }

theorem table_p (own x y : X) : (h.table k own).p x y = g x y ^ α := rfl

end sum

end IsGTable

end ChainLaw
