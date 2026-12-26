import Shared.Table.FourStates
import Shared.Table.Hilbert
import Shared.Table.OctonionPlane

/-!
# The states of the octonion plane

The octonion case in the proof of `Answers.from_premise1`.  If the numbers are the octonions, no four states
exclude one another, all states are in the plane of three of them, and they get coordinates in the octonion
plane.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw

variable {X : Type*} {T : Table X}

/-- What Hurwitz's theorem leaves in the octonion case. -/
structure Table.OctCase (h : T.Three) (a b c v₀ : X) (C : LengthMul ((h.sys c).Na a))
    (F : LengthMul.Into (A := Oct) Oct.mul Oct.conj (Oct.mk 1 0) C) : Prop where
  ha : T.p a c = 0
  hb : T.p b c = 0
  hab : T.p a b = 0
  hv : T.p v₀ a + T.p v₀ b = 1
  hva : T.p v₀ a ≠ 0
  hvb : T.p v₀ b ≠ 0
  h1 : ∀ L ∈ (h.sys c).maps a b v₀, ∃ m, ∀ y : (h.sys c).Na a, L y = C.mul m y
  h2 : ∀ m, ∃ L ∈ (h.sys c).maps a b v₀, ∀ y : (h.sys c).Na a, L y = C.mul m y
  sur : Function.Surjective F.f

namespace Table.OctCase

variable {h : T.Three} {a b c v₀ : X} {C : LengthMul ((h.sys c).Na a)}
variable {F : LengthMul.Into (A := Oct) Oct.mul Oct.conj (Oct.mk 1 0) C}
variable (O : Table.OctCase h a b c v₀ C F)

local notation "S" => Three.sys h c

include O

/-- No fourth state excludes the three. -/
theorem no_fourth {d : X} (hd : T.p d c = 0) (had : T.p a d = 0) (hbd : T.p b d = 0) :
    False := by
  refine Oct.not_assoc fun x y z => F.f.injective ?_
  rw [F.map_mul, F.map_mul, F.map_mul, F.map_mul]
  exact (S).assoc O.ha O.hb hd O.hab had hbd O.hv O.h1 O.h2 _ _ _

/-- So all states are in the plane of `c`, `a` and `b`. -/
theorem on3 (z : X) : T.On3 c a b z := by
  have H : T.Tri c a b := ⟨T.symm0 O.ha, T.symm0 O.hb, O.hab⟩
  refine (H.on3_iff z).2 fun d dc da db => ?_
  exact (O.no_fourth dc (T.symm0 da) (T.symm0 db)).elim

/-- What excludes `c` is on the line of `a` and `b`. -/
theorem on {v : X} (vc : T.p v c = 0) : T.p v a + T.p v b = 1 := by
  have := O.on3 v
  unfold On3 at this; linarith

/-- No four states exclude one another. -/
theorem no_four {t r s s' : X} (tr : T.p t r = 0) (ts : T.p t s = 0) (rs : T.p r s = 0)
    (ts' : T.p t s' = 0) (rs' : T.p r s' = 0) (ss' : T.p s s' = 0) : False := by
  have H : T.Tri c a b := ⟨T.symm0 O.ha, T.symm0 O.hb, O.hab⟩
  have := H.change ⟨tr, ts, rs⟩ (O.on3 t) (O.on3 r) (O.on3 s) (O.on3 s')
  unfold On3 at this
  rw [T.symm0 ts', T.symm0 rs', T.symm0 ss'] at this
  norm_num at this

theorem v0c : T.p v₀ c = 0 := Sys.perp_of O.ha O.hb O.hab O.hv

/-- The octonion that belongs to a change along `a`. -/
def g (O : Table.OctCase h a b c v₀ C F) : (S).Na a ≃ₗᵢ[ℝ] Oct :=
  (LinearIsometryEquiv.ofSurjective F.f O.sur).symm

theorem f_g (x : (S).Na a) : F.f (O.g x) = x :=
  (LinearIsometryEquiv.ofSurjective F.f O.sur).apply_symm_apply x

theorem g_mul (x y : (S).Na a) : O.g (C.mul x y) = Oct.num.mul (O.g x) (O.g y) := by
  apply F.f.injective
  rw [O.f_g, Oct.num_mul, F.map_mul, O.f_g, O.f_g]

/-- The number that makes the way from `b` to `a` keep lengths. -/
def lam (_ : Table.OctCase h a b c v₀ C F) : ℝ := (Real.sqrt (T.p v₀ a * T.p b v₀))⁻¹

theorem lam_sq : O.lam ^ 2 * (T.p v₀ a * T.p b v₀) = 1 := by
  have p : T.p v₀ a * T.p b v₀ ≠ 0 := mul_ne_zero O.hva fun k => O.hvb (T.symm0 k)
  unfold lam
  rw [inv_pow, Real.sq_sqrt (mul_nonneg (T.nonneg _ _) (T.nonneg _ _)), inv_mul_cancel₀ p]

theorem lam_ne : O.lam ≠ 0 := by
  intro k
  have := O.lam_sq
  rw [k] at this; norm_num at this

/-- The coordinates of a change. -/
def al (O : Table.OctCase h a b c v₀ C F) (ω : h.Ch c) : Oct := O.g ⟨(S).pr a ω, ⟨ω, rfl⟩⟩

@[inherit_doc al]
def be (O : Table.OctCase h a b c v₀ C F) (ω : h.Ch c) : Oct :=
  O.g ⟨(S).pr a (O.lam • (S).pr v₀ ((S).pr b ω)), ⟨_, rfl⟩⟩

theorem al_inner (ω ω' : h.Ch c) : ⟪O.al ω, O.al ω'⟫_ℝ = ⟪(S).pr a ω, (S).pr a ω'⟫_ℝ :=
  O.g.inner_map_map _ _

theorem be_inner (ω ω' : h.Ch c) : ⟪O.be ω, O.be ω'⟫_ℝ = ⟪(S).pr b ω, (S).pr b ω'⟫_ℝ := by
  have e : ⟪O.be ω, O.be ω'⟫_ℝ = ⟪(S).pr a (O.lam • (S).pr v₀ ((S).pr b ω)),
      (S).pr a (O.lam • (S).pr v₀ ((S).pr b ω'))⟫_ℝ := O.g.inner_map_map _ _
  have vc := O.v0c
  have bb : (S).pr b ((S).pr b ω) = (S).pr b ω :=
    congrArg (fun A : Module.End ℝ (h.Ch c) => A ω) ((S).idem O.hb)
  have k1 : (S).pr v₀ ((S).pr a ((S).pr v₀ ((S).pr b ω'))) = T.p v₀ a • (S).pr v₀ ((S).pr b ω') :=
    congrArg (fun A : Module.End ℝ (h.Ch c) => A ((S).pr b ω')) ((S).pr_mul vc O.ha)
  have k2 : (S).pr b ((S).pr v₀ ((S).pr b ω')) = T.p b v₀ • (S).pr b ω' :=
    congrArg (fun A : Module.End ℝ (h.Ch c) => A ω') ((S).pr_mul O.hb vc)
  have aa : ∀ x, (S).pr a ((S).pr a x) = (S).pr a x := fun x =>
    congrArg (fun A : Module.End ℝ (h.Ch c) => A x) ((S).idem O.ha)
  rw [e, map_smul, map_smul, real_inner_smul_left, real_inner_smul_right, (S).adj O.ha, aa,
    (S).adj vc, k1, real_inner_smul_right]
  conv_lhs => rw [← bb]
  rw [(S).adj O.hb, k2, real_inner_smul_right]
  linear_combination ⟪(S).pr b ω, (S).pr b ω'⟫_ℝ * O.lam_sq

theorem al_sub (ω ω' : h.Ch c) : O.al (ω - ω') = O.al ω - O.al ω' := by
  unfold al
  rw [← map_sub]
  congr 1
  exact Subtype.ext (map_sub _ _ _)

theorem al_smul (r : ℝ) (ω : h.Ch c) : O.al (r • ω) = r • O.al ω := by
  refine Eq.trans ?_ (O.g.map_smul r _)
  exact congrArg O.g (Subtype.ext (map_smul _ _ _))

theorem be_sub (ω ω' : h.Ch c) : O.be (ω - ω') = O.be ω - O.be ω' := by
  unfold be
  rw [← map_sub]
  congr 1
  refine Subtype.ext ?_
  show (S).pr a (O.lam • (S).pr v₀ ((S).pr b (ω - ω'))) = (S).pr a (O.lam • (S).pr v₀ ((S).pr b ω)) -
    (S).pr a (O.lam • (S).pr v₀ ((S).pr b ω'))
  rw [← map_sub, ← smul_sub, ← map_sub, ← map_sub]

theorem be_smul (r : ℝ) (ω : h.Ch c) : O.be (r • ω) = r • O.be ω := by
  refine Eq.trans ?_ (O.g.map_smul r _)
  refine congrArg O.g (Subtype.ext ?_)
  show (S).pr a (O.lam • (S).pr v₀ ((S).pr b (r • ω))) =
    r • (S).pr a (O.lam • (S).pr v₀ ((S).pr b ω))
  rw [show (S).pr b (r • ω) = r • (S).pr b ω from map_smul _ _ _,
    show (S).pr v₀ (r • (S).pr b ω) = r • (S).pr v₀ ((S).pr b ω) from map_smul _ _ _, smul_comm,
    map_smul ((S).pr a)]

/-- The coordinates are not longer than the change. -/
theorem le (ω : h.Ch c) : ‖O.al ω‖ ≤ ‖ω‖ ∧ ‖O.be ω‖ ≤ ‖ω‖ := by
  have short : ∀ {u : X}, T.p u c = 0 → ‖(S).pr u ω‖ ≤ ‖ω‖ := by
    intro u uc
    have uu : (S).pr u ((S).pr u ω) = (S).pr u ω :=
      congrArg (fun A : Module.End ℝ (h.Ch c) => A ω) ((S).idem uc)
    have e : ‖(S).pr u ω‖ ^ 2 = ⟪ω, (S).pr u ω⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, (S).adj uc, uu]
    have k := real_inner_le_norm ω ((S).pr u ω)
    rw [← e] at k
    by_contra hlt
    push Not at hlt
    have := norm_nonneg ω
    nlinarith
  constructor
  · have : ‖O.al ω‖ = ‖(S).pr a ω‖ := O.g.norm_map _
    rw [this]; exact short O.ha
  · have : ‖O.be ω‖ ^ 2 = ‖(S).pr b ω‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, O.be_inner, real_inner_self_eq_norm_sq]
    rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this]; exact short O.hb

/-- All pairs of octonions are coordinates. -/
theorem onto (x y : Oct) : ∃ ω, O.al ω = x ∧ O.be ω = y := by
  have vc := O.v0c
  have fix : ∀ z : Oct, (S).pr a (F.f z : (S).Na a) = (F.f z : (S).Na a) := fun z =>
    ((S).mem_Na O.ha).1 (F.f z).2
  have ab := (S).nul O.ha O.hb (T.symm0 O.hab)
  have ba := (S).nul O.hb O.ha O.hab
  have bb : ∀ x, (S).pr b ((S).pr b x) = (S).pr b x := fun x =>
    congrArg (fun A : Module.End ℝ (h.Ch c) => A x) ((S).idem O.hb)
  have ab' : ∀ x, (S).pr a ((S).pr b x) = 0 := fun x =>
    congrArg (fun A : Module.End ℝ (h.Ch c) => A x) ab
  have ba' : ∀ x, (S).pr b ((S).pr a x) = 0 := fun x =>
    congrArg (fun A : Module.End ℝ (h.Ch c) => A x) ba
  have n0 : O.lam * (T.p v₀ b * T.p a v₀) ≠ 0 :=
    mul_ne_zero O.lam_ne (mul_ne_zero O.hvb fun k => O.hva (T.symm0 k))
  -- the part along `b`
  let η : h.Ch c := (O.lam * (T.p v₀ b * T.p a v₀))⁻¹ • (S).pr b ((S).pr v₀ (F.f y : (S).Na a))
  have k : (S).pr a ((S).pr v₀ ((S).pr b ((S).pr v₀ (F.f y : (S).Na a)))) =
      (T.p v₀ b * T.p a v₀) • ((F.f y : (S).Na a) : h.Ch c) := by
    have : (S).pr a * ((S).pr v₀ * ((S).pr b * ((S).pr v₀ * (S).pr a))) =
        (T.p v₀ b * T.p a v₀) • (S).pr a := by
      simp only [(S).sand vc O.hb, (S).pr_mul O.ha vc, mul_smul_comm, smul_smul]
    have := congrArg (fun A : Module.End ℝ (h.Ch c) => A (F.f y : (S).Na a)) this
    simp only [Module.End.mul_apply, LinearMap.smul_apply, fix] at this
    exact this
  refine ⟨((F.f x : (S).Na a) : h.Ch c) + η, ?_, ?_⟩
  · apply F.f.injective
    unfold al
    rw [O.f_g]
    refine Subtype.ext ?_
    show (S).pr a (((F.f x : (S).Na a) : h.Ch c) + (O.lam * (T.p v₀ b * T.p a v₀))⁻¹ •
      (S).pr b ((S).pr v₀ (F.f y : (S).Na a))) = _
    rw [map_add, map_smul, fix, ab', smul_zero, add_zero]
  · apply F.f.injective
    unfold be
    rw [O.f_g]
    refine Subtype.ext ?_
    show (S).pr a (O.lam • (S).pr v₀ ((S).pr b (((F.f x : (S).Na a) : h.Ch c) +
      (O.lam * (T.p v₀ b * T.p a v₀))⁻¹ • (S).pr b ((S).pr v₀ (F.f y : (S).Na a))))) = _
    have e : (S).pr b (((F.f x : (S).Na a) : h.Ch c) + (O.lam * (T.p v₀ b * T.p a v₀))⁻¹ •
        (S).pr b ((S).pr v₀ (F.f y : (S).Na a))) = (O.lam * (T.p v₀ b * T.p a v₀))⁻¹ •
          (S).pr b ((S).pr v₀ (F.f y : (S).Na a)) := by
      rw [map_add, ← fix x, ba', zero_add, map_smul, bb]
    rw [e, map_smul, map_smul, map_smul, k, smul_smul, smul_smul]
    have : O.lam * ((O.lam * (T.p v₀ b * T.p a v₀))⁻¹ * (T.p v₀ b * T.p a v₀)) = 1 := by
      rw [mul_left_comm, inv_mul_cancel₀ n0]
    rw [mul_assoc, this, one_smul]

/-- The coordinates give the inner products. -/
theorem inner_eq {w : X} (hw : T.p w a + T.p w b = 1) {ω ω' : h.Ch c} (h' : (S).pr w ω' = ω') :
    ⟪O.al ω, O.al ω'⟫_ℝ + ⟪O.be ω, O.be ω'⟫_ℝ = ⟪ω, ω'⟫_ℝ := by
  have aa : ∀ x, (S).pr a ((S).pr a x) = (S).pr a x := fun x =>
    congrArg (fun A : Module.End ℝ (h.Ch c) => A x) ((S).idem O.ha)
  have bb : ∀ x, (S).pr b ((S).pr b x) = (S).pr b x := fun x =>
    congrArg (fun A : Module.End ℝ (h.Ch c) => A x) ((S).idem O.hb)
  have k : (S).pr a ((S).pr w ω') + (S).pr b ((S).pr w ω') = (S).pr w ω' :=
    congrArg (fun A : Module.End ℝ (h.Ch c) => A ω') ((S).line' O.ha O.hb O.hab hw)
  rw [h'] at k
  rw [O.al_inner, O.be_inner, (S).adj O.ha, (S).adj O.hb, aa, bb, ← inner_add_right, k]

theorem norm_eq {w : X} (hw : T.p w a + T.p w b = 1) {ω : h.Ch c} (h' : (S).pr w ω = ω) :
    ‖O.al ω‖ ^ 2 + ‖O.be ω‖ ^ 2 = ‖ω‖ ^ 2 := by
  have := O.inner_eq hw (ω := ω) h'
  rwa [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at this

/-- Along a state of the line of `a` and `b` other than `b`, the coordinate along `b` is a multiple of that
    along `a`. -/
theorem slope {v : X} (hv : T.p v a + T.p v b = 1) (hva : T.p v a ≠ 0) :
    ∃ m : Oct, ∀ ω, (S).pr v ω = ω → O.be ω = Oct.num.mul m (O.al ω) := by
  have vc := Sys.perp_of O.ha O.hb O.hab hv
  obtain ⟨m₀, hm⟩ := O.h1 _ (Submodule.subset_span ⟨v, hv, rfl⟩)
  refine ⟨O.g ((O.lam * (T.p v a)⁻¹) • m₀), fun ω hω => ?_⟩
  have aa : ∀ x, (S).pr a ((S).pr a x) = (S).pr a x := fun x =>
    congrArg (fun A : Module.End ℝ (h.Ch c) => A x) ((S).idem O.ha)
  have k : (S).pr v ((S).pr a ω) = T.p v a • ω := by
    have := congrArg (fun A : Module.End ℝ (h.Ch c) => A ω) ((S).pr_mul vc O.ha)
    simp only [Module.End.mul_apply, LinearMap.smul_apply, hω] at this
    exact this
  have k2 : ω = (T.p v a)⁻¹ • (S).pr v ((S).pr a ω) := by
    rw [k, smul_smul, inv_mul_cancel₀ hva, one_smul]
  unfold be al
  rw [← O.g_mul]
  congr 1
  refine Subtype.ext ?_
  show (S).pr a (O.lam • (S).pr v₀ ((S).pr b ω)) = _
  have e := hm ⟨(S).pr a ω, ⟨ω, rfl⟩⟩
  have e' : (S).G a b v₀ v ((S).pr a ω) = (S).pr a ((S).pr v₀ ((S).pr b ((S).pr v ((S).pr a ω)))) := by
    show (S).pr a ((S).pr v₀ ((S).pr b ((S).pr v ((S).pr a ((S).pr a ω))))) = _
    rw [aa]
  rw [e'] at e
  conv_lhs => rw [k2]
  rw [map_smul, map_smul, map_smul, map_smul, e, map_smul, LinearMap.smul_apply, smul_smul]
  rfl

/-- The transition probability along the line of `a` and `b`, in coordinates. -/
theorem along {v w : X} (hv : T.p v a + T.p v b = 1) (hw : T.p w a + T.p w b = 1) {ω ω' : h.Ch c}
    (hω : (S).pr v ω = ω) (hω' : (S).pr w ω' = ω') : T.p v w * ‖ω‖ ^ 2 * ‖ω'‖ ^ 2 =
      ‖O.al ω‖ ^ 2 * ‖O.al ω'‖ ^ 2 + ‖O.be ω‖ ^ 2 * ‖O.be ω'‖ ^ 2 +
        2 * ⟪Oct.num.mul (O.al ω) (Oct.num.conj (O.be ω)),
          Oct.num.mul (O.al ω') (Oct.num.conj (O.be ω'))⟫_ℝ := by
  have vc := Sys.perp_of O.ha O.hb O.hab hv
  have wc := Sys.perp_of O.ha O.hb O.hab hw
  -- what a projection leaves of the length
  have len : ∀ {u v : X} {ω : h.Ch c}, T.p u c = 0 → T.p v c = 0 → (S).pr v ω = ω →
      ‖(S).pr u ω‖ ^ 2 = T.p v u * ‖ω‖ ^ 2 := by
    intro u v ω uc vc hω
    have k : (S).pr v ((S).pr u ((S).pr v ω)) = T.p v u • (S).pr v ω :=
      congrArg (fun A : Module.End ℝ (h.Ch c) => A ω) ((S).pr_mul vc uc)
    have uu : (S).pr u ((S).pr u ω) = (S).pr u ω :=
      congrArg (fun A : Module.End ℝ (h.Ch c) => A ω) ((S).idem uc)
    rw [← real_inner_self_eq_norm_sq, (S).adj uc, uu]
    conv_lhs => rw [← hω]
    rw [(S).adj vc, k, hω, real_inner_smul_right, real_inner_self_eq_norm_sq]
  -- a state of the line that excludes `a` is `b`
  have zero : ∀ {v : X} {ω : h.Ch c}, T.p v c = 0 → (S).pr v ω = ω → T.p v a = 0 → O.al ω = 0 := by
    intro v ω vc hω k
    have : ⟪O.al ω, O.al ω⟫_ℝ = 0 := by
      rw [O.al_inner, real_inner_self_eq_norm_sq, len O.ha vc hω, k, zero_mul]
    exact inner_self_eq_zero.1 this
  have isb : ∀ {v : X}, T.p v a + T.p v b = 1 → T.p v a = 0 → v = b := fun hv k =>
    T.eq_of_one (by linarith)
  have nb : ∀ ω, ‖O.be ω‖ ^ 2 = ‖(S).pr b ω‖ ^ 2 := fun ω => by
    rw [← real_inner_self_eq_norm_sq, O.be_inner, real_inner_self_eq_norm_sq]
  by_cases hva : T.p v a = 0
  · have := isb hv hva
    subst this
    have z := zero vc hω hva
    have n := O.norm_eq hv hω
    rw [z, norm_zero] at n
    rw [z, map_zero, LinearMap.zero_apply, inner_zero_left, norm_zero, nb ω', len vc wc hω', ← n,
      h.sym w v]
    ring
  by_cases hwa : T.p w a = 0
  · have := isb hw hwa
    subst this
    have z := zero wc hω' hwa
    have n := O.norm_eq hw hω'
    rw [z, norm_zero] at n
    rw [z, map_zero, LinearMap.zero_apply, inner_zero_right, norm_zero, nb ω, len wc vc hω, ← n]
    ring
  obtain ⟨m, hm⟩ := O.slope hv hva
  obtain ⟨n, hn⟩ := O.slope hw hwa
  have ww : (S).pr w ((S).pr w ω) = (S).pr w ω :=
    congrArg (fun A : Module.End ℝ (h.Ch c) => A ω) ((S).idem wc)
  -- the coordinate of `pr w ω` along `a`
  have key : (1 + ‖n‖ ^ 2) • O.al ((S).pr w ω) =
      O.al ω + Oct.num.mul (Oct.num.conj n) (Oct.num.mul m (O.al ω)) := by
    refine ext_inner_right ℝ fun z => ?_
    -- a change along `w` with a given coordinate along `a`
    let y : h.Ch c := (T.p a w)⁻¹ • (S).pr w (F.f z : (S).Na a)
    have aw : T.p a w ≠ 0 := fun k => hwa (T.symm0 k)
    have yw : (S).pr w y = y := by
      show (S).pr w ((T.p a w)⁻¹ • (S).pr w _) = _
      rw [map_smul]
      congr 1
      exact congrArg (fun A : Module.End ℝ (h.Ch c) => A _) ((S).idem wc)
    have ya : O.al y = z := by
      have fz : (S).pr a (F.f z : (S).Na a) = (F.f z : (S).Na a) := ((S).mem_Na O.ha).1 (F.f z).2
      have k : (S).pr a ((S).pr w (F.f z : (S).Na a)) = T.p a w • ((F.f z : (S).Na a) : h.Ch c) := by
        have := congrArg (fun A : Module.End ℝ (h.Ch c) => A (F.f z : (S).Na a))
          ((S).pr_mul O.ha wc)
        simp only [Module.End.mul_apply, LinearMap.smul_apply, fz] at this
        exact this
      apply F.f.injective
      unfold al
      rw [O.f_g]
      refine Subtype.ext ?_
      show (S).pr a ((T.p a w)⁻¹ • (S).pr w (F.f z : (S).Na a)) = _
      rw [map_smul, k, smul_smul, inv_mul_cancel₀ aw, one_smul]
    have e1 : ⟪(S).pr w ω, y⟫_ℝ = ⟪ω, y⟫_ℝ := by rw [(S).adj wc, yw]
    rw [← O.inner_eq hw yw, ← O.inner_eq hw yw, hn _ ww, hn _ yw, hm _ hω, Oct.num.inner_left, ya]
      at e1
    rw [real_inner_smul_left, inner_add_left, Oct.num.adj_left (Oct.num.conj n), Oct.num.conj_conj]
    linear_combination e1
  have n1 : ‖(S).pr w ω‖ ^ 2 = (1 + ‖n‖ ^ 2) * ‖O.al ((S).pr w ω)‖ ^ 2 := by
    rw [← O.norm_eq hw ww, hn _ ww, Oct.num.norm_mul]; ring
  have n2 : ‖ω'‖ ^ 2 = (1 + ‖n‖ ^ 2) * ‖O.al ω'‖ ^ 2 := by
    rw [← O.norm_eq hw hω', hn _ hω', Oct.num.norm_mul]; ring
  have n3 : ((1 + ‖n‖ ^ 2) * ‖O.al ((S).pr w ω)‖) ^ 2 =
      ‖O.al ω‖ ^ 2 + 2 * (‖O.al ω‖ ^ 2 * ⟪n, m⟫_ℝ) + ‖n‖ ^ 2 * ‖Oct.num.mul m (O.al ω)‖ ^ 2 := by
    have : (1 + ‖n‖ ^ 2) * ‖O.al ((S).pr w ω)‖ = ‖(1 + ‖n‖ ^ 2) • O.al ((S).pr w ω)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have nc : ‖Oct.num.conj n‖ ^ 2 = ‖n‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, Oct.num.conj_inner, Oct.num.conj_conj,
        real_inner_self_eq_norm_sq]
    rw [this, key, norm_add_sq_real, real_inner_comm, Oct.num.adj_left, Oct.num.conj_conj,
      Oct.num.inner_right, Oct.num.norm_mul, mul_pow, nc, real_inner_comm n m]
  have l : ∀ (m x : Oct), Oct.num.mul x (Oct.num.conj (Oct.num.mul m x)) = ‖x‖ ^ 2 • Oct.num.conj m := by
    intro m x
    have k := Oct.num.alt_left (Oct.num.conj x) (Oct.num.conj x) (Oct.num.conj m)
    have nc : ⟪Oct.num.conj x, Oct.num.conj x⟫_ℝ = ‖x‖ ^ 2 := by
      rw [Oct.num.conj_inner, Oct.num.conj_conj, real_inner_self_eq_norm_sq]
    rw [Oct.num.conj_conj, nc] at k
    have e : (2 : ℝ) • (Oct.num.mul x (Oct.num.mul (Oct.num.conj x) (Oct.num.conj m)) -
        ‖x‖ ^ 2 • Oct.num.conj m) = 0 := by linear_combination (norm := module) k
    rw [Oct.num.conj_mul]
    exact sub_eq_zero.1 ((smul_eq_zero.1 e).resolve_left two_ne_zero)
  rw [hm _ hω, hn _ hω', l, l, real_inner_smul_left, real_inner_smul_right, Oct.num.conj_inner,
    Oct.num.conj_conj, ← len wc vc hω, n1, n2, Oct.num.norm_mul n, real_inner_comm n m]
  linear_combination ‖O.al ω'‖ ^ 2 * n3

end Table.OctCase

/-! ### All states -/

/-- **Every state is a unit vector `(t, ω)`**, with the change `ω` along some state `v` that excludes
    `c`, and this gives all transition probabilities. -/
theorem Table.Three.exists_data (h : T.Three) {c a : X} (ha : T.p a c = 0) :
    ∃ (t : X → ℝ) (ω : X → h.Ch c) (v : X → X), (∀ x, T.p (v x) c = 0 ∧ (h.sys c).pr (v x) (ω x) = ω x ∧
      t x ^ 2 + ‖ω x‖ ^ 2 = 1) ∧ (∀ x y, T.p x y = t x ^ 2 * t y ^ 2 + 2 * (t x * t y) * ⟪ω x, ω y⟫_ℝ +
        T.p (v x) (v y) * ‖ω x‖ ^ 2 * ‖ω y‖ ^ 2) ∧
      (∀ x, T.p x c ≠ 0 → 0 < t x ∧ ω x = t x • h.ch c x) ∧ (∀ x, t x ^ 2 = T.p x c) ∧
      ∀ x, T.p x c = 0 → v x = x := by
  classical
  have unit : ∀ v, T.p v c = 0 → ∃ ω : h.Ch c, (h.sys c).pr v ω = ω ∧ ‖ω‖ = 1 := by
    intro v vc
    obtain ⟨x, hx, hxc, h0⟩ := (h.sys c).nu_ne vc
    have fix := (h.sys c).pr_nu vc hx hxc
    have n0 : ‖(h.sys c).nu x‖ ≠ 0 := norm_ne_zero_iff.2 h0
    refine ⟨‖(h.sys c).nu x‖⁻¹ • (h.sys c).nu x, by rw [map_smul, fix], ?_⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0]
  choose! e he1 he2 using unit
  let t : X → ℝ := fun x => Real.sqrt (T.p x c)
  let ω : X → h.Ch c := fun x => if T.p x c = 0 then e x else t x • h.ch c x
  let v : X → X := fun x => if T.p x c = 0 then x else if x = c then a else T.lv c x
  have tt : ∀ x, t x ^ 2 = T.p x c := fun x => Real.sq_sqrt (T.nonneg _ _)
  have ω0 : ∀ x, T.p x c = 0 → ω x = e x := fun x hx => by simp only [ω, if_pos hx]
  have ω1 : ∀ x, T.p x c ≠ 0 → ω x = t x • h.ch c x := fun x hx => by simp only [ω, if_neg hx]
  have v0 : ∀ x, T.p x c = 0 → v x = x := fun x hx => by simp only [v, if_pos hx]
  have v1 : ∀ x, T.p x c ≠ 0 → x ≠ c → v x = T.lv c x := fun x hx hxc => by
    simp only [v, if_neg hx, if_neg hxc]
  have ωc : ω c = 0 := by
    rw [ω1 c (by rw [T.self]; exact one_ne_zero), h.ch_self, smul_zero]
  have nn : ∀ x, ‖ω x‖ ^ 2 = 1 - T.p x c := by
    intro x
    by_cases hx : T.p x c = 0
    · rw [ω0 x hx, he2 x hx, hx]; norm_num
    · rw [ω1 x hx, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, tt, h.norm_ch hx]; field_simp
  refine ⟨t, ω, v, fun x => ?_, fun x y => ?_, fun x hx =>
    ⟨Real.sqrt_pos.2 (lt_of_le_of_ne (T.nonneg _ _) (Ne.symm hx)), ω1 x hx⟩, tt, v0⟩
  · by_cases hx : T.p x c = 0
    · rw [v0 x hx, nn, tt, ω0 x hx]; exact ⟨hx, he1 x hx, by ring⟩
    · by_cases hxc : x = c
      · subst hxc
        have : v x = a := by simp only [v, if_neg hx, if_true]
        rw [this, ωc, map_zero, norm_zero, tt, T.self]; exact ⟨ha, rfl, by norm_num⟩
      · obtain ⟨a1, a2⟩ := h.ch_along hx hxc
        rw [v1 x hx hxc, nn, tt, ω1 x hx, map_smul, a2]; exact ⟨a1, rfl, by ring⟩
  · have tz : ∀ x, T.p x c = 0 → t x = 0 := fun x hx => by
      show Real.sqrt (T.p x c) = 0
      rw [hx, Real.sqrt_zero]
    rw [tt, tt, nn, nn]
    by_cases hx : T.p x c = 0
    · rw [tz x hx, v0 x hx, hx]
      by_cases hy : T.p y c = 0
      · rw [v0 y hy, hy]; ring
      · by_cases hyc : y = c
        · subst hyc; rw [T.self, hx]; ring
        · rw [v1 y hy hyc, h.sym x y, T.no_eq (b := c) (x := y) hx, h.sym (T.lv c y) x]; ring
    · by_cases hy : T.p y c = 0
      · rw [tz y hy, v0 y hy, hy]
        by_cases hxc : x = c
        · subst hxc; rw [T.self, T.symm0 hy]; ring
        · rw [v1 x hx hxc, T.no_eq (b := c) (x := x) hy]; ring
      · by_cases hxc : x = c
        · subst hxc; rw [ωc, inner_zero_left, T.self, h.sym x y]; ring
        by_cases hyc : y = c
        · subst hyc; rw [ωc, inner_zero_right, T.self]; ring
        · have k := h.pair_nu_nu hx hy
          have e1 : ⟪h.ch c x, h.ch c y⟫_ℝ = h.pair (h.nu c x) (h.nu c y) := rfl
          rw [v1 x hx hxc, v1 y hy hyc, ω1 x hx, ω1 y hy, real_inner_smul_left, real_inner_smul_right,
            e1]
          have k2 : 2 * (T.p x c * T.p y c) * h.pair (h.nu c x) (h.nu c y) = T.p x y -
              T.p x c * T.p y c - (1 - T.p x c) * (1 - T.p y c) * T.p (T.lv c x) (T.lv c y) := by
            have : 2 * (T.p x c * T.p y c) * h.pair (h.nu c x) (h.nu c y) =
                (T.p x c * T.p y c) * (2 * h.pair (h.nu c x) (h.nu c y)) := by ring
            rw [this, k]; field_simp
          have tx := tt x
          have ty := tt y
          have k3 : 2 * (t x * t y) * (t x * (t y * h.pair (h.nu c x) (h.nu c y))) =
              2 * (T.p x c * T.p y c) * h.pair (h.nu c x) (h.nu c y) := by
            rw [← tx, ← ty]; ring
          rw [k3, k2]; ring

end ChainLaw
