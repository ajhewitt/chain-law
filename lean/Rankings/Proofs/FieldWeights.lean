import Rankings.Proofs.ByValue
import Rankings.Proofs.RayLines
import Rankings.Proofs.Spaces

/-!
# Weights with values in a field

For the examples in `Rankings/Limits.lean`: over a field `F` with the identity
as involution the Born weight of a step is an element of `F`.  An embedding of `F` in an ordered field that
makes the form positive gives numbers for the steps.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open Excl

variable {F V : Type*} [Field F] [StarRing F] [AddCommGroup V] [Module Fᵐᵒᵖ V] (H : Herm F V)

/-- **The Born weight of a step, in `F`** -/
def prF (x y : Point (Submodule Fᵐᵒᵖ V)) : F := H.form (rep x) (rep y) ^ 2 / (H.q (rep x) * H.q (rep y))

/-- **the weight of a sequence, in `F`** -/
def piF {x y : Point (Submodule Fᵐᵒᵖ V)} (U : H.excl.Seq x y) : F := U.val H.prF

variable {H} [TrivialStar F]

theorem symm_triv (u v : V) : H.form v u = H.form u v := by rw [H.symm u v, star_trivial]

theorem q_smul_triv (v : V) (a : F) : H.q (v <• a) = a ^ 2 * H.q v := by
  rw [H.q_smul, star_trivial]; ring

theorem prF_line {u v : V} (hu : u ≠ 0) (hv : v ≠ 0) :
    H.prF (line F u hu) (line F v hv) = H.form u v ^ 2 / (H.q u * H.q v) := by
  obtain ⟨a, a0, e1⟩ := rep_line (D := F) hu
  obtain ⟨b, b0, e2⟩ := rep_line (D := F) hv
  have qu := H.q_ne (rep_spec (line F u hu)).1
  have qv := H.q_ne (rep_spec (line F v hv)).1
  have h1 : H.form u v = star a * H.form (rep (line F u hu)) (rep (line F v hv)) * b := by
    refine (congrArg₂ H.form e1 e2).trans ?_
    rw [H.smul_left, H.smul_right, mul_assoc]
  have h2 : H.q u = a ^ 2 * H.q (rep (line F u hu)) := (congrArg H.q e1).trans (q_smul_triv _ _)
  have h3 : H.q v = b ^ 2 * H.q (rep (line F v hv)) := (congrArg H.q e2).trans (q_smul_triv _ _)
  rw [h1, h2, h3, star_trivial]
  unfold prF
  field_simp

theorem prF_self (x : Point (Submodule Fᵐᵒᵖ V)) : H.prF x x = 1 := by
  obtain ⟨u, hu, rfl⟩ := exists_line x
  have := H.q_ne hu
  rw [prF_line]; change H.q u ^ 2 / _ = 1; field_simp

theorem prF_comm (x y : Point (Submodule Fᵐᵒᵖ V)) : H.prF x y = H.prF y x := by
  unfold prF; rw [symm_triv, mul_comm]

/-- **the chain law** -/
theorem prF_chain {x z y : Point (Submodule Fᵐᵒᵖ V)} (h : H.excl.Implied x z y) :
    H.prF z y * H.prF x z = H.prF x y := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨w, hw, rfl⟩ := exists_line z
  obtain ⟨u, hu, rfl⟩ := exists_line y
  rw [implied_iff] at h
  have qv := H.q_ne hv
  have qw := H.q_ne hw
  have qu := H.q_ne hu
  rw [prF_line, prF_line, prF_line, symm_triv u v, ← h, symm_triv u w, symm_triv w v]
  field_simp

/-- the weight of a step to the side -/
theorem prF_side {u w : V} (hu : u ≠ 0) (uw : H.form u w = 0) {s : F} (n : u + w <• s ≠ 0) :
    H.prF (line F u hu) (line F _ n) = H.q u / (H.q u + s ^ 2 * H.q w) := by
  have qu := H.q_ne hu
  have qn := H.q_ne n
  have e : H.q (u + w <• s) = H.q u + s ^ 2 * H.q w := by
    rw [H.q_add (by rw [H.smul_right, uw, zero_mul]), q_smul_triv]
  have f : H.form u (u + w <• s) = H.q u := by rw [H.add_right, H.smul_right, uw, zero_mul, add_zero]; rfl
  rw [prF_line, f, ← e]; field_simp

/-- **the two alternatives on a line** -/
theorem prF_sum {a b y y' : Point (Submodule Fᵐᵒᵖ V)} (ab : H.excl.perp a b) (hy : y ∈ H.excl.Line a b)
    (hy' : y' ∈ H.excl.Line a b) (yy : H.excl.perp y y') : H.prF a y + H.prF a y' = 1 := by
  obtain ⟨p, p0, rfl⟩ := exists_line a
  obtain ⟨q, q0, rfl⟩ := exists_line b
  obtain ⟨v, v0, rfl⟩ := exists_line y
  obtain ⟨v', v0', rfl⟩ := exists_line y'
  rw [H.perp_line] at ab yy
  have e := Sp.two q0 p0 ab v0 v0' (Sp.of_line p0 q0 v0 ab hy) (Sp.of_line p0 q0 v0' ab hy') yy
  have qp := H.q_ne p0
  have qv := H.q_ne v0
  have qv' := H.q_ne v0'
  have h1 : H.q p = H.form p v * ((H.q v)⁻¹ * H.form v p) + H.form p v' * ((H.q v')⁻¹ * H.form v' p) := by
    have := congrArg (H.form p) e
    rw [H.add_right, H.smul_right, H.smul_right] at this; exact this
  rw [symm_triv p v, symm_triv p v'] at h1
  rw [prF_line, prF_line]
  field_simp at h1 ⊢
  linear_combination -h1

/-- **two alternatives on a line**, with a given distance -/
theorem exists_alternatives {a b : Point (Submodule Fᵐᵒᵖ V)} (ab : H.excl.perp a b) {s : F} (s0 : s ≠ 0) :
    ∃ y y', y ∈ H.excl.Line a b ∧ y' ∈ H.excl.Line a b ∧ H.excl.perp y y' ∧ y ≠ a ∧ ¬ H.excl.perp a y ∧ ¬ H.excl.perp a y' ∧
      H.prF a y = H.q (rep a) / (H.q (rep a) + s ^ 2 * H.q (rep b)) := by
  obtain ⟨p0, ea⟩ := rep_spec a
  obtain ⟨q0, eb⟩ := rep_spec b
  set p := rep a with hp
  set q := rep b with hq
  rw [ea, eb, H.perp_line] at ab
  have qp := H.q_ne p0
  have qq := H.q_ne q0
  have ba := H.symm0 ab
  have n : ∀ s : F, p + q <• s ≠ 0 := fun s k => qp (by
    have : H.form p (p + q <• s) = H.q p := by rw [H.add_right, H.smul_right, ab, zero_mul, add_zero]; rfl
    rw [← this, k, H.zero_right])
  have f : ∀ s, H.form p (p + q <• s) = H.q p := fun s => by
    rw [H.add_right, H.smul_right, ab, zero_mul, add_zero]; rfl
  rw [ea, eb]
  refine ⟨line F _ (n s), line F _ (n (-(H.q p / (s * H.q q)))), Sp.line p0 q0 _ ⟨1, s, by rw [smul_one' p]⟩,
    Sp.line p0 q0 _ ⟨1, _, by rw [smul_one' p]⟩, ?_, fun k => ?_, ?_, ?_, prF_side p0 ab (n s)⟩
  · rw [H.perp_line, H.add_left, f, H.smul_left, H.add_right, ba, H.smul_right, star_trivial]
    show H.q p + s * (0 + H.q q * _) = 0
    field_simp; ring
  · obtain ⟨c, -, e⟩ := line_eq (D := F) _ _ k
    have := congrArg (H.form q) e
    rw [H.add_right, ba, H.smul_right, H.smul_right, ba, zero_mul, zero_add] at this
    exact mul_ne_zero qq s0 this
  · rw [H.perp_line, f]; exact qp
  · rw [H.perp_line, f]; exact qp

/-! ### An embedding in an ordered field -/

variable {F' : Type*} [Field F'] [LinearOrder F'] [IsStrictOrderedRing F'] (σ : F →+* F')
  (pos : ∀ v, v ≠ 0 → 0 < σ (H.q v))

include pos

omit [TrivialStar F] in
theorem prF_pos {x y : Point (Submodule Fᵐᵒᵖ V)} (h : ¬ H.excl.perp x y) : 0 < σ (H.prF x y) := by
  have h1 := pos _ (rep_spec x).1
  have h2 := pos _ (rep_spec y).1
  have h3 : σ (H.form (rep x) (rep y)) ≠ 0 := fun k => h ((H.perp_rep x y).2 (σ.injective (k.trans (map_zero σ).symm)))
  unfold prF
  rw [map_div₀, map_pow, map_mul]
  positivity

/-- **Cauchy and Schwarz** -/
theorem prF_lt {x y : Point (Submodule Fᵐᵒᵖ V)} (h : x ≠ y) : σ (H.prF x y) < 1 := by
  obtain ⟨u, hu, rfl⟩ := exists_line x
  obtain ⟨v, hv, rfl⟩ := exists_line y
  have h1 := pos _ hu
  have h2 := pos _ hv
  have h3 := pos _ (H.rest_ne hu hv h)
  have qu := H.q_ne hu
  have e : H.q (H.rest u v) = H.q v - H.form u v ^ 2 / H.q u := by
    have a1 : H.form (H.rest u v) (H.rest u v) = H.form v (H.rest u v) := by
      have : H.form (H.rest u v) (H.rest u v) = H.form v (H.rest u v) - H.form (u <• H.co u v) (H.rest u v) := H.sub_left _ _ _
      rw [this, H.smul_left, H.form_rest hu, mul_zero, sub_zero]
    show H.form _ _ = _
    rw [a1, form_rest', symm_triv u v]
    show H.q v - _ = _
    field_simp
  rw [e, map_sub, map_div₀, map_pow, sub_pos, div_lt_iff₀ h1] at h3
  rw [prF_line, map_div₀, map_pow, map_mul, div_lt_one (by positivity)]
  linarith

/-- **the numbers of the steps** -/
theorem wts_of (near : ∀ x : Point (Submodule Fᵐᵒᵖ V), ∀ μ < 1, ∃ y, y ≠ x ∧ ¬ H.excl.perp x y ∧ μ < σ (H.prF x y)) :
    Wts H.excl fun x y => σ (H.prF x y) where
  self x := by rw [prF_self, map_one]
  comm x y := by rw [prF_comm]
  pos := prF_pos σ pos
  lt h _ := prF_lt σ pos h
  near := near

omit [LinearOrder F'] [IsStrictOrderedRing F'] pos in
theorem chain_of : Chain H.excl fun x y => σ (H.prF x y) := fun {x z y} h => by
  show σ _ * σ _ = σ _
  rw [← map_mul, prF_chain h]

theorem half_of {a b : Point (Submodule Fᵐᵒᵖ V)} (ab : H.excl.perp a b) : Half H.excl (fun x y => σ (H.prF x y)) a := by
  have ne : b ≠ a := fun k => H.excl.irrefl a (by rw [k] at ab; exact ab)
  have sum : ∀ {y y'}, y ∈ H.excl.Line a b → y' ∈ H.excl.Line a b → H.excl.perp y y' → σ (H.prF a y) + σ (H.prF a y') = 1 := by
    intro y y' h h' yy; rw [← map_add, prF_sum ab h h' yy, map_one]
  obtain ⟨y, y', h1, h2, h3, h4, h5, h6, -⟩ := exists_alternatives (H := H) ab one_ne_zero
  have key : ∀ u, ¬ H.excl.perp a u → σ (H.prF a u) ≤ 1 / 2 → Half H.excl (fun x y => σ (H.prF x y)) a := by
    intro u hu l
    refine ⟨b, u, ne, hu, fun z z' hz hz' zz _ _ _ => ?_⟩
    have := sum hz hz' zz
    by_contra k
    push Not at k
    linarith [k.1, k.2]
  have := sum h1 h2 h3
  rcases le_total (σ (H.prF a y)) (1 / 2) with l | l
  · exact key y h5 l
  · exact key y' h6 (by linarith)

end ChainLaw.Herm
