import Mathlib.Analysis.Subadditive
import Rankings.Proofs.Weight
import Shared.Grade.Tables

/-!
# One sum fixes the power, a picture of implied states, and the numbers of returns are unique

`Rankings.one_sum`, `Rankings.picture`, and a part of `Rankings.numbers_of_returns`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw

namespace Herm

open Excl

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} (I : H.Inner)

include I

/-- **The right angle** (`Rankings.picture`): `⟨e + r⟩` is implied between `⟨e⟩` and `⟨e + s⟩` if and only if
    `r ⊥ s - r`. -/
theorem implied_right {e r s : V} (ee : H.form e e = 1) (er : H.form e r = 0) (es : H.form e s = 0) (e0 : e ≠ 0) (r0 : e + r ≠ 0) (s0 : e + s ≠ 0) :
    H.excl.Implied (line K e e0) (line K (e + r) r0) (line K (e + s) s0) ↔ H.form r (s - r) = 0 := by
  rw [implied_iff]
  have q0 : H.q (e + r) ≠ 0 := fun k => r0 (H.aniso _ k)
  have h1 : H.form (e + r) e = 1 := by rw [H.add_left, ee, H.symm0 er, add_zero]
  have h2 : H.form (e + s) e = 1 := by rw [H.add_left, ee, H.symm0 es, add_zero]
  have h3 : H.form (e + s) (e + r) = 1 + H.form s r := by rw [H.add_right, h2, H.add_left, er, zero_add]
  have h4 : H.q (e + r) = 1 + H.form r r := by
    show H.form (e + r) (e + r) = _
    rw [H.add_right, h1, H.add_left, er, zero_add]
  rw [h1, h2, h3, mul_one, mul_inv_eq_one₀ q0, h4, add_right_inj, H.sub_right, sub_eq_zero]
  constructor
  · intro k
    have := congrArg star k
    rwa [← H.symm, ← H.symm] at this
  · intro k
    have := congrArg star k
    rwa [← H.symm, ← H.symm] at this

/-- **the weights of a state in two orthogonal states that span it add up to one** -/
theorem pr_parts {x y z : Point (Submodule Kᵐᵒᵖ V)} (yz : H.excl.perp y z) (h : x.1 ≤ y.1 ⊔ z.1) : H.pr x y + H.pr x z = 1 := by
  obtain ⟨u, u0, uu, rfl⟩ := exists_uline I x
  obtain ⟨p, p0, pp, rfl⟩ := exists_uline I y
  obtain ⟨q, q0, qq, rfl⟩ := exists_uline I z
  have pq := (H.perp_line p0 q0).1 yz
  obtain ⟨s, hs, t, ht, e⟩ := Submodule.mem_sup.1 (h (Submodule.mem_span_singleton_self u))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hs
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 ht
  have e : p <• a.unop + q <• b.unop = u := e
  have h1 : H.form p u = a.unop := by rw [← e, H.add_right, H.smul_right, H.smul_right, pp, pq, one_mul, zero_mul, add_zero]
  have h2 : H.form q u = b.unop := by rw [← e, H.add_right, H.smul_right, H.smul_right, qq, H.symm0 pq, one_mul, zero_mul, zero_add]
  rw [pr_comm, pr_comm _ (line K q q0), pr_line, pr_line, wt_unit pp uu, wt_unit qq uu, h1, h2]
  have k : H.form u u = star a.unop * a.unop + star b.unop * b.unop := by
    conv_lhs => rw [← e, H.add_left, H.smul_left, H.smul_left]
    rw [e, h1, h2]
  rw [uu, Scalars.star_mul, Scalars.star_mul, ← map_add, ← map_one (algebraMap ℝ K)] at k
  exact ((algebraMap ℝ K).injective k).symm

/-- **The power in `Rankings.powers` is one** if the numbers of one pair of alternatives add up to one. -/
theorem power_one {κ : ℝ} (κ0 : 0 < κ) {x y y' : Point (Submodule Kᵐᵒᵖ V)} (yy : H.excl.perp y y') (h : x.1 ≤ y.1 ⊔ y'.1) (hy : y ≠ x) (hy' : y' ≠ x)
    (hs : H.pr x y ^ κ + H.pr x y' ^ κ = 1) : κ = 1 := by
  have e := pr_parts I yy h
  have p1 := pr_lt_one I (Ne.symm hy)
  have p2 := pr_lt_one I (Ne.symm hy')
  have a0 : 0 < H.pr x y := by linarith
  have b0 : 0 < H.pr x y' := by linarith
  exact expo_unique (α := 1) (β := κ) a0 b0 p1.le p2.le (by rw [Real.rpow_one, Real.rpow_one]; exact e) hs

end Herm

namespace Excl.Ranking

open Excl

variable {X : Type*} {E : Excl X} {a : X} {R : E.Ranking a}

/-- **The numbers of `Rankings.numbers_of_returns` are unique up to a positive factor.**  (With `g = exp(-ν)`
    this is a positive power.) -/
theorem numbers_unique {ν ν' : E.Seq a a → ℝ} (add : ∀ U V, ν (U.app V) = ν U + ν V) (add' : ∀ U V, ν' (U.app V) = ν' U + ν' V)
    (ord : ∀ U V : E.Seq a a, R.ge U.fr V.fr ↔ ν U ≤ ν V) (ord' : ∀ U V : E.Seq a a, R.ge U.fr V.fr ↔ ν' U ≤ ν' V) {L : E.Seq a a} (L0 : 0 < ν L) (pos : ∀ U, 0 ≤ ν U) :
    ∃ c : ℝ, 0 < c ∧ ∀ U, ν' U = c * ν U := by
  have pow : ∀ {μ : E.Seq a a → ℝ}, (∀ U V, μ (U.app V) = μ U + μ V) → ∀ (U : E.Seq a a) (n : ℕ), μ (U.pow n) = n * μ U := by
    intro μ h U n
    have nil0 : μ (.nil a) = 0 := by have := h (.nil a) (.nil a); rw [Seq.nil_app] at this; linarith
    induction n with
    | zero => show μ (.nil a) = _; rw [nil0]; simp
    | succ n ih => show μ (U.app (U.pow n)) = _; rw [h, ih]; push_cast; ring
  have nil0 : ν (.nil a) = 0 := by have := add (.nil a) (.nil a); rw [Seq.nil_app] at this; linarith
  have nil0' : ν' (.nil a) = 0 := by have := add' (.nil a) (.nil a); rw [Seq.nil_app] at this; linarith
  have same : ∀ U V, ν U ≤ ν V ↔ ν' U ≤ ν' V := fun U V => (ord U V).symm.trans (ord' U V)
  have L0' : 0 < ν' L := by
    by_contra k
    push Not at k
    have := (same L (.nil a)).2 (by rw [nil0']; exact k)
    rw [nil0] at this; linarith
  have pos' : ∀ U, 0 ≤ ν' U := fun U => by have := (same (.nil a) U).1 (by rw [nil0]; exact pos U); rwa [nil0'] at this
  -- the same rational comparisons
  have cmp : ∀ (U : E.Seq a a) (m n : ℕ), m * ν U ≤ n * ν L ↔ m * ν' U ≤ n * ν' L := fun U m n => by
    rw [← pow add, ← pow add, ← pow add', ← pow add']; exact same _ _
  have key : ∀ U, ν U / ν L = ν' U / ν' L := by
    intro U
    have le : ∀ {s s' t t' : ℝ}, 0 ≤ s → 0 < t → 0 < t' → 0 ≤ s' → (∀ m n : ℕ, m * s ≤ n * t → m * s' ≤ n * t') → s' / t' ≤ s / t := by
      intro s s' t t' s0 t0 t0' s0' h
      by_contra k
      push Not at k
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn k
      have q0 : 0 < (q : ℝ) := (div_nonneg s0 t0.le).trans_lt h1
      have q0' : 0 < q := by exact_mod_cast q0
      have d0 : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
      have num : ((q.num.toNat : ℕ) : ℝ) = q.num := by
        have : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg (Rat.num_pos.2 q0').le
        exact_mod_cast this
      have e : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
      rw [e, div_lt_div_iff₀ t0 d0] at h1
      rw [e, div_lt_div_iff₀ d0 t0'] at h2
      have := h q.den q.num.toNat (by rw [num]; linarith)
      rw [num] at this
      linarith
    refine le_antisymm (le (pos' U) L0' L0 (pos U) fun m n => (cmp U m n).2) (le (pos U) L0 L0' (pos' U) fun m n => (cmp U m n).1)
  refine ⟨ν' L / ν L, by positivity, fun U => ?_⟩
  have := key U
  rw [div_eq_div_iff L0.ne' L0'.ne'] at this
  field_simp
  linarith

end Excl.Ranking

end ChainLaw
