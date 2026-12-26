import Geometry.Proofs.Spaces.Independent

/-!
# Bohnenblust's lemma, and laws of the whole

`Geometry.bohnenblust`: a
homogeneous, symmetric, associative and monotone law is a power sum or the maximum.  So the chain law
with any such law in place of the sum gives a power of a transition probability, or a transition
possibility.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

/-! ### A monotone multiplicative function of the natural numbers -/

/-- **A monotone multiplicative map of the positive integers is a power.** -/
theorem mono_mul_power {f : ℕ → ℝ} (one : f 1 = 1) (mul : ∀ m n, f (m * n) = f m * f n) (mono : Monotone f) (two : 1 < f 2) :
    ∃ α : ℝ, 0 < α ∧ ∀ n, 1 ≤ n → f n = (n : ℝ) ^ α := by
  have L0 : 0 < Real.log (f 2) := Real.log_pos two
  have l0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have pw : ∀ n k, f (n ^ k) = f n ^ k := by
    intro n k
    induction k with
    | zero => rw [pow_zero, pow_zero, one]
    | succ k ih => rw [pow_succ, mul, ih, pow_succ]
  refine ⟨Real.log (f 2) / Real.log 2, div_pos L0 l0, fun n hn => ?_⟩
  have fn : 1 ≤ f n := by rw [← one]; exact mono hn
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  -- the logarithms are proportional
  have key : ∀ k : ℕ, |k * (Real.log (f n) / Real.log (f 2) - Real.log n / Real.log 2)| ≤ 1 := by
    intro k
    have np : n ^ k ≠ 0 := pow_ne_zero _ (by omega)
    set j := Nat.log 2 (n ^ k) with hj
    have a1 : 2 ^ j ≤ n ^ k := Nat.pow_log_le_self 2 np
    have a2 : n ^ k < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have b1 : f 2 ^ j ≤ f n ^ k := by rw [← pw, ← pw]; exact mono a1
    have b2 : f n ^ k ≤ f 2 ^ (j + 1) := by rw [← pw, ← pw]; exact mono a2.le
    have c1 : (2 : ℝ) ^ j ≤ (n : ℝ) ^ k := by exact_mod_cast a1
    have c2 : (n : ℝ) ^ k ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast a2.le
    have d1 := Real.log_le_log (by positivity) b1
    have d2 := Real.log_le_log (by positivity) b2
    have d3 := Real.log_le_log (by positivity) c1
    have d4 := Real.log_le_log (by positivity) c2
    rw [Real.log_pow, Real.log_pow] at d1 d2 d3 d4
    push_cast at d2 d4
    have e1 : (j : ℝ) ≤ k * Real.log (f n) / Real.log (f 2) := (le_div_iff₀ L0).2 d1
    have e2 : k * Real.log (f n) / Real.log (f 2) ≤ j + 1 := (div_le_iff₀ L0).2 d2
    have e3 : (j : ℝ) ≤ k * Real.log n / Real.log 2 := (le_div_iff₀ l0).2 d3
    have e4 : k * Real.log n / Real.log 2 ≤ j + 1 := (div_le_iff₀ l0).2 d4
    rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc, abs_le]
    constructor <;> linarith
  have e : Real.log (f n) / Real.log (f 2) - Real.log n / Real.log 2 = 0 := by
    by_contra h
    have p := abs_pos.2 h
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / |Real.log (f n) / Real.log (f 2) - Real.log n / Real.log 2|)
    have := key k
    rw [abs_mul, Nat.abs_cast] at this
    rw [div_lt_iff₀ p] at hk
    linarith
  have e' : Real.log (f n) = Real.log n * (Real.log (f 2) / Real.log 2) := by
    have := sub_eq_zero.1 e
    field_simp at this ⊢; linarith
  rw [Real.rpow_def_of_pos (by linarith), ← e', Real.exp_log (by linarith)]

/-! ### The lemma -/

/-- **The hypotheses on a law of the whole**: homogeneous, symmetric, `F(0, 1) = 1`, associative and monotone -/
structure IsLaw (F : ℝ → ℝ → ℝ) : Prop where
  nonneg : ∀ {a b}, 0 ≤ a → 0 ≤ b → 0 ≤ F a b
  hom : ∀ {r a b}, 0 ≤ r → 0 ≤ a → 0 ≤ b → F (r * a) (r * b) = r * F a b
  symm : ∀ {a b}, 0 ≤ a → 0 ≤ b → F a b = F b a
  unit : F 0 1 = 1
  assoc : ∀ {a b c}, 0 ≤ a → 0 ≤ b → 0 ≤ c → F a (F b c) = F (F a b) c
  mono : ∀ {a a' b b'}, 0 ≤ a → 0 ≤ b → a ≤ a' → b ≤ b' → F a b ≤ F a' b'

namespace IsLaw

variable {F : ℝ → ℝ → ℝ} (h : IsLaw F)
include h

theorem zero_left {a : ℝ} (ha : 0 ≤ a) : F 0 a = a := by
  have := h.hom ha le_rfl zero_le_one
  rwa [mul_zero, mul_one, h.unit, mul_one] at this

theorem zero_right {a : ℝ} (ha : 0 ≤ a) : F a 0 = a := by rw [h.symm ha le_rfl, h.zero_left ha]

theorem max_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : max a b ≤ F a b := by
  refine _root_.max_le ?_ ?_
  · have := h.mono ha le_rfl le_rfl hb; rwa [h.zero_right ha] at this
  · have := h.mono le_rfl hb ha le_rfl; rwa [h.zero_left hb] at this

/-- `n` parts of size one -/
def ones (_ : IsLaw F) : ℕ → ℝ
  | 0 => 0
  | n + 1 => F (ones ‹_› n) 1

theorem ones_nonneg : ∀ n, 0 ≤ h.ones n
  | 0 => le_rfl
  | n + 1 => h.nonneg (ones_nonneg n) zero_le_one

theorem ones_one : h.ones 1 = 1 := h.unit

theorem ones_add (m n : ℕ) : F (h.ones m) (h.ones n) = h.ones (m + n) := by
  induction n with
  | zero => exact h.zero_right (h.ones_nonneg m)
  | succ n ih =>
    show F (h.ones m) (F (h.ones n) 1) = F (h.ones (m + n)) 1
    rw [h.assoc (h.ones_nonneg m) (h.ones_nonneg n) zero_le_one, ih]

theorem ones_mul (m n : ℕ) : h.ones (m * n) = h.ones m * h.ones n := by
  induction n with
  | zero => show (0 : ℝ) = _ * 0; rw [mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, ← h.ones_add, ih]
    have := h.hom (h.ones_nonneg m) (h.ones_nonneg n) zero_le_one
    rw [mul_one] at this
    exact this

theorem ones_mono : Monotone h.ones := monotone_nat_of_le_succ fun n => by
  have := h.mono (h.ones_nonneg n) le_rfl le_rfl zero_le_one
  rwa [h.zero_right (h.ones_nonneg n)] at this

/-- **Bohnenblust's lemma**: a power sum or the maximum -/
theorem bohnenblust : (∃ s : ℝ, 0 < s ∧ ∀ a b, 0 ≤ a → 0 ≤ b → F a b = (a ^ s + b ^ s) ^ (1 / s)) ∨
    ∀ a b, 0 ≤ a → 0 ≤ b → F a b = max a b := by
  have o2 : 1 ≤ h.ones 2 := by rw [← h.ones_one]; exact h.ones_mono (by norm_num)
  rcases o2.lt_or_eq with o2 | o2
  · -- the sum
    left
    obtain ⟨α, α0, hα⟩ := mono_mul_power h.ones_one h.ones_mul h.ones_mono o2
    have hα' : ∀ n : ℕ, h.ones n = (n : ℝ) ^ α := fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [Nat.cast_zero, Real.zero_rpow α0.ne']; rfl
      · exact hα n hn
    -- on rational numbers
    have rat : ∀ p q : ℚ, 0 ≤ p → 0 ≤ q → F ((p : ℝ) ^ α) ((q : ℝ) ^ α) = ((p : ℝ) + q) ^ α := by
      intro p q hp hq
      -- a common denominator
      obtain ⟨m, n, k, hk, rfl, rfl⟩ : ∃ m n k : ℕ, 0 < k ∧ p = (m : ℚ) / k ∧ q = (n : ℚ) / k := by
        refine ⟨p.num.toNat * q.den, q.num.toNat * p.den, p.den * q.den, Nat.mul_pos p.den_pos q.den_pos, ?_, ?_⟩
        · have e : ((p.num.toNat : ℕ) : ℚ) = p.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hp)
          have d := (Nat.cast_ne_zero (R := ℚ)).2 q.den_ne_zero
          push_cast; rw [e, mul_div_mul_right _ _ d]; exact (Rat.num_div_den p).symm
        · have e : ((q.num.toNat : ℕ) : ℚ) = q.num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 hq)
          have d := (Nat.cast_ne_zero (R := ℚ)).2 p.den_ne_zero
          push_cast; rw [e, mul_comm (p.den : ℚ), mul_div_mul_right _ _ d]; exact (Rat.num_div_den q).symm
      have k0 : (0 : ℝ) < k := by exact_mod_cast hk
      have s := h.ones_add m n
      rw [hα', hα', hα'] at s
      push_cast at s ⊢
      have e : ∀ m : ℝ, 0 ≤ m → (m / k) ^ α = ((k : ℝ) ^ α)⁻¹ * m ^ α := fun m hm => by
        rw [Real.div_rpow hm k0.le, div_eq_inv_mul]
      rw [e _ (Nat.cast_nonneg m), e _ (Nat.cast_nonneg n), h.hom (by positivity) (by positivity) (by positivity), s, ← add_div,
        e _ (by positivity)]
    -- on real numbers, between rational ones
    have real : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → F (u ^ α) (v ^ α) = (u + v) ^ α := by
      intro u v hu hv
      have near : ∀ {u : ℝ}, 0 ≤ u → ∀ {ε : ℝ}, 0 < ε → ∃ p p' : ℚ, 0 ≤ p ∧ (p : ℝ) ≤ u ∧ u ≤ p' ∧ (p' : ℝ) < u + ε ∧ u - ε < p := by
        intro u hu ε hε
        obtain ⟨p', h1, h2⟩ := exists_rat_btwn (show u < u + ε by linarith)
        rcases hu.lt_or_eq with hu | hu
        · obtain ⟨p, h3, h4⟩ := exists_rat_btwn (show max 0 (u - ε) < u from max_lt hu (by linarith))
          exact ⟨p, p', by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) h3).le, h4.le, h1.le, h2,
            lt_of_le_of_lt (le_max_right _ _) h3⟩
        · exact ⟨0, p', le_rfl, by rw [← hu]; norm_num, h1.le, h2, by rw [← hu]; push_cast; linarith⟩
      have F0 := h.nonneg (Real.rpow_nonneg hu α) (Real.rpow_nonneg hv α)
      -- compare the `1/α`-th powers
      suffices k : F (u ^ α) (v ^ α) ^ (1 / α) = u + v by
        rw [← k, ← Real.rpow_mul F0, one_div_mul_cancel α0.ne', Real.rpow_one]
      have back : ∀ {t : ℝ}, 0 ≤ t → (t ^ α) ^ (1 / α) = t := fun {t} ht => by
        rw [← Real.rpow_mul ht, mul_one_div_cancel α0.ne', Real.rpow_one]
      have bound : ∀ ε : ℝ, 0 < ε → |F (u ^ α) (v ^ α) ^ (1 / α) - (u + v)| ≤ 2 * ε := by
        intro ε hε
        obtain ⟨p, p', p0, a1, a2, a3, a4⟩ := near hu hε
        obtain ⟨q, q', q0, b1, b2, b3, b4⟩ := near hv hε
        have p0' : (0 : ℝ) ≤ p := by exact_mod_cast p0
        have q0' : (0 : ℝ) ≤ q := by exact_mod_cast q0
        have pp : (0 : ℝ) ≤ p' := hu.trans a2
        have qq : (0 : ℝ) ≤ q' := hv.trans b2
        have m1 := h.mono (Real.rpow_nonneg p0' α) (Real.rpow_nonneg q0' α) (Real.rpow_le_rpow p0' a1 α0.le)
          (Real.rpow_le_rpow q0' b1 α0.le)
        have m2 := h.mono (Real.rpow_nonneg hu α) (Real.rpow_nonneg hv α) (Real.rpow_le_rpow hu a2 α0.le)
          (Real.rpow_le_rpow hv b2 α0.le)
        rw [rat p q p0 q0] at m1
        rw [rat p' q' (by exact_mod_cast pp) (by exact_mod_cast qq)] at m2
        have i0 : 0 ≤ 1 / α := (one_div_pos.2 α0).le
        have n1 := Real.rpow_le_rpow (Real.rpow_nonneg (add_nonneg p0' q0') α) m1 i0
        have n2 := Real.rpow_le_rpow F0 m2 i0
        rw [back (add_nonneg p0' q0')] at n1
        rw [back (add_nonneg pp qq)] at n2
        rw [abs_le]; constructor <;> linarith
      have : |F (u ^ α) (v ^ α) ^ (1 / α) - (u + v)| ≤ 0 := le_of_forall_pos_le_add fun ε hε => by
        have := bound (ε / 2) (by linarith); linarith
      exact sub_eq_zero.1 (abs_nonpos_iff.1 this)
    refine ⟨1 / α, one_div_pos.2 α0, fun a b ha hb => ?_⟩
    have back : ∀ {t : ℝ}, 0 ≤ t → (t ^ (1 / α)) ^ α = t := fun {t} ht => by
      rw [← Real.rpow_mul ht, one_div_mul_cancel α0.ne', Real.rpow_one]
    have := real (a ^ (1 / α)) (b ^ (1 / α)) (Real.rpow_nonneg ha _) (Real.rpow_nonneg hb _)
    rw [back ha, back hb] at this
    rw [one_div_one_div]; exact this
  · -- the maximum
    right
    intro a b ha hb
    refine le_antisymm ?_ (h.max_le ha hb)
    have m0 : 0 ≤ max a b := ha.trans (le_max_left _ _)
    have := h.mono ha hb (le_max_left a b) (le_max_right a b)
    refine this.trans (le_of_eq ?_)
    have e := h.hom m0 zero_le_one zero_le_one
    have o : F 1 1 = 1 := by
      have : h.ones 2 = F (h.ones 1) 1 := rfl
      rw [← o2, h.ones_one] at this; exact this.symm
    rwa [mul_one, o, mul_one] at e

end IsLaw

/-! ### The chain law with a law of the whole -/

section lattice

variable {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} {p : Point L → L → ℝ}

/-- **With the law `F` of Bohnenblust's lemma in place of the sum, a power of the map is a transition
    probability, or the map is a transition possibility.** -/
theorem IsLaw.dichotomy {F : ℝ → ℝ → ℝ} (h : IsLaw F) (nonneg : ∀ x P, 0 ≤ p x P) (le : ∀ x P, p x P ≤ 1)
    (zero : ∀ x P, p x P = 0 ↔ x.1 ≤ O.perp P) (top : ∀ x, p x ⊤ = 1) (chain : O.Chain p)
    (law : ∀ x P Q, P ≤ O.perp Q → p x (P ⊔ Q) = F (p x P) (p x Q)) :
    (∃ s : ℝ, 0 < s ∧ O.IsTransition fun x P => p x P ^ s) ∨ O.IsPossibility p := by
  have whole : ∀ x P, F (p x P) (p x (O.perp P)) = 1 := fun x P => by
    rw [← law x P (O.perp P) (by rw [O.invol]), Ortho.sup_perp, top]
  rcases h.bohnenblust with ⟨s, s0, hs⟩ | hm
  · left
    have add : ∀ x P, p x P ^ s + p x (O.perp P) ^ s = 1 := fun x P => by
      have e := whole x P
      rw [hs _ _ (nonneg _ _) (nonneg _ _)] at e
      have n : 0 ≤ p x P ^ s + p x (O.perp P) ^ s := add_nonneg (Real.rpow_nonneg (nonneg _ _) _) (Real.rpow_nonneg (nonneg _ _) _)
      have := congrArg (· ^ s) e
      rwa [← Real.rpow_mul n, one_div_mul_cancel s0.ne', Real.rpow_one, Real.one_rpow] at this
    have z : ∀ x P, p x P ^ s = 0 ↔ p x P = 0 := fun x P => by
      rw [Real.rpow_eq_zero_iff_of_nonneg (nonneg _ _)]; exact and_iff_left s0.ne'
    refine ⟨s, s0, fun x P => Real.rpow_nonneg (nonneg _ _) _, fun x P => Real.rpow_le_one (nonneg _ _) (le _ _) s0.le, fun x P => ?_,
      fun x P => (z x P).trans (zero x P), add, fun x P Q hQ hx y hy => ?_⟩
    · have a := add x P
      have b := (z x (O.perp P)).trans (zero x (O.perp P))
      rw [O.invol] at b
      rw [← b]
      constructor <;> intro k <;> linarith
    · show p x Q ^ s = p x P ^ s * p y Q ^ s
      rw [chain x P Q hQ hx y hy, Real.mul_rpow (nonneg _ _) (nonneg _ _)]
  · right
    exact ⟨nonneg, le, zero, fun x P => by rw [← hm _ _ (nonneg _ _) (nonneg _ _), whole], chain⟩

/-- **Under (T1) every such law is a power of the sum**, where some point is neither in `P` nor in `P^⊥`. -/
theorem IsLaw.transition {F : ℝ → ℝ → ℝ} (h : IsLaw F) (T : O.IsT1 p) (chain : O.Chain p)
    (law : ∀ x P Q, P ≤ O.perp Q → p x (P ⊔ Q) = F (p x P) (p x Q)) (between : ∃ (x : Point L) (P : L), ¬ x.1 ≤ P ∧ ¬ x.1 ≤ O.perp P) :
    ∃ s : ℝ, 0 < s ∧ O.IsTransition fun x P => p x P ^ s := by
  rcases h.dichotomy (fun x P => (T.bounds x P).1) (fun x P => (T.bounds x P).2) T.zero_iff (fun x => (T.one_iff x _).2 le_top) chain law with
    k | k
  · exact k
  · exfalso
    obtain ⟨x, P, h1, h2⟩ := between
    rcases max_choice (p x P) (p x (O.perp P)) with e | e
    · have := k.max x P; rw [e] at this; exact h1 ((T.one_iff _ _).1 this)
    · have := k.max x P; rw [e] at this; exact h2 ((T.one_iff _ _).1 this)

/-- **What the chain law gives of these hypotheses**, for any law of the whole: homogeneity where the values
    occur, and `F(a, b) ≥ max(a, b)` there. -/
theorem chain_law_of_whole {F : ℝ → ℝ → ℝ} (nonneg : ∀ x P, 0 ≤ p x P) (le : ∀ x P, p x P ≤ 1) (zero : ∀ x P, p x P = 0 ↔ x.1 ≤ O.perp P)
    (feet : ∀ (x : Point L) (P : L), ¬ x.1 ≤ O.perp P → ∃ y : Point L, y.1 = O.foot x.1 P)
    (chain : O.Chain p) (law : ∀ x P Q, P ≤ O.perp Q → p x (P ⊔ Q) = F (p x P) (p x Q)) :
    (∀ (x : Point L) (P P₁ P₂ : L), P₁ ≤ P → P₂ ≤ P → P₁ ≤ O.perp P₂ → ¬ x.1 ≤ O.perp P → ∀ y : Point L, y.1 = O.foot x.1 P →
      F (p x P * p y P₁) (p x P * p y P₂) = p x P * F (p y P₁) (p y P₂)) ∧
    (∀ x P R, P ≤ R → p x P ≤ p x R) ∧ ∀ x P Q, P ≤ O.perp Q → max (p x P) (p x Q) ≤ F (p x P) (p x Q) := by
  have mono : ∀ x P R, P ≤ R → p x P ≤ p x R := by
    intro x P R hP
    by_cases k : x.1 ≤ O.perp R
    · rw [(zero x R).2 k, (zero x P).2 (k.trans (O.anti hP))]
    · obtain ⟨y, hy⟩ := feet x R k
      rw [chain x R P hP k y hy]
      have := le y P; have := nonneg x R
      nlinarith
  refine ⟨fun x P P₁ P₂ h1 h2 o hx y hy => ?_, mono, fun x P Q o => ?_⟩
  · rw [← chain x P P₁ h1 hx y hy, ← chain x P P₂ h2 hx y hy, ← law x P₁ P₂ o, ← law y P₁ P₂ o]
    exact chain x P _ (sup_le h1 h2) hx y hy
  · rw [← law x P Q o]
    exact max_le (mono x P _ le_sup_left) (mono x Q _ le_sup_right)

end lattice

namespace Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] {H : Herm D V}

/-- in dimension two or more some line is neither in `P` nor in `P^⊥` -/
theorem exists_between (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) : ∃ (x : Point (Submodule Dᵐᵒᵖ V)) (P : Submodule Dᵐᵒᵖ V),
    ¬ x.1 ≤ P ∧ ¬ x.1 ≤ H.ortho.perp P := by
  obtain ⟨u, hu, -⟩ := H.big_of_dim dim 0 0
  obtain ⟨w, hw, uw, -⟩ := H.big_of_dim dim u u
  have h0 : u + w ≠ 0 := fun k => by
    have := H.add_right u u w
    rw [k, H.zero_right, uw, add_zero] at this
    exact H.q_ne hu this.symm
  refine ⟨line D _ h0, (line D u hu).1, fun k => ?_, fun k => ?_⟩
  · -- `w` would be a multiple of `u`
    have h1 := (line_le h0).1 k
    have h2 : w ∈ (line D u hu).1 := by
      have := (line D u hu).1.sub_mem h1 (Submodule.mem_span_singleton_self u)
      rwa [add_sub_cancel_left] at this
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h2
    have := H.smul_right u u a.unop
    rw [MulOpposite.op_unop, uw] at this
    rcases mul_eq_zero.1 this.symm with e | e
    · exact H.q_ne hu e
    · exact hw (by rw [← MulOpposite.op_unop a, e, MulOpposite.op_zero, zero_smul])
  · have h1 := H.mem_perp_span.1 ((line_le h0).1 k)
    rw [H.add_right, uw, add_zero] at h1
    exact H.q_ne hu h1

/-- **`Geometry.spaces_with_a_law`**: a power of the map is the Born weight read
    through an embedding of the scalars in `ℝ`, `ℂ` or `ℍ`. -/
theorem main_law (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ} (T : H.ortho.IsT1 p)
    (chain : H.ortho.Chain p) {F : ℝ → ℝ → ℝ} (h : IsLaw F) (law : ∀ x P Q, P ≤ H.ortho.perp Q → p x (P ⊔ Q) = F (p x P) (p x Q)) :
    ∃ s : ℝ, 0 < s ∧ CharZero D ∧ ((∃ φ : D →+* ℝ, H.Fits (fun x P => p x P ^ s) φ) ∨ (∃ φ : D →+* ℂ, H.Fits (fun x P => p x P ^ s) φ) ∨
      ∃ φ : D →+* Quaternion ℝ, H.Fits (fun x P => p x P ^ s) φ) := by
  obtain ⟨s, s0, t⟩ := h.transition T chain law (exists_between dim)
  exact ⟨s, s0, main dim t⟩

end Herm

end ChainLaw
