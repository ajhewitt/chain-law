import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# `ℓ`-adic numbers

What is used here of the `ℓ`-adic numbers: squares near to one, zeros of a form in three
variables with unit coefficients for odd `ℓ`, and the sum of two units for `ℓ = 2`.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

open PadicInt

variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem toZMod_zero_iff (z : ℤ_[ℓ]) : toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, ker_toZMod, IsLocalRing.mem_maximalIdeal]
  exact PadicInt.mem_nonunits

theorem unit_iff (z : ℤ_[ℓ]) : ‖z‖ = 1 ↔ toZMod z ≠ 0 := by
  rw [Ne, toZMod_zero_iff, not_lt]
  exact ⟨fun h => h.ge, fun h => le_antisymm (PadicInt.norm_le_one z) h⟩

theorem two_ne (odd : ℓ ≠ 2) : (2 : ZMod ℓ) ≠ 0 := by
  intro h
  have h1 : ((2 : ℕ) : ZMod ℓ) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h1
  exact odd ((Nat.prime_dvd_prime_iff_eq (Fact.out : ℓ.Prime) Nat.prime_two).1 h1)

/-- **Hensel's lemma for squares**: for odd `ℓ` an `ℓ`-adic integer that is `1` modulo `ℓ` is a square. -/
theorem exists_sqrt (odd : ℓ ≠ 2) (k : ℤ_[ℓ]) (h : toZMod k = 1) : ∃ s : ℤ_[ℓ], s * s = k := by
  let F : Polynomial ℤ_[ℓ] := Polynomial.X ^ 2 - Polynomial.C k
  have e1 : F.aeval (1 : ℤ_[ℓ]) = 1 - k := by simp [F]
  have e2 : F.derivative.aeval (1 : ℤ_[ℓ]) = 2 := by simp [F]; norm_num
  have n2 : ‖(2 : ℤ_[ℓ])‖ = 1 := (unit_iff _).2 (by rw [map_ofNat]; exact two_ne odd)
  have hn : ‖F.aeval (1 : ℤ_[ℓ])‖ < ‖F.derivative.aeval (1 : ℤ_[ℓ])‖ ^ 2 := by
    rw [e1, e2, n2, one_pow, ← toZMod_zero_iff, map_sub, map_one, h, sub_self]
  obtain ⟨z, hz, -⟩ := hensels_lemma hn
  refine ⟨z, ?_⟩
  have : z ^ 2 - k = 0 := by simpa [F] using hz
  rw [← pow_two]; exact sub_eq_zero.1 this

/-- the same for `ℓ`-adic numbers -/
theorem exists_sqrt' (odd : ℓ ≠ 2) (k : ℚ_[ℓ]) (h : ‖1 - k‖ < 1) : ∃ s : ℚ_[ℓ], s * s = k := by
  have n : ‖k‖ ≤ 1 := by
    have e : k = 1 + -(1 - k) := by ring
    rw [e]
    refine (Padic.nonarchimedean _ _).trans (max_le (by rw [norm_one]) ?_)
    rw [norm_neg]; exact h.le
  let k' : ℤ_[ℓ] := ⟨k, n⟩
  obtain ⟨s, hs⟩ := exists_sqrt odd k' (by
    have : toZMod (1 - k') = 0 := by
      rw [toZMod_zero_iff]; exact h
    rw [map_sub, map_one, sub_eq_zero] at this; exact this.symm)
  exact ⟨s, congrArg Subtype.val hs⟩

/-- **For odd `ℓ` a form `u₁x² + u₂y² + u₃z²` with unit coefficients has a zero.** -/
theorem exists_zero_units (odd : ℓ ≠ 2) (u₁ u₂ u₃ : ℤ_[ℓ]) (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1) (h₃ : ‖u₃‖ = 1) :
    ∃ x y z : ℤ_[ℓ], (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ u₁ * (x * x) + u₂ * (y * y) + u₃ * (z * z) = 0 := by
  rw [unit_iff] at h₁ h₂ h₃
  have sur : ∀ a : ZMod ℓ, ∃ a' : ℤ_[ℓ], toZMod a' = a := fun a => by
    refine ⟨(a.val : ℤ_[ℓ]), ?_⟩
    rw [map_natCast, ZMod.natCast_zmod_val]
  -- a zero modulo `ℓ`
  obtain ⟨a, b, hab⟩ : ∃ a b : ZMod ℓ, toZMod u₁ * (a * a) + toZMod u₂ * (b * b) + toZMod u₃ = 0 := by
    let f : Polynomial (ZMod ℓ) := Polynomial.C (toZMod u₁) * Polynomial.X ^ 2
    let g : Polynomial (ZMod ℓ) := Polynomial.C (toZMod u₂) * Polynomial.X ^ 2 + Polynomial.C (toZMod u₃)
    have hf : f.degree = 2 := Polynomial.degree_C_mul_X_pow 2 h₁
    have hg : g.degree = 2 := by
      have h2 : (Polynomial.C (toZMod u₂) * Polynomial.X ^ 2 : Polynomial (ZMod ℓ)).degree = 2 := Polynomial.degree_C_mul_X_pow 2 h₂
      rw [Polynomial.degree_add_eq_left_of_degree_lt, h2]
      rw [h2]; exact Polynomial.degree_C_lt.trans_le (by norm_num)
    have card : Fintype.card (ZMod ℓ) % 2 = 1 := by
      rw [ZMod.card]
      exact ((Fact.out : ℓ.Prime).eq_two_or_odd).resolve_left odd
    obtain ⟨a, b, h⟩ := FiniteField.exists_root_sum_quadratic hf hg card
    refine ⟨a, b, ?_⟩
    simp only [f, g, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_add] at h
    rw [← h]; ring
  -- lift the solution in the variable that is not zero modulo `ℓ`
  have lift : ∀ {v₁ v₂ : ℤ_[ℓ]} {a b : ZMod ℓ}, toZMod v₁ ≠ 0 → a ≠ 0 →
      toZMod v₁ * (a * a) + toZMod v₂ * (b * b) + toZMod u₃ = 0 → ∃ x y : ℤ_[ℓ], v₁ * (x * x) + v₂ * (y * y) + u₃ = 0 := by
    intro v₁ v₂ a b hv ha h
    obtain ⟨a', rfl⟩ := sur a
    obtain ⟨b', rfl⟩ := sur b
    have ua : IsUnit a' := PadicInt.isUnit_iff.2 ((unit_iff _).2 ha)
    have uv : IsUnit v₁ := PadicInt.isUnit_iff.2 ((unit_iff _).2 hv)
    obtain ⟨p, hp⟩ := (uv.mul (ua.mul ua)).exists_right_inv
    obtain ⟨s, hs⟩ := exists_sqrt odd (-(v₂ * (b' * b') + u₃) * p) (by
      have h1 : toZMod v₁ * (toZMod a' * toZMod a') * toZMod p = 1 := by
        rw [← map_mul, ← map_mul, ← map_mul, hp, map_one]
      have h2 : -(toZMod v₂ * (toZMod b' * toZMod b') + toZMod u₃) = toZMod v₁ * (toZMod a' * toZMod a') := by
        linear_combination -h
      rw [map_mul, map_neg, map_add, map_mul, map_mul, h2, h1])
    refine ⟨s * a', b', ?_⟩
    have : v₁ * (s * a' * (s * a')) = (s * s) * (v₁ * (a' * a')) := by ring
    rw [this, hs]
    linear_combination (-(v₂ * (b' * b') + u₃)) * hp
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rintro rfl
      rw [ha, mul_zero, mul_zero, mul_zero, zero_add, zero_add] at hab; exact h₃ hab
    obtain ⟨y, x, h⟩ := lift (v₁ := u₂) (v₂ := u₁) (a := b) (b := a) h₂ hb (by rw [← hab]; ring)
    exact ⟨x, y, 1, Or.inr (Or.inr one_ne_zero), by rw [← h]; ring⟩
  · obtain ⟨x, y, h⟩ := lift (v₁ := u₁) (v₂ := u₂) h₁ ha hab
    exact ⟨x, y, 1, Or.inr (Or.inr one_ne_zero), by rw [← h]; ring⟩

/-- **Three numbers whose valuations have the same parity**, for odd `ℓ` -/
theorem exists_zero_parity (odd : ℓ ≠ 2) {a : Fin 3 → ℚ_[ℓ]} {m : Fin 3 → ℤ} {k : ℤ}
    (h : ∀ i, ‖a i‖ = (ℓ : ℝ) ^ (2 * m i + k)) : ∃ x : Fin 3 → ℚ_[ℓ], x ≠ 0 ∧ ∑ i, a i * (x i * x i) = 0 := by
  have l0 : (ℓ : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have lr : (0 : ℝ) < ℓ := by exact_mod_cast (Fact.out : ℓ.Prime).pos
  have nl : ∀ n : ℤ, ‖(ℓ : ℚ_[ℓ]) ^ n‖ = (ℓ : ℝ) ^ (-n) := fun n => by
    rw [norm_zpow, Padic.norm_p, inv_zpow, zpow_neg]
  -- the unit parts
  have nu : ∀ i, ‖a i * (ℓ : ℚ_[ℓ]) ^ (2 * m i + k)‖ = 1 := fun i => by
    rw [norm_mul, h, nl, ← zpow_add₀ lr.ne', add_neg_cancel, zpow_zero]
  let u : Fin 3 → ℤ_[ℓ] := fun i => ⟨a i * (ℓ : ℚ_[ℓ]) ^ (2 * m i + k), (nu i).le⟩
  obtain ⟨x, y, z, ne, e⟩ := exists_zero_units odd (u 0) (u 1) (u 2) (nu 0) (nu 1) (nu 2)
  have e' := congrArg (Subtype.val : ℤ_[ℓ] → ℚ_[ℓ]) e
  let X : Fin 3 → ℚ_[ℓ] := ![x, y, z]
  have p0 : ∀ n : ℤ, (ℓ : ℚ_[ℓ]) ^ n ≠ 0 := fun n => zpow_ne_zero _ l0
  refine ⟨fun i => X i * (ℓ : ℚ_[ℓ]) ^ m i, fun hx => ?_, ?_⟩
  · have z0 : ∀ i, X i = 0 := fun i => (mul_eq_zero.1 (congrFun hx i)).resolve_right (p0 _)
    rcases ne with h | h | h
    · exact h (Subtype.ext (z0 0))
    · exact h (Subtype.ext (z0 1))
    · exact h (Subtype.ext (z0 2))
  · have key : ∀ i, a i * (X i * (ℓ : ℚ_[ℓ]) ^ m i * (X i * (ℓ : ℚ_[ℓ]) ^ m i)) =
        (ℓ : ℚ_[ℓ]) ^ (-k) * (a i * (ℓ : ℚ_[ℓ]) ^ (2 * m i + k) * (X i * X i)) := fun i => by
      have : (ℓ : ℚ_[ℓ]) ^ (2 * m i + k) = (ℓ : ℚ_[ℓ]) ^ m i * (ℓ : ℚ_[ℓ]) ^ m i * (ℓ : ℚ_[ℓ]) ^ k := by
        rw [two_mul, zpow_add₀ l0, zpow_add₀ l0]
      rw [this, zpow_neg]
      have := p0 k
      field_simp
    rw [Fin.sum_univ_three, key, key, key, ← mul_add, ← mul_add]
    have e2 : a 0 * (ℓ : ℚ_[ℓ]) ^ (2 * m 0 + k) * (X 0 * X 0) + a 1 * (ℓ : ℚ_[ℓ]) ^ (2 * m 1 + k) * (X 1 * X 1) +
        a 2 * (ℓ : ℚ_[ℓ]) ^ (2 * m 2 + k) * (X 2 * X 2) = 0 := e'
    rw [e2, mul_zero]

/-- the sum of two `2`-adic units is not a unit. -/
theorem two_units (k : ℚ_[2]) (h : ‖k‖ = 1) : ‖1 + k‖ < 1 := by
  let k' : ℤ_[2] := ⟨k, h.le⟩
  have h1 : toZMod k' ≠ 0 := (unit_iff _).1 h
  have h2 : ∀ z : ZMod 2, z ≠ 0 → 1 + z = 0 := by decide
  have : toZMod (1 + k') = 0 := by rw [map_add, map_one]; exact h2 _ h1
  exact (toZMod_zero_iff _).1 this

/-- the norm of a nonzero number is a power of `ℓ` -/
theorem exists_norm {a : ℚ_[ℓ]} (h : a ≠ 0) : ∃ n : ℤ, ‖a‖ = (ℓ : ℝ) ^ n :=
  ⟨-a.valuation, Padic.norm_eq_zpow_neg_valuation h⟩

end ChainLaw
