import Geometry.Proofs.Grades.VanishingExample

/-!
# The product formula ties a transition possibility to the Born weight

`Geometry.product_formula`: on `ℚ³` with `v₁² + v₂² + 3v₃²`, for lines `x` and `y` that are not orthogonal, the
Born weight `r = p(x, y)` is a positive rational number, the possibility of the gauge `|q|₃` has the value
`|r|₃`, and the product of `p(x, y)`, of this value and of the `|r|_ℓ` for the primes `ℓ ≠ 3` is one.  No other
transition possibility on this space has this property.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

/-- the product of the `ℓ`-adic sizes of a natural number over a set of primes that has all its prime factors -/
theorem prod_padicNorm_nat {n : ℕ} (hn : n ≠ 0) {T : Finset ℕ} (hT : ∀ ℓ ∈ T, ℓ.Prime) (sub : n.primeFactors ⊆ T) : ∏ ℓ ∈ T, padicNorm ℓ (n : ℚ) = (n : ℚ)⁻¹ := by
  have e : ∀ ℓ ∈ T, padicNorm ℓ (n : ℚ) = ((ℓ : ℚ) ^ (n.factorization ℓ))⁻¹ := fun ℓ hℓ => by
    rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hn), padicValRat.of_nat, zpow_neg, zpow_natCast, Nat.factorization_def n (hT ℓ hℓ)]
  rw [Finset.prod_congr rfl e, Finset.prod_inv_distrib]
  congr 1
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod_of_support_subset _ (s := T) (by rw [Nat.support_factorization]; exact sub) _ (fun ℓ _ => pow_zero _)] at h
  exact_mod_cast h

/-- **The product formula** for a positive rational number -/
theorem product_formula {r : ℚ} (hr : 0 < r) : r * ∏ᶠ ℓ ∈ {ℓ : ℕ | ℓ.Prime}, padicNorm ℓ r = 1 := by
  have n0 : r.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_pos.2 hr).ne'
  have d0 := r.den_nz
  have rat : r = (r.num.natAbs : ℚ) / (r.den : ℚ) := by
    have : ((r.num.natAbs : ℕ) : ℚ) = r.num := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_pos.2 hr).le]
    rw [this]; exact (Rat.num_div_den r).symm
  set T := r.num.natAbs.primeFactors ∪ r.den.primeFactors with hT
  have pr : ∀ ℓ ∈ T, ℓ.Prime := fun ℓ h => by
    rcases Finset.mem_union.1 h with h | h <;> exact Nat.prime_of_mem_primeFactors h
  have split : ∀ ℓ : ℕ, ℓ.Prime → padicNorm ℓ r = padicNorm ℓ (r.num.natAbs : ℚ) / padicNorm ℓ (r.den : ℚ) := fun ℓ h => by
    have := Fact.mk h
    conv_lhs => rw [rat]
    exact padicNorm.div _ _
  have one : ∀ {n : ℕ}, n ≠ 0 → ∀ ℓ : ℕ, ℓ.Prime → ℓ ∉ n.primeFactors → padicNorm ℓ (n : ℚ) = 1 := fun {n} hn ℓ h k => by
    have := Fact.mk h
    exact (padicNorm.nat_eq_one_iff (p := ℓ) n).2 fun d => k (Nat.mem_primeFactors.2 ⟨h, d, hn⟩)
  rw [finprod_mem_eq_prod_of_inter_mulSupport_eq _ (t := T) (by
    ext ℓ
    constructor
    · rintro ⟨h, k⟩
      refine ⟨?_, k⟩
      by_contra no
      have no1 : ℓ ∉ r.num.natAbs.primeFactors := fun h => no (Finset.mem_coe.2 (Finset.mem_union_left _ h))
      have no2 : ℓ ∉ r.den.primeFactors := fun h => no (Finset.mem_coe.2 (Finset.mem_union_right _ h))
      exact k (by show padicNorm ℓ r = 1; rw [split ℓ h, one n0 ℓ h no1, one d0 ℓ h no2, div_one])
    · rintro ⟨h, k⟩; exact ⟨pr ℓ h, k⟩)]
  rw [Finset.prod_congr rfl fun ℓ h => split ℓ (pr ℓ h), Finset.prod_div_distrib, prod_padicNorm_nat n0 pr Finset.subset_union_left,
    prod_padicNorm_nat d0 pr Finset.subset_union_right]
  have a0 : (r.num.natAbs : ℚ) ≠ 0 := by exact_mod_cast n0
  have b0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast d0
  have key : ∀ a b : ℚ, a ≠ 0 → b ≠ 0 → a / b * (a⁻¹ / b⁻¹) = 1 := fun a b ha hb => by field_simp
  have := key _ _ a0 b0
  rwa [← rat] at this

/-- the product formula with one prime apart -/
theorem product_formula_apart {r : ℚ} (hr : 0 < r) {q : ℕ} (hq : q.Prime) : r * padicNorm q r * ∏ᶠ ℓ ∈ {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ q}, padicNorm ℓ r = 1 := by
  have h := product_formula hr
  have fin : ({ℓ : ℕ | ℓ.Prime} ∩ Function.mulSupport fun ℓ => padicNorm ℓ r).Finite := by
    by_contra inf
    rw [finprod_mem_eq_one_of_infinite inf, mul_one] at h
    apply inf
    refine Set.Finite.subset Set.finite_empty ?_
    rintro ℓ ⟨h1, h2⟩
    have := Fact.mk h1
    exact absurd (by show padicNorm ℓ r = 1; rw [h]; exact padicNorm.one) h2
  have e : {ℓ : ℕ | ℓ.Prime} = insert q {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ q} := by
    ext ℓ
    constructor
    · intro h; by_cases k : ℓ = q
      · exact Or.inl k
      · exact Or.inr ⟨h, k⟩
    · rintro (rfl | h)
      · exact hq
      · exact h.1
  rw [e, finprod_mem_insert' _ (fun k => k.2 rfl) (fin.subset fun ℓ hℓ => ⟨hℓ.1.1, hℓ.2⟩), ← mul_assoc] at h
  exact h

namespace Herm

/-- the size of the Born weight is a transition possibility: it reads the gauge `|q|₃` -/
theorem lad_born : ∃ p : Point L3 → L3 → ℝ, Q113.Reads (fun v => lad 3 (Q113.q v)) p ∧ Q113.ortho.IsPossibility p ∧ ∀ x P, p x P = ((padicNorm 3 (bornQ x P) : ℚ) : ℝ) := by
  obtain ⟨c, G⟩ := (Nt_gauge_iff (t := 1) one_pos).2 (by norm_num)
  obtain ⟨p, rp, hp⟩ := G.possibility
  have e : (fun v => lad 3 (Q113.q v)) = Nt 1 := funext fun v => by unfold Nt; split_ifs <;> simp
  refine ⟨p, by rw [e]; exact rp, hp, fun x P => ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu⟩ := exists_isProj (H := Q113) P v
  rw [rp v hv P u hu, bornQ_eq hv hu, ← e]
  show ‖((Q113.q u : ℚ) : ℚ_[3])‖ / ‖((Q113.q v : ℚ) : ℚ_[3])‖ = _
  rw [← norm_div, ← Rat.cast_div]
  exact Padic.eq_padicNorm _

/-- **`Geometry.product_formula`.** -/
theorem tied_by_product : ∃ p : Point L3 → L3 → ℝ, Q113.Reads (fun v => lad 3 (Q113.q v)) p ∧ Q113.ortho.IsPossibility p ∧
    (∀ x y : Point L3, ¬ x.1 ≤ Q113.ortho.perp y.1 → 0 < bornQ x y.1 ∧ p x y.1 = ((padicNorm 3 (bornQ x y.1) : ℚ) : ℝ) ∧
      ((bornQ x y.1 : ℚ) : ℝ) * p x y.1 * (((∏ᶠ ℓ ∈ {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ 3}, padicNorm ℓ (bornQ x y.1)) : ℚ) : ℝ) = 1) ∧
    ∀ p', Q113.ortho.IsPossibility p' → (∀ x y : Point L3, ¬ x.1 ≤ Q113.ortho.perp y.1 →
      ((bornQ x y.1 : ℚ) : ℝ) * p' x y.1 * (((∏ᶠ ℓ ∈ {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ 3}, padicNorm ℓ (bornQ x y.1)) : ℚ) : ℝ) = 1) → p' = p := by
  obtain ⟨p, rp, hp, val⟩ := lad_born
  have pos : ∀ x y : Point L3, ¬ x.1 ≤ Q113.ortho.perp y.1 → 0 < bornQ x y.1 := fun x y h => by
    have h0 := bornQ_transition.nonneg x y.1
    have h1 : ((bornQ x y.1 : ℚ) : ℝ) ≠ 0 := fun k => h ((bornQ_transition.zero_iff x y.1).1 k)
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  have form : ∀ x y : Point L3, ¬ x.1 ≤ Q113.ortho.perp y.1 →
      ((bornQ x y.1 : ℚ) : ℝ) * p x y.1 * (((∏ᶠ ℓ ∈ {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ 3}, padicNorm ℓ (bornQ x y.1)) : ℚ) : ℝ) = 1 := fun x y h => by
    rw [val]
    exact_mod_cast product_formula_apart (pos x y h) Nat.prime_three
  refine ⟨p, rp, hp, fun x y h => ⟨pos x y h, val x y.1, form x y h⟩, fun p' hp' h' => ?_⟩
  have F := Vanishing.vanishing.1.feet
  have g : Q113.ortho.IsGrade p := ⟨hp.nonneg, hp.le_one, hp.zero_iff, hp.chain⟩
  have g' : Q113.ortho.IsGrade p' := ⟨hp'.nonneg, hp'.le_one, hp'.zero_iff, hp'.chain⟩
  have pts : ∀ x y : Point L3, p' x y.1 = p x y.1 := fun x y => by
    by_cases h : x.1 ≤ Q113.ortho.perp y.1
    · rw [(hp.zero_iff _ _).2 h, (hp'.zero_iff _ _).2 h]
    · have e := (h' x y h).trans (form x y h).symm
      have n : (((∏ᶠ ℓ ∈ {ℓ : ℕ | ℓ.Prime ∧ ℓ ≠ 3}, padicNorm ℓ (bornQ x y.1)) : ℚ) : ℝ) ≠ 0 := fun k => by
        have := form x y h; rw [k, mul_zero] at this; exact zero_ne_one this
      have b0 : ((bornQ x y.1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast (pos x y h).ne'
      exact mul_left_cancel₀ b0 (mul_right_cancel₀ n e)
  funext x P
  by_cases h : x.1 ≤ Q113.ortho.perp P
  · rw [(hp.zero_iff _ _).2 h, (hp'.zero_iff _ _).2 h]
  · rw [← g.foot F.mod (y := ⟨_, F.atom x P h⟩) h rfl, ← g'.foot F.mod (y := ⟨_, F.atom x P h⟩) h rfl]
    exact pts _ _

end Herm

end ChainLaw
