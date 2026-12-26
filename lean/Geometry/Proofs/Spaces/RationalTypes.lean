import Geometry.Proofs.Spaces.Rational
import Shared.Space.Many

/-!
# The transition possibilities of rational spaces

`Geometry.rational_primes` and `Geometry.rational_dimension_five`.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

namespace Herm

variable {V : Type*} [AddCommGroup V] [Module ℚᵐᵒᵖ V] {H : Herm ℚ V} {N : V → ℝ} {c : ℚ → ℝ}
  [FiniteDimensional ℚᵐᵒᵖ V] {p : Point (Submodule ℚᵐᵒᵖ V) → Submodule ℚᵐᵒᵖ V → ℝ}

/-- **`Geometry.rational_dimension_five`**: in dimension at least five the support is the only transition
    possibility. -/
theorem rational_five (dim : 5 ≤ Module.finrank ℚᵐᵒᵖ V) (hp : H.ortho.IsPossibility p) : H.ortho.IsSupport p := by
  obtain ⟨N, c, G, h⟩ := exists_gauge (by omega) hp
  obtain ⟨e₁, e₂, e₃, h₁, h₂, h₃, o₁₂, o₁₃, o₂₃⟩ := exists_three (H := H) (by omega)
  by_cases tr : IsTrivialScale c
  · exact (G.support (by omega) tr h).2
  exfalso
  obtain ⟨ℓ, hℓ, σ, s0, hc⟩ := scale_padic G h₁ h₂ h₃ o₁₂ o₁₃ o₂₃ tr
  have odd := scale_odd G h₁ h₂ h₃ o₁₂ o₁₃ o₂₃ s0 hc
  obtain ⟨b, B⟩ := exists_basis (H := H)
  -- five vectors of an orthogonal basis
  let i : Fin 5 → Fin (Module.finrank ℚᵐᵒᵖ V) := Fin.castLE dim
  choose n hn using fun k => lad_expo ℓ (H.q_ne (B.ne (i k)))
  obtain ⟨j, inj, m, k, hj⟩ := exists_same_parity n
  obtain ⟨x, x0, hx⟩ := parity_zero B odd (j := i ∘ j) ((Fin.castLE_injective dim).comp inj) (m := m) (k := k)
    fun r => by show lad ℓ (H.q (b (i (j r)))) = _; rw [hn, hj]
  exact x0 (no_zero B G s0 hc x hx)

section three

variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : ℝ}

/-- the values of `|·|_ℓ^σ` are the powers of `ℓ^σ` -/
theorem lad_power (s0 : 0 < σ) : PowerScale (fun a => lad ℓ a ^ σ) ((ℓ : ℝ) ^ σ) where
  gt := Real.one_lt_rpow (prime_gt ℓ) s0
  pow a ha := by
    obtain ⟨n, hn⟩ := lad_expo ℓ ha
    refine ⟨n, ?_⟩
    have l0 : (0 : ℝ) ≤ ℓ := by positivity
    show lad ℓ a ^ σ = _
    rw [hn, ← Real.rpow_intCast, ← Real.rpow_mul l0, mul_comm, Real.rpow_mul l0, Real.rpow_intCast]
  all k := by
    have l1 : (0 : ℝ) < ℓ := one_pos.trans (prime_gt ℓ)
    have lq : (ℓ : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
    refine ⟨(ℓ : ℚ) ^ (-k), zpow_ne_zero _ lq, ?_⟩
    have e : lad ℓ ((ℓ : ℚ) ^ (-k)) = (ℓ : ℝ) ^ k := by
      unfold lad
      rw [Rat.cast_zpow, norm_zpow, Rat.cast_natCast, Padic.norm_p, inv_zpow', neg_neg]
    show lad ℓ _ ^ σ = _
    rw [e, ← Real.rpow_intCast, ← Real.rpow_mul l1.le, mul_comm, Real.rpow_mul l1.le, Real.rpow_intCast]

omit [FiniteDimensional ℚᵐᵒᵖ V] in
/-- a vector is even for `|·|_ℓ^σ` if the valuation of `q(v)` is even -/
theorem even_lad (s0 : 0 < σ) {v : V} (hv : v ≠ 0) {n : ℤ} (hn : lad ℓ (H.q v) = (ℓ : ℝ) ^ n) :
    H.Even (fun a => lad ℓ a ^ σ) ((ℓ : ℝ) ^ σ) v ↔ n % 2 = 0 := by
  refine even_iff (lad_power s0) ?_
  show lad ℓ (H.q v) ^ σ = _
  have l0 : (0 : ℝ) ≤ ℓ := by positivity
  rw [hn, ← Real.rpow_intCast, ← Real.rpow_mul l0, mul_comm, Real.rpow_mul l0, Real.rpow_intCast]

/-- **`Geometry.rational_primes`**: in dimension at least three, for an odd prime `ℓ` at which the form has no zero,
    both parities occur, and the gauges with scale `|·|_ℓ^σ` are the positive multiples of the maps `N_t`. -/
theorem rational_types (dim : 3 ≤ Module.finrank ℚᵐᵒᵖ V) (odd : ℓ ≠ 2) (s0 : 0 < σ) {ι : Type*} [Fintype ι] {b : ι → V}
    (B : H.OrthoBasis b) (nz : ∀ x : ι → ℚ_[ℓ], ∑ i, ((H.q (b i) : ℚ) : ℚ_[ℓ]) * (x i * x i) = 0 → x = 0) :
    (∃ v, v ≠ 0 ∧ ∃ n : ℤ, lad ℓ (H.q v) = (ℓ : ℝ) ^ (2 * n)) ∧ (∃ v, v ≠ 0 ∧ ∃ n : ℤ, lad ℓ (H.q v) = (ℓ : ℝ) ^ (2 * n + 1)) ∧
      ∀ N : V → ℝ, H.IsGauge N (fun a => lad ℓ a ^ σ) ↔ ∃ a t, 0 < a ∧ (√((ℓ : ℝ) ^ σ))⁻¹ ≤ t ∧ t ≤ √((ℓ : ℝ) ^ σ) ∧
        ∀ v, N v = a * H.typeGauge (fun a => lad ℓ a ^ σ) ((ℓ : ℝ) ^ σ) t v := by
  classical
  obtain ⟨e₁, e₂, e₃, h₁, h₂, h₃, o₁₂, o₁₃, o₂₃⟩ := exists_three (H := H) dim
  -- the form gauge
  have G₀ : H.IsGauge (fun v => lad ℓ (H.q v) ^ (σ / 2)) fun a => lad ℓ a ^ σ := by
    have := padic_gauge B odd nz (τ := σ / 2) (by linarith)
    rwa [show 2 * (σ / 2) = σ by ring] at this
  -- both parities occur in every orthogonal basis
  have par : ∀ (P : ℤ → Prop) [DecidablePred P], (∀ v, v ≠ 0 → ∀ n : ℤ, lad ℓ (H.q v) = (ℓ : ℝ) ^ n → P n) →
      (∃ k : ℤ, ∀ n, P n → ∃ m, n = 2 * m + k) → False := by
    intro P _ hP ⟨k, hk⟩
    -- three vectors of the basis
    have card : 3 ≤ Fintype.card ι := by
      have li : LinearIndependent ℚᵐᵒᵖ b := H.independent B.ne B.perp
      have sp : Submodule.span ℚᵐᵒᵖ (Set.range b) = ⊤ := by
        rw [eq_top_iff]; intro v _
        rw [← B.sum v]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have := finrank_range_le_card (R := ℚᵐᵒᵖ) (b := b)
      unfold Set.finrank at this
      rw [sp, finrank_top] at this
      omega
    let i : Fin 3 → ι := fun k => (Fintype.equivFin ι).symm (Fin.castLE card k)
    have inj : Function.Injective i := (Fintype.equivFin ι).symm.injective.comp (Fin.castLE_injective card)
    choose n hn using fun r => lad_expo ℓ (H.q_ne (B.ne (i r)))
    choose m hm using fun r => hk _ (hP _ (B.ne (i r)) _ (hn r))
    obtain ⟨x, x0, hx⟩ := parity_zero B odd inj (m := m) (k := k) fun r => by rw [hn, ← hm]
    exact x0 (nz x hx)
  refine ⟨?_, ?_, fun N => ⟨fun G => ?_, ?_⟩⟩
  · by_contra h
    push Not at h
    refine par (fun n => n % 2 = 1) (fun v hv n hn => ?_) ⟨1, fun n hn => ⟨n / 2, by omega⟩⟩
    by_contra k
    exact h v hv (n / 2) (by rw [hn]; congr 1; omega)
  · by_contra h
    push Not at h
    refine par (fun n => n % 2 = 0) (fun v hv n hn => ?_) ⟨0, fun n hn => ⟨n / 2, by omega⟩⟩
    by_contra k
    exact h v hv (n / 2) (by rw [hn]; congr 1; omega)
  · obtain ⟨a, t, a0, t1, t2, ev, od⟩ := power_types G h₁ h₂ o₁₂ (lad_power (ℓ := ℓ) s0)
    refine ⟨a, t, a0, t1, t2, fun v => ?_⟩
    unfold typeGauge
    by_cases e : H.Even (fun a => lad ℓ a ^ σ) ((ℓ : ℝ) ^ σ) v
    · rw [if_pos e]; exact ev v e
    · rw [if_neg e, od v e]; ring
  · rintro ⟨a, t, a0, t1, t2, h⟩
    have T := typeGauge_gauge G₀ h₁ h₂ o₁₂ (lad_power (ℓ := ℓ) s0) t1 t2
    refine ⟨⟨fun v => by rw [h]; exact mul_nonneg a0.le (T.nonneg v), fun v => ?_, T.scale_nonneg, fun v l => ?_⟩, fun u w uw => ?_⟩
    · rw [h, mul_eq_zero, T.zero_iff]; exact ⟨fun k => k.resolve_left a0.ne', Or.inr⟩
    · rw [h, h, T.scale]; ring
    · rw [h, h, h, T.max _ _ uw, mul_max_of_nonneg _ _ a0.le]

end three

end Herm

end ChainLaw
