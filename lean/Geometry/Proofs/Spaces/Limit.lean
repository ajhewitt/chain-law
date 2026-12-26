import Mathlib.Algebra.AlgebraicCard
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Algebra.Polynomial
import Geometry.Proofs.Spaces.Diag
import Geometry.Proofs.Spaces.Possibilities
import Geometry.Proofs.Spaces.Ratio

/-!
# A transition possibility as a limit of transition probabilities

`Geometry.orders_of_magnitude`: over `ℚ(t)`, with a form whose coefficients have positive lowest terms, the
possibility of the `t`-adic absolute value is a limit of transition probabilities.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions LaurentSeries Polynomial RatFunc
open Filter Topology

namespace ChainLaw

/-- **The field `ℚ(t)`**, with the identity as involution -/
def Qt : Type := RatFunc ℚ

namespace Qt

instance : Field Qt := inferInstanceAs (Field (RatFunc ℚ))
instance : StarRing Qt := starRingOfComm
instance : TrivialStar Qt := ⟨fun _ => rfl⟩

/-- a polynomial as a rational function -/
def of : ℚ[X] →+* Qt := algebraMap ℚ[X] (RatFunc ℚ)

/-- the Laurent series at `0` -/
def lau : Qt →+* ℚ⸨X⸩ := algebraMap (RatFunc ℚ) ℚ⸨X⸩

theorem lau_ne {r : Qt} (h : r ≠ 0) : lau r ≠ 0 := (map_ne_zero lau).2 h

/-- **the `t`-adic valuation `ν`** -/
def nu (r : Qt) : ℤ := (lau r).order
/-- the coefficient of the lowest term -/
def lc (r : Qt) : ℚ := (lau r).leadingCoeff

theorem nu_mul {a b : Qt} (ha : a ≠ 0) (hb : b ≠ 0) : nu (a * b) = nu a + nu b := by
  unfold nu; rw [map_mul]; exact HahnSeries.order_mul (lau_ne ha) (lau_ne hb)
theorem lc_mul (a b : Qt) : lc (a * b) = lc a * lc b := by unfold lc; rw [map_mul, HahnSeries.leadingCoeff_mul]
theorem nu_one : nu 1 = 0 := by unfold nu; rw [map_one, HahnSeries.order_one]
theorem lc_one : lc 1 = 1 := by unfold lc; rw [map_one, HahnSeries.leadingCoeff_one]
theorem lc_ne {a : Qt} (ha : a ≠ 0) : lc a ≠ 0 := HahnSeries.leadingCoeff_ne_zero.2 (lau_ne ha)
theorem ne_of_lc {a : Qt} (h : 0 < lc a) : a ≠ 0 := by
  rintro rfl; unfold lc at h; rw [map_zero, HahnSeries.leadingCoeff_zero] at h; exact lt_irrefl _ h
theorem nu_inv {a : Qt} (ha : a ≠ 0) : nu a⁻¹ = -nu a := by
  have := nu_mul ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha, nu_one] at this; omega
theorem lc_inv {a : Qt} (ha : a ≠ 0) : lc a⁻¹ = (lc a)⁻¹ := by
  have := lc_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, lc_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm

/-- **Positive lowest terms do not cancel.** -/
theorem lowest {a b : Qt} (ha : 0 < lc a) (hb : 0 < lc b) : 0 < lc (a + b) ∧ nu (a + b) = min (nu a) (nu b) := by
  have key : ∀ {x y : ℚ⸨X⸩}, 0 < x.leadingCoeff → 0 < y.leadingCoeff → x.order ≤ y.order →
      0 < (x + y).leadingCoeff ∧ (x + y).order = x.order := by
    intro x y hx hy h
    rw [HahnSeries.leadingCoeff_eq] at hx hy
    have c : 0 < (x + y).coeff x.order := by
      rw [HahnSeries.coeff_add]
      rcases h.lt_or_eq with k | k
      · rw [HahnSeries.coeff_eq_zero_of_lt_order k, add_zero]; exact hx
      · rw [k] at hx ⊢; exact add_pos hx hy
    have low : (x + y).order ≤ x.order := HahnSeries.order_le_of_coeff_ne_zero c.ne'
    have n0 : x + y ≠ 0 := fun k => by rw [k, HahnSeries.coeff_zero] at c; exact lt_irrefl _ c
    have up : x.order ≤ (x + y).order := by
      by_contra k
      push Not at k
      refine HahnSeries.coeff_order_eq_zero.not.2 n0 ?_
      rw [HahnSeries.coeff_add, HahnSeries.coeff_eq_zero_of_lt_order k, HahnSeries.coeff_eq_zero_of_lt_order (k.trans_le h), add_zero]
    have e := le_antisymm low up
    refine ⟨?_, e⟩
    rw [HahnSeries.leadingCoeff_eq, e]; exact c
  unfold lc nu at *
  rw [map_add]
  rcases le_total (lau a).order (lau b).order with h | h
  · rw [min_eq_left h]; exact key ha hb h
  · rw [min_eq_right h, add_comm]; exact key hb ha h

/-! ### The normal form -/

theorem of_ne {p : ℚ[X]} (h : p ≠ 0) : of p ≠ 0 := fun k => h (RatFunc.algebraMap_injective ℚ (k.trans (map_zero _).symm))

/-- a polynomial with a constant term -/
theorem of_unit {p : ℚ[X]} (h : p.eval 0 ≠ 0) : nu (of p) = 0 ∧ lc (of p) = p.eval 0 := by
  have e : lau (of p) = ((p : PowerSeries ℚ) : ℚ⸨X⸩) := (RatFunc.coe_coe p).symm
  have c0 : (lau (of p)).coeff 0 = p.eval 0 := by
    rw [e, PowerSeries.coeff_coe, if_neg (lt_irrefl _), Int.natAbs_zero, Polynomial.coeff_coe, Polynomial.coeff_zero_eq_eval_zero]
  have neg : ∀ i : ℤ, i < 0 → (lau (of p)).coeff i = 0 := fun i hi => by rw [e, PowerSeries.coeff_coe, if_pos hi]
  have p0 : lau (of p) ≠ 0 := fun k => h (by rw [← c0, k, HahnSeries.coeff_zero])
  have o : (lau (of p)).order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by rw [c0]; exact h)) ?_
    by_contra k
    push Not at k
    exact HahnSeries.coeff_order_eq_zero.not.2 p0 (neg _ k)
  refine ⟨o, ?_⟩
  show (lau (of p)).leadingCoeff = _
  rw [HahnSeries.leadingCoeff_eq, o, c0]

/-- `t` -/
def T : Qt := of Polynomial.X

theorem T_ne : T ≠ 0 := of_ne Polynomial.X_ne_zero

theorem T_val : nu T = 1 ∧ lc T = 1 := by
  have e : lau T = HahnSeries.single 1 1 := RatFunc.coe_X
  constructor
  · unfold nu; rw [e, HahnSeries.order_single one_ne_zero]
  · unfold lc; rw [e, HahnSeries.leadingCoeff_of_single]

theorem T_zpow (k : ℤ) : nu (T ^ k) = k ∧ lc (T ^ k) = 1 := by
  have nat : ∀ n : ℕ, nu (T ^ n) = n ∧ lc (T ^ n) = 1 := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact ⟨nu_one, lc_one⟩
    | succ n ih => rw [pow_succ, nu_mul (pow_ne_zero n T_ne) T_ne, lc_mul, ih.1, ih.2, T_val.1, T_val.2]; push_cast; exact ⟨rfl, mul_one 1⟩
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [zpow_natCast]; exact nat n
  · rw [zpow_neg, zpow_natCast, nu_inv (pow_ne_zero n T_ne), lc_inv (pow_ne_zero n T_ne), (nat n).1, (nat n).2]; exact ⟨rfl, inv_one⟩

/-- **the normal form** `r = tᵏ p/q`, where `p` and `q` have constant terms -/
theorem normal {r : Qt} (hr : r ≠ 0) : ∃ p q : ℚ[X], p.eval 0 ≠ 0 ∧ q.eval 0 ≠ 0 ∧ r = T ^ (nu r) * (of p / of q) ∧
    lc r = p.eval 0 / q.eval 0 := by
  have poly : ∀ p : ℚ[X], p ≠ 0 → ∃ (n : ℕ) (p' : ℚ[X]), p'.eval 0 ≠ 0 ∧ of p = T ^ n * of p' := by
    intro p hp
    obtain ⟨p', e, nd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp 0
    rw [Polynomial.C_0, sub_zero] at e nd
    refine ⟨p.rootMultiplicity 0, p', fun k => nd ?_, ?_⟩
    · rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact k
    · have := congrArg of e
      rw [map_mul, map_pow] at this; exact this
  obtain ⟨a, b, hb, e⟩ : ∃ a b : ℚ[X], b ≠ 0 ∧ r = of a / of b := by
    refine ⟨RatFunc.num r, RatFunc.denom r, RatFunc.denom_ne_zero r, (RatFunc.num_div_denom r).symm⟩
  have ha : a ≠ 0 := by rintro rfl; rw [map_zero, zero_div] at e; exact hr e
  obtain ⟨m, p, hp, ep⟩ := poly a ha
  obtain ⟨n, q, hq, eq⟩ := poly b hb
  have p0 : of p ≠ 0 := of_ne fun k => hp (by rw [k, Polynomial.eval_zero])
  have q0 : of q ≠ 0 := of_ne fun k => hq (by rw [k, Polynomial.eval_zero])
  have f : r = T ^ ((m : ℤ) - n) * (of p / of q) := by
    have t := T_ne
    rw [e, ep, eq, zpow_sub₀ t, zpow_natCast, zpow_natCast]; field_simp
  have v : nu r = (m : ℤ) - n := by
    rw [f, nu_mul (zpow_ne_zero _ T_ne) (div_ne_zero p0 q0), (T_zpow _).1, div_eq_mul_inv, nu_mul p0 (inv_ne_zero q0), nu_inv q0,
      (of_unit hp).1, (of_unit hq).1]; ring
  refine ⟨p, q, hp, hq, by rw [v]; exact f, ?_⟩
  rw [f, lc_mul, (T_zpow _).2, one_mul, div_eq_mul_inv, lc_mul, lc_inv q0, (of_unit hp).2, (of_unit hq).2, div_eq_mul_inv]

/-! ### The values at a transcendental number -/

/-- **the value `r(s)`** of a rational function -/
def ev (s : ℝ) (r : Qt) : ℝ := RatFunc.eval (algebraMap ℚ ℝ) s r

theorem denom_ne {s : ℝ} (hs : Transcendental ℚ s) (r : Qt) : Polynomial.eval₂ (algebraMap ℚ ℝ) s (RatFunc.denom r) ≠ 0 :=
  fun h => hs ⟨RatFunc.denom r, RatFunc.denom_ne_zero r, h⟩

/-- **the homomorphism `φ_s`** with `φ_s(t) = s`, for a transcendental number `s` -/
def hom {s : ℝ} (hs : Transcendental ℚ s) : Qt →+* ℝ where
  toFun := ev s
  map_one' := RatFunc.eval_one _ _
  map_mul' a b := RatFunc.eval_mul _ _ (denom_ne hs a) (denom_ne hs b)
  map_zero' := RatFunc.eval_zero _ _
  map_add' a b := RatFunc.eval_add _ _ (denom_ne hs a) (denom_ne hs b)

theorem hom_of {s : ℝ} (hs : Transcendental ℚ s) (p : ℚ[X]) : hom hs (of p) = Polynomial.aeval s p := by
  show RatFunc.eval (algebraMap ℚ ℝ) s (algebraMap ℚ[X] (RatFunc ℚ) p) = _
  rw [RatFunc.eval_algebraMap]; rfl

theorem hom_T {s : ℝ} (hs : Transcendental ℚ s) : hom hs T = s := by
  unfold T; rw [hom_of, Polynomial.aeval_X]

open Classical in
/-- **the size `e^(-σ ν(r))`** -/
def size (σ : ℝ) (r : Qt) : ℝ := if r = 0 then 0 else Real.exp (-(σ * nu r))

/-- the positive transcendental numbers -/
def Pos : Set ℝ := {s | 0 < s ∧ Transcendental ℚ s}

/-- there are positive transcendental numbers near to zero -/
theorem pos_neBot : (𝓝[Pos] (0 : ℝ)).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
  intro ε hε
  have d : Dense {x : ℝ | IsAlgebraic ℚ x}ᶜ := (Algebraic.countable ℚ ℝ).dense_compl ℝ
  obtain ⟨s, h1, h2⟩ := d.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.2 hε)
  exact ⟨s, ⟨h2.1, h1⟩, by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos h2.1]; exact h2.2⟩

/-- **The limit**: if the lowest coefficient of `r` is positive, then `r(s)^(σ/ln(1/s))` tends to `e^(-σ ν(r))`
    as `s` tends to zero through the positive transcendental numbers. -/
theorem limit {r : Qt} (hr : 0 < lc r) (σ : ℝ) :
    Tendsto (fun s => ev s r ^ (σ / Real.log (1 / s))) (𝓝[Pos] 0) (𝓝 (size σ r)) := by
  have r0 := ne_of_lc hr
  obtain ⟨p, q, hp, hq, e, l⟩ := normal r0
  -- the value of `p/q` tends to the lowest coefficient
  let g : ℝ → ℝ := fun s => Polynomial.aeval s p / Polynomial.aeval s q
  have v0 : ∀ p : ℚ[X], Polynomial.aeval (0 : ℝ) p = ((p.eval 0 : ℚ) : ℝ) := fun p => by
    have := Polynomial.aeval_algebraMap_apply ℝ (0 : ℚ) p
    rw [map_zero] at this
    rw [this]; rfl
  have g0 : g 0 = ((lc r : ℚ) : ℝ) := by
    show _ / _ = _; rw [v0, v0, l]; push_cast; rfl
  have cont : ContinuousAt g 0 := by
    refine ContinuousAt.div (Polynomial.continuous_aeval p).continuousAt (Polynomial.continuous_aeval q).continuousAt ?_
    rw [v0]; exact_mod_cast hq
  have gpos : 0 < g 0 := by rw [g0]; exact_mod_cast hr
  have lim : Tendsto g (𝓝[Pos] 0) (𝓝 (g 0)) := cont.tendsto.mono_left nhdsWithin_le_nhds
  have ev1 : ∀ᶠ s in 𝓝[Pos] (0 : ℝ), 0 < g s := lim.eventually (lt_mem_nhds gpos)
  have mem : ∀ᶠ s in 𝓝[Pos] (0 : ℝ), s ∈ Pos := self_mem_nhdsWithin
  have small : ∀ᶠ s in 𝓝[Pos] (0 : ℝ), s < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  -- `ln(1/s)` tends to infinity
  have inf : Tendsto (fun s : ℝ => Real.log (1 / s)) (𝓝[Pos] 0) atTop := by
    have h1 : Tendsto Real.log (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
    have h2 : (𝓝[Pos] (0 : ℝ)) ≤ 𝓝[>] 0 := nhdsWithin_mono _ fun s hs => hs.1
    have h3 := (tendsto_neg_atBot_atTop.comp h1).mono_left h2
    refine h3.congr fun s => ?_
    show -Real.log s = _; rw [one_div, Real.log_inv]
  have lg : Tendsto (fun s => Real.log (g s)) (𝓝[Pos] 0) (𝓝 (Real.log (g 0))) := lim.log gpos.ne'
  have rest : Tendsto (fun s => σ * (Real.log (g s) / Real.log (1 / s))) (𝓝[Pos] 0) (𝓝 0) := by
    have := (lg.div_atTop inf).const_mul σ
    rwa [mul_zero] at this
  have main : Tendsto (fun s => Real.exp (-(σ * nu r) + σ * (Real.log (g s) / Real.log (1 / s)))) (𝓝[Pos] 0) (𝓝 (size σ r)) := by
    have := (Real.continuous_exp.tendsto _).comp (rest.const_add (-(σ * nu r)))
    rw [add_zero] at this
    unfold size; rw [if_neg r0]; exact this
  refine main.congr' ?_
  filter_upwards [ev1, mem, small] with s g1 hs s1
  have s0 : 0 < s := hs.1
  have L : 0 < Real.log (1 / s) := Real.log_pos (by rw [lt_div_iff₀ s0]; linarith)
  have val : ev s r = s ^ (nu r) * g s := by
    show hom hs.2 r = _
    conv_lhs => rw [e]
    rw [map_mul, map_zpow₀, hom_T, map_div₀, hom_of, hom_of]
  have pos : 0 < ev s r := by rw [val]; exact mul_pos (zpow_pos s0 _) g1
  rw [Real.rpow_def_of_pos pos, val, Real.log_mul (zpow_pos s0 _).ne' g1.ne', Real.log_zpow]
  congr 1
  have : Real.log s = -Real.log (1 / s) := by rw [one_div, Real.log_inv, neg_neg]
  rw [this]; field_simp

/-! ### The size -/

theorem size_zero (σ : ℝ) : size σ 0 = 0 := by unfold size; rw [if_pos rfl]
theorem size_ne {σ : ℝ} {r : Qt} (h : r ≠ 0) : size σ r = Real.exp (-(σ * nu r)) := by unfold size; rw [if_neg h]
theorem size_pos {σ : ℝ} {r : Qt} (h : r ≠ 0) : 0 < size σ r := by rw [size_ne h]; exact Real.exp_pos _
theorem size_nonneg (σ : ℝ) (r : Qt) : 0 ≤ size σ r := by
  by_cases h : r = 0
  · rw [h, size_zero]
  · exact (size_pos h).le
theorem size_zero_iff {σ : ℝ} {r : Qt} : size σ r = 0 ↔ r = 0 :=
  ⟨fun h => by by_contra k; exact (size_pos k).ne' h, fun h => by rw [h, size_zero]⟩
theorem size_mul (σ : ℝ) (a b : Qt) : size σ (a * b) = size σ a * size σ b := by
  by_cases ha : a = 0
  · rw [ha, zero_mul, size_zero, zero_mul]
  by_cases hb : b = 0
  · rw [hb, mul_zero, size_zero, mul_zero]
  rw [size_ne ha, size_ne hb, size_ne (mul_ne_zero ha hb), nu_mul ha hb, ← Real.exp_add]; push_cast; congr 1; ring
/-- sums with positive lowest terms obey the maximum -/
theorem size_add {σ : ℝ} (σ0 : 0 < σ) {a b : Qt} (ha : 0 < lc a) (hb : 0 < lc b) : size σ (a + b) = max (size σ a) (size σ b) := by
  obtain ⟨h1, h2⟩ := lowest ha hb
  rw [size_ne (ne_of_lc h1), size_ne (ne_of_lc ha), size_ne (ne_of_lc hb), h2]
  rcases le_total (nu a) (nu b) with h | h
  · rw [min_eq_left h, max_eq_left]
    have : (nu a : ℝ) ≤ nu b := by exact_mod_cast h
    exact Real.exp_le_exp.2 (by nlinarith)
  · rw [min_eq_right h, max_eq_right]
    have : (nu b : ℝ) ≤ nu a := by exact_mod_cast h
    exact Real.exp_le_exp.2 (by nlinarith)

end Qt

/-! ### The form -/

namespace Herm

open Qt

variable {n : ℕ} {a : Fin n → ℚ[X]}

/-- a sum of squares with coefficients whose lowest terms are positive has a positive lowest term -/
theorem lc_form (ha : ∀ i, 0 < lc (of (a i))) {v : Fin n → Qt} (hv : v ≠ 0) : 0 < lc (∑ i, of (a i) * (v i * v i)) := by
  have key : ∀ s : Finset (Fin n), (∀ i ∈ s, v i = 0) ∧ ∑ i ∈ s, of (a i) * (v i * v i) = 0 ∨
      0 < lc (∑ i ∈ s, of (a i) * (v i * v i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact Or.inl ⟨fun i hi => absurd hi (Finset.notMem_empty i), Finset.sum_empty⟩
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      by_cases k : v i = 0
      · rw [k, mul_zero, mul_zero, zero_add]
        rcases ih with ⟨h1, h2⟩ | h
        · exact Or.inl ⟨fun j hj => by rcases Finset.mem_insert.1 hj with rfl | h; exacts [k, h1 j h], h2⟩
        · exact Or.inr h
      · right
        have t : 0 < lc (of (a i) * (v i * v i)) := by
          rw [lc_mul, lc_mul]; exact mul_pos (ha i) (mul_self_pos.2 (lc_ne k))
        rcases ih with ⟨-, h2⟩ | h
        · rw [h2, add_zero]; exact t
        · exact (lowest t h).1
  rcases key Finset.univ with ⟨h, -⟩ | h
  · exact absurd (funext fun i => h i (Finset.mem_univ i)) hv
  · exact h

/-- **the form `∑ aᵢ vᵢ²`** over `ℚ(t)` -/
def functionForm (a : Fin n → ℚ[X]) (ha : ∀ i, 0 < lc (of (a i))) : Herm Qt (Fin n → Qt) :=
  diag (fun i => of (a i)) fun v h => by
    by_contra k
    exact ne_of_lc (lc_form ha k) h

variable (ha : ∀ i, 0 < lc (of (a i)))

theorem functionForm_q (v : Fin n → Qt) : (functionForm a ha).q v = ∑ i, of (a i) * (v i * v i) := rfl

/-- **`e^(-σν) ∘ q` is a gauge.** -/
theorem functionForm_gauge {σ : ℝ} (σ0 : 0 < σ) :
    (functionForm a ha).IsGauge (fun v => size σ ((functionForm a ha).q v)) fun l => size σ l ^ 2 where
  nonneg v := size_nonneg _ _
  zero_iff v := size_zero_iff.trans ⟨(functionForm a ha).aniso v, fun h => by rw [h]; exact (functionForm a ha).zero_right 0⟩
  scale_nonneg l := sq_nonneg _
  scale v l := by rw [(functionForm a ha).q_smul, star_trivial, size_mul, size_mul]; ring
  max u w uw := by
    by_cases hu : u = 0
    · rw [hu, zero_add, show (functionForm a ha).q 0 = 0 from (functionForm a ha).zero_right 0, size_zero, max_eq_right (size_nonneg _ _)]
    by_cases hw : w = 0
    · rw [hw, add_zero, show (functionForm a ha).q 0 = 0 from (functionForm a ha).zero_right 0, size_zero, max_eq_left (size_nonneg _ _)]
    rw [(functionForm a ha).q_add uw]
    exact size_add σ0 (lc_form ha hu) (lc_form ha hw)

/-- **`e^(-σν(q(v)⁻¹ q(v_P)))` is a symmetric transition possibility.** -/
theorem functionForm_possibility {σ : ℝ} (σ0 : 0 < σ) :
    (functionForm a ha).ortho.IsPossibility (fun x P => size σ ((functionForm a ha).ratio x P)) ∧
      ∀ x y : Point (Submodule Qtᵐᵒᵖ (Fin n → Qt)), size σ ((functionForm a ha).ratio x y.1) = size σ ((functionForm a ha).ratio y x.1) := by
  refine ⟨?_, fun x y => by rw [ratio_symm]⟩
  obtain ⟨p, h, hp⟩ := (functionForm_gauge ha σ0).possibility
  have : p = fun x P => size σ ((functionForm a ha).ratio x P) := by
    funext x P
    obtain ⟨v, hv, rfl⟩ := exists_line x
    obtain ⟨u, hu⟩ := exists_isProj (H := functionForm a ha) P v
    have q0 := (functionForm a ha).q_ne hv
    rw [h v hv P u hu, div_eq_iff (size_pos q0).ne', ← size_mul, ratio_val hv hu, div_mul_cancel₀ _ q0]
  rwa [this] at hp

/-- **for a transcendental `s > 0` with `aᵢ(s) > 0` the values at `s` are a transition probability** -/
theorem functionForm_transition [NeZero n] {s : ℝ} (hs : Transcendental ℚ s) (pos : ∀ i, 0 < Polynomial.aeval s (a i)) :
    (functionForm a ha).ortho.IsTransition fun x P => ev s ((functionForm a ha).ratio x P) := by
  have : Nontrivial (Fin n → Qt) := Function.nontrivial
  refine ratio_transition (hom hs) fun v hv => ?_
  have q0 := (functionForm a ha).q_ne hv
  refine lt_of_le_of_ne ?_ fun k => q0 ((map_eq_zero (hom hs)).1 k.symm)
  rw [functionForm_q, map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  rw [map_mul, map_mul, hom_of]
  exact mul_nonneg (pos i).le (mul_self_nonneg _)

include ha in
/-- the coefficients are positive at all small `s > 0` -/
theorem functionForm_small : ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ i, 0 < Polynomial.aeval s (a i) := by
  rw [eventually_all]
  intro i
  have r0 := ne_of_lc (ha i)
  -- `aᵢ = tᵏ p` with a positive constant term
  have p0 : a i ≠ 0 := fun k => r0 (by rw [k, map_zero])
  obtain ⟨p, e, nd⟩ := (a i).exists_eq_pow_rootMultiplicity_mul_and_not_dvd p0 0
  rw [Polynomial.C_0, sub_zero] at e nd
  have hp : p.eval 0 ≠ 0 := fun k => nd (by rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]; exact k)
  have l : lc (of (a i)) = p.eval 0 := by
    have : of (a i) = T ^ ((Polynomial.rootMultiplicity 0 (a i) : ℕ) : ℤ) * of p := by
      rw [zpow_natCast]
      have := congrArg of e
      rw [map_mul, map_pow] at this; exact this
    rw [this, lc_mul, (T_zpow _).2, one_mul, (of_unit hp).2]
  have g0 : 0 < Polynomial.aeval (0 : ℝ) p := by
    have := Polynomial.aeval_algebraMap_apply ℝ (0 : ℚ) p
    rw [map_zero] at this
    rw [this]
    have h := ha i
    rw [l] at h
    show (0 : ℝ) < ((p.eval 0 : ℚ) : ℝ)
    exact_mod_cast h
  have ev1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < Polynomial.aeval s p :=
    nhdsWithin_le_nhds ((Polynomial.continuous_aeval p).continuousAt.eventually (lt_mem_nhds g0))
  filter_upwards [ev1, self_mem_nhdsWithin] with s h1 h2
  rw [e, map_mul, map_pow, Polynomial.aeval_X]
  exact mul_pos (pow_pos h2 _) h1

/-- **The possibility is a limit of transition probabilities**: as `s` tends to zero through the positive
    transcendental numbers, `p_s(x, P)^(σ/ln(1/s))` tends to `Π(x, P) = e^(-σν(q(v)⁻¹ q(v_P)))`. -/
theorem functionForm_limit {σ : ℝ} {x : Point (Submodule Qtᵐᵒᵖ (Fin n → Qt))} {P : Submodule Qtᵐᵒᵖ (Fin n → Qt)}
    (h : ¬ x.1 ≤ (functionForm a ha).ortho.perp P) :
    Tendsto (fun s => ev s ((functionForm a ha).ratio x P) ^ (σ / Real.log (1 / s))) (𝓝[Pos] 0)
      (𝓝 (size σ ((functionForm a ha).ratio x P))) := by
  refine limit ?_ σ
  have r0 := (ratio_zero_iff (H := functionForm a ha) x P).not.2 h
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu⟩ := exists_isProj (H := functionForm a ha) P v
  rw [ratio_val hv hu] at r0 ⊢
  have u0 : u ≠ 0 := fun k => r0 (by rw [k, show (functionForm a ha).q 0 = 0 from (functionForm a ha).zero_right 0, zero_div])
  rw [div_eq_mul_inv, lc_mul, lc_inv ((functionForm a ha).q_ne hv)]
  exact mul_pos (lc_form ha u0) (inv_pos.2 (lc_form ha hv))

end Herm

end ChainLaw
