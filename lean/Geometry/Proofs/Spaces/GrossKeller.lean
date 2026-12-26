import Geometry.Proofs.Spaces.ClosedLattice
import Geometry.Proofs.Spaces.HermMatrix

/-!
# In infinite dimension the scalars are complete

A part of `Geometry.orthomodular_spaces`, after a theorem of Gross and Keller: if an orthomodular space `V` of
infinite dimension has a homomorphism `φ` of its scalars into `K = ℝ, ℂ, ℍ` with (i), then `φ` is onto.  For an
orthogonal sequence `f₀, f₁, …` with partial sums `r_n` of square length `s_n → ∞`, `s_{n+1} ≤ 2 s_n`, the
vectors `ρ_n = r_n / s_n` tend to zero, and `ρ₀` is the sum of the orthogonal vectors `d_n = ρ_n - ρ_{n+1}`.
The projection of `ρ₀` on the vectors orthogonal to any part of the `d_n` has as square length the sum of the
others, and these sums fill an interval.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

open Filter Topology

universe u v

namespace ChainLaw

/-! ### Sums of a part of a series -/

/-- **Kakeya**: if `T` decreases and `T_n - T_{n+1} ≤ T_{n+1}`, every `x` between `0` and `T₀` is, up to `T_n`,
    the sum of a part of the differences with numbers below `n` -/
theorem exists_part {T : ℕ → ℝ} (half : ∀ n, T n - T (n + 1) ≤ T (n + 1)) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ T 0) :
    ∃ I : Set ℕ, ∀ n, 0 ≤ x - ∑ k ∈ Finset.range n, I.indicator (fun k => T k - T (k + 1)) k ∧
      x - ∑ k ∈ Finset.range n, I.indicator (fun k => T k - T (k + 1)) k ≤ T n := by
  classical
  -- what is left after `n` steps
  let y : ℕ → ℝ := fun n => Nat.rec (motive := fun _ => ℝ) x (fun n t => if T (n + 1) < t then t - (T n - T (n + 1)) else t) n
  have ys : ∀ n : ℕ, y (n + 1) = if T (n + 1) < y n then y n - (T n - T (n + 1)) else y n := fun n => rfl
  have bd : ∀ n, 0 ≤ y n ∧ y n ≤ T n := by
    intro n
    induction n with
    | zero => exact ⟨x0, x1⟩
    | succ n ih =>
      rw [ys]
      have := half n
      split_ifs with h
      · constructor <;> linarith [ih.2]
      · exact ⟨ih.1, not_lt.1 h⟩
  let I : Set ℕ := {n | T (n + 1) < y n}
  refine ⟨I, fun n => ?_⟩
  have e : x - ∑ k ∈ Finset.range n, I.indicator (fun k => T k - T (k + 1)) k = y n := by
    induction n with
    | zero => rw [Finset.range_zero, Finset.sum_empty, sub_zero]; rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, ← sub_sub, ih, ys]
      by_cases h : T (n + 1) < y n
      · rw [if_pos h, Set.indicator_of_mem (show n ∈ I from h)]
      · rw [if_neg h, Set.indicator_of_notMem (show n ∉ I from h), sub_zero]
  rw [e]; exact bd n

namespace Herm

variable {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Herm D V}
  {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {φ : D →+* K}

/-! ### The form over `K` -/

/-- **`φ(q(e)⁻¹ ⟨u, w⟩)`** -/
def hh (H : Herm D V) (φ : D →+* K) (e u w : V) : K := φ ((H.q e)⁻¹ * H.form u w)

section form

variable (pos : H.Positive φ) {e : V} (he : e ≠ 0)

omit [StarRing K] [Scalars K] [NormedAlgebra ℝ K] in
theorem hh_add_right (u v w : V) : hh H φ e u (v + w) = hh H φ e u v + hh H φ e u w := by unfold hh; rw [H.add_right, mul_add, map_add]
omit [StarRing K] [Scalars K] [NormedAlgebra ℝ K] in
theorem hh_sub_right (u v w : V) : hh H φ e u (v - w) = hh H φ e u v - hh H φ e u w := by unfold hh; rw [H.sub_right, mul_sub, map_sub]
omit [StarRing K] [Scalars K] [NormedAlgebra ℝ K] in
theorem hh_add_left (u v w : V) : hh H φ e (u + v) w = hh H φ e u w + hh H φ e v w := by unfold hh; rw [H.add_left, mul_add, map_add]
omit [StarRing K] [Scalars K] [NormedAlgebra ℝ K] in
theorem hh_sub_left (u v w : V) : hh H φ e (u - v) w = hh H φ e u w - hh H φ e v w := by unfold hh; rw [H.sub_left, mul_sub, map_sub]
omit [StarRing K] [Scalars K] [NormedAlgebra ℝ K] in
theorem hh_smul_right (u w : V) (a : D) : hh H φ e u (w <• a) = hh H φ e u w * φ a := by unfold hh; rw [H.smul_right, ← mul_assoc, map_mul]

omit [StarRing K] [Scalars K] [NormedAlgebra ℝ K] in
include he in
theorem hh_zero {u w : V} : hh H φ e u w = 0 ↔ H.form u w = 0 := by
  unfold hh
  rw [map_eq_zero, mul_eq_zero, or_iff_right (inv_ne_zero (H.q_ne he))]

include pos he

theorem hh_symm (u w : V) : hh H φ e w u = star (hh H φ e u w) := by
  unfold hh
  rw [← pos.star_eq he, star_mul, star_inv₀, H.q_star, ← H.symm, mul_assoc, mul_assoc, inv_mul_cancel₀ (H.q_ne he), mul_one]

theorem hh_smul_left (u w : V) (a : D) : hh H φ e (u <• a) w = star (φ a) * hh H φ e u w := by
  rw [hh_symm pos he w, hh_smul_right, StarMul.star_mul, ← hh_symm pos he]

theorem hh_self (v : V) : ∃ r : ℝ, 0 ≤ r ∧ hh H φ e v v = algebraMap ℝ K r := by
  by_cases hv : v = 0
  · refine ⟨0, le_rfl, ?_⟩
    unfold hh; rw [hv, H.zero_left, mul_zero, map_zero, map_zero]
  · obtain ⟨r, r0, hr⟩ := pos v e hv he
    exact ⟨r, r0.le, hr⟩

omit pos he in
/-- the square length -/
def nn (H : Herm D V) (φ : D →+* K) (e v : V) : ℝ := Scalars.re (hh H φ e v v)

theorem nn_eq (v : V) : hh H φ e v v = algebraMap ℝ K (nn H φ e v) := by
  obtain ⟨r, -, hr⟩ := hh_self pos he v
  unfold nn; rw [hr, Scalars.re_real]

theorem nn_nonneg (v : V) : 0 ≤ nn H φ e v := by
  obtain ⟨r, r0, hr⟩ := hh_self pos he v
  unfold nn; rw [hr, Scalars.re_real]; exact r0

theorem nn_pos {v : V} (hv : v ≠ 0) : 0 < nn H φ e v := by
  refine lt_of_le_of_ne (nn_nonneg pos he v) fun k => hv ?_
  have := nn_eq pos he v
  rw [← k, map_zero, hh_zero he] at this
  exact H.aniso v this

/-- the theorem of Pythagoras -/
theorem nn_add {u w : V} (h : H.form u w = 0) : nn H φ e (u + w) = nn H φ e u + nn H φ e w := by
  refine Scalars.real_inj (K := K) ?_
  rw [map_add, ← nn_eq pos he, ← nn_eq pos he, ← nn_eq pos he, hh_add_left, hh_add_right, hh_add_right, (hh_zero he).2 h, (hh_zero he).2 (H.symm0 h), add_zero, zero_add]

theorem nn_smul_real (v : V) {a : D} {r : ℝ} (ha : φ a = algebraMap ℝ K r) : nn H φ e (v <• a) = r ^ 2 * nn H φ e v := by
  refine Scalars.real_inj (K := K) ?_
  rw [← nn_eq pos he, hh_smul_right, hh_smul_left pos he, ha, Scalars.star_real, nn_eq pos he, ← map_mul, ← map_mul]
  congr 1; ring

/-- **the inequality of Bessel** for orthogonal vectors `d_k` with `h(d_k, d_k) = h(d_k, m) = δ_k` -/
theorem bessel {d : ℕ → V} {δ : ℕ → ℝ} (F : Finset ℕ) (o : ∀ i ∈ F, ∀ k ∈ F, i ≠ k → H.form (d i) (d k) = 0) (dd : ∀ k ∈ F, hh H φ e (d k) (d k) = algebraMap ℝ K (δ k))
    {m : V} (dm : ∀ k ∈ F, hh H φ e (d k) m = algebraMap ℝ K (δ k)) : ∑ k ∈ F, δ k ≤ nn H φ e m := by
  classical
  set s := ∑ k ∈ F, d k with hs
  -- `m - s` is orthogonal to `s`
  have sumr : ∀ (u : V) (G : Finset ℕ), H.form u (∑ k ∈ G, d k) = ∑ k ∈ G, H.form u (d k) := fun u G => by
    induction G using Finset.induction_on with
    | empty => exact H.zero_right u
    | insert a G ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, H.add_right, ih]
  have suml : ∀ (u : V) (G : Finset ℕ), hh H φ e (∑ k ∈ G, d k) u = ∑ k ∈ G, hh H φ e (d k) u := fun u G => by
    induction G using Finset.induction_on with
    | empty => unfold hh; rw [Finset.sum_empty, Finset.sum_empty, H.zero_left, mul_zero, map_zero]
    | insert a G ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hh_add_left, ih]
  have ds : ∀ k ∈ F, hh H φ e (d k) s = algebraMap ℝ K (δ k) := fun k hk => by
    rw [← dd k hk]
    unfold hh
    rw [hs, sumr, Finset.sum_eq_single k]
    · intro i hi ik; exact o k hk i hi (Ne.symm ik)
    · intro n; exact absurd hk n
  have ss : hh H φ e s s = algebraMap ℝ K (∑ k ∈ F, δ k) := by
    conv_lhs => rw [show hh H φ e s s = hh H φ e (∑ k ∈ F, d k) s from rfl]
    rw [suml, Finset.sum_congr rfl ds, map_sum]
  have sm : hh H φ e s m = algebraMap ℝ K (∑ k ∈ F, δ k) := by
    rw [hs, suml, Finset.sum_congr rfl dm, map_sum]
  have z : H.form s (m - s) = 0 := (hh_zero (φ := φ) he).1 (by rw [hh_sub_right, ss, sm, sub_self])
  have h1 := nn_add pos he z
  rw [add_sub_cancel] at h1
  have h2 : nn H φ e s = ∑ k ∈ F, δ k := Scalars.real_inj (K := K) (by rw [← nn_eq pos he, ss])
  rw [h1, h2]
  have := nn_nonneg pos he (m - s)
  linarith

end form

/-! ### An orthogonal sequence -/

/-- in infinite dimension a finite set of vectors has a nonzero vector orthogonal to it -/
theorem exists_perp_finset (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) (s : Finset V) : ∃ t : V, t ≠ 0 ∧ ∀ x ∈ s, H.form x t = 0 := by
  let P : Submodule Dᵐᵒᵖ V := Submodule.span Dᵐᵒᵖ (s : Set V)
  have fg : P.FG := ⟨s, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∉ P := by
    by_contra k
    push Not at k
    exact inf (Module.finite_def.2 (by rw [← Submodule.eq_top_iff'.2 k]; exact fg))
  obtain ⟨u, h1, h2⟩ := H.exists_proj fg v
  exact ⟨v - u, fun k => hv (by rw [sub_eq_zero.1 k]; exact h1), fun x hx => h2 x (Submodule.subset_span hx)⟩

theorem exists_orth_seq (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) : ∃ f : ℕ → V, (∀ n, f n ≠ 0) ∧ ∀ i j, i ≠ j → H.form (f i) (f j) = 0 := by
  obtain ⟨f, h1, h2⟩ := exists_seq_of_forall_finset_exists (fun v : V => v ≠ 0) (fun u w => H.form u w = 0) fun s _ => exists_perp_finset inf s
  refine ⟨f, h1, fun i j ij => ?_⟩
  rcases lt_or_gt_of_ne ij with h | h
  · exact h2 i j h
  · exact H.symm0 (h2 j i h)

/-! ### The values fill an interval -/

section main

variable (pos : H.Positive φ)

include pos

/-- **an orthogonal sequence with controlled lengths**: `f₀ = e`, and the square lengths of the others lie
    between `1/2` and `1` -/
theorem exists_scaled (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) : ∃ (e : V) (_ : e ≠ 0) (f : ℕ → V), f 0 = e ∧ (∀ i j, i ≠ j → H.form (f i) (f j) = 0) ∧
    (∀ n, 1 / 2 ≤ nn H φ e (f n) ∧ nn H φ e (f n) ≤ 1) := by
  have cz : CharZero D := charZero_of_hom φ
  obtain ⟨g, g0, go⟩ := exists_orth_seq (H := H) inf
  have he := g0 0
  -- rational factors
  have ex : ∀ n, ∃ b : ℚ, b ≠ 0 ∧ (n = 0 → b = 1) ∧ 1 / 2 ≤ (b : ℝ) ^ 2 * nn H φ (g 0) (g n) ∧ (b : ℝ) ^ 2 * nn H φ (g 0) (g n) ≤ 1 := by
    intro n
    have p0 := nn_pos pos he (g0 n)
    set c := nn H φ (g 0) (g n) with hc
    by_cases n0 : n = 0
    · have : c = 1 := by
        refine Scalars.real_inj (K := K) ?_
        rw [hc, n0, ← nn_eq pos he, map_one]
        unfold hh
        rw [show H.form (g 0) (g 0) = H.q (g 0) from rfl, inv_mul_cancel₀ (H.q_ne he), map_one]
      exact ⟨1, one_ne_zero, fun _ => rfl, by rw [this]; norm_num, by rw [this]; norm_num⟩
    · have s1 : √(1 / 2 / c) < √(1 / c) := Real.sqrt_lt_sqrt (by positivity) (by gcongr; norm_num)
      obtain ⟨b, h1, h2⟩ := exists_rat_btwn s1
      have b0 : 0 < (b : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) h1
      have e1 : 1 / 2 / c < (b : ℝ) ^ 2 := by
        have := pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at this
      have e2 : (b : ℝ) ^ 2 < 1 / c := by
        have := pow_lt_pow_left₀ h2 b0.le two_ne_zero
        rwa [Real.sq_sqrt (by positivity)] at this
      refine ⟨b, fun k => by rw [k, Rat.cast_zero] at b0; exact lt_irrefl _ b0, fun k => absurd k n0, ?_, ?_⟩
      · rw [div_lt_iff₀ p0] at e1; exact e1.le
      · rw [lt_div_iff₀ p0] at e2; exact e2.le
  choose b b0 b1 h1 h2 using ex
  have rat : ∀ q : ℚ, φ (q : D) = algebraMap ℝ K q := fun q => by rw [map_ratCast, map_ratCast]
  refine ⟨g 0, he, fun n => g n <• (b n : D), ?_, fun i j ij => ?_, fun n => ?_⟩
  · beta_reduce; rw [b1 0 rfl, Rat.cast_one, smul_one']
  · beta_reduce; rw [H.smul_left, H.smul_right, go i j ij, zero_mul, mul_zero]
  · beta_reduce; rw [nn_smul_real pos he _ (rat (b n))]; exact ⟨h1 n, h2 n⟩

/-- **every number between `0` and `1` is a value `φ(q(e)⁻¹ q(m))`** in an orthomodular space of infinite dimension -/
theorem exists_value (om : H.IsOrthomodular) (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) : ∃ (e : V) (_ : e ≠ 0), ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∃ m : V, φ ((H.q e)⁻¹ * H.q m) = algebraMap ℝ K x := by
  obtain ⟨e, he, f, f0, fo, fl⟩ := exists_scaled pos inf
  refine ⟨e, he, ?_⟩
  -- the partial sums and their square lengths
  let c : ℕ → ℝ := fun n => nn H φ e (f n)
  let r : ℕ → V := fun n => ∑ k ∈ Finset.range (n + 1), f k
  let s : ℕ → ℝ := fun n => ∑ k ∈ Finset.range (n + 1), c k
  have c0 : c 0 = 1 := by
    refine Scalars.real_inj (K := K) ?_
    show algebraMap ℝ K (nn H φ e (f 0)) = _
    rw [← nn_eq pos he, f0, map_one]
    unfold hh
    rw [show H.form e e = H.q e from rfl, inv_mul_cancel₀ (H.q_ne he), map_one]
  have s0 : s 0 = 1 := by show ∑ k ∈ Finset.range 1, c k = 1; rw [Finset.sum_range_one, c0]
  have ss : ∀ n, s (n + 1) = s n + c (n + 1) := fun n => Finset.sum_range_succ _ _
  have rs : ∀ n, r (n + 1) = r n + f (n + 1) := fun n => Finset.sum_range_succ _ _
  have low : ∀ n : ℕ, 1 + (n : ℝ) / 2 ≤ s n := by
    intro n
    induction n with
    | zero => rw [s0]; norm_num
    | succ n ih => rw [ss]; push_cast; have := (fl (n + 1)).1; have : 1 / 2 ≤ c (n + 1) := this; linarith
  have s1 : ∀ n, 1 ≤ s n := fun n => by have := low n; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have spos : ∀ n, 0 < s n := fun n => lt_of_lt_of_le one_pos (s1 n)
  -- `h(f_i, r_n)` and `h(r_m, r_n)`
  have fr : ∀ n i, hh H φ e (f i) (r n) = if i ≤ n then algebraMap ℝ K (c i) else 0 := by
    intro n i
    have ff : ∀ i k, hh H φ e (f i) (f k) = if i = k then algebraMap ℝ K (c i) else 0 := fun i k => by
      by_cases h : i = k
      · subst h; rw [if_pos rfl, nn_eq pos he]
      · rw [if_neg h, hh_zero he]; exact fo i k h
    induction n with
    | zero =>
      show hh H φ e (f i) (∑ k ∈ Finset.range 1, f k) = _
      rw [Finset.sum_range_one, ff]
      by_cases h : i = 0
      · rw [if_pos h, if_pos h.le]
      · rw [if_neg h, if_neg (by omega)]
    | succ n ih =>
      rw [rs, hh_add_right, ih, ff]
      by_cases h : i ≤ n
      · rw [if_pos h, if_neg (by omega), if_pos (by omega), add_zero]
      · by_cases h' : i = n + 1
        · rw [if_neg h, if_pos h', if_pos h'.le, zero_add]
        · rw [if_neg h, if_neg h', if_neg (by omega), add_zero]
  have rr : ∀ m n, m ≤ n → hh H φ e (r m) (r n) = algebraMap ℝ K (s m) := by
    intro m n mn
    induction m with
    | zero =>
      show hh H φ e (∑ k ∈ Finset.range 1, f k) (r n) = _
      rw [Finset.sum_range_one, fr, if_pos (Nat.zero_le n), s0, c0]
    | succ m ih => rw [rs, hh_add_left, ih (by omega), fr, if_pos mn, ss, map_add]
  have rself : ∀ n, r n ≠ 0 := fun n k => by
    have := rr n n le_rfl
    rw [k] at this
    unfold hh at this
    rw [H.zero_left, mul_zero, map_zero] at this
    exact (spos n).ne (Scalars.real_inj (K := K) ((map_zero _).trans this))
  -- the vectors `ρ_n = r_n / s_n`
  let σ : ℕ → D := fun n => (H.q (r n))⁻¹ * H.q e
  have φσ : ∀ n, φ (σ n) = algebraMap ℝ K (1 / s n) := fun n => by
    have h : φ ((H.q e)⁻¹ * H.q (r n)) = algebraMap ℝ K (s n) := rr n n le_rfl
    have e1 : σ n = ((H.q e)⁻¹ * H.q (r n))⁻¹ := by rw [mul_inv_rev, inv_inv]
    rw [e1, map_inv₀, h, ← map_inv₀, one_div]
  let ρ : ℕ → V := fun n => r n <• σ n
  have ρρ : ∀ m n, m ≤ n → hh H φ e (ρ m) (ρ n) = algebraMap ℝ K (1 / s n) := by
    intro m n mn
    show hh H φ e (r m <• σ m) (r n <• σ n) = _
    rw [hh_smul_right, hh_smul_left pos he, rr m n mn, φσ, φσ, Scalars.star_real, ← map_mul, ← map_mul]
    congr 1
    have := (spos m).ne'
    field_simp
  have ρρ' : ∀ m n, n ≤ m → hh H φ e (ρ m) (ρ n) = algebraMap ℝ K (1 / s m) := fun m n mn => by
    rw [hh_symm pos he, ρρ n m mn, Scalars.star_real]
  -- their differences
  let T : ℕ → ℝ := fun n => 1 / s n
  let d : ℕ → V := fun n => ρ n - ρ (n + 1)
  have dρ : ∀ k, hh H φ e (d k) (ρ 0) = algebraMap ℝ K (T k - T (k + 1)) := fun k => by
    show hh H φ e (ρ k - ρ (k + 1)) (ρ 0) = _
    rw [hh_sub_left, ρρ' k 0 (Nat.zero_le _), ρρ' (k + 1) 0 (Nat.zero_le _), ← map_sub]
  have dd0 : ∀ i k, i < k → H.form (d i) (d k) = 0 := fun i k ik => by
    refine (hh_zero (φ := φ) he).1 ?_
    show hh H φ e (ρ i - ρ (i + 1)) (ρ k - ρ (k + 1)) = 0
    rw [hh_sub_left, hh_sub_right, hh_sub_right, ρρ i k ik.le, ρρ i (k + 1) (by omega), ρρ (i + 1) k ik, ρρ (i + 1) (k + 1) (by omega), sub_self]
  have ddo : ∀ i k, i ≠ k → H.form (d i) (d k) = 0 := fun i k ik => by
    rcases lt_or_gt_of_ne ik with h | h
    · exact dd0 i k h
    · exact H.symm0 (dd0 k i h)
  have dds : ∀ k, hh H φ e (d k) (d k) = algebraMap ℝ K (T k - T (k + 1)) := fun k => by
    show hh H φ e (ρ k - ρ (k + 1)) (ρ k - ρ (k + 1)) = _
    rw [hh_sub_left, hh_sub_right, hh_sub_right, ρρ k k le_rfl, ρρ k (k + 1) (by omega), ρρ' (k + 1) k (by omega), ρρ (k + 1) (k + 1) le_rfl, sub_self, sub_zero, ← map_sub]
  have half : ∀ n, T n - T (n + 1) ≤ T (n + 1) := fun n => by
    show 1 / s n - 1 / s (n + 1) ≤ 1 / s (n + 1)
    have h1 : s (n + 1) ≤ 2 * s n := by rw [ss]; have := (fl (n + 1)).2; have : c (n + 1) ≤ 1 := this; linarith [s1 n]
    have p1 := spos n; have p2 := spos (n + 1)
    have : 1 / s n ≤ 2 / s (n + 1) := by rw [div_le_div_iff₀ p1 p2]; linarith
    have e2 : 2 / s (n + 1) = 1 / s (n + 1) + 1 / s (n + 1) := by ring
    linarith
  have T0 : T 0 = 1 := by show 1 / s 0 = 1; rw [s0, one_div_one]
  have lim : Tendsto T atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (one_div_pos.2 (spos n)).le) (fun n => ?_) (tendsto_const_div_atTop_nhds_zero_nat 2 |>.comp (tendsto_add_atTop_nat 1))
    show 1 / s n ≤ 2 / ((n + 1 : ℕ) : ℝ)
    rw [div_le_div_iff₀ (spos n) (by positivity)]
    have := low n; push_cast; linarith
  -- the part of the series that adds up to `x`
  intro x x0 x1
  obtain ⟨I, hI⟩ := exists_part half x0 (by rw [T0]; exact x1)
  obtain ⟨m, m1, m2⟩ := om.set {v | ∃ k, k ∉ I ∧ v = d k} (ρ 0)
  have dm1 : ∀ k, k ∉ I → hh H φ e (d k) m = 0 := fun k hk => (hh_zero he).2 (m1 _ ⟨k, hk, rfl⟩)
  have dm2 : ∀ k, k ∈ I → hh H φ e (d k) m = algebraMap ℝ K (T k - T (k + 1)) := fun k hk => by
    have : H.form (d k) (ρ 0 - m) = 0 := m2 _ (by rintro _ ⟨i, hi, rfl⟩; exact ddo i k fun h => hi (h ▸ hk))
    have := (hh_zero (φ := φ) he).2 this
    rw [hh_sub_right, sub_eq_zero] at this
    rw [← this, dρ]
  have split : nn H φ e m + nn H φ e (ρ 0 - m) = 1 := by
    have h1 := nn_add pos he (m2 m m1)
    rw [add_sub_cancel] at h1
    rw [← h1]
    refine Scalars.real_inj (K := K) ?_
    rw [← nn_eq pos he, ρρ 0 0 le_rfl, s0, one_div_one]
  -- both parts are bounded below by the inequality of Bessel
  have b1 : ∀ n, ∑ k ∈ Finset.range n, I.indicator (fun k => T k - T (k + 1)) k ≤ nn H φ e m := by
    intro n
    classical
    have := bessel pos he ((Finset.range n).filter fun k => k ∈ I) (fun i _ k _ ik => ddo i k ik) (fun k _ => dds k) (m := m)
      (fun k hk => dm2 k (Finset.mem_filter.1 hk).2)
    rw [Finset.sum_filter] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) this
    by_cases h : k ∈ I
    · rw [Set.indicator_of_mem h, if_pos h]
    · rw [Set.indicator_of_notMem h, if_neg h]
  have b2 : ∀ n, ∑ k ∈ Finset.range n, Iᶜ.indicator (fun k => T k - T (k + 1)) k ≤ nn H φ e (ρ 0 - m) := by
    intro n
    classical
    have := bessel pos he ((Finset.range n).filter fun k => k ∉ I) (fun i _ k _ ik => ddo i k ik) (fun k _ => dds k) (m := ρ 0 - m)
      (fun k hk => by rw [hh_sub_right, dm1 k (Finset.mem_filter.1 hk).2, sub_zero, dρ])
    rw [Finset.sum_filter] at this
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_)) this
    by_cases h : k ∈ I
    · rw [Set.indicator_of_notMem (show k ∉ Iᶜ from fun j => j h), if_neg (show ¬ k ∉ I from fun j => j h)]
    · rw [Set.indicator_of_mem (show k ∈ Iᶜ from h), if_pos h]
  have tel : ∀ n, ∑ k ∈ Finset.range n, I.indicator (fun k => T k - T (k + 1)) k + ∑ k ∈ Finset.range n, Iᶜ.indicator (fun k => T k - T (k + 1)) k = 1 - T n := by
    intro n
    have both : ∀ k, I.indicator (fun k => T k - T (k + 1)) k + Iᶜ.indicator (fun k => T k - T (k + 1)) k = T k - T (k + 1) := fun k => by
      by_cases h : k ∈ I
      · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (show k ∉ Iᶜ from fun j => j h), add_zero]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (show k ∈ Iᶜ from h), zero_add]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => both k, Finset.sum_range_sub', T0]
  have near : ∀ n, |nn H φ e m - x| ≤ T n := by
    intro n
    obtain ⟨h1, h2⟩ := hI n
    have h3 := b1 n; have h4 := b2 n; have h5 := tel n
    rw [abs_le]; constructor <;> linarith
  have : nn H φ e m = x := by
    have h : |nn H φ e m - x| ≤ 0 := ge_of_tendsto' lim near
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h (abs_nonneg _)))
  exact ⟨m, by rw [← this]; exact nn_eq pos he m⟩

/-- **the homomorphism is onto** in infinite dimension, if its image is dense -/
theorem surjective_of_infinite [FiniteDimensional ℝ K] (om : H.IsOrthomodular) (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) (dense : DenseRange φ) : Function.Surjective φ := by
  obtain ⟨e, he, val⟩ := exists_value pos om inf
  have cz : CharZero D := charZero_of_hom φ
  have rat : ∀ q : ℚ, φ (q : D) = algebraMap ℝ K q := fun q => by rw [map_ratCast, map_ratCast]
  -- every real number is in the image
  have real : ∀ x : ℝ, ∃ a : D, φ a = algebraMap ℝ K x := by
    have nonneg : ∀ x : ℝ, 0 ≤ x → ∃ a : D, φ a = algebraMap ℝ K x := by
      intro x x0
      obtain ⟨n, hn⟩ := exists_nat_gt x
      have n0 : (0 : ℝ) < n := lt_of_le_of_lt x0 hn
      obtain ⟨m, hm⟩ := val (x / n) (by positivity) (by rw [div_le_one n0]; exact hn.le)
      refine ⟨(H.q e)⁻¹ * H.q m * ((n : ℚ) : D), ?_⟩
      rw [map_mul, hm, rat, ← map_mul]
      congr 1; push_cast; field_simp
    intro x
    rcases le_total 0 x with h | h
    · exact nonneg x h
    · obtain ⟨a, ha⟩ := nonneg (-x) (by linarith)
      exact ⟨-a, by rw [map_neg, ha, ← map_neg, neg_neg]⟩
  -- the image is a real subspace, so it is closed
  let R : Submodule ℝ K :=
    { carrier := Set.range φ
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      smul_mem' := by
        rintro x _ ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := real x
        exact ⟨b * a, by rw [map_mul, hb, Algebra.smul_def]⟩ }
  have cl : IsClosed (R : Set K) := R.closed_of_finiteDimensional
  have top : (R : Set K) = Set.univ := by
    have : closure (Set.range φ) = Set.univ := dense.closure_range
    rw [← this]; exact cl.closure_eq.symm
  intro z
  have : z ∈ (R : Set K) := by rw [top]; trivial
  exact this

end main

end Herm

end ChainLaw
