import Shared.Space.Coordinates
import Shared.Space.Split

/-!
# A space with projections is complete

A theorem of Amemiya and Araki, which the proof of `Rankings.every_ray` uses: let `H₀` be a dense subspace of a
complete space, such that for every set `S` of vectors of `H₀` every vector of `H₀` has a projection on the
vectors of `H₀` that are orthogonal to `S`.  Then `H₀` is the whole space.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

open RightMul Filter Topology

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} (I : H.Inner)

variable (H) in
omit [Scalars K] [NormedAlgebra ℝ K] in
/-- **projections on the vectors orthogonal to a set** -/
def Projects (H₀ : Submodule Kᵐᵒᵖ V) : Prop := ∀ (S : Set V), S ⊆ H₀ → ∀ g ∈ H₀, ∃ m ∈ H₀, (∀ s ∈ S, H.form s m = 0) ∧
  ∀ y ∈ H₀, (∀ s ∈ S, H.form s y = 0) → H.form y (g - m) = 0

variable (H) in
omit [Scalars K] in
/-- a sequence of vectors as the remainders of an orthogonal series, with lengths `t n` -/
structure Tail (t : ℕ → ℝ) (r : ℕ → V) : Prop where
  gram : ∀ {m n}, m ≤ n → H.form (r m) (r n) = rk (t n ^ 2)

theorem Tail.gram' {t : ℕ → ℝ} {r : ℕ → V} (T : H.Tail t r) {m n : ℕ} (h : n ≤ m) : H.form (r m) (r n) = rk (t m ^ 2) := by
  rw [H.symm (r n), T.gram h, star_rk]

include I in
theorem Tail.len {t : ℕ → ℝ} (t0 : ∀ n, 0 ≤ t n) {r : ℕ → V} (T : H.Tail t r) (n : ℕ) : H.len (r n) = t n := by
  have h1 : H.q (r n) = rk (t n ^ 2) := T.gram le_rfl
  rw [q_eq I] at h1
  exact (sq_eq_sq₀ (len_nonneg _) (t0 n)).1 (rk_inj h1)

/-- a part of the series and a vector further on -/
theorem Tail.diff {t : ℕ → ℝ} {r : ℕ → V} (T : H.Tail t r) {m n : ℕ} (h : m + 1 ≤ n) :
    H.form (r m - r (m + 1)) (r n) = 0 := by
  rw [H.sub_left, T.gram ((Nat.le_succ m).trans h), T.gram h, sub_self]

theorem Tail.diff' {t : ℕ → ℝ} {r : ℕ → V} (T : H.Tail t r) {m n : ℕ} (h : n ≤ m) :
    H.form (r m - r (m + 1)) (r n) = rk (t m ^ 2 - t (m + 1) ^ 2) := by
  rw [H.sub_left, T.gram' h, T.gram' (h.trans (Nat.le_succ m))]; exact (map_sub (algebraMap ℝ K) _ _).symm

include I in
/-- a vector that is orthogonal to all parts of a series is orthogonal to the sum -/
theorem Tail.orth {t : ℕ → ℝ} (t0 : ∀ n, 0 ≤ t n) (lim : Tendsto t atTop (𝓝 0)) {r : ℕ → V} (T : H.Tail t r) {w : V}
    (h : ∀ n, H.form w (r n - r (n + 1)) = 0) : H.form w (r 0) = 0 := by
  have h1 : ∀ n, H.form w (r 0) = H.form w (r n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [ih]; have := h n; rwa [H.sub_right, sub_eq_zero] at this
  rw [← norm_eq_zero]
  refine le_antisymm (ge_of_tendsto' (x := atTop) (f := fun n => H.len w * t n) ?_ fun n => ?_) (norm_nonneg _)
  · have := lim.const_mul (H.len w); rwa [mul_zero] at this
  · rw [h1 n, ← T.len I t0 n]; exact norm_form_le I _ _

include I in
/-- **Two orthogonal series with the same lengths**: if one sum and all parts are in the space, so is the
    other sum. -/
theorem Projects.sum {H₀ : Submodule Kᵐᵒᵖ V} (P : H.Projects H₀) {t : ℕ → ℝ} (t0 : ∀ n, 0 ≤ t n) (lim : Tendsto t atTop (𝓝 0))
    {κ ρ : ℕ → V} (Tκ : H.Tail t κ) (Tρ : H.Tail t ρ) (o : ∀ m n, H.form (κ m) (ρ n) = 0)
    (hκ : ∀ n, κ n - κ (n + 1) ∈ H₀) (hρ : ∀ n, ρ n - ρ (n + 1) ∈ H₀) (g : ρ 0 ∈ H₀) : κ 0 ∈ H₀ := by
  have o' : ∀ m n, H.form (ρ m) (κ n) = 0 := fun m n => H.symm0 (o n m)
  -- the exclusion of the differences
  let z : ℕ → V := fun n => (ρ n - ρ (n + 1)) - (κ n - κ (n + 1))
  let y : ℕ → V := fun n => (ρ n - ρ (n + 1)) + (κ n - κ (n + 1))
  obtain ⟨m, hm, h1, h2⟩ := P (Set.range z) (by rintro _ ⟨n, rfl⟩; exact H₀.sub_mem (hρ n) (hκ n)) (ρ 0) g
  have dρ : ∀ i j, H.form (ρ i - ρ (i + 1)) (ρ j - ρ (j + 1)) = if i = j then rk (t i ^ 2 - t (i + 1) ^ 2) else 0 := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [if_neg h.ne, H.sub_right, Tρ.diff h, Tρ.diff (h.trans (Nat.lt_succ_self j)), sub_zero]
    · subst h
      rw [if_pos rfl, H.sub_right, Tρ.diff' le_rfl, Tρ.diff le_rfl, sub_zero]
    · rw [if_neg h.ne', H.sub_right, Tρ.diff' h.le, Tρ.diff' h, sub_self]
  have dκ : ∀ i j, H.form (κ i - κ (i + 1)) (κ j - κ (j + 1)) = if i = j then rk (t i ^ 2 - t (i + 1) ^ 2) else 0 := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · rw [if_neg h.ne, H.sub_right, Tκ.diff h, Tκ.diff (h.trans (Nat.lt_succ_self j)), sub_zero]
    · subst h
      rw [if_pos rfl, H.sub_right, Tκ.diff' le_rfl, Tκ.diff le_rfl, sub_zero]
    · rw [if_neg h.ne', H.sub_right, Tκ.diff' h.le, Tκ.diff' h, sub_self]
  have oρκ : ∀ i j, H.form (ρ i - ρ (i + 1)) (κ j - κ (j + 1)) = 0 := fun i j => by
    rw [H.sub_left, H.sub_right, H.sub_right, o', o', o', o']; simp
  have oκρ : ∀ i j, H.form (κ i - κ (i + 1)) (ρ j - ρ (j + 1)) = 0 := fun i j => H.symm0 (oρκ j i)
  have yz : ∀ i j, H.form (z i) (y j) = 0 := fun i j => by
    show H.form (_ - _) (_ + _) = 0
    rw [H.sub_left, H.add_right, H.add_right, dρ, dκ, oρκ, oκρ, add_zero, zero_add, sub_self]
  have h3 : ∀ n, H.form (y n) (ρ 0 - m) = 0 := fun n =>
    h2 _ (H₀.add_mem (hρ n) (hκ n)) (by rintro _ ⟨i, rfl⟩; exact yz i n)
  -- `D = 2 m - (ρ 0 + κ 0)`
  set D := m + m - (ρ 0 + κ 0) with hD
  have sρ : ∀ n, H.form (ρ n - ρ (n + 1)) (ρ 0) = rk (t n ^ 2 - t (n + 1) ^ 2) := fun n => Tρ.diff' (Nat.zero_le n)
  have sκ : ∀ n, H.form (κ n - κ (n + 1)) (κ 0) = rk (t n ^ 2 - t (n + 1) ^ 2) := fun n => Tκ.diff' (Nat.zero_le n)
  have cρκ : ∀ n, H.form (ρ n - ρ (n + 1)) (κ 0) = 0 := fun n => by rw [H.sub_left, o', o', sub_zero]
  have cκρ : ∀ n, H.form (κ n - κ (n + 1)) (ρ 0) = 0 := fun n => by rw [H.sub_left, o, o, sub_zero]
  have dz : ∀ n, H.form (z n) D = 0 := fun n => by
    have e1 : H.form (z n) m = 0 := h1 _ ⟨n, rfl⟩
    have e2 : H.form (z n) (ρ 0 + κ 0) = 0 := by
      show H.form (_ - _) _ = 0
      rw [H.sub_left, H.add_right, H.add_right, sρ, sκ, cρκ, cκρ, add_zero, zero_add, sub_self]
    rw [hD, H.sub_right, H.add_right, e1, e2, add_zero, sub_zero]
  have dy : ∀ n, H.form (y n) D = 0 := fun n => by
    have e1 := h3 n
    rw [H.sub_right, sub_eq_zero] at e1
    have e2 : H.form (y n) (ρ 0) = rk (t n ^ 2 - t (n + 1) ^ 2) := by
      show H.form (_ + _) _ = _
      rw [H.add_left, sρ, cκρ, add_zero]
    have e3 : H.form (y n) (κ 0) = rk (t n ^ 2 - t (n + 1) ^ 2) := by
      show H.form (_ + _) _ = _
      rw [H.add_left, sκ, cρκ, zero_add]
    rw [hD, H.sub_right, H.add_right, H.add_right, ← e1, e2, e3, sub_self]
  -- so `D` is orthogonal to the parts of both series
  have dd : ∀ n, H.form D (ρ n - ρ (n + 1)) = 0 ∧ H.form D (κ n - κ (n + 1)) = 0 := fun n => by
    have a1 := dz n; have a2 := dy n
    have a1 : H.form (ρ n - ρ (n + 1)) D - H.form (κ n - κ (n + 1)) D = 0 := by rw [← H.sub_left]; exact a1
    have a2 : H.form (ρ n - ρ (n + 1)) D + H.form (κ n - κ (n + 1)) D = 0 := by rw [← H.add_left]; exact a2
    rw [sub_eq_zero] at a1
    rw [a1, ← two_mul] at a2
    have two : (2 : K) ≠ 0 := by
      have : (2 : K) = rk (2 : ℝ) := (map_ofNat (algebraMap ℝ K) 2).symm
      rw [this]; exact rk_ne two_ne_zero
    have a3 := (mul_eq_zero.1 a2).resolve_left two
    exact ⟨H.symm0 (a1.trans a3), H.symm0 a3⟩
  have d1 : H.form D (ρ 0) = 0 := Tρ.orth I t0 lim fun n => (dd n).1
  have d2 : H.form D (κ 0) = 0 := Tκ.orth I t0 lim fun n => (dd n).2
  -- the projection is orthogonal to the rest
  have h4 : H.form m (ρ 0 - m) = 0 := h2 m hm h1
  have mm : m + m = ρ 0 + κ 0 + D := by rw [hD]; abel
  have h5 : H.form D D = 0 := by
    have e1 : H.form (m + m) ((ρ 0 - m) + (ρ 0 - m)) = 0 := by rw [H.add_right, H.add_left, h4]; simp
    have e2 : (ρ 0 - m) + (ρ 0 - m) = ρ 0 - κ 0 - D := by
      have : (ρ 0 - m) + (ρ 0 - m) = ρ 0 + ρ 0 - (m + m) := by abel
      rw [this, mm]; abel
    have g1 : H.form (ρ 0) (ρ 0) = rk (t 0 ^ 2) := Tρ.gram le_rfl
    have g2 : H.form (κ 0) (κ 0) = rk (t 0 ^ 2) := Tκ.gram le_rfl
    rw [mm, e2, H.sub_right, H.sub_right, H.add_left, H.add_left, H.add_left, H.add_left, H.add_left, H.add_left, g1, g2, d1, d2,
      o, o', H.symm0 d1, H.symm0 d2] at e1
    simp only [add_zero, zero_add, sub_self, zero_sub, neg_eq_zero] at e1
    exact e1
  have D0 := H.aniso _ h5
  rw [D0, add_zero] at mm
  have : κ 0 = m + m - ρ 0 := by rw [mm]; abel
  rw [this]; exact H₀.sub_mem (H₀.add_mem hm hm) g

include I in
/-- **the remainders of a vector** with respect to a sequence of vectors that come near to it -/
theorem exists_tail {H₀ : Submodule Kᵐᵒᵖ V} (dense : ∀ v, ∀ ε > 0, ∃ h ∈ H₀, H.len (v - h) < ε) {v : V} (hv : v ∉ H₀) :
    ∃ (t : ℕ → ℝ) (r : ℕ → V), r 0 = v ∧ (∀ n, 0 < t n) ∧ StrictAnti t ∧ Tendsto t atTop (𝓝 0) ∧ H.Tail t r ∧
      ∀ n, r n - r (n + 1) ∈ H₀ := by
  choose h hh hl using fun n : ℕ => dense v (1 / (n + 1)) (by positivity)
  -- the projections on the spans
  let P : ℕ → Submodule Kᵐᵒᵖ V := fun n => Submodule.span Kᵐᵒᵖ (h '' {i | i < n})
  have fg : ∀ n, (P n).FG := fun n => Submodule.fg_span ((Set.finite_lt_nat n).image h)
  choose p hp hp' using fun n => H.exists_proj (fg n) v
  have mono : ∀ {m n}, m ≤ n → P m ≤ P n := fun h => Submodule.span_mono (Set.image_mono fun i hi => lt_of_lt_of_le hi h)
  have PH : ∀ n, P n ≤ H₀ := fun n => Submodule.span_le.2 (by rintro _ ⟨i, -, rfl⟩; exact hh i)
  have p0 : p 0 = 0 := by
    have : P 0 = ⊥ := by
      show Submodule.span _ _ = _
      have : {i : ℕ | i < 0} = ∅ := by ext i; simp
      rw [this, Set.image_empty, Submodule.span_empty]
    have h1 := hp 0
    rw [this] at h1; exact (Submodule.mem_bot _).1 h1
  let r : ℕ → V := fun n => v - p n
  let t : ℕ → ℝ := fun n => H.len (r n)
  have T : H.Tail t r := ⟨fun {m n} mn => by
    have h1 : r m = r n + (p n - p m) := by show v - p m = v - p n + _; abel
    have h2 : H.form (p n - p m) (r n) = 0 := hp' n _ ((P n).sub_mem (hp n) (mono mn (hp m)))
    rw [h1, H.add_left, h2, add_zero]; exact q_eq I _⟩
  have r0 : ∀ n, r n ≠ 0 := fun n k => hv (by
    have : v = p n := sub_eq_zero.1 k
    rw [this]; exact PH n (hp n))
  have tpos : ∀ n, 0 < t n := fun n => len_pos I (r0 n)
  -- the projection is the nearest vector
  have near : ∀ n, ∀ x ∈ P n, t n ≤ H.len (v - x) := by
    intro n x hx
    have h1 : v - x = r n + (p n - x) := by show _ = v - p n + _; abel
    have h2 : H.form (r n) (p n - x) = 0 := H.symm0 (hp' n _ ((P n).sub_mem (hp n) hx))
    have h3 : H.len (v - x) ^ 2 = t n ^ 2 + H.len (p n - x) ^ 2 := by
      apply rk_inj (K := K)
      rw [← q_eq I, h1, H.q_add h2, q_eq I, q_eq I]; exact (map_add (algebraMap ℝ K) _ _).symm
    exact le_of_sq_le_sq (by linarith [sq_nonneg (H.len (p n - x))]) (len_nonneg _)
  have anti : Antitone t := fun m n mn => near n (p m) (mono mn (hp m))
  have lim : Tendsto t atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => (tpos n).le) (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.1 hn)
    have := (near (m + 1) (h m) (Submodule.subset_span ⟨m, Nat.lt_succ_self m, rfl⟩)).trans (hl m).le
    rw [Nat.succ_eq_add_one]; push_cast; exact this
  -- a subsequence that decreases strictly
  have next : ∀ n, ∃ m, n < m ∧ t m < t n := fun n => by
    obtain ⟨N, hN⟩ := (eventually_atTop.1 (lim.eventually (gt_mem_nhds (tpos n))))
    exact ⟨max N (n + 1), lt_of_lt_of_le (Nat.lt_succ_self n) (le_max_right _ _), hN _ (le_max_left _ _)⟩
  choose s hs1 hs2 using next
  let σ : ℕ → ℕ := fun k => Nat.rec 0 (fun _ n => s n) k
  have σs : ∀ k, σ (k + 1) = s (σ k) := fun _ => rfl
  have smono : StrictMono σ := strictMono_nat_of_lt_succ fun k => by rw [σs]; exact hs1 _
  refine ⟨fun k => t (σ k), fun k => r (σ k), by show v - p 0 = v; rw [p0, sub_zero], fun n => tpos _,
    strictAnti_nat_of_succ_lt fun k => by rw [σs]; exact hs2 _, lim.comp smono.tendsto_atTop,
    ⟨fun {m n} h => T.gram (smono.monotone h)⟩, fun n => ?_⟩
  have : r (σ n) - r (σ (n + 1)) = p (σ (n + 1)) - p (σ n) := by show v - _ - (v - _) = _; abel
  rw [this]; exact H₀.sub_mem (PH _ (hp _)) (PH _ (hp _))

include I in
/-- a series with given lengths whose sum is a multiple of `f 0`, for orthonormal vectors `f n` -/
theorem exists_series {H₀ : Submodule Kᵐᵒᵖ V} {t : ℕ → ℝ} (tpos : ∀ n, 0 < t n) (anti : Antitone t) {f : ℕ → V}
    (hf : ∀ n, f n ∈ H₀) (on : ∀ i j, H.form (f i) (f j) = if i = j then 1 else 0) :
    ∃ ρ : ℕ → V, H.Tail t ρ ∧ (∀ n, ρ n ∈ H₀) ∧ ∀ w, (∀ j, H.form w (f j) = 0) → ∀ n, H.form w (ρ n) = 0 := by
  let b : ℕ → ℝ := fun n => √(1 / t (n + 1) ^ 2 - 1 / t n ^ 2)
  have b2 : ∀ n, b n ^ 2 = 1 / t (n + 1) ^ 2 - 1 / t n ^ 2 := fun n => by
    refine Real.sq_sqrt ?_
    have h1 := tpos n; have h2 := tpos (n + 1)
    have := pow_le_pow_left₀ h2.le (anti (Nat.le_succ n)) 2
    rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) this
  -- `r (n + 1) = r n - f (n + 1) b n`
  let r : ℕ → V := fun n => Nat.rec (f 0 <• (rk (1 / t 0) : K)) (fun n v => v - f (n + 1) <• (rk (b n) : K)) n
  have rs : ∀ n, r (n + 1) = r n - f (n + 1) <• (rk (b n) : K) := fun _ => rfl
  have r00 : r 0 = f 0 <• (rk (1 / t 0) : K) := rfl
  have far : ∀ n j, n < j → H.form (r n) (f j) = 0 := by
    intro n
    induction n with
    | zero => intro j hj; rw [r00, H.smul_left, on, if_neg hj.ne, mul_zero]
    | succ n ih =>
      intro j hj
      rw [rs, H.sub_left, ih j (by omega), H.smul_left, on, if_neg (by omega), mul_zero, sub_zero]
  have mem : ∀ n, r n ∈ H₀ := by
    intro n
    induction n with
    | zero => exact H₀.smul_mem _ (hf 0)
    | succ n ih => rw [rs]; exact H₀.sub_mem ih (H₀.smul_mem _ (hf _))
  have perp : ∀ w, (∀ j, H.form w (f j) = 0) → ∀ n, H.form w (r n) = 0 := by
    intro w hw n
    induction n with
    | zero => rw [r00, H.smul_right, hw, zero_mul]
    | succ n ih => rw [rs, H.sub_right, ih, H.smul_right, hw, zero_mul, sub_zero]
  have diag : ∀ n, H.form (r n) (r n) = rk (1 / t n ^ 2) := by
    intro n
    induction n with
    | zero =>
      rw [r00, H.smul_left, H.smul_right, on, if_pos rfl, one_mul, star_rk, ← rk_mul]; congr 1; field_simp
    | succ n ih =>
      have h1 := far n (n + 1) (Nat.lt_succ_self n)
      rw [rs, H.sub_left, H.sub_right, H.sub_right, ih, H.smul_right, h1, H.smul_left, H.smul_left, H.smul_right, on, if_pos rfl,
        H.symm0 h1, star_rk]
      simp only [zero_mul, mul_zero, sub_zero, zero_sub, one_mul, sub_neg_eq_add]
      rw [← rk_mul]
      show algebraMap ℝ K _ + algebraMap ℝ K _ = algebraMap ℝ K _
      rw [← map_add]; congr 1; linarith [b2 n, pow_two (b n)]
  have gram : ∀ m k, H.form (r m) (r (m + k)) = rk (1 / t m ^ 2) := by
    intro m k
    induction k with
    | zero => exact diag m
    | succ k ih =>
      rw [← add_assoc, rs, H.sub_right, ih, H.smul_right, far m _ (by omega), zero_mul, sub_zero]
  refine ⟨fun n => r n <• (rk (t n ^ 2) : K), ⟨fun {m n} mn => ?_⟩, fun n => H₀.smul_mem _ (mem n), fun w hw n => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le mn
    rw [H.smul_left, H.smul_right, gram, star_rk, ← rk_mul, ← rk_mul]; congr 1
    have := tpos m
    field_simp
  · rw [H.smul_right, perp w hw, zero_mul]

include I in
/-- **The theorem of Amemiya and Araki** -/
theorem Projects.eq_top (com : H.Complete) {H₀ : Submodule Kᵐᵒᵖ V} (P : H.Projects H₀)
    (dense : ∀ v, ∀ ε > 0, ∃ h ∈ H₀, H.len (v - h) < ε) (v : V) : v ∈ H₀ := by
  by_contra hv
  obtain ⟨t, r, r0, tpos, santi, lim, T, hd⟩ := exists_tail I dense hv
  have anti := santi.antitone
  -- the parts, and their orthonormal multiples
  let d : ℕ → V := fun n => r n - r (n + 1)
  have dd : ∀ i j, H.form (d i) (d j) = if i = j then rk (t i ^ 2 - t (i + 1) ^ 2) else 0 := by
    intro i j
    show H.form (r i - r (i + 1)) (r j - r (j + 1)) = _
    rcases lt_trichotomy i j with h | h | h
    · rw [if_neg h.ne, H.sub_right, T.diff h, T.diff (h.trans (Nat.lt_succ_self j)), sub_zero]
    · subst h; rw [if_pos rfl, H.sub_right, T.diff' le_rfl, T.diff le_rfl, sub_zero]
    · rw [if_neg h.ne', H.sub_right, T.diff' h.le, T.diff' h, sub_self]
  have c0 : ∀ i, 0 < t i ^ 2 - t (i + 1) ^ 2 := fun i => by
    have := pow_lt_pow_left₀ (santi (Nat.lt_succ_self i)) (tpos _).le two_ne_zero
    simpa using this
  have dv : ∀ i, H.form (d i) v = rk (t i ^ 2 - t (i + 1) ^ 2) := fun i => by rw [← r0]; exact T.diff' (Nat.zero_le i)
  -- half of the series is in the space, for either half
  have half : ∀ (α β : ℕ → ℕ), Function.Injective α → Function.Injective β → (∀ i j, α i ≠ β j) →
      (∀ n k, k < α n → (∃ i < n, k = α i) ∨ ∃ i < n + 1, k = β i) → (∀ i, i ≤ α i) →
      ∃ q ∈ H₀, (∀ i, H.form (d (α i)) (v - q) = 0) ∧ (∀ i, H.form (d (β i)) q = 0) ∧
        ∀ x, (∀ i, H.form (d (α i)) x = 0) → H.form x q = 0 := by
    intro α β hα hβ ab cover le
    obtain ⟨p, q, e, h1, h2⟩ := split I com (Set.range fun i => d (α i)) v
    have h1 : ∀ i, H.form (d (α i)) p = 0 := fun i => h1 _ ⟨i, rfl⟩
    have h2 : ∀ x, (∀ i, H.form (d (α i)) x = 0) → H.form x q = 0 := fun x hx => h2 x (by rintro _ ⟨i, rfl⟩; exact hx i)
    have qv : ∀ i, H.form (d (α i)) q = rk (t (α i) ^ 2 - t (α i + 1) ^ 2) := fun i => by
      rw [← dv, e, H.add_right, h1, zero_add]
    have βq : ∀ i, H.form (d (β i)) q = 0 := fun i => h2 _ fun j => by rw [dd, if_neg (ab j i)]
    refine ⟨q, ?_, fun i => by rw [e, add_sub_cancel_right, h1], βq, h2⟩
    -- the remainders of `q`
    let κ : ℕ → V := fun n => q - ∑ i ∈ Finset.range n, d (α i)
    have κd : ∀ n, κ n - κ (n + 1) = d (α n) := fun n => by
      show q - _ - (q - _) = _; rw [Finset.sum_range_succ]; abel
    have fd : ∀ n i, i < n → H.form (d (α i)) (κ n) = 0 := by
      intro n i hi
      show H.form _ (q - _) = 0
      rw [H.sub_right, qv, H.form_sum_right, Finset.sum_eq_single i]
      · rw [dd, if_pos rfl, sub_self]
      · intro j _ ji; rw [dd, if_neg fun k => ji (hα k).symm]
      · intro h; exact absurd (Finset.mem_range.2 hi) h
    have fd' : ∀ n i, n ≤ i → H.form (d (α i)) (κ n) = rk (t (α i) ^ 2 - t (α i + 1) ^ 2) := by
      intro n i hi
      show H.form _ (q - _) = _
      rw [H.sub_right, qv, H.form_sum_right, Finset.sum_eq_zero, sub_zero]
      intro j hj; rw [dd, if_neg fun k => ?_]
      have := hα k; have := Finset.mem_range.1 hj; omega
    let u : ℕ → ℝ := fun n => H.len (κ n)
    have κstep : ∀ m k, H.form (κ m) (κ (m + k)) = H.form (κ (m + k)) (κ (m + k)) := by
      intro m k
      have : κ m = κ (m + k) + ∑ i ∈ Finset.range k, d (α (m + i)) := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, ← add_assoc m k 1]
          have := κd (m + k)
          rw [ih]
          have e1 : κ (m + k) = κ (m + k + 1) + d (α (m + k)) := by rw [← this]; abel
          nth_rw 1 [e1]; abel
      rw [this, H.add_left, H.form_sum_left, Finset.sum_eq_zero, add_zero]
      intro i hi; exact fd _ _ (by have := Finset.mem_range.1 hi; omega)
    have Tκ : H.Tail u κ := ⟨fun {m n} mn => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le mn
      rw [κstep]; exact q_eq I _⟩
    have κ0 : ∀ n, κ n ≠ 0 := fun n k => by
      have := fd' n n le_rfl
      rw [k, H.zero_right] at this
      exact rk_ne (c0 (α n)).ne' this.symm
    have upos : ∀ n, 0 < u n := fun n => len_pos I (κ0 n)
    have uanti : Antitone u := antitone_nat_of_succ_le fun n => by
      have h3 : H.len (κ n) ^ 2 = H.len (κ (n + 1)) ^ 2 + H.len (d (α n)) ^ 2 := by
        apply rk_inj (K := K)
        have e1 : κ n = κ (n + 1) + d (α n) := by rw [← κd n]; abel
        rw [← q_eq I, e1, H.q_add (H.symm0 (fd _ _ (Nat.lt_succ_self n))), q_eq I, q_eq I]
        exact (map_add (algebraMap ℝ K) _ _).symm
      exact le_of_sq_le_sq (by linarith [sq_nonneg (H.len (d (α n)))]) (len_nonneg _)
    -- they are shorter than remainders of `v`
    have short : ∀ n, u n ≤ t (α n) := by
      intro n
      -- the remainder of `v` after all parts with `α i`, `i < n`, and the parts with `β i` before them
      have ex : ∃ w, r (α n) = κ n + w ∧ H.form w (κ n) = 0 := by
        refine ⟨r (α n) - κ n, by abel, ?_⟩
        -- `r (α n) - κ n` is orthogonal to all `d (α i)`
        have o1 : ∀ i, H.form (d (α i)) (r (α n) - κ n) = 0 := by
          intro i
          rw [H.sub_right]
          by_cases hi : i < n
          · -- then `α i < α n` or not
            rw [fd n i hi, sub_zero]
            by_cases c : α i < α n
            · exact T.diff c
            · exfalso
              push Not at c
              have := (cover i (α n) (lt_of_le_of_ne c fun k => absurd (hα k) (by omega)))
              rcases this with ⟨j, hj, k⟩ | ⟨j, hj, k⟩
              · have := hα k; omega
              · exact ab _ _ k
          · push Not at hi
            rw [fd' n i hi]
            by_cases c : α n ≤ α i
            · have := T.diff' c
              show H.form (r (α i) - r (α i + 1)) (r (α n)) - _ = 0
              rw [this, sub_self]
            · exfalso
              push Not at c
              rcases cover n (α i) c with ⟨j, hj, k⟩ | ⟨j, hj, k⟩
              · have := hα k; omega
              · exact ab _ _ k
        have o2 := h2 _ o1
        have : κ n = q - ∑ i ∈ Finset.range n, d (α i) := rfl
        rw [this, H.sub_right]
        rw [this] at o2 o1
        rw [o2, H.form_sum_right, Finset.sum_eq_zero, sub_zero]
        intro i _; exact H.symm0 (o1 i)
      obtain ⟨w, e1, e2⟩ := ex
      have h3 : t (α n) ^ 2 = u n ^ 2 + H.len w ^ 2 := by
        rw [← T.len I (fun n => (tpos n).le)]
        apply rk_inj (K := K)
        rw [← q_eq I, e1, H.q_add (H.symm0 e2), q_eq I, q_eq I]; exact (map_add (algebraMap ℝ K) _ _).symm
      exact le_of_sq_le_sq (by linarith [sq_nonneg (H.len w)]) (tpos _).le
    have ulim : Tendsto u atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (upos n).le) (fun n => (short n).trans (anti (le n))) lim
    -- the other half gives the orthonormal vectors
    let f : ℕ → V := fun i => d (β i) <• (rk (H.len (d (β i)))⁻¹ : K)
    have ln : ∀ i, H.len (d (β i)) ^ 2 = t (β i) ^ 2 - t (β i + 1) ^ 2 := fun i => by
      apply rk_inj (K := K); rw [← q_eq I]; exact (dd _ _).trans (if_pos rfl)
    have lpos : ∀ i, 0 < H.len (d (β i)) := fun i => by
      refine lt_of_le_of_ne (len_nonneg _) fun k => ?_
      have := ln i; rw [← k] at this
      have := c0 (β i); linarith [zero_pow (M₀ := ℝ) two_ne_zero]
    have on : ∀ i j, H.form (f i) (f j) = if i = j then 1 else 0 := by
      intro i j
      show H.form (_ <• _) (_ <• _) = _
      rw [H.smul_left, H.smul_right, dd, star_rk]
      by_cases h : i = j
      · subst h
        rw [if_pos rfl, if_pos rfl, ← ln, ← rk_mul, ← rk_mul, ← rk_one]; congr 1
        have := (lpos i).ne'; field_simp
      · rw [if_neg fun k => h (hβ k), if_neg h, zero_mul, mul_zero]
    obtain ⟨ρ, Tρ, hρ, perp⟩ := exists_series I (H₀ := H₀) upos uanti (f := f) (fun i => H₀.smul_mem _ (hd _)) on
    have κf : ∀ n j, H.form (κ n) (f j) = 0 := by
      intro n j
      show H.form _ (_ <• _) = 0
      rw [H.smul_right]
      have : H.form (d (β j)) (κ n) = 0 := by
        show H.form _ (q - _) = 0
        rw [H.sub_right, βq, H.form_sum_right, Finset.sum_eq_zero, sub_zero]
        intro i _; rw [dd, if_neg fun k => ab i j k.symm]
      rw [H.symm0 this, zero_mul]
    have := P.sum I (fun n => (upos n).le) ulim Tκ Tρ (fun m n => perp _ (κf m) n) (fun n => by rw [κd]; exact hd _)
      (fun n => H₀.sub_mem (hρ _) (hρ _)) (hρ 0)
    have e0 : κ 0 = q := by show q - _ = q; simp
    rwa [e0] at this
  -- even and odd parts
  obtain ⟨q, hq, a1, a2, a3⟩ := half (fun i => 2 * i) (fun i => 2 * i + 1) (fun i j h => by simpa using h)
    (fun i j h => by simpa using h) (fun i j => by omega) (fun n k h => by
      rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
      · by_cases hi : i < n
        · exact Or.inl ⟨i, hi, rfl⟩
        · omega
      · exact Or.inr ⟨i, by omega, rfl⟩) (fun i => by show i ≤ 2 * i; omega)
  obtain ⟨q', hq', b1, b2, b3⟩ := half (fun i => 2 * i + 1) (fun i => 2 * i) (fun i j h => by simpa using h)
    (fun i j h => by simpa using h) (fun i j => by omega) (fun n k h => by
      rcases Nat.even_or_odd' k with ⟨i, rfl | rfl⟩
      · exact Or.inr ⟨i, by omega, rfl⟩
      · by_cases hi : i < n
        · exact Or.inl ⟨i, hi, rfl⟩
        · omega) (fun i => by show i ≤ 2 * i + 1; omega)
  -- the rest is orthogonal to all parts
  set w := v - q - q' with hw
  have w0 : ∀ n, H.form w (r n - r (n + 1)) = 0 := by
    intro n
    apply H.symm0
    show H.form (d n) w = 0
    rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
    · rw [hw, H.sub_right, a1, b2, sub_zero]
    · have : v - q - q' = v - q' - q := by abel
      rw [hw, this, H.sub_right, b1, a2, sub_zero]
  have w1 := T.orth I (fun n => (tpos n).le) lim w0
  rw [r0] at w1
  have w2 : H.form w q = 0 := a3 w fun i => H.symm0 (w0 _)
  have w3 : H.form w q' = 0 := b3 w fun i => H.symm0 (w0 _)
  have w4 : w = 0 := H.aniso _ (by
    have : H.form w w = H.form w v - H.form w q - H.form w q' := by nth_rw 2 [hw]; rw [H.sub_right, H.sub_right]
    rw [this, w1, w2, w3]; simp)
  apply hv
  have : v = q + q' := by have := w4; rw [hw, sub_sub, sub_eq_zero] at this; exact this
  rw [this]; exact H₀.add_mem hq hq'

end ChainLaw.Herm
