import Geometry.Proofs.Spaces.Gauges

/-!
# Transition possibilities

`Geometry.gauge_gives_possibility` and `Geometry.possibility_has_gauge`; and weights with a non-archimedean
scale are gauges (`Geometry.non_archimedean`).
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

namespace Herm

local notation "mx" => Max.max (α := ℝ)

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
variable {H : Herm D V} {N : V → ℝ} {c : D → ℝ}

/-- the logarithms of the values of the scale -/
def logs [Nontrivial V] (W : H.IsWeight N c) : AddSubgroup ℝ where
  carrier := {t | ∃ l, l ≠ 0 ∧ t = Real.log (c l)}
  add_mem' := by
    rintro _ _ ⟨l, l0, rfl⟩ ⟨m, m0, rfl⟩
    exact ⟨l * m, mul_ne_zero l0 m0, by rw [W.scale_mul, Real.log_mul (W.scale_pos l0).ne' (W.scale_pos m0).ne']⟩
  zero_mem' := ⟨1, one_ne_zero, by rw [W.scale_one, Real.log_one]⟩
  neg_mem' := by
    rintro _ ⟨l, l0, rfl⟩
    exact ⟨l⁻¹, inv_ne_zero l0, by rw [W.scale_inv l0, Real.log_inv]⟩

section three

variable (G : H.IsGauge N c) {e₁ e₂ e₃ : V} (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0) (h₃ : e₃ ≠ 0) (o₁₂ : H.form e₁ e₂ = 0)
  (o₁₃ : H.form e₁ e₃ = 0) (o₂₃ : H.form e₂ e₃ = 0)

include G h₁ h₂ h₃ o₁₂ o₁₃ o₂₃

/-- **Two orthogonal vectors at which the values of the form have nearly the same size** -/
theorem near_pair {η : ℝ} (hη : 0 < η) : ∃ a b : V, a ≠ 0 ∧ b ≠ 0 ∧ H.form a b = 0 ∧
    |Real.log (c ((H.q b)⁻¹ * H.q a))| < η := by
  have : Nontrivial V := ⟨e₁, 0, h₁⟩
  have W := G.toIsWeight
  have st := gauge_star G h₁ h₂ o₁₂
  -- the value after a scaling
  have val : ∀ {a b : V} {l : D}, a ≠ 0 → b ≠ 0 → l ≠ 0 → Real.log (c ((H.q (b <• l))⁻¹ * H.q a)) =
      Real.log (c (H.q a)) - Real.log (c (H.q b)) - 2 * Real.log (c l) := by
    intro a b l ha hb l0
    have qa := H.q_ne ha
    have qb := H.q_ne hb
    have cl := (W.scale_pos l0).ne'
    have cb := (W.scale_pos qb).ne'
    rw [H.q_smul, W.scale_mul, W.scale_inv (mul_ne_zero (mul_ne_zero (star_ne_zero.2 l0) qb) l0), W.scale_mul, W.scale_mul,
      st, Real.log_mul (inv_ne_zero (mul_ne_zero (mul_ne_zero cl cb) cl)) (W.scale_pos qa).ne', Real.log_inv,
      Real.log_mul (mul_ne_zero cl cb) cl, Real.log_mul cl cb]
    ring
  have mem : ∀ {a : V}, a ≠ 0 → Real.log (c (H.q a)) ∈ logs W := fun {a} ha => ⟨H.q a, H.q_ne ha, rfl⟩
  have fin : ∀ {a b : V} {l : D}, a ≠ 0 → b ≠ 0 → l ≠ 0 → H.form a b = 0 →
      |Real.log (c (H.q a)) - Real.log (c (H.q b)) - 2 * Real.log (c l)| < η →
      ∃ a b : V, a ≠ 0 ∧ b ≠ 0 ∧ H.form a b = 0 ∧ |Real.log (c ((H.q b)⁻¹ * H.q a))| < η := by
    intro a b l ha hb l0 ab h
    exact ⟨a, b <• l, ha, smul_ne hb l0, by rw [H.smul_right, ab, zero_mul], by rw [val ha hb l0]; exact h⟩
  rcases (logs W).dense_or_cyclic with d | ⟨g, hg⟩
  · obtain ⟨t, ht, l, l0, rfl⟩ := Metric.dense_iff.1 d ((Real.log (c (H.q e₁)) - Real.log (c (H.q e₂))) / 2) (η / 2) (by linarith)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
    refine fin h₁ h₂ l0 o₁₂ ?_
    rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  · have k : ∀ {a : V}, a ≠ 0 → ∃ n : ℤ, n • g = Real.log (c (H.q a)) := fun ha => by
      have := mem ha; rw [hg, AddSubgroup.mem_closure_singleton] at this; exact this
    have sc : ∀ m : ℤ, ∃ l : D, l ≠ 0 ∧ m • g = Real.log (c l) := fun m => by
      have : m • g ∈ logs W := by rw [hg, AddSubgroup.mem_closure_singleton]; exact ⟨m, rfl⟩
      exact this
    obtain ⟨n₁, k₁⟩ := k h₁
    obtain ⟨n₂, k₂⟩ := k h₂
    obtain ⟨n₃, k₃⟩ := k h₃
    have par : (∃ m, n₁ - n₂ = 2 * m) ∨ (∃ m, n₁ - n₃ = 2 * m) ∨ ∃ m, n₂ - n₃ = 2 * m := by
      rcases Int.emod_two_eq_zero_or_one n₁ with a | a <;> rcases Int.emod_two_eq_zero_or_one n₂ with b | b <;>
        rcases Int.emod_two_eq_zero_or_one n₃ with d | d <;>
        first
          | exact Or.inl ⟨(n₁ - n₂) / 2, by omega⟩
          | exact Or.inr (Or.inl ⟨(n₁ - n₃) / 2, by omega⟩)
          | exact Or.inr (Or.inr ⟨(n₂ - n₃) / 2, by omega⟩)
    have use : ∀ {a b : V} {n n' m : ℤ}, a ≠ 0 → b ≠ 0 → H.form a b = 0 → n • g = Real.log (c (H.q a)) →
        n' • g = Real.log (c (H.q b)) → n - n' = 2 * m →
        ∃ a b : V, a ≠ 0 ∧ b ≠ 0 ∧ H.form a b = 0 ∧ |Real.log (c ((H.q b)⁻¹ * H.q a))| < η := by
      intro a b n n' m ha hb ab e e' h
      obtain ⟨l, l0, hl⟩ := sc m
      refine fin ha hb l0 ab ?_
      rw [← e, ← e', ← hl, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul]
      have : ((n : ℝ) - n') = 2 * m := by exact_mod_cast h
      have : (n : ℝ) * g - n' * g - 2 * (m * g) = 0 := by linear_combination g * this
      rw [this, abs_zero]; exact hη
    rcases par with ⟨m, h⟩ | ⟨m, h⟩ | ⟨m, h⟩
    · exact use h₁ h₂ o₁₂ k₁ k₂ h
    · exact use h₁ h₃ o₁₃ k₁ k₃ h
    · exact use h₂ h₃ o₂₃ k₂ k₃ h

/-- **`Geometry.scale_of_a_gauge`**: the scale of a gauge is a non-archimedean absolute value. -/
theorem gauge_nonarch : IsNonarch c := by
  have : Nontrivial V := ⟨e₁, 0, h₁⟩
  have W := G.toIsWeight
  refine ⟨W.scale_nonneg, fun a => W.scale_zero_iff, W.scale_mul, fun l m => ?_⟩
  set M := mx (c l) (c m) with hM
  have M0 : 0 ≤ M := (W.scale_nonneg _).trans (le_max_left _ _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- a factor near to one
  set δ := min 1 (ε / (3 * M + 1)) with hδ
  have δ0 : 0 < δ := lt_min one_pos (by positivity)
  have δ1 : δ ≤ 1 := min_le_left _ _
  have δ2 : δ * (3 * M + 1) ≤ ε := by
    have : δ ≤ ε / (3 * M + 1) := min_le_right _ _
    rwa [le_div_iff₀ (by positivity)] at this
  obtain ⟨a, b, ha, hb, ab, h⟩ := near_pair G h₁ h₂ h₃ o₁₂ o₁₃ o₂₃ (η := Real.log (1 + δ)) (Real.log_pos (by linarith))
  have ck : 0 < c ((H.q b)⁻¹ * H.q a) := W.scale_pos (mul_ne_zero (inv_ne_zero (H.q_ne hb)) (H.q_ne ha))
  rw [abs_lt] at h
  have k1 : c ((H.q b)⁻¹ * H.q a) ≤ 1 + δ := ((Real.log_lt_log_iff ck (by linarith)).1 h.2).le
  have k2 : 1 ≤ (1 + δ) * c ((H.q b)⁻¹ * H.q a) := by
    have : Real.log (1 + δ)⁻¹ < Real.log (c ((H.q b)⁻¹ * H.q a)) := by rw [Real.log_inv]; exact h.1
    have := (Real.log_lt_log_iff (by positivity) ck).1 this
    rw [inv_lt_iff_one_lt_mul₀ (by positivity)] at this; linarith
  have := gauge_add_near G ha hb ab (by linarith) k1 k2 l m
  refine this.trans ?_
  rw [← hM]
  nlinarith [mul_nonneg M0 δ0.le, mul_nonneg M0 (mul_nonneg δ0.le (sub_nonneg.2 δ1))]

/-- the inequality of Cauchy and Schwarz for the scale -/
theorem gauge_cs (u w : V) : c (H.form u w) ^ 2 ≤ c (H.q u) * c (H.q w) := by
  have : Nontrivial V := ⟨e₁, 0, h₁⟩
  have W := G.toIsWeight
  have st := gauge_star G h₁ h₂ o₁₂
  by_cases hu : u = 0
  · subst hu
    rw [H.zero_left, W.scale_zero, zero_pow two_ne_zero]
    exact mul_nonneg (W.scale_nonneg _) (W.scale_nonneg _)
  by_cases hw : w = 0
  · subst hw
    rw [H.zero_right, W.scale_zero, zero_pow two_ne_zero]
    exact mul_nonneg (W.scale_nonneg _) (W.scale_nonneg _)
  have p1 := gauge_proj G hu w
  have p2 := gauge_proj G hw u
  have cu := W.scale_pos (H.q_ne hu)
  have cw := W.scale_pos (H.q_ne hw)
  have nu := W.pos hu
  have nw := W.pos hw
  unfold co at p1 p2
  rw [W.scale_mul, W.scale_inv (H.q_ne hu)] at p1
  rw [W.scale_mul, W.scale_inv (H.q_ne hw), H.symm u w, st] at p2
  set x := c (H.form u w)
  have x0 : 0 ≤ x := W.scale_nonneg _
  have := mul_le_mul p1 p2 (by positivity) nw.le
  have e : N u * ((c (H.q u))⁻¹ * x) * (N w * ((c (H.q w))⁻¹ * x)) = N w * N u * (x ^ 2 / (c (H.q u) * c (H.q w))) := by
    field_simp
  rw [e] at this
  have := le_of_mul_le_mul_left (this.trans_eq (mul_one _).symm) (by positivity)
  rwa [div_le_one (by positivity)] at this

/-- **the inequality of the maximum for the gauge itself** -/
theorem gauge_add (u w : V) : N (u + w) ≤ mx (N u) (N w) := by
  have : Nontrivial V := ⟨e₁, 0, h₁⟩
  have W := G.toIsWeight
  have A := gauge_nonarch G h₁ h₂ h₃ o₁₂ o₁₃ o₂₃
  by_cases hu : u = 0
  · rw [hu, zero_add]; exact le_max_right _ _
  set α := H.co u w
  set w' := w - u <• α with hw'
  have o : H.form u w' = 0 := H.form_co hu w
  have e1 : u + w = u <• (1 + α) + w' := by
    rw [hw', MulOpposite.op_add, add_smul, MulOpposite.op_one, one_smul]; abel
  have e2 : N w = mx (N (u <• α)) (N w') := by
    rw [← G.max _ _ (by rw [H.smul_left, o, mul_zero])]; congr 1; rw [hw']; abel
  rw [e1, G.max _ _ (by rw [H.smul_left, o, mul_zero]), W.scale]
  refine max_le ?_ (le_max_of_le_right (by rw [e2]; exact le_max_right _ _))
  have h1 := mul_le_mul_of_nonneg_left (A.add 1 α) (W.nonneg u)
  rw [W.scale_one, mul_max_of_nonneg _ _ (W.nonneg u), mul_one] at h1
  refine h1.trans (max_le (le_max_left _ _) (le_max_of_le_right ?_))
  rw [e2, W.scale]; exact le_max_left _ _

omit h₃ o₁₃ o₂₃ in
/-- **`Geometry.trivial_scale`**: with a trivial scale the gauge is constant. -/
theorem gauge_trivial (tr : IsTrivialScale c) {u w : V} (hu : u ≠ 0) (hw : w ≠ 0) (exists_perp : ∀ u : V, ∃ t, t ≠ 0 ∧ H.form u t = 0) :
    N u = N w := by
  have : Nontrivial V := ⟨e₁, 0, h₁⟩
  have W := G.toIsWeight
  -- orthogonal vectors
  have orth : ∀ {a b : V}, a ≠ 0 → b ≠ 0 → H.form a b = 0 → N a ≤ N b := by
    intro a b ha hb ab
    by_contra lt
    push Not at lt
    obtain ⟨-, h1, h2⟩ := gauge_pair G ha hb ab
    have k0 : (H.q b)⁻¹ * H.q a ≠ 0 := mul_ne_zero (inv_ne_zero (H.q_ne hb)) (H.q_ne ha)
    rw [tr _ k0, max_self, mul_one] at h2
    rw [le_div_iff₀ (W.pos ha), one_mul] at h2
    exact absurd lt (not_lt.2 h2)
  have orth' : ∀ {a b : V}, a ≠ 0 → b ≠ 0 → H.form a b = 0 → N a = N b := fun ha hb ab =>
    le_antisymm (orth ha hb ab) (orth hb ha (H.symm0 ab))
  -- the general case: `w = u α + w'`
  set α := H.co u w
  set w' := w - u <• α with hw'
  have o : H.form u w' = 0 := H.form_co hu w
  have e : w = u <• α + w' := by rw [hw']; abel
  have nu : ∀ {a : D}, a ≠ 0 → N (u <• a) = N u := fun ha => by rw [W.scale, tr _ ha, mul_one]
  by_cases w0 : w' = 0
  · have α0 : α ≠ 0 := fun h => hw (by rw [e, w0, h, smul_zero', add_zero])
    rw [e, w0, add_zero, nu α0]
  · have h1 := orth' hu w0 o
    rw [e, G.max _ _ (by rw [H.smul_left, o, mul_zero]), ← h1]
    by_cases α0 : α = 0
    · rw [α0, smul_zero', (W.zero_iff 0).2 rfl, max_eq_right (W.nonneg u)]
    · rw [nu α0, max_self]

end three

/-! ### Maps and their gauges -/

variable {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ} [FiniteDimensional Dᵐᵒᵖ V]

/-- three orthogonal vectors -/
theorem exists_three (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) : ∃ e₁ e₂ e₃ : V, e₁ ≠ 0 ∧ e₂ ≠ 0 ∧ e₃ ≠ 0 ∧ H.form e₁ e₂ = 0 ∧
    H.form e₁ e₃ = 0 ∧ H.form e₂ e₃ = 0 := by
  have big := H.big_of_dim dim
  obtain ⟨a, ha, -⟩ := big 0 0
  obtain ⟨b, hb, ab, -⟩ := big a a
  obtain ⟨d, hd, ad, bd⟩ := big a b
  exact ⟨a, b, d, ha, hb, hd, ab, ad, bd⟩

/-- **`Geometry.gauge_gives_possibility`**: a gauge gives a transition possibility. -/
theorem IsGauge.possibility (G : H.IsGauge N c) : ∃ p, H.Reads N p ∧ H.ortho.IsPossibility p := by
  obtain ⟨p, h, w⟩ := G.toIsWeight.weighting
  have W := G.toIsWeight
  refine ⟨p, h, w.nonneg, ?_, w.zero_iff, fun x P => ?_, w.chain⟩
  · refine (h.le_one_iff W).2 fun u w uw => ?_
    rw [G.max _ _ uw]; exact le_max_left _ _
  · obtain ⟨v, hv, rfl⟩ := exists_line x
    obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
    have n0 := W.pos hv
    have e : N v = mx (N u) (N (v - u)) := by
      rw [← G.max _ _ (hu.2 u hu.1), add_sub_cancel]
    have h1 := h v hv P u hu
    have h2 := h v hv (H.ortho.perp P) (v - u) hu.perp
    rw [h1, h2, max_div_div_right n0.le, ← e, div_self n0.ne']

/-- **`Geometry.possibility_has_gauge`**: every transition possibility comes from a gauge. -/
theorem exists_gauge (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) (hp : H.ortho.IsPossibility p) :
    ∃ (N : V → ℝ) (c : D → ℝ), H.IsGauge N c ∧ H.Reads N p := by
  have w : H.ortho.IsWeighting p := ⟨hp.nonneg, hp.zero_iff, hp.chain⟩
  obtain ⟨N, c, W, h⟩ := exists_weight w dim
  refine ⟨N, c, ⟨W, fun u w uw => ?_⟩, h⟩
  by_cases hu : u = 0
  · rw [hu, zero_add, (W.zero_iff 0).2 rfl, max_eq_right (W.nonneg w)]
  have hs := sum_ne hu uw
  have pa : H.IsProj (line D u hu).1 (u + w) u := ⟨Submodule.mem_span_singleton_self u, by
    rw [add_sub_cancel_left]; exact H.mem_perp_span.2 uw⟩
  have h1 := h _ hs _ _ pa
  have h2 := h _ hs _ _ pa.perp
  have := hp.max (line D _ hs) (line D u hu).1
  rw [h1, show p (line D _ hs) (H.ortho.perp (line D u hu).1) = _ from h2, add_sub_cancel_left,
    max_div_div_right (W.nonneg _), div_eq_one_iff_eq (W.pos hs).ne'] at this
  exact this.symm

/-- **`Geometry.scale_of_a_gauge`**, all parts -/
theorem IsGauge.scale_props (G : H.IsGauge N c) (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) :
    IsNonarch c ∧ (∀ l, c (star l) = c l) ∧ (∀ u w, c (H.form u w) ^ 2 ≤ c (H.q u) * c (H.q w)) ∧
      ∀ u w, N (u + w) ≤ mx (N u) (N w) := by
  obtain ⟨a, b, d, ha, hb, hd, ab, ad, bd⟩ := exists_three (H := H) dim
  exact ⟨gauge_nonarch G ha hb hd ab ad bd, gauge_star G ha hb ab, gauge_cs G ha hb hd ab ad bd, gauge_add G ha hb hd ab ad bd⟩

/-- **`Geometry.trivial_scale`**: with a trivial scale the gauge is constant and the transition possibility is
    the support. -/
theorem IsGauge.support (G : H.IsGauge N c) (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) (tr : IsTrivialScale c) (h : H.Reads N p) :
    (∀ u w, u ≠ 0 → w ≠ 0 → N u = N w) ∧ H.ortho.IsSupport p := by
  obtain ⟨a, b, d, ha, hb, hd, ab, ad, bd⟩ := exists_three (H := H) dim
  have big := H.big_of_dim dim
  have const : ∀ u w, u ≠ 0 → w ≠ 0 → N u = N w := fun u w hu hw =>
    gauge_trivial G ha hb ab tr hu hw fun u => by obtain ⟨t, t0, h, -⟩ := big u u; exact ⟨t, t0, h⟩
  refine ⟨const, fun x P => ?_⟩
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
  have W := G.toIsWeight
  have k := H.line_perp hv hu
  constructor
  · intro l
    rw [h v hv P u hu, (W.zero_iff u).2 (k.1 l), zero_div]
  · intro l
    have u0 : u ≠ 0 := fun e => l (k.2 e)
    rw [h v hv P u hu, const u v u0 hv, div_self (W.pos hv).ne']

/-! ### Weights with a non-archimedean scale -/

/-- **`Geometry.non_archimedean`**: if `p'` has values in `[0, 1]` and its scale is non-archimedean, its weight
    is a gauge. -/
theorem IsWeight.gauge_of_nonarch (W : H.IsWeight N c) (A : IsNonarch c) (h : H.Reads N p) (le : ∀ x P, p x P ≤ 1) :
    H.IsGauge N c := by
  have le' := (h.le_one_iff W).1 le
  refine ⟨W, fun u w uw => ?_⟩
  by_cases hu : u = 0
  · rw [hu, zero_add, (W.zero_iff 0).2 rfl, max_eq_right (W.nonneg w)]
  by_cases hw : w = 0
  · rw [hw, add_zero, (W.zero_iff 0).2 rfl, max_eq_left (W.nonneg u)]
  have : Nontrivial V := ⟨u, 0, hu⟩
  have hs := sum_ne hu uw
  have wu := H.symm0 uw
  obtain ⟨a1, a2⟩ := W.le_scale le' uw hu
  obtain ⟨b1, b2⟩ := W.le_scale le' wu hw
  rw [add_comm w u] at b1 b2
  have cs := W.scale_pos (H.q_ne hs)
  have eq : c (H.q (u + w)) = mx (c (H.q u)) (c (H.q w)) := by
    refine le_antisymm ?_ (max_le a2 b2)
    rw [H.q_add uw]; exact A.add _ _
  have n1 := le' u w uw
  have n2 := le' w u wu
  rw [add_comm w u] at n2
  refine le_antisymm ?_ (max_le n1 n2)
  rcases le_total (c (H.q w)) (c (H.q u)) with l | l
  · rw [max_eq_left l] at eq
    rw [W.scale_mul, W.scale_inv (H.q_ne hs), eq, inv_mul_cancel₀ (by rw [← eq]; exact cs.ne'), mul_one] at a1
    exact le_max_of_le_left a1
  · rw [max_eq_right l] at eq
    rw [W.scale_mul, W.scale_inv (H.q_ne hs), eq, inv_mul_cancel₀ (by rw [← eq]; exact cs.ne'), mul_one] at b1
    exact le_max_of_le_right b1

end Herm

end ChainLaw
