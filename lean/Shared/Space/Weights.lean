import Mathlib.Algebra.Order.Positive.Field
import Shared.Space.Steps
import Shared.Words.Gauges

/-!
# The chain law makes a map a ratio of weights

`Geometry.size_gives_map`: a map
`p'` with (T1') and (T3) is `N(v_P)/N(v)` for a weight `N`, which it determines up to a factor.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

section lattice

variable {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} {p : Point L → L → ℝ}

theorem Ortho.foot_of_le {x P : L} (h : x ≤ P) (hx : x ⊔ O.perp P ≤ x ⊔ O.perp P) :
    x ≤ O.foot x P := le_inf le_sup_left h

end lattice

namespace Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
variable {H : Herm D V} [FiniteDimensional Dᵐᵒᵖ V]
variable {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ}

theorem exists_isProj (P : Submodule Dᵐᵒᵖ V) (v : V) : ∃ u, H.IsProj P v u :=
  H.exists_proj (IsNoetherian.noetherian P) v

theorem isProj_self {P : Submodule Dᵐᵒᵖ V} {v : V} (h : v ∈ P) : H.IsProj P v v :=
  ⟨h, by rw [sub_self]; exact Submodule.zero_mem _⟩

/-- the chain law in terms of vectors -/
theorem chain_vec (hp : H.ortho.Chain p) {v u : V} (hv : v ≠ 0) (hu : u ≠ 0)
    {P Q : Submodule Dᵐᵒᵖ V} (h : H.IsProj P v u) (hQ : Q ≤ P) :
    p (line D v hv) Q = p (line D v hv) P * p (line D u hu) Q :=
  hp _ P Q hQ (fun k => hu ((H.line_perp hv h).1 k)) _ (H.foot_line hv hu h).symm

variable (hp : H.ortho.IsWeighting p)

include hp

theorem w_self {v : V} (hv : v ≠ 0) {P : Submodule Dᵐᵒᵖ V} (h : v ∈ P) : p (line D v hv) P = 1 := by
  have h1 := chain_vec hp.chain hv hv (isProj_self h) (le_refl P)
  have h2 : p (line D v hv) P ≠ 0 := fun k =>
    hv ((H.line_perp hv (isProj_self h)).1 ((hp.zero_iff _ _).1 k))
  exact (mul_eq_left₀ h2).1 h1.symm

theorem w_pos {v u : V} (hv : v ≠ 0) {P : Submodule Dᵐᵒᵖ V} (h : H.IsProj P v u) (hu : u ≠ 0) :
    0 < p (line D v hv) P :=
  lt_of_le_of_ne (hp.nonneg _ _) fun k => hu ((H.line_perp hv h).1 ((hp.zero_iff _ _).1 k.symm))

/-- the value at `P` is the value at the line of the projection -/
theorem w_foot {v u : V} (hv : v ≠ 0) (hu : u ≠ 0) {P : Submodule Dᵐᵒᵖ V} (h : H.IsProj P v u) :
    p (line D v hv) (line D u hu).1 = p (line D v hv) P := by
  have h1 := chain_vec hp.chain hv hu h ((line_le hu).2 h.1)
  rwa [w_self hp hu (P := (line D u hu).1) (Submodule.mem_span_singleton_self u), mul_one] at h1

open Classical in
/-- the numbers of the steps, as elements of the group of the positive numbers -/
noncomputable def stepNum (_ : H.ortho.IsWeighting p) (u v : V) : {x : ℝ // 0 < x} :=
  if h : ∃ (hu : u ≠ 0) (hv : v ≠ 0), 0 < p (line D v hv) (line D u hu).1 then
    ⟨p (line D v h.2.1) (line D u h.1).1, h.2.2⟩ else 1

theorem pos_of_form {u v : V} (h : H.form u v ≠ 0) :
    0 < p (line D v (H.ne_right h)) (line D u (H.ne_left h)).1 :=
  w_pos hp _ (H.isProj_line (H.ne_left h) v) (smul_ne (H.ne_left h) (H.co_ne h))

theorem stepNum_eq {u v : V} (h : H.form u v ≠ 0) :
    ((stepNum hp u v : {x : ℝ // 0 < x}) : ℝ) = p (line D v (H.ne_right h)) (line D u (H.ne_left h)).1 := by
  unfold stepNum
  rw [dif_pos ⟨H.ne_left h, H.ne_right h, pos_of_form hp h⟩]

theorem stepNum_orth {u v : V} (h : H.form u v = 0) : stepNum hp u v = 1 := by
  unfold stepNum
  refine dif_neg ?_
  rintro ⟨hu, hv, k⟩
  refine k.ne' ((hp.zero_iff _ _).2 ?_)
  exact (line_le hv).2 (H.mem_perp_span.2 h)

theorem stepNum_steps : H.Steps (stepNum hp) where
  left u v a ha := by
    by_cases h : H.form u v = 0
    · rw [stepNum_orth hp h, stepNum_orth hp (by rw [H.smul_left, h, mul_zero])]
    · have h' : H.form (u <• a) v ≠ 0 := by
        rw [H.smul_left]; exact mul_ne_zero (star_ne_zero.2 ha) h
      refine Subtype.ext ?_
      rw [stepNum_eq hp h, stepNum_eq hp h', line_smul (H.ne_left h) ha]
  right u v a ha := by
    by_cases h : H.form u v = 0
    · rw [stepNum_orth hp h, stepNum_orth hp (by rw [H.smul_right, h, zero_mul])]
    · have h' : H.form u (v <• a) ≠ 0 := by
        rw [H.smul_right]; exact mul_ne_zero h ha
      refine Subtype.ext ?_
      rw [stepNum_eq hp h, stepNum_eq hp h', line_smul (H.ne_right h) ha]
  self u hu := by
    refine Subtype.ext ?_
    rw [stepNum_eq hp (H.q_ne hu)]
    exact w_self hp hu (Submodule.mem_span_singleton_self u)
  mid u f v h1 h2 h3 := by
    have hu := H.ne_left h1
    have hf := H.ne_right h1
    have fv : H.form f v ≠ 0 := by
      have : H.form f v = H.form f (v - f) + H.form f f := by rw [← H.add_right, sub_add_cancel]
      rw [this, h3, zero_add]; exact H.q_ne hf
    have uv : H.form u v ≠ 0 := by
      have : H.form u v = H.form u (v - f) + H.form u f := by rw [← H.add_right, sub_add_cancel]
      rw [this, h2, zero_add]; exact h1
    have hv := H.ne_right fv
    refine Subtype.ext ?_
    rw [Positive.val_mul, stepNum_eq hp uv, stepNum_eq hp h1, stepNum_eq hp fv]
    -- the plane of `u` and `f`
    set P : Submodule Dᵐᵒᵖ V := (line D u hu).1 ⊔ (line D f hf).1 with hP
    have fP : H.IsProj P v f := by
      refine ⟨(line_le hf).1 le_sup_right, fun w hw => ?_⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have k1 := H.smul_left u (v - f) a.unop
      have k2 := H.smul_left f (v - f) b.unop
      rw [MulOpposite.op_unop] at k1 k2
      rw [H.add_left, k1, k2, h2, h3, mul_zero, mul_zero, add_zero]
    rw [w_foot hp hv hf fP, mul_comm]
    exact chain_vec hp.chain hv hf fP le_sup_left

open Classical in
/-- **`Geometry.map_has_size`, existence.**  A map with (T1') and (T3) is a ratio of weights. -/
theorem exists_weight (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) :
    ∃ (N : V → ℝ) (c : D → ℝ), H.IsWeight N c ∧ H.Reads N p := by
  have big := H.big_of_dim dim
  obtain ⟨e, he, -⟩ := big 0 0
  obtain ⟨c, N, cmul, Nmul, -, -, val⟩ := (stepNum_steps hp).weights big he
  refine ⟨fun v => if v = 0 then 0 else (N v : ℝ), fun a => if a = 0 then 0 else (c a : ℝ),
    ⟨fun v => ?_, fun v => ?_, fun a => ?_, fun v a => ?_⟩, fun v hv P u h => ?_⟩
  · split_ifs
    · exact le_rfl
    · exact (N v).2.le
  · split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (N v).2.ne' h
  · split_ifs
    · exact le_rfl
    · exact (c a).2.le
  · by_cases hv : v = 0
    · rw [if_pos hv, zero_mul, if_pos (by rw [hv, smul_zero])]
    by_cases ha : a = 0
    · rw [if_pos ha, mul_zero, if_pos (by rw [ha, smul_zero'])]
    rw [if_neg hv, if_neg ha, if_neg (smul_ne hv ha), Nmul v a hv ha, Positive.val_mul]
  · show _ = (if u = 0 then (0 : ℝ) else (N u : ℝ)) / (if v = 0 then (0 : ℝ) else (N v : ℝ))
    rw [if_neg hv]
    by_cases hu : u = 0
    · rw [if_pos hu, zero_div]
      exact (hp.zero_iff _ _).2 ((H.line_perp hv h).2 hu)
    · rw [if_neg hu, ← w_foot hp hv hu h]
      have uv : H.form u v = H.form u u := by
        have k := h.2 u h.1
        rwa [H.sub_right, sub_eq_zero] at k
      have uv0 : H.form u v ≠ 0 := by rw [uv]; exact H.q_ne hu
      have co1 : H.co u v = 1 := by unfold co; rw [uv]; exact inv_mul_cancel₀ (H.q_ne hu)
      have k := congrArg Subtype.val (val u v uv0)
      rw [stepNum_eq hp uv0, co1, smul_one', Positive.val_mul, Positive.coe_inv] at k
      rw [k, div_eq_mul_inv]

end Herm

namespace Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
variable {H : Herm D V}
variable {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ}

namespace IsWeight

variable {N : V → ℝ} {c : D → ℝ} (W : H.IsWeight N c)

include W

theorem pos {v : V} (hv : v ≠ 0) : 0 < N v :=
  lt_of_le_of_ne (W.nonneg v) fun h => hv ((W.zero_iff v).1 h.symm)

theorem scale_mul [Nontrivial V] (a b : D) : c (a * b) = c a * c b := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 := W.scale v (a * b)
  rw [smul_mul, W.scale, W.scale, mul_assoc] at h1
  exact (mul_left_cancel₀ (W.pos hv).ne' h1).symm

theorem scale_one [Nontrivial V] : c 1 = 1 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 := W.scale v 1
  rw [smul_one'] at h1
  exact (mul_eq_left₀ (W.pos hv).ne').1 h1.symm

theorem scale_zero [Nontrivial V] : c 0 = 0 := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h1 := W.scale v 0
  rw [smul_zero', (W.zero_iff 0).2 rfl] at h1
  exact (mul_eq_zero.1 h1.symm).resolve_left (W.pos hv).ne'

theorem scale_pos [Nontrivial V] {a : D} (ha : a ≠ 0) : 0 < c a := by
  refine lt_of_le_of_ne (W.scale_nonneg a) fun h => ?_
  have := W.scale_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, W.scale_one, ← h, zero_mul] at this
  exact one_ne_zero this

theorem scale_zero_iff [Nontrivial V] {a : D} : c a = 0 ↔ a = 0 :=
  ⟨fun h => by by_contra ha; exact (W.scale_pos ha).ne' h, fun h => by rw [h, W.scale_zero]⟩

theorem scale_inv [Nontrivial V] {a : D} (ha : a ≠ 0) : c a⁻¹ = (c a)⁻¹ := by
  have := W.scale_mul a a⁻¹
  rw [mul_inv_cancel₀ ha, W.scale_one] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem scale_neg_one [Nontrivial V] : c (-1) = 1 := by
  have h := W.scale_mul (-1) (-1)
  rw [neg_one_mul, neg_neg, W.scale_one] at h
  have h0 := W.scale_nonneg (-1)
  nlinarith [sq_nonneg (c (-1) - 1)]

theorem scale_neg [Nontrivial V] (a : D) : c (-a) = c a := by
  rw [← neg_one_mul, W.scale_mul, W.scale_neg_one, one_mul]

/-- **`Geometry.size_gives_map`.**  The ratio of a weight is well defined and satisfies (T1') and (T3). -/
theorem weighting [FiniteDimensional Dᵐᵒᵖ V] : ∃ p, H.Reads N p ∧ H.ortho.IsWeighting p := by
  classical
  -- the ratio does not depend on the vector
  have indep : ∀ {v w u u' : V} (hv : v ≠ 0) (hw : w ≠ 0) {P : Submodule Dᵐᵒᵖ V},
      line D v hv = line D w hw → H.IsProj P v u → H.IsProj P w u' → N u / N v = N u' / N w := by
    intro v w u u' hv hw P h h1 h2
    obtain ⟨a, ha, rfl⟩ := line_eq hv hw h
    have : u = u' <• a := by
      refine IsProj.unique H h1 ⟨P.smul_mem _ h2.1, ?_⟩
      rw [← smul_sub]; exact (H.perp P).smul_mem _ h2.2
    have : Nontrivial V := ⟨w, 0, hw⟩
    rw [‹u = _›, W.scale, W.scale, mul_div_mul_right _ _ (W.scale_pos ha).ne']
  choose vec hvec hline using fun x : Point (Submodule Dᵐᵒᵖ V) => exists_line x
  choose pr hpr using fun (P : Submodule Dᵐᵒᵖ V) (v : V) => exists_isProj (H := H) P v
  let p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ := fun x P => N (pr P (vec x)) / N (vec x)
  have reads : H.Reads N p := fun v hv P u h =>
    indep (hvec _) hv (hline _).symm (hpr P _) h
  refine ⟨p, reads, fun x P => div_nonneg (W.nonneg _) (W.nonneg _), fun x P => ?_, ?_⟩
  · rw [H.ortho_perp, hline x, reads _ _ _ _ (hpr P (vec x)), H.line_perp (hvec x) (hpr P (vec x)),
      div_eq_zero_iff, W.zero_iff, W.zero_iff]
    exact or_iff_left (hvec x)
  · intro x P Q hQ hx y hy
    have ex := hline x
    have hu : pr P (vec x) ≠ 0 := fun h => hx (by
      have := (H.line_perp (hvec x) (hpr P (vec x))).2 h
      rwa [← ex] at this)
    have y' : y = line D _ hu := by
      refine Subtype.ext ?_
      have := H.foot_line (hvec x) hu (hpr P (vec x))
      rw [← ex] at this
      rw [hy, this]
    obtain ⟨w, hw⟩ := exists_isProj (H := H) Q (vec x)
    -- projecting twice
    have h2 : H.IsProj Q (pr P (vec x)) w := by
      refine ⟨hw.1, ?_⟩
      have e : pr P (vec x) - w = (vec x - w) - (vec x - pr P (vec x)) := by abel
      rw [e]
      exact (H.perp Q).sub_mem hw.2 (H.perp_anti hQ (hpr P (vec x)).2)
    have r1 := reads _ (hvec x) _ _ hw
    have r2 := reads _ (hvec x) _ _ (hpr P (vec x))
    rw [← ex] at r1 r2
    rw [y', r1, r2, reads _ hu _ _ h2, div_mul_div_cancel₀' (W.pos hu).ne']

omit W in
/-- **`Geometry.map_has_size`, uniqueness** up to a positive factor -/
theorem unique [FiniteDimensional Dᵐᵒᵖ V] (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) {N N' : V → ℝ}
    {c c' : D → ℝ} (W : H.IsWeight N c) (W' : H.IsWeight N' c') (h : H.Reads N p) (h' : H.Reads N' p) :
    ∃ r, 0 < r ∧ ∀ v, N' v = r * N v := by
  have big := H.big_of_dim dim
  -- two orthogonal vectors have the same quotient
  have perp : ∀ {a b : V}, a ≠ 0 → b ≠ 0 → H.form a b = 0 → N' a / N a = N' b / N b := by
    intro a b ha hb ab
    have hs : a + b ≠ 0 := fun k => by
      have : H.form a (a + b) = 0 := by rw [k, H.zero_right]
      rw [H.add_right, ab, add_zero] at this
      exact H.q_ne ha this
    have pa : H.IsProj (line D a ha).1 (a + b) a := ⟨Submodule.mem_span_singleton_self a, by
      rw [add_sub_cancel_left]; exact H.mem_perp_span.2 ab⟩
    have pb : H.IsProj (line D b hb).1 (a + b) b := ⟨Submodule.mem_span_singleton_self b, by
      rw [add_sub_cancel_right]; exact H.mem_perp_span.2 (H.symm0 ab)⟩
    have h1 := (h _ hs _ _ pa).symm.trans (h' _ hs _ _ pa)
    have h2 := (h _ hs _ _ pb).symm.trans (h' _ hs _ _ pb)
    have ps := (W.pos hs).ne'
    have ps' := (W'.pos hs).ne'
    have na := (W.pos ha).ne'
    have nb := (W.pos hb).ne'
    rw [div_eq_div_iff ps ps'] at h1 h2
    rw [div_eq_div_iff na nb]
    refine mul_right_cancel₀ ps ?_
    refine mul_right_cancel₀ ps' ?_
    linear_combination (-N b * N' (a + b)) * h1 + (N a * N' (a + b)) * h2
  obtain ⟨e, he, -⟩ := big 0 0
  refine ⟨N' e / N e, div_pos (W'.pos he) (W.pos he), fun v => ?_⟩
  by_cases hv : v = 0
  · rw [(W.zero_iff v).2 hv, (W'.zero_iff v).2 hv, mul_zero]
  obtain ⟨t, ht, et, vt⟩ := big e v
  rw [perp he ht et, ← perp hv ht vt, div_mul_cancel₀ _ (W.pos hv).ne']

omit W in
/-- a map is known from its weight -/
theorem _root_.ChainLaw.Herm.Reads.ext [FiniteDimensional Dᵐᵒᵖ V] {N : V → ℝ}
    {p p' : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ} (h : H.Reads N p) (h' : H.Reads N p') :
    p = p' := by
  funext x P
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
  rw [h v hv P u hu, h' v hv P u hu]

end IsWeight

/-- **`Geometry.at_most_one`.**  The values lie in `[0, 1]` exactly if `N(u) ≤ N(u + w)` for `u ⊥ w`; -/
theorem Reads.le_one_iff [FiniteDimensional Dᵐᵒᵖ V] {N : V → ℝ} {c : D → ℝ} (W : H.IsWeight N c)
    (h : H.Reads N p) : (∀ x P, p x P ≤ 1) ↔ ∀ u w, H.form u w = 0 → N u ≤ N (u + w) := by
  constructor
  · intro k u w uw
    by_cases hu : u = 0
    · rw [(W.zero_iff u).2 hu]; exact W.nonneg _
    have hs : u + w ≠ 0 := fun k => by
      have : H.form u (u + w) = 0 := by rw [k, H.zero_right]
      rw [H.add_right, uw, add_zero] at this
      exact H.q_ne hu this
    have pa : H.IsProj (line D u hu).1 (u + w) u := ⟨Submodule.mem_span_singleton_self u, by
      rw [add_sub_cancel_left]; exact H.mem_perp_span.2 uw⟩
    have := k (line D _ hs) (line D u hu).1
    rwa [h _ hs _ _ pa, div_le_one (W.pos hs)] at this
  · intro k x P
    obtain ⟨v, hv, rfl⟩ := exists_line x
    obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
    rw [h v hv P u hu, div_le_one (W.pos hv)]
    have := k u (v - u) (hu.2 u hu.1)
    rwa [add_sub_cancel] at this

/-- and then the two inequalities of `Geometry.at_most_one` hold. -/
theorem IsWeight.le_scale [FiniteDimensional Dᵐᵒᵖ V] {N : V → ℝ} {c : D → ℝ} (W : H.IsWeight N c)
    (h : ∀ u w, H.form u w = 0 → N u ≤ N (u + w)) {u w : V} (uw : H.form u w = 0) (hu : u ≠ 0) :
    N (u + w) * c ((H.q (u + w))⁻¹ * H.q u) ≤ N u ∧ c (H.q u) ≤ c (H.q (u + w)) := by
  have : Nontrivial V := ⟨u, 0, hu⟩
  have hs : u + w ≠ 0 := fun k => by
    have : H.form u (u + w) = 0 := by rw [k, H.zero_right]
    rw [H.add_right, uw, add_zero] at this
    exact H.q_ne hu this
  have e : H.co (u + w) u = (H.q (u + w))⁻¹ * H.q u := by
    unfold co; congr 1; rw [H.add_left, H.symm0 uw, add_zero]; rfl
  have o := H.form_co hs u
  have k1 := h ((u + w) <• H.co (u + w) u) (u - (u + w) <• H.co (u + w) u)
    (by rw [H.smul_left, o, mul_zero])
  rw [add_sub_cancel, W.scale, e] at k1
  refine ⟨k1, ?_⟩
  have k2 : c ((H.q (u + w))⁻¹ * H.q u) ≤ 1 := by
    have := k1.trans (h u w uw)
    exact (mul_le_iff_le_one_right (W.pos hs)).1 this
  rw [W.scale_mul, W.scale_inv (H.q_ne hs), inv_mul_le_iff₀ (W.scale_pos (H.q_ne hs)), mul_one] at k2
  exact k2

end Herm

end ChainLaw
