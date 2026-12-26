import Shared.Words.Spaces

/-!
# Hermitian spaces: elementary facts

Projections on subspaces of finite dimension, the lattice of subspaces of a space of finite dimension
with its orthocomplementation, and the Sasaki projection of a line.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw.Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
variable (H : Herm D V)

theorem add_left (u v w : V) : H.form (u + v) w = H.form u w + H.form v w := by
  rw [H.symm w, H.add_right, star_add, ← H.symm, ← H.symm]

theorem smul_left (u v : V) (a : D) : H.form (u <• a) v = star a * H.form u v := by
  rw [H.symm v, H.smul_right, star_mul, ← H.symm]

theorem zero_right (u : V) : H.form u 0 = 0 := by
  have h := H.add_right u 0 0
  rw [add_zero] at h
  exact left_eq_add.1 h

theorem zero_left (u : V) : H.form 0 u = 0 := by rw [H.symm u, H.zero_right, star_zero]

theorem neg_right (u v : V) : H.form u (-v) = -H.form u v := by
  have h := H.add_right u v (-v)
  rw [add_neg_cancel, H.zero_right] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

theorem sub_right (u v w : V) : H.form u (v - w) = H.form u v - H.form u w := by
  rw [sub_eq_add_neg, H.add_right, H.neg_right, sub_eq_add_neg]

theorem neg_left (u v : V) : H.form (-u) v = -H.form u v := by
  rw [H.symm v, H.neg_right, star_neg, ← H.symm]

theorem sub_left (u v w : V) : H.form (u - v) w = H.form u w - H.form v w := by
  rw [sub_eq_add_neg, H.add_left, H.neg_left, sub_eq_add_neg]

theorem symm0 {u v : V} (h : H.form u v = 0) : H.form v u = 0 := by rw [H.symm u, h, star_zero]

theorem symm_ne {u v : V} (h : H.form u v ≠ 0) : H.form v u ≠ 0 := fun k => h (H.symm0 k)

theorem q_ne {v : V} (hv : v ≠ 0) : H.q v ≠ 0 := fun h => hv (H.aniso v h)

theorem q_star (v : V) : star (H.q v) = H.q v := (H.symm v v).symm

theorem q_smul (v : V) (a : D) : H.q (v <• a) = star a * H.q v * a := by
  unfold q; rw [H.smul_left, H.smul_right, mul_assoc]

theorem q_add {u v : V} (h : H.form u v = 0) : H.q (u + v) = H.q u + H.q v := by
  unfold q; rw [H.add_left, H.add_right, H.add_right, h, H.symm0 h, add_zero, zero_add]

theorem ne_left {u v : V} (h : H.form u v ≠ 0) : u ≠ 0 := fun k => h (by rw [k, H.zero_left])
theorem ne_right {u v : V} (h : H.form u v ≠ 0) : v ≠ 0 := fun k => h (by rw [k, H.zero_right])

omit [StarRing D] in
theorem smul_ne {v : V} (hv : v ≠ 0) {a : D} (ha : a ≠ 0) : v <• a ≠ 0 :=
  smul_ne_zero (by rwa [Ne, MulOpposite.op_eq_zero_iff]) hv

omit [StarRing D] in
theorem smul_mul (v : V) (a b : D) : v <• (a * b) = (v <• a) <• b := by
  rw [MulOpposite.op_mul, mul_smul]

omit [StarRing D] in
theorem smul_one' (v : V) : v <• (1 : D) = v := by rw [MulOpposite.op_one, one_smul]

omit [StarRing D] in
theorem smul_zero' (v : V) : v <• (0 : D) = 0 := by rw [MulOpposite.op_zero, zero_smul]

theorem co_smul_right (u v : V) (a : D) : H.co u (v <• a) = H.co u v * a := by
  unfold co; rw [H.smul_right, mul_assoc]

theorem co_self {u : V} (hu : u ≠ 0) : H.co u u = 1 := inv_mul_cancel₀ (H.q_ne hu)

theorem co_ne {u v : V} (h : H.form u v ≠ 0) : H.co u v ≠ 0 :=
  mul_ne_zero (inv_ne_zero (H.q_ne (H.ne_left h))) h

/-- `v - u (co u v)` is orthogonal to `u` -/
theorem form_co {u : V} (hu : u ≠ 0) (v : V) : H.form u (v - u <• H.co u v) = 0 := by
  rw [H.sub_right, H.smul_right, co, ← mul_assoc]
  change _ - H.q u * _ * _ = 0
  rw [mul_inv_cancel₀ (H.q_ne hu), one_mul, sub_self]

/-- the coefficient is known from the orthogonality -/
theorem co_of {u v : V} (hu : u ≠ 0) {a : D} (h : H.form u (v - u <• a) = 0) : H.co u v = a := by
  rw [H.sub_right, H.smul_right, sub_eq_zero] at h
  unfold co; rw [h, ← mul_assoc]; change (H.q u)⁻¹ * H.q u * a = a
  rw [inv_mul_cancel₀ (H.q_ne hu), one_mul]

/-! ### Projections -/

theorem mem_perp {P : Submodule Dᵐᵒᵖ V} {w : V} : w ∈ H.perp P ↔ ∀ u ∈ P, H.form u w = 0 := Iff.rfl

theorem mem_perp_span {u w : V} : w ∈ H.perp (Submodule.span Dᵐᵒᵖ {u}) ↔ H.form u w = 0 := by
  constructor
  · intro h; exact h u (Submodule.mem_span_singleton_self u)
  · intro h x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    have := H.smul_left u w a.unop
    rw [MulOpposite.op_unop] at this
    rw [this, h, mul_zero]

theorem perp_anti {P Q : Submodule Dᵐᵒᵖ V} (h : P ≤ Q) : H.perp Q ≤ H.perp P :=
  fun _ hw u hu => hw u (h hu)

theorem disj {P : Submodule Dᵐᵒᵖ V} {v : V} (h1 : v ∈ P) (h2 : v ∈ H.perp P) : v = 0 :=
  H.aniso v (h2 v h1)

theorem IsProj.unique {P : Submodule Dᵐᵒᵖ V} {v u u' : V} (h : H.IsProj P v u)
    (h' : H.IsProj P v u') : u = u' := by
  refine sub_eq_zero.1 (H.disj (P := P) (P.sub_mem h.1 h'.1) ?_)
  have := (H.perp P).sub_mem h'.2 h.2
  rwa [sub_sub_sub_cancel_left] at this

theorem proj_sup {P : Submodule Dᵐᵒᵖ V} (hP : ∀ v, ∃ u, H.IsProj P v u) (w v : V) :
    ∃ u, H.IsProj (Submodule.span Dᵐᵒᵖ {w} ⊔ P) v u := by
  obtain ⟨p, hp, hp'⟩ := hP w
  obtain ⟨r, hr, hr'⟩ := hP v
  -- the new direction, orthogonal to `P`
  set t := w - p with ht
  have tm : t ∈ Submodule.span Dᵐᵒᵖ {w} ⊔ P :=
    Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self w))
      (Submodule.mem_sup_right hp)
  have key : ∀ x : V, (∀ u ∈ P, H.form u x = 0) → H.form t x = 0 →
      x ∈ H.perp (Submodule.span Dᵐᵒᵖ {w} ⊔ P) := by
    intro x h1 h2 u hu
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hw : H.form w x = 0 := by
      have : w = t + p := by rw [ht, sub_add_cancel]
      rw [this, H.add_left, h2, h1 p hp, add_zero]
    have := H.smul_left w x a.unop
    rw [MulOpposite.op_unop] at this
    rw [H.add_left, this, hw, mul_zero, h1 z hz, add_zero]
  by_cases h0 : t = 0
  · exact ⟨r, Submodule.mem_sup_right hr, key _ hr' (by rw [h0, H.zero_left])⟩
  · refine ⟨r + t <• H.co t v, Submodule.add_mem _ (Submodule.mem_sup_right hr)
      (Submodule.smul_mem _ _ tm), key _ (fun u hu => ?_) ?_⟩
    · rw [← sub_sub, H.sub_right, hr' u hu, H.smul_right, hp' u hu, zero_mul, sub_zero]
    · have e : v - (r + t <• H.co t v) = (v - t <• H.co t v) - r := by abel
      rw [e, H.sub_right, H.form_co h0, H.symm r, hp' r hr, star_zero, sub_zero]

/-- Every vector has a projection on a subspace that is finitely generated. -/
theorem exists_proj {P : Submodule Dᵐᵒᵖ V} (hP : P.FG) (v : V) : ∃ u, H.IsProj P v u := by
  classical
  obtain ⟨S, rfl⟩ := hP
  induction S using Finset.induction_on generalizing v with
  | empty =>
    refine ⟨0, Submodule.zero_mem _, fun u hu => ?_⟩
    rw [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hu
    rw [hu, H.zero_left]
  | insert w S _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert]
    exact H.proj_sup ih w v

theorem perp_perp {P : Submodule Dᵐᵒᵖ V} (hP : P.FG) : H.perp (H.perp P) = P := by
  apply le_antisymm
  · intro v hv
    obtain ⟨u, hu, hu'⟩ := H.exists_proj hP v
    have h1 : H.form (v - u) v = 0 := hv _ hu'
    have h2 : H.form (v - u) u = 0 := H.symm0 (hu' u hu)
    have h3 : H.form (v - u) (v - u) = 0 := by rw [H.sub_right, h1, h2, sub_zero]
    rw [sub_eq_zero.1 (H.aniso _ h3)]; exact hu
  · intro v hv u hu
    exact H.symm0 (hu v hv)

/-- **The lattice `L(V)` of all subspaces of a space of finite dimension**, with its
    orthocomplementation -/
def ortho [FiniteDimensional Dᵐᵒᵖ V] : Ortho (Submodule Dᵐᵒᵖ V) where
  perp := H.perp
  anti := H.perp_anti
  invol P := H.perp_perp (IsNoetherian.noetherian P)
  disj P := by
    rw [eq_bot_iff]
    intro v hv
    exact (Submodule.mem_bot _).2 (H.disj hv.1 hv.2)

theorem inf_eq [FiniteDimensional Dᵐᵒᵖ V] (P Q : Submodule Dᵐᵒᵖ V) :
    P ⊓ Q = H.perp (H.perp P ⊔ H.perp Q) := by
  have pp : ∀ P, H.perp (H.perp P) = P := H.ortho.invol
  apply le_antisymm
  · rw [← pp (P ⊓ Q)]
    exact H.perp_anti (sup_le (H.perp_anti inf_le_left) (H.perp_anti inf_le_right))
  · refine le_inf ?_ ?_
    · conv_rhs => rw [← pp P]
      exact H.perp_anti le_sup_left
    · conv_rhs => rw [← pp Q]
      exact H.perp_anti le_sup_right

theorem ortho_perp [FiniteDimensional Dᵐᵒᵖ V] (P : Submodule Dᵐᵒᵖ V) : H.ortho.perp P = H.perp P :=
  rfl

/-- every point of the lattice of subspaces is a line -/
theorem _root_.ChainLaw.exists_line (x : Point (Submodule Dᵐᵒᵖ V)) : ∃ v hv, x = line D v hv := by
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff x.1).1 x.2.1
  refine ⟨w, hw0, Subtype.ext ?_⟩
  exact ((x.2.le_iff_eq (line D w hw0).2.1).1
    ((Submodule.span_singleton_le_iff_mem w x.1).2 hw)).symm

theorem _root_.ChainLaw.line_le {v : V} (hv : v ≠ 0) {P : Submodule Dᵐᵒᵖ V} :
    (line D v hv).1 ≤ P ↔ v ∈ P := Submodule.span_singleton_le_iff_mem v P

theorem _root_.ChainLaw.line_smul {v : V} (hv : v ≠ 0) {a : D} (ha : a ≠ 0) :
    line D (v <• a) (smul_ne hv ha) = line D v hv := by
  refine Subtype.ext (le_antisymm ?_ ?_)
  · exact (line_le _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
  · refine (line_le _).2 ?_
    have : v = (v <• a) <• a⁻¹ := by rw [← smul_mul, mul_inv_cancel₀ ha, smul_one']
    have k := Submodule.smul_mem (Submodule.span Dᵐᵒᵖ {v <• a}) (MulOpposite.op a⁻¹)
      (Submodule.mem_span_singleton_self (v <• a))
    rw [← this] at k
    exact k

/-- a line is a multiple of the other -/
theorem _root_.ChainLaw.line_eq {v w : V} (hv : v ≠ 0) (hw : w ≠ 0) (h : line D v hv = line D w hw) :
    ∃ a : D, a ≠ 0 ∧ v = w <• a := by
  have : v ∈ (line D w hw).1 := by rw [← h]; exact Submodule.mem_span_singleton_self v
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 this
  refine ⟨a.unop, fun h => hv ?_, by rw [MulOpposite.op_unop]⟩
  rw [MulOpposite.unop_eq_zero_iff] at h
  rw [h, zero_smul]

/-- **The Sasaki projection of `⟨v⟩` on `P` is the line of `v_P`.** -/
theorem foot_line [FiniteDimensional Dᵐᵒᵖ V] {v : V} (hv : v ≠ 0) {P : Submodule Dᵐᵒᵖ V} {u : V}
    (hu : u ≠ 0) (h : H.IsProj P v u) : H.ortho.foot (line D v hv).1 P = (line D u hu).1 := by
  apply le_antisymm
  · rintro x ⟨h1, h2⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 h1
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    have hz : z ∈ H.perp P := hz
    -- `v a + z` lies in `P`, so it is `u a`
    have k : a • u = a • v + z := by
      refine IsProj.unique H (P := P) (v := a • v) ⟨P.smul_mem a h.1, ?_⟩ ⟨h2, ?_⟩
      · rw [← smul_sub]; exact (H.perp P).smul_mem a h.2
      · rw [sub_add_cancel_left]; exact (H.perp P).neg_mem hz
    rw [← k]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u)
  · refine (line_le hu).2 ⟨?_, h.1⟩
    have : u = v + -(v - u) := by abel
    rw [this]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v))
      (Submodule.mem_sup_right ((H.perp P).neg_mem h.2))

theorem line_perp {v : V} (hv : v ≠ 0) {P : Submodule Dᵐᵒᵖ V} {u : V} (h : H.IsProj P v u) :
    (line D v hv).1 ≤ H.perp P ↔ u = 0 := by
  rw [line_le]
  constructor
  · intro k
    refine H.disj h.1 ?_
    have : u = v - (v - u) := by abel
    rw [this]; exact (H.perp P).sub_mem k h.2
  · rintro rfl; simpa using h.2

theorem line_mem {v : V} (hv : v ≠ 0) {P : Submodule Dᵐᵒᵖ V} {u : V} (h : H.IsProj P v u) :
    (line D v hv).1 ≤ P ↔ v = u := by
  rw [line_le]
  constructor
  · intro k
    exact IsProj.unique H ⟨k, by rw [sub_self]; exact Submodule.zero_mem _⟩ h
  · intro k; rw [k]; exact h.1

/-- the projection on the line of `u` -/
theorem isProj_line {u : V} (hu : u ≠ 0) (v : V) :
    H.IsProj (line D u hu).1 v (u <• H.co u v) :=
  ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self u),
    H.mem_perp_span.2 (H.form_co hu v)⟩

/-- the projection on `P^⊥` -/
theorem IsProj.perp {P : Submodule Dᵐᵒᵖ V} {v u : V} (h : H.IsProj P v u) :
    H.IsProj (H.perp P) v (v - u) :=
  ⟨h.2, by rw [sub_sub_cancel]; exact fun w hw => H.symm0 (hw u h.1)⟩

/-- Any two vectors are orthogonal to a third one. -/
def Big : Prop := ∀ u v, ∃ t, t ≠ 0 ∧ H.form u t = 0 ∧ H.form v t = 0

theorem big_of_dim [FiniteDimensional Dᵐᵒᵖ V] (h : 3 ≤ Module.finrank Dᵐᵒᵖ V) : H.Big := by
  intro u v
  set P := Submodule.span Dᵐᵒᵖ {u, v}
  by_contra k
  push Not at k
  have bot : H.perp P = ⊥ := by
    rw [eq_bot_iff]
    intro t ht
    by_contra t0
    exact k t (fun e => t0 (by rw [e]; exact Submodule.zero_mem _))
      (ht u (Submodule.subset_span (Set.mem_insert _ _)))
      (ht v (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  have top : P = ⊤ := by
    rw [← H.perp_perp (IsNoetherian.noetherian P), bot, eq_top_iff]
    intro x _ w hw
    rw [(Submodule.mem_bot _).1 hw, H.zero_left]
  classical
  have := finrank_span_finset_le_card (R := Dᵐᵒᵖ) ({u, v} : Finset V)
  have c := Finset.card_le_two (a := u) (b := v)
  have e : ((({u, v} : Finset V) : Set V)) = {u, v} := by push_cast; rfl
  unfold Set.finrank at this
  rw [e, show Submodule.span Dᵐᵒᵖ {u, v} = ⊤ from top, finrank_top] at this
  omega

end ChainLaw.Herm
