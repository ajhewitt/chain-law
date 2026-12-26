import Shared.Space.Converse
import Shared.Space.Standard

/-!
# The Born weight of `Kⁿ`

`Geometry.into_the_standard_space`: in the
coordinates of an orthogonal basis the space embeds in `Kⁿ`, and the transition probability is the Born
weight of `Kⁿ`.
-/

set_option autoImplicit false

open scoped RightActions Quaternion

namespace ChainLaw.Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
variable {H : Herm D V}

theorem form_sum_right {ι : Type*} (s : Finset ι) (u : V) (f : ι → V) :
    H.form u (∑ i ∈ s, f i) = ∑ i ∈ s, H.form u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, H.zero_right]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, H.add_right, ih]

theorem form_sum_left {ι : Type*} (s : Finset ι) (u : V) (f : ι → V) :
    H.form (∑ i ∈ s, f i) u = ∑ i ∈ s, H.form (f i) u := by
  rw [H.symm u, form_sum_right, star_sum]
  exact Finset.sum_congr rfl fun i _ => (H.symm _ _).symm

/-- **An orthogonal basis**, with the coordinates of the vectors -/
structure OrthoBasis (H : Herm D V) {ι : Type*} [Fintype ι] (b : ι → V) : Prop where
  ne : ∀ i, b i ≠ 0
  perp : ∀ i j, i ≠ j → H.form (b i) (b j) = 0
  sum : ∀ v, ∑ i, b i <• H.co (b i) v = v

variable {ι : Type*} [Fintype ι] {b : ι → V}

namespace OrthoBasis

variable (B : H.OrthoBasis b)

include B

theorem form_eq (u w : V) :
    H.form u w = ∑ i, star (H.co (b i) u) * H.q (b i) * H.co (b i) w := by
  classical
  conv_lhs => rw [← B.sum u, ← B.sum w]
  rw [form_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [form_sum_right, Finset.sum_eq_single i]
  · rw [H.smul_left, H.smul_right, ← mul_assoc]; rfl
  · intro j _ hj
    rw [H.smul_left, H.smul_right, B.perp i j hj.symm, zero_mul, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem co_sum (l : ι → D) (i : ι) : H.co (b i) (∑ j, b j <• l j) = l i := by
  classical
  unfold co
  rw [form_sum_right, Finset.sum_eq_single i]
  · rw [H.smul_right, ← mul_assoc]
    change (H.q (b i))⁻¹ * H.q (b i) * l i = l i
    rw [inv_mul_cancel₀ (H.q_ne (B.ne i)), one_mul]
  · intro j _ hj
    rw [H.smul_right, B.perp i j hj.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem ext_co {u v : V} (h : ∀ i, H.co (b i) u = H.co (b i) v) : u = v := by
  rw [← B.sum u, ← B.sum v]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

omit B in
/-- the coefficients are additive -/
theorem _root_.ChainLaw.Herm.co_add (u v w : V) : H.co u (v + w) = H.co u v + H.co u w := by
  unfold co; rw [H.add_right, mul_add]

end OrthoBasis

omit [Fintype ι] in
/-- vectors that are orthogonal are independent -/
theorem ortho_card_le [Fintype ι] [FiniteDimensional Dᵐᵒᵖ V] {b : ι → V} (ne : ∀ i, b i ≠ 0)
    (o : ∀ i j, i ≠ j → H.form (b i) (b j) = 0) : Fintype.card ι ≤ Module.finrank Dᵐᵒᵖ V := by
  classical
  have li : LinearIndependent Dᵐᵒᵖ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have k := congrArg (H.form (b i)) hg
    rw [form_sum_right, H.zero_right, Finset.sum_eq_single i] at k
    · have e := H.smul_right (b i) (b i) (g i).unop
      rw [MulOpposite.op_unop] at e
      rw [e] at k
      have := (mul_eq_zero.1 k).resolve_left (H.q_ne (ne i))
      rwa [MulOpposite.unop_eq_zero_iff] at this
    · intro j _ hj
      have e := H.smul_right (b i) (b j) (g j).unop
      rw [MulOpposite.op_unop] at e
      rw [e, o i j hj.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  exact li.fintype_card_le_finrank

/-- Every space of finite dimension has an orthogonal basis. -/
theorem exists_basis [FiniteDimensional Dᵐᵒᵖ V] :
    ∃ b : Fin (Module.finrank Dᵐᵒᵖ V) → V, H.OrthoBasis b := by
  -- an orthogonal family of any smaller size extends
  have step : ∀ k ≤ Module.finrank Dᵐᵒᵖ V, ∃ b : Fin k → V, (∀ i, b i ≠ 0) ∧
      ∀ i j, i ≠ j → H.form (b i) (b j) = 0 := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨b, h1, h2⟩ := ih (by omega)
      have fg : (Submodule.span Dᵐᵒᵖ (Set.range b)).FG :=
        Submodule.fg_span (Set.finite_range b)
      have : H.perp (Submodule.span Dᵐᵒᵖ (Set.range b)) ≠ ⊥ := by
        intro k0
        have top : Submodule.span Dᵐᵒᵖ (Set.range b) = ⊤ := by
          rw [← H.perp_perp fg, k0, eq_top_iff]
          intro x _ w hw
          rw [(Submodule.mem_bot _).1 hw, H.zero_left]
        have := finrank_range_le_card (R := Dᵐᵒᵖ) (b := b)
        unfold Set.finrank at this
        rw [top, finrank_top, Fintype.card_fin] at this
        omega
      obtain ⟨t, ht, t0⟩ := (Submodule.ne_bot_iff _).1 this
      have bt : ∀ i, H.form (b i) t = 0 := fun i => ht _ (Submodule.subset_span ⟨i, rfl⟩)
      refine ⟨Fin.cons t b, fun i => ?_, fun i j hij => ?_⟩
      · refine Fin.cases t0 (fun i => h1 i) i
      · induction i using Fin.cases with
        | zero =>
          induction j using Fin.cases with
          | zero => exact absurd rfl hij
          | succ j => exact H.symm0 (bt j)
        | succ i =>
          induction j using Fin.cases with
          | zero => exact bt i
          | succ j => exact h2 i j fun h => hij (by rw [h])
  obtain ⟨b, h1, h2⟩ := step _ le_rfl
  refine ⟨b, h1, h2, fun v => ?_⟩
  -- what is left of `v` is orthogonal to the family, so the family could be extended
  set w := v - ∑ i, b i <• H.co (b i) v with hw
  have bw : ∀ i, H.form (b i) w = 0 := by
    intro i
    rw [hw, H.sub_right, form_sum_right, Finset.sum_eq_single i]
    · have := H.form_co (h1 i) v
      rwa [H.sub_right] at this
    · intro j _ hj
      rw [H.smul_right, h2 i j hj.symm, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  by_contra h0
  have w0 : w ≠ 0 := fun h => h0 (sub_eq_zero.1 h).symm
  -- a family of orthogonal vectors is independent
  let b' : Fin (Module.finrank Dᵐᵒᵖ V + 1) → V := Fin.cons w b
  have := ortho_card_le (H := H) (b := b') (fun i => Fin.cases (motive := fun i => b' i ≠ 0) w0
    (fun i => h1 i) i) (by
    intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact H.symm0 (bw j)
    | succ i =>
      induction j using Fin.cases with
      | zero => exact bw i
      | succ j => exact h2 i j fun h => hij (by rw [h]))
  rw [Fintype.card_fin] at this
  omega

section coordinates

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
variable {φ : D →+* K}

/-- The map `Φ(∑ eᵢ aᵢ) = (√dᵢ φ(aᵢ))` -/
noncomputable def toStd (H : Herm D V) (φ : D →+* K) (b : ι → V) (d : ι → ℝ) (v : V) : ι → K :=
  fun i => algebraMap ℝ K (√(d i)) * φ (H.co (b i) v)

variable (B : H.OrthoBasis b) (pos : H.Positive φ) {e : V} (he : e ≠ 0) {d : ι → ℝ}
  (d0 : ∀ i, 0 < d i) (hd : ∀ i, φ ((H.q e)⁻¹ * H.q (b i)) = algebraMap ℝ K (d i))

theorem toStd_add (u v : V) : H.toStd φ b d (u + v) = H.toStd φ b d u + H.toStd φ b d v := by
  funext i
  show algebraMap ℝ K (√(d i)) * φ (H.co (b i) (u + v)) = _ * _ + _ * _
  rw [co_add, map_add, mul_add]

theorem toStd_smul (v : V) (a : D) : H.toStd φ b d (v <• a) = H.toStd φ b d v <• φ a := by
  funext i
  show algebraMap ℝ K (√(d i)) * φ (H.co (b i) (v <• a)) = _ * _ * φ a
  rw [H.co_smul_right, map_mul, mul_assoc]

include B in
theorem toStd_sum (l : ι → D) :
    H.toStd φ b d (∑ i, b i <• l i) = fun i => algebraMap ℝ K (√(d i)) * φ (l i) := by
  funext i
  unfold toStd
  rw [B.co_sum]

include B pos he d0 hd in
/-- it carries the form to the standard one -/
theorem toStd_form (u w : V) :
    (std K ι).form (H.toStd φ b d u) (H.toStd φ b d w) = φ ((H.q e)⁻¹ * H.form u w) := by
  rw [B.form_eq, Finset.mul_sum, map_sum]
  show ∑ i, _ = _
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold toStd
  set m := H.co (b i) u
  set l := H.co (b i) w
  have qe := H.q_ne he
  have e1 : (H.q e)⁻¹ * (star m * H.q (b i) * l) =
      ((H.q e)⁻¹ * star m * H.q e) * ((H.q e)⁻¹ * H.q (b i)) * l := by
    calc _ = (H.q e)⁻¹ * star m * (H.q e * (H.q e)⁻¹) * H.q (b i) * l := by
          rw [mul_inv_cancel₀ qe]; noncomm_ring
      _ = _ := by noncomm_ring
  rw [e1, map_mul, map_mul, pos.star_eq he, hd, star_mul, Scalars.star_real]
  have e2 : algebraMap ℝ K (d i) = algebraMap ℝ K (√(d i)) * algebraMap ℝ K (√(d i)) := by
    rw [← map_mul, Real.mul_self_sqrt (d0 i).le]
  rw [e2]; noncomm_ring

include B pos he d0 hd in
theorem toStd_inj : Function.Injective (H.toStd φ b d) := by
  intro u v h
  have h1 : H.toStd φ b d (u - v) = 0 := by
    have k := toStd_add (H := H) (φ := φ) (b := b) (d := d) (u - v) v
    rw [sub_add_cancel, h] at k
    exact (right_eq_add.1 k)
  have h2 := toStd_form B pos he d0 hd (u - v) (u - v)
  rw [h1, (std K ι).zero_left] at h2
  have h3 := (map_eq_zero φ).1 h2.symm
  exact sub_eq_zero.1 (H.aniso _ ((mul_eq_zero.1 h3).resolve_left (inv_ne_zero (H.q_ne he))))

/-- the `K`-span of the image of a subspace -/
def toStdSub (H : Herm D V) (φ : D →+* K) (b : ι → V) (d : ι → ℝ) (P : Submodule Dᵐᵒᵖ V) :
    Submodule Kᵐᵒᵖ (ι → K) := Submodule.span Kᵐᵒᵖ (H.toStd φ b d '' P)

theorem mem_toStdSub {P : Submodule Dᵐᵒᵖ V} {v : V} (hv : v ∈ P) :
    H.toStd φ b d v ∈ H.toStdSub φ b d P := Submodule.subset_span ⟨v, hv, rfl⟩

omit [Fintype ι] in
theorem perp_span (G : Herm K (ι → K)) {S : Set (ι → K)} {w : ι → K} (h : ∀ u ∈ S, G.form u w = 0) :
    w ∈ G.perp (Submodule.span Kᵐᵒᵖ S) := by
  intro u hu
  induction hu using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero => exact G.zero_left w
  | add x y _ _ hx hy => rw [G.add_left, hx, hy, add_zero]
  | smul a x _ hx =>
    have := G.smul_left x w a.unop
    rw [MulOpposite.op_unop] at this
    rw [this, hx, mul_zero]

include B pos he d0 hd in
/-- **`Φ(v_P)` is the orthogonal projection of `Φ(v)` on the span of `Φ(P)`.** -/
theorem toStd_proj {P : Submodule Dᵐᵒᵖ V} {v u : V} (h : H.IsProj P v u) :
    (std K ι).IsProj (H.toStdSub φ b d P) (H.toStd φ b d v) (H.toStd φ b d u) := by
  refine ⟨mem_toStdSub h.1, perp_span _ ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have e : H.toStd φ b d v - H.toStd φ b d u = H.toStd φ b d (v - u) := by
    rw [sub_eq_iff_eq_add, ← toStd_add, sub_add_cancel]
  rw [e, toStd_form B pos he d0 hd, h.2 x hx, mul_zero, map_zero]

/-- the square of the length -/
def lenSq (w : ι → K) : ℝ := ∑ i, ‖w i‖ ^ 2

include B pos he d0 hd in
theorem toStd_len (v : V) : φ ((H.q e)⁻¹ * H.q v) = algebraMap ℝ K (lenSq (H.toStd φ b d v)) := by
  refine (toStd_form B pos he d0 hd v v).symm.trans ?_
  exact Scalars.sum_eq _

include B pos he d0 hd in
/-- **The transition probability is the Born weight of `Kⁿ`.** -/
theorem toStd_born {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ} (h : H.Born φ p)
    {v : V} (hv : v ≠ 0) {P : Submodule Dᵐᵒᵖ V} {u : V} (hu : H.IsProj P v u) :
    p (line D v hv) P = lenSq (H.toStd φ b d u) / lenSq (H.toStd φ b d v) := by
  refine Scalars.real_inj (K := K) ?_
  rw [h v hv P u hu]
  have e1 : (H.q v)⁻¹ * H.q u = ((H.q e)⁻¹ * H.q v)⁻¹ * ((H.q e)⁻¹ * H.q u) := by
    rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (H.q e), mul_inv_cancel₀ (H.q_ne he), one_mul]
  rw [e1, map_mul, map_inv₀, toStd_len B pos he d0 hd, toStd_len B pos he d0 hd, ← map_inv₀,
    ← map_mul]
  congr 1
  rw [div_eq_inv_mul]

include B pos he d0 hd in
/-- **The subspaces of `V` embed in the lattice of subspaces of `Kⁿ`**, and `∨`, `∧` and `⊥` are kept. -/
theorem toStd_emb [FiniteDimensional Dᵐᵒᵖ V] : H.ortho.Emb (std K ι).ortho (H.toStdSub φ b d) := by
  classical
  set f := H.toStdSub φ b d
  have sup : ∀ P Q, f (P ⊔ Q) = f P ⊔ f Q := by
    intro P Q
    apply le_antisymm
    · refine Submodule.span_le.2 ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      rw [toStd_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (mem_toStdSub hy))
        (Submodule.mem_sup_right (mem_toStdSub hz))
    · refine sup_le ?_ ?_ <;> refine Submodule.span_mono (Set.image_mono ?_)
      · exact (le_sup_left : P ≤ P ⊔ Q)
      · exact (le_sup_right : Q ≤ P ⊔ Q)
  -- the whole space
  have top : f ⊤ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have : x = ∑ i, (Pi.single i 1 : ι → K) <• x i := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · show x j = (Pi.single j 1 : ι → K) j * x j
        rw [Pi.single_eq_same, one_mul]
      · intro i _ hi
        show (Pi.single i 1 : ι → K) j * x i = 0
        rw [Pi.single_eq_of_ne hi.symm, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [this]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have s0 : algebraMap ℝ K (√(d i)) ≠ 0 := by
      rw [Ne, map_eq_zero]; exact (Real.sqrt_pos.2 (d0 i)).ne'
    have e : (Pi.single i 1 : ι → K) =
        H.toStd φ b d (b i) <• (algebraMap ℝ K (√(d i)))⁻¹ := by
      funext j
      show _ = algebraMap ℝ K (√(d j)) * φ (H.co (b j) (b i)) * (algebraMap ℝ K (√(d i)))⁻¹
      by_cases h : j = i
      · rw [h, Pi.single_eq_same, H.co_self (B.ne i), map_one, mul_one, mul_inv_cancel₀ s0]
      · have : H.co (b j) (b i) = 0 := by unfold co; rw [B.perp j i h, mul_zero]
        rw [Pi.single_eq_of_ne h, this, map_zero, mul_zero, zero_mul]
    rw [e]
    exact Submodule.smul_mem _ _ (mem_toStdSub Submodule.mem_top)
  have perp : ∀ P, f (H.perp P) = (std K ι).perp (f P) := by
    intro P
    have le : f (H.perp P) ≤ (std K ι).perp (f P) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨w, hw, rfl⟩
      refine perp_span _ ?_
      rintro _ ⟨u, hu, rfl⟩
      rw [toStd_form B pos he d0 hd, hw u hu, mul_zero, map_zero]
    refine le_antisymm le fun x hx => ?_
    have all : P ⊔ H.perp P = ⊤ := by
      rw [eq_top_iff]
      intro v _
      obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
      have : v = u + (v - u) := by abel
      rw [this]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hu.1) (Submodule.mem_sup_right hu.2)
    have xt : x ∈ f P ⊔ f (H.perp P) := by rw [← sup, all, top]; exact Submodule.mem_top
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 xt
    have : y = 0 := by
      refine (std K ι).disj hy ?_
      have := Submodule.sub_mem _ hx (le hz)
      rwa [add_sub_cancel_right] at this
    rw [this, zero_add]; exact hz
  have refl : ∀ P Q, f P ≤ f Q → P ≤ Q := by
    intro P Q h v hv
    obtain ⟨u, hu⟩ := exists_isProj (H := H) Q v
    have k := toStd_proj B pos he d0 hd hu
    have vQ : H.toStd φ b d v ∈ f Q := h (mem_toStdSub hv)
    have := IsProj.unique (std K ι) k ⟨vQ, by rw [sub_self]; exact Submodule.zero_mem _⟩
    rw [← toStd_inj B pos he d0 hd this]
    exact hu.1
  refine ⟨fun P Q h => le_antisymm (refl _ _ h.le) (refl _ _ h.ge), sup, fun P Q => ?_, perp⟩
  rw [H.inf_eq P Q, perp, sup, perp, perp]
  exact ((std K ι).inf_eq (f P) (f Q)).symm

include B d0 in
/-- **If `φ` is onto, so is `Φ`**, -/
theorem toStd_surj (sur : Function.Surjective φ) : Function.Surjective (H.toStd φ b d) := by
  intro x
  choose l hl using fun i => sur ((algebraMap ℝ K (√(d i)))⁻¹ * x i)
  refine ⟨∑ i, b i <• l i, ?_⟩
  rw [toStd_sum B]
  funext i
  have s0 : algebraMap ℝ K (√(d i)) ≠ 0 := by
    rw [Ne, map_eq_zero]; exact (Real.sqrt_pos.2 (d0 i)).ne'
  show _ * φ (l i) = _
  rw [hl, mul_inv_cancel_left₀ s0]

include B d0 in
/-- and it carries the subspaces of `V` onto those of `Kⁿ`. -/
theorem toStdSub_surj (sur : Function.Surjective φ) : Function.Surjective (H.toStdSub φ b d) := by
  intro S
  let P : Submodule Dᵐᵒᵖ V :=
    { carrier := {v | H.toStd φ b d v ∈ S}
      add_mem' := fun {u v} hu hv => by
        show H.toStd φ b d (u + v) ∈ S
        rw [toStd_add]; exact S.add_mem hu hv
      zero_mem' := by
        show H.toStd φ b d 0 ∈ S
        have := toStd_smul (H := H) (φ := φ) (b := b) (d := d) (0 : V) (0 : D)
        rw [smul_zero', map_zero, smul_zero'] at this
        rw [this]; exact S.zero_mem
      smul_mem' := fun a v hv => by
        show H.toStd φ b d (a • v) ∈ S
        have := toStd_smul (H := H) (φ := φ) (b := b) (d := d) v a.unop
        rw [MulOpposite.op_unop] at this
        rw [this]; exact S.smul_mem _ hv }
  refine ⟨P, le_antisymm ?_ ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩; exact hx
  · intro x hx
    obtain ⟨v, rfl⟩ := toStd_surj B d0 sur x
    exact mem_toStdSub (P := P) hx

end coordinates

/-- **Transition probabilities are symmetric**: `p(x, y) = p(y, x)` for all lines. -/
theorem Fits.symm {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    {φ : D →+* K} {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ} (h : H.Fits p φ)
    (x y : Point (Submodule Dᵐᵒᵖ V)) : p x y.1 = p y x.1 := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨w, hw, rfl⟩ := exists_line y
  obtain ⟨N, W, hN, -⟩ := h.pos.weight hv
  have r := (h.pos.reads_iff hv hN W).1 h.born
  rw [r v hv _ _ (H.isProj_line hw v), r w hw _ _ (H.isProj_line hv w), W.scale, W.scale]
  -- the two coefficients
  obtain ⟨t, ht, et⟩ := h.pos v w hv hw
  have qv := H.q_ne hv
  have qw := H.q_ne hw
  have nv := (W.pos hv).ne'
  have nw := (W.pos hw).ne'
  have e : t = N v / N w := by
    refine Scalars.real_inj (K := K) ?_
    have e1 : (H.q w)⁻¹ * H.q v = ((H.q v)⁻¹ * H.q w)⁻¹ * ((H.q v)⁻¹ * H.q v) := by
      rw [inv_mul_cancel₀ qv, mul_one, mul_inv_rev, inv_inv]
    rw [← et, e1, map_mul, map_inv₀, hN, hN, ← map_inv₀, ← map_mul]
    congr 1; field_simp
  have k : ‖φ (H.co w v)‖ = N v / N w * ‖φ (H.co v w)‖ := by
    have e1 : H.co w v = ((H.q w)⁻¹ * H.q v) * ((H.q v)⁻¹ * Star.star (H.form v w) * H.q v) * (H.q v)⁻¹ := by
      unfold co
      rw [H.symm v w, mul_assoc, mul_assoc, mul_inv_cancel_right₀ qv, mul_inv_cancel_left₀ qv]
    have e2 : H.co v w = (H.q v)⁻¹ * H.form v w := rfl
    rw [e1, e2, map_mul, map_mul, et, h.star v _ hv, map_mul, norm_mul, norm_mul, norm_mul,
      Scalars.norm_star, map_inv₀, norm_algebraMap', Real.norm_eq_abs, abs_of_pos ht, e]
    ring
  rw [k]
  field_simp

end ChainLaw.Herm
