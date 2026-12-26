import Shared.Plane.Emb
import Shared.Space.Embedding

/-!
# The plane of a Hermitian space of dimension three
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions Quaternion

namespace ChainLaw

namespace Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
variable {H : Herm D V} [FiniteDimensional Dᵐᵒᵖ V]

/-- In dimension three the vectors orthogonal to two orthogonal ones form a line. -/
theorem perp_two (dim : Module.finrank Dᵐᵒᵖ V = 3) {v w t : V} (hv : v ≠ 0) (hw : w ≠ 0)
    (ht : t ≠ 0) (vw : H.form v w = 0) (vt : H.form v t = 0) (wt : H.form w t = 0) {s : V}
    (vs : H.form v s = 0) (ws : H.form w s = 0) : s ∈ (line D t ht).1 := by
  set r := s - t <• H.co t s with hr
  have rt : H.form t r = 0 := H.form_co ht s
  have vr : H.form v r = 0 := by rw [hr, H.sub_right, vs, H.smul_right, vt, zero_mul, sub_zero]
  have wr : H.form w r = 0 := by rw [hr, H.sub_right, ws, H.smul_right, wt, zero_mul, sub_zero]
  have r0 : r = 0 := by
    by_contra r0
    have := ortho_card_le (H := H) (b := ![v, w, t, r])
      (by intro i; fin_cases i <;> assumption)
      (by
        intro i j hij
        fin_cases i <;> fin_cases j <;> first
          | exact absurd rfl hij
          | assumption
          | (apply H.symm0; assumption))
    rw [Fintype.card_fin, dim] at this
    omega
  rw [sub_eq_zero.1 r0]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self t)

theorem mem_perp_sup {P Q : Submodule Dᵐᵒᵖ V} {w : V} (h1 : w ∈ H.perp P) (h2 : w ∈ H.perp Q) :
    w ∈ H.perp (P ⊔ Q) := by
  intro u hu
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hu
  rw [H.add_left, h1 y hy, h2 z hz, add_zero]

/-- the elements that contain two orthogonal vectors and are not the whole space are lines -/
theorem coatom_of_two (dim : Module.finrank Dᵐᵒᵖ V = 3) {P : Submodule Dᵐᵒᵖ V} {v w : V}
    (hv : v ≠ 0) (hw : w ≠ 0) (vw : H.form v w = 0) (vP : v ∈ P) (wP : w ∈ P) (top : P ≠ ⊤) :
    IsCoatom P := by
  have pp : H.perp (H.perp P) = P := H.ortho.invol P
  have bot : H.perp P ≠ ⊥ := fun e => top (by
    rw [← pp, e]; exact H.ortho.perp_bot)
  obtain ⟨t, tP, ht⟩ := (Submodule.ne_bot_iff _).1 bot
  have e : H.perp P = (line D t ht).1 := by
    apply le_antisymm
    · intro s hs
      exact perp_two dim hv hw ht vw (tP v vP) (tP w wP) (hs v vP) (hs w wP)
    · exact (line_le ht).2 tP
  rw [← pp, e]
  exact H.ortho.perp_atom (line D t ht).2

/-- **The subspaces of a Hermitian space of dimension three form an orthocomplemented projective
    plane.** -/
theorem isPlane (dim : Module.finrank Dᵐᵒᵖ V = 3) : H.ortho.IsPlane := by
  have join : ∀ x y : Submodule Dᵐᵒᵖ V, IsAtom x → IsAtom y → x ≠ y → IsCoatom (x ⊔ y) := by
    intro x y hx hy hne
    obtain ⟨v, hv, ex⟩ := exists_line (⟨x, hx⟩ : Point _)
    obtain ⟨w, hw, ey⟩ := exists_line (⟨y, hy⟩ : Point _)
    have ex : x = (line D v hv).1 := congrArg Subtype.val ex
    have ey : y = (line D w hw).1 := congrArg Subtype.val ey
    set r := w - v <• H.co v w with hr
    have vr : H.form v r = 0 := H.form_co hv w
    have r0 : r ≠ 0 := fun k => hne (by
      have : w ∈ x := by
        rw [ex, sub_eq_zero.1 k]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
      have : y ≤ x := by rw [ey]; exact (line_le hw).2 this
      exact ((hx.le_iff).1 this |>.resolve_left hy.1).symm)
    have vm : v ∈ x ⊔ y := Submodule.mem_sup_left (by
      rw [ex]; exact Submodule.mem_span_singleton_self v)
    have wm : w ∈ x ⊔ y := Submodule.mem_sup_right (by
      rw [ey]; exact Submodule.mem_span_singleton_self w)
    refine coatom_of_two dim hv r0 vr vm (Submodule.sub_mem _ wm (Submodule.smul_mem _ _ vm)) ?_
    intro top
    obtain ⟨t, ht, vt, wt⟩ := H.big_of_dim dim.ge v w
    have : t ∈ H.perp (x ⊔ y) := mem_perp_sup (by rw [ex]; exact H.mem_perp_span.2 vt)
      (by rw [ey]; exact H.mem_perp_span.2 wt)
    rw [top] at this
    exact ht (H.disj Submodule.mem_top this)
  refine ⟨fun P => ?_, join, fun l m hl hm hne => ?_, ?_⟩
  · by_cases bot : P = ⊥
    · exact Or.inl bot
    by_cases top : P = ⊤
    · exact Or.inr (Or.inr (Or.inr top))
    obtain ⟨v, vP, hv⟩ := (Submodule.ne_bot_iff _).1 bot
    by_cases le : P ≤ (line D v hv).1
    · refine Or.inr (Or.inl ?_)
      rw [le_antisymm le ((line_le hv).2 vP)]
      exact (line D v hv).2
    · refine Or.inr (Or.inr (Or.inl ?_))
      obtain ⟨u, uP, hu⟩ := Set.not_subset.1 le
      refine coatom_of_two dim hv (w := u - v <• H.co v u) (fun k => hu ?_) (H.form_co hv u) vP
        (P.sub_mem uP (P.smul_mem _ vP)) top
      rw [sub_eq_zero.1 k]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v)
  · have h1 := join _ _ (H.ortho.perp_coatom hl) (H.ortho.perp_coatom hm)
      fun e => hne (H.ortho.perp_inj e)
    have := H.ortho.perp_coatom h1
    rwa [H.ortho.perp_sup, H.ortho.invol, H.ortho.invol] at this
  · obtain ⟨b, B⟩ := H.exists_basis
    let i : Fin 3 → Fin (Module.finrank Dᵐᵒᵖ V) := Fin.cast dim.symm
    have ii : Function.Injective i := Fin.cast_injective _
    let e := fun k => b (i k)
    have ne : ∀ k, e k ≠ 0 := fun k => B.ne _
    have o : ∀ j k, j ≠ k → H.form (e j) (e k) = 0 := fun j k h => B.perp _ _ (ii.ne h)
    set d := e 0 + e 1 + e 2 with hd
    have d0 : H.form (e 0) d = H.q (e 0) := by
      rw [hd, H.add_right, H.add_right, o 0 1 (by decide), o 0 2 (by decide), add_zero, add_zero]; rfl
    have d1 : H.form (e 1) d = H.q (e 1) := by
      rw [hd, H.add_right, H.add_right, o 1 0 (by decide), o 1 2 (by decide), add_zero, zero_add]; rfl
    have d2 : H.form (e 2) d = H.q (e 2) := by
      rw [hd, H.add_right, H.add_right, o 2 0 (by decide), o 2 1 (by decide), zero_add, zero_add]; rfl
    have dn : d ≠ 0 := fun k => H.q_ne (ne 0) (by rw [← d0, k, H.zero_right])
    -- a vector on the line of two is orthogonal to the third
    have off : ∀ {j k l : Fin 3} {x : V} (hx : x ≠ 0), j ≠ l → k ≠ l → H.form (e l) x ≠ 0 →
        ¬ (line D x hx).1 ≤ (line D (e j) (ne j)).1 ⊔ (line D (e k) (ne k)).1 := by
      intro j k l x hx jl kl h le
      have : (line D (e j) (ne j)).1 ⊔ (line D (e k) (ne k)).1 ≤ H.perp (line D (e l) (ne l)).1 :=
        sup_le ((line_le _).2 (H.mem_perp_span.2 (o l j jl.symm)))
          ((line_le _).2 (H.mem_perp_span.2 (o l k kl.symm)))
      exact h (H.mem_perp_span.1 ((line_le hx).1 (le.trans this)))
    refine ⟨(line D (e 0) (ne 0)).1, (line D (e 1) (ne 1)).1, (line D (e 2) (ne 2)).1,
      (line D d dn).1, (line D _ _).2, (line D _ _).2, (line D _ _).2, (line D _ _).2, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      have : e 1 ∈ (line D (e 0) (ne 0)).1 := by rw [k]; exact Submodule.mem_span_singleton_self _
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 this
      have h1 := H.smul_right (e 1) (e 0) a.unop
      rw [MulOpposite.op_unop, ha, o 1 0 (by decide), zero_mul] at h1
      exact H.q_ne (ne 1) h1
    · exact off (ne 2) (l := 2) (by decide) (by decide) (H.q_ne (ne 2))
    · exact off dn (l := 2) (by decide) (by decide) (by rw [d2]; exact H.q_ne (ne 2))
    · exact off dn (l := 1) (by decide) (by decide) (by rw [d1]; exact H.q_ne (ne 1))
    · exact off dn (l := 0) (by decide) (by decide) (by rw [d0]; exact H.q_ne (ne 0))

end Herm

section standard

variable (K : Type*) [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]

theorem finrank_op (D : Type*) [DivisionRing D] : Module.finrank Dᵐᵒᵖ D = 1 :=
  finrank_eq_one (1 : D) one_ne_zero fun x => ⟨MulOpposite.op x, one_mul x⟩

theorem finrank_std (D : Type*) [DivisionRing D] (ι : Type*) [Fintype ι] :
    Module.finrank Dᵐᵒᵖ (ι → D) = Fintype.card ι := by
  rw [Module.finrank_pi_fintype]
  simp only [finrank_op, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-- The plane `K P²` of the subspaces of `K³` -/
theorem std_isPlane : (std K (Fin 3)).ortho.IsPlane := (std K (Fin 3)).isPlane (finrank_std K _)

variable {K}

theorem std_positive (ι : Type*) [Fintype ι] : (std K ι).Positive (RingHom.id K) := by
  intro v w hv hw
  have len : ∀ v : ι → K, (std K ι).q v = algebraMap ℝ K (∑ i, ‖v i‖ ^ 2) := Scalars.sum_eq
  have pos : ∀ {v : ι → K}, v ≠ 0 → 0 < ∑ i, ‖v i‖ ^ 2 := by
    intro v hv
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) fun h => ?_
    exact (std K ι).q_ne hv (by rw [len, ← h, map_zero])
  refine ⟨(∑ i, ‖w i‖ ^ 2)⁻¹ * ∑ i, ‖v i‖ ^ 2, mul_pos (inv_pos.2 (pos hw)) (pos hv), ?_⟩
  rw [RingHom.id_apply, len, len, map_mul, map_inv₀]

variable (K)

/-- **The standard transition probability of `Kⁿ`**, the Born weight `|v_P|²/|v|²` -/
def stdProb (ι : Type*) [Fintype ι] [Nonempty ι] : Point (Submodule Kᵐᵒᵖ (ι → K)) →
    Submodule Kᵐᵒᵖ (ι → K) → ℝ := (std_positive (K := K) ι).exists_transition.choose

variable {K} {ι : Type*} [Fintype ι] [Nonempty ι]

theorem stdProb_transition : (std K ι).ortho.IsTransition (stdProb K ι) :=
  (std_positive (K := K) ι).exists_transition.choose_spec.2

/-- the square of the length of the projection, over that of the vector -/
theorem stdProb_eq {v : ι → K} (hv : v ≠ 0) {P : Submodule Kᵐᵒᵖ (ι → K)} {u : ι → K}
    (hu : (std K ι).IsProj P v u) :
    stdProb K ι (line K v hv) P = (∑ i, ‖u i‖ ^ 2) / ∑ i, ‖v i‖ ^ 2 := by
  have h := (std_positive (K := K) ι).exists_transition.choose_spec.1 v hv P u hu
  have len : ∀ v : ι → K, (std K ι).q v = algebraMap ℝ K (∑ i, ‖v i‖ ^ 2) := Scalars.sum_eq
  refine Scalars.real_inj (K := K) (h.trans ?_)
  rw [RingHom.id_apply, len, len, ← map_inv₀, ← map_mul, div_eq_inv_mul]

/-- for two unit vectors it is `|⟨w, v⟩|²` -/
theorem stdProb_line {v w : ι → K} (hv : v ≠ 0) (hw : w ≠ 0) (qv : (std K ι).q v = 1)
    (qw : (std K ι).q w = 1) :
    stdProb K ι (line K v hv) (line K w hw).1 = ‖(std K ι).form w v‖ ^ 2 := by
  have one : ∀ {v : ι → K}, (std K ι).q v = 1 → ∑ i, ‖v i‖ ^ 2 = 1 := fun {v} h => by
    refine Scalars.real_inj (K := K) ?_
    rw [map_one, ← h]; exact (Scalars.sum_eq v).symm
  rw [stdProb_eq hv ((std K ι).isProj_line hw v), one qv, div_one]
  have co : (std K ι).co w v = (std K ι).form w v := by unfold Herm.co; rw [qw, inv_one, one_mul]
  rw [co]
  have : ∀ i, ‖(w <• (std K ι).form w v) i‖ ^ 2 = ‖w i‖ ^ 2 * ‖(std K ι).form w v‖ ^ 2 := fun i => by
    show ‖w i * (std K ι).form w v‖ ^ 2 = _
    rw [norm_mul, mul_pow]
  rw [Finset.sum_congr rfl fun i _ => this i, ← Finset.sum_mul, one qw, one_mul]

end standard

end ChainLaw
