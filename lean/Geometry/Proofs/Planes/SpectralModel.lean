import Geometry.Proofs.Planes.Spectral
import Geometry.Proofs.Spaces.ModelLattice

/-!
# Models from a spectral theorem: effects, filters, and the projection postulate
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

universe u v

namespace ChainLaw

namespace Spectral

open StateSpace

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Spectral O V)

/-- linear maps that agree at the points are equal -/
theorem ext_lin {M : Type*} [AddCommMonoid M] [Module ℝ M] {f g : V →ₗ[ℝ] M} (h : ∀ x : Point L, f (S.E x.1) = g (S.E x.1)) : f = g := by
  refine LinearMap.ext fun v => ?_
  obtain ⟨n, x, c, -, -, rfl⟩ := S.spec v
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, h]

theorem ext_rho {φ ψ : S.W →ₗ[ℝ] S.W} (h : ∀ x, φ (S.rho x) = ψ (S.rho x)) : φ = ψ := by
  have e := S.ext_lin (f := φ ∘ₗ S.vec.symm.toLinearMap) (g := ψ ∘ₗ S.vec.symm.toLinearMap) h
  refine LinearMap.ext fun v => ?_
  have := congrArg (fun f : V →ₗ[ℝ] S.W => f (S.vec v)) e
  have this : φ (S.vec.symm (S.vec v)) = ψ (S.vec.symm (S.vec v)) := this
  rwa [LinearEquiv.symm_apply_apply] at this

/-! ### Effects -/

/-- a vector between `0` and `1` is an effect -/
theorem vector_effect {X : V} (h0 : S.Pos X) (h1 : S.Pos (S.E ⊤ - X)) {f : S.W →L[ℝ] ℝ} (hf : ∀ v, f v = ⟪S.vec v, X⟫_ℝ) : f ∈ S.states.effects := by
  intro v hv
  have hv : S.Pos (S.vec v) := hv
  rw [hf, e_apply]
  refine ⟨hv.inner S h0, ?_⟩
  have := hv.inner S h1
  rw [inner_sub_right] at this
  unfold tr; linarith

theorem effC_effect (P : L) : S.effC P ∈ S.states.effects :=
  S.vector_effect (S.pos_E P) (by rw [← S.perp]; exact S.pos_E _) (S.effC_apply P)

/-- the values of the order of the lattice -/
theorem effC_le {P Q : L} : P ≤ Q ↔ ∀ v ∈ S.states.cone, S.effC P v ≤ S.effC Q v := by
  constructor
  · intro h v hv
    obtain ⟨n, x, c, hc, -, -, e⟩ := (S.mem_cone.1 hv).spec
    rw [effC_apply, effC_apply, e, sum_inner, sum_inner]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [real_inner_smul_left, real_inner_smul_left]
    refine mul_le_mul_of_nonneg_left ?_ (hc i)
    by_cases k : (x i).1 ≤ O.perp Q
    · rw [S.orthogonal' k, S.orthogonal' (k.trans (O.anti h))]
    · obtain ⟨y, hy, -⟩ := S.foot (x i) Q k
      have := S.trans.chain (x i) Q P h k y hy
      rw [this]
      exact mul_le_of_le_one_right (S.trans.nonneg _ _) (S.trans.le_one _ _)
  · intro h
    refine S.atomistic P Q fun x hx => ?_
    have := h _ (S.rho_state x).1
    rw [(S.effC_one P x).2 hx] at this
    exact (S.effC_one Q x).1 (le_antisymm (effect_state (S.effC_effect Q) (S.rho_state x)).2 this)

theorem effC_inj : Function.Injective S.effC := fun P Q h => le_antisymm (S.effC_le.2 fun v _ => by rw [h]) (S.effC_le.2 fun v _ => by rw [h])

theorem effC_perp (P : L) : S.effC (O.perp P) = S.states.e - S.effC P := by
  refine ContinuousLinearMap.ext fun v => ?_
  show S.effC _ v = S.effC ⊤ v - S.effC P v
  rw [effC_apply, effC_apply, effC_apply, S.perp, inner_sub_right]

theorem effC_bot : S.effC ⊥ = 0 := ContinuousLinearMap.ext fun v => by rw [effC_apply, S.bot, inner_zero_right]; rfl

/-- points that exclude one another add up to their join -/
theorem E_sup {n : ℕ} {x : Fin n → Point L} (o : ∀ i j, i ≠ j → (x i).1 ≤ O.perp (x j).1) (I : Finset (Fin n)) :
    S.E (I.sup fun i => (x i).1) = ∑ i ∈ I, S.E (x i).1 := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sup_empty, S.bot, Finset.sum_empty]
  | insert j I hj ih =>
    rw [Finset.sup_insert, Finset.sum_insert hj, ← ih]
    refine S.join _ _ ?_
    have : (I.sup fun i => (x i).1) ≤ O.perp (x j).1 := Finset.sup_le fun i hi => o i j fun e => hj (e ▸ hi)
    have := O.anti this
    rwa [O.invol] at this

section finite

variable [FiniteDimensional ℝ V]

instance : FiniteDimensional ℝ S.W := inferInstanceAs (FiniteDimensional ℝ V)

/-- **the effects are the vectors between `0` and `1`** -/
theorem effect_vector {f : S.W →L[ℝ] ℝ} (hf : f ∈ S.states.effects) :
    ∃ X : V, S.Pos X ∧ S.Pos (S.E ⊤ - X) ∧ ∀ v, f v = ⟪S.vec v, X⟫_ℝ := by
  let F : V →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (f.toLinearMap ∘ₗ S.vec.symm.toLinearMap)
  let X := (InnerProductSpace.toDual ℝ V).symm F
  have val : ∀ v, f v = ⟪S.vec v, X⟫_ℝ := fun v => by
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
    show f v = f (S.vec.symm (S.vec v)); rw [LinearEquiv.symm_apply_apply]
  have out : ∀ x : Point L, 0 ≤ ⟪X, S.E x.1⟫_ℝ ∧ ⟪X, S.E x.1⟫_ℝ ≤ 1 := fun x => by
    have := effect_state hf (S.rho_state x)
    rwa [val, rho_vec, real_inner_comm] at this
  refine ⟨X, fun x => (out x).1, fun x => ?_, val⟩
  rw [inner_sub_left, real_inner_comm (S.E x.1) (S.E ⊤), show ⟪S.E x.1, S.E ⊤⟫_ℝ = 1 from S.tr_pt x]
  linarith [(out x).2]

/-- **an extreme effect is a proposition** -/
theorem extreme_effC {f : S.W →L[ℝ] ℝ} (hf : f ∈ S.states.effects.extremePoints ℝ) : ∃ P, f = S.effC P := by
  classical
  obtain ⟨X, h0, h1, val⟩ := S.effect_vector hf.1
  obtain ⟨n, x, c, hc, o, s, e⟩ := h0.spec
  have c1 : ∀ i, c i ≤ 1 := fun i => by
    have := h1 (x i)
    rw [inner_sub_left, real_inner_comm (S.E (x i).1) (S.E ⊤), show ⟪S.E (x i).1, S.E ⊤⟫_ℝ = 1 from S.tr_pt _, e, S.coeff o] at this
    linarith
  -- the functional of a vector
  let G : V → (S.W →L[ℝ] ℝ) := fun Y => LinearMap.toContinuousLinearMap ((innerₛₗ ℝ Y).comp S.vec.toLinearMap)
  have Gv : ∀ Y v, G Y v = ⟪S.vec v, Y⟫_ℝ := fun Y v => real_inner_comm _ _
  -- every coefficient is zero or one
  have zo : ∀ i, c i = 0 ∨ c i = 1 := by
    intro j
    by_contra k
    push Not at k
    set ε := min (c j) (1 - c j) with hε
    have ε0 : 0 < ε := lt_min (lt_of_le_of_ne (hc j) (Ne.symm k.1)) (by have := lt_of_le_of_ne (c1 j) k.2; linarith)
    have ε1 : ε ≤ c j := min_le_left _ _
    have ε2 : ε ≤ 1 - c j := min_le_right _ _
    have shape : ∀ r : ℝ, X + r • S.E (x j).1 = ∑ i, (c i + if i = j then r else 0) • S.E (x i).1 := by
      intro r
      rw [e]
      simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have one : ∀ d : Fin n → ℝ, S.E ⊤ - ∑ i, d i • S.E (x i).1 = ∑ i, (1 - d i) • S.E (x i).1 := by
      intro d
      rw [← s, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [sub_smul, one_smul]
    have mem : ∀ r : ℝ, |r| ≤ ε → G (X + r • S.E (x j).1) ∈ S.states.effects := by
      intro r hr
      have hr := abs_le.1 hr
      refine S.vector_effect ?_ ?_ (Gv _)
      · rw [shape]
        refine Pos.sum S _ fun i _ => (S.pt_pos _).smul S ?_
        by_cases ij : i = j
        · rw [if_pos ij, ij]; linarith
        · rw [if_neg ij, add_zero]; exact hc i
      · rw [shape, one]
        refine Pos.sum S _ fun i _ => (S.pt_pos _).smul S ?_
        by_cases ij : i = j
        · rw [if_pos ij, ij]; linarith
        · rw [if_neg ij, add_zero]; linarith [c1 i]
    have := hf.2 (mem ε (by rw [abs_of_pos ε0])) (mem (-ε) (by rw [abs_neg, abs_of_pos ε0])) ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
      ext v
      show 1 / 2 * G _ v + 1 / 2 * G _ v = f v
      rw [Gv, Gv, val, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring⟩
    have := congrArg (fun f : S.W →L[ℝ] ℝ => f (S.rho (x j))) this
    have this : G (X + ε • S.E (x j).1) (S.rho (x j)) = f (S.rho (x j)) := this
    rw [Gv, val, inner_add_right, real_inner_smul_right, rho_vec, S.self] at this
    linarith
  refine ⟨(Finset.univ.filter fun i => c i = 1).sup fun i => (x i).1, ContinuousLinearMap.ext fun v => ?_⟩
  rw [val, effC_apply, S.E_sup o, e, Finset.sum_filter]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases zo i with h | h
  · rw [h, zero_smul, if_neg zero_ne_one]
  · rw [h, one_smul, if_pos rfl]

/-- **and every proposition is an extreme effect** -/
theorem effC_extreme (P : L) : S.effC P ∈ S.states.effects.extremePoints ℝ := by
  classical
  refine ⟨S.effC_effect P, fun g hg k hk hs => ?_⟩
  obtain ⟨a, b, a0, b0, ab, e⟩ := hs
  obtain ⟨X, h0, h1, vX⟩ := S.effect_vector hg
  have ev : ∀ x : Point L, a * g (S.rho x) + b * k (S.rho x) = ⟪S.E x.1, S.E P⟫_ℝ := fun x => by
    have := congrArg (fun f : S.W →L[ℝ] ℝ => f (S.rho x)) e
    have this : a * g (S.rho x) + b * k (S.rho x) = S.effC P (S.rho x) := this
    rwa [effC_rho] at this
  have on : ∀ x : Point L, x.1 ≤ P → ⟪X, S.E x.1⟫_ℝ = 1 := by
    intro x hx
    have h := ev x
    rw [show ⟪S.E x.1, S.E P⟫_ℝ = 1 from (S.trans.one_iff x P).2 hx] at h
    have b1 := effect_state hg (S.rho_state x)
    have b2 := effect_state hk (S.rho_state x)
    have : g (S.rho x) = 1 := by nlinarith
    rwa [vX, rho_vec, real_inner_comm] at this
  have off : ∀ x : Point L, x.1 ≤ O.perp P → ⟪X, S.E x.1⟫_ℝ = 0 := by
    intro x hx
    have h := ev x
    rw [show ⟪S.E x.1, S.E P⟫_ℝ = 0 from (S.trans.zero_iff x P).2 hx] at h
    have b1 := effect_state hg (S.rho_state x)
    have b2 := effect_state hk (S.rho_state x)
    have : g (S.rho x) = 0 := by nlinarith
    rwa [vX, rho_vec, real_inner_comm] at this
  obtain ⟨n, x, c, hc, o, s, e'⟩ := h0.spec
  -- the points with a coefficient that does not vanish lie below `P`
  have low : ∀ i, c i ≠ 0 → (x i).1 ≤ P := by
    intro i hi
    have : O.perp P ≤ O.perp (x i).1 := S.atomistic _ _ fun y hy => by
      have h := off y hy
      rw [e', sum_inner] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by rw [real_inner_smul_left]; exact mul_nonneg (hc i) (S.trans.nonneg _ _)).1 h i (Finset.mem_univ i)
      rw [real_inner_smul_left] at this
      have := (mul_eq_zero.1 this).resolve_left hi
      rw [real_inner_comm] at this
      exact (S.trans.zero_iff y (x i).1).1 this
    have := O.anti this
    rwa [O.invol, O.invol] at this
  have c1 : ∀ i, c i ≠ 0 → c i = 1 := fun i hi => by
    have := on (x i) (low i hi)
    rwa [e', S.coeff o] at this
  set Q := (Finset.univ.filter fun i => c i ≠ 0).sup fun i => (x i).1 with hQ
  have XQ : X = S.E Q := by
    rw [hQ, S.E_sup o, e', Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c i = 0
    · rw [h, zero_smul, if_neg (fun k => k rfl)]
    · rw [if_pos h, c1 i h, one_smul]
  have QP : Q = P := by
    refine le_antisymm (Finset.sup_le fun i hi => low i (Finset.mem_filter.1 hi).2) (S.atomistic _ _ fun y hy => ?_)
    have := on y hy
    rw [XQ, real_inner_comm] at this
    exact (S.trans.one_iff y Q).1 this
  exact ContinuousLinearMap.ext fun v => by rw [vX, XQ, QP, effC_apply]

end finite

/-! ### Filters -/

/-- the filter of a proposition -/
def fil (P : L) : S.W →ₗ[ℝ] S.W := S.vec.symm.toLinearMap ∘ₗ S.U P ∘ₗ S.vec.toLinearMap

theorem fil_vec (P : L) (v : S.W) : S.vec (S.fil P v) = S.U P (S.vec v) := LinearEquiv.apply_symm_apply _ _

theorem fil_zero {x : Point L} {P : L} (h : x.1 ≤ O.perp P) : S.fil P (S.rho x) = 0 := by
  refine LinearEquiv.injective S.vec ?_
  rw [fil_vec, rho_vec, S.U_zero x P h, map_zero]

theorem fil_foot {x : Point L} {P : L} (h : ¬ x.1 ≤ O.perp P) : ∃ y : Point L, y.1 = O.foot x.1 P ∧ S.fil P (S.rho x) = S.effC P (S.rho x) • S.rho y := by
  obtain ⟨y, hy, e⟩ := S.foot x P h
  refine ⟨y, hy, LinearEquiv.injective S.vec ?_⟩
  rw [fil_vec, rho_vec, e, map_smul, rho_vec, effC_rho]

/-- the filter of a pure state `α`: `v ↦ ⟨α, v⟩ α` -/
def pfil (α : S.W) : S.W →ₗ[ℝ] S.W where
  toFun v := ⟪S.vec α, S.vec v⟫_ℝ • α
  map_add' v w := by rw [map_add, inner_add_right, add_smul]
  map_smul' r v := by rw [map_smul, real_inner_smul_right, mul_smul]; rfl

theorem pfil_apply (α v : S.W) : S.pfil α v = ⟪S.vec α, S.vec v⟫_ℝ • α := rfl

theorem fil_pt (x : Point L) : S.fil x.1 = S.pfil (S.rho x) := by
  refine S.ext_rho fun z => ?_
  rw [pfil_apply, rho_vec, rho_vec]
  by_cases h : z.1 ≤ O.perp x.1
  · rw [S.fil_zero h, real_inner_comm, show ⟪S.E z.1, S.E x.1⟫_ℝ = 0 from S.orthogonal h, zero_smul]
  · obtain ⟨y, hy, e⟩ := S.fil_foot h
    have yx : y = x := Subtype.ext ((x.2.le_iff.1 (by rw [hy]; exact inf_le_right)).resolve_left y.2.1)
    rw [e, yx, effC_rho, real_inner_comm]

theorem e_fil (P : L) (v : S.W) : S.states.e (S.fil P v) = S.effC P v := by
  have : S.states.e.toLinearMap ∘ₗ S.fil P ∘ₗ S.vec.symm.toLinearMap = (S.effC P).toLinearMap ∘ₗ S.vec.symm.toLinearMap := S.ext_lin fun x => by
    show S.states.e (S.fil P (S.rho x)) = S.effC P (S.rho x)
    by_cases h : x.1 ≤ O.perp P
    · rw [S.fil_zero h, map_zero, effC_rho, show ⟪S.E x.1, S.E P⟫_ℝ = 0 from (S.trans.zero_iff x P).2 h]
    · obtain ⟨y, -, e⟩ := S.fil_foot h
      rw [e, map_smul, (S.rho_state y).2, smul_eq_mul, mul_one]
  have := congrArg (fun f : V →ₗ[ℝ] ℝ => f (S.vec v)) this
  have this : S.states.e (S.fil P (S.vec.symm (S.vec v))) = S.effC P (S.vec.symm (S.vec v)) := this
  rwa [LinearEquiv.symm_apply_apply] at this

/-- **these maps are filters** -/
theorem fil_filter (P : L) : S.states.IsFilter S.pfil (S.fil P) where
  pos v hv := by
    rw [mem_cone, fil_vec]
    obtain ⟨n, x, c, hc, -, -, e⟩ := (S.mem_cone.1 hv).spec
    rw [e, map_sum]
    refine Pos.sum S _ fun i _ => ?_
    rw [map_smul]
    refine Pos.smul S (hc i) ?_
    by_cases h : (x i).1 ≤ O.perp P
    · rw [S.U_zero _ _ h]; exact S.pos_zero
    · obtain ⟨y, -, e⟩ := S.foot _ _ h
      rw [e]; exact (S.pt_pos y).smul S (S.trans.nonneg _ _)
  le v hv := by rw [e_fil]; exact (S.effC_effect P v hv).2
  P1 α hα := by
    obtain ⟨x, rfl⟩ := S.pure_iff.1 hα
    by_cases h : x.1 ≤ O.perp P
    · exact ⟨0, le_rfl, _, hα, by rw [S.fil_zero h, zero_smul]⟩
    · obtain ⟨y, -, e⟩ := S.fil_foot h
      exact ⟨_, (S.effC_effect P _ (S.rho_state x).1).1, _, S.pure_iff.2 ⟨y, rfl⟩, e⟩
  F1 α hα h := by
    obtain ⟨x, rfl⟩ := S.pure_iff.1 hα
    rw [e_fil, effC_one] at h
    have n : ¬ x.1 ≤ O.perp P := fun k => x.2.1 (le_bot_iff.1 (by rw [← O.disj P]; exact le_inf h k))
    obtain ⟨y, hy, e⟩ := S.fil_foot n
    have yx : y = x := by
      -- the foot of `x` in `P` is `x`
      have xy : x.1 ≤ y.1 := by rw [hy]; exact le_inf le_sup_left h
      exact (Subtype.ext ((y.2.le_iff.1 xy).resolve_left x.2.1)).symm
    rw [e, yx, (S.effC_one P x).2 h, one_smul]
  F2 α hα := by
    obtain ⟨x, rfl⟩ := S.pure_iff.1 hα
    by_cases h : x.1 ≤ O.perp P
    · rw [S.fil_zero h, map_zero]
    · obtain ⟨y, hy, e⟩ := S.fil_foot h
      rw [e, map_smul, map_smul, map_smul, e_fil, (S.effC_one P y).2 (by rw [hy]; exact inf_le_right), (S.rho_state y).2]
  I1 α hα hn := by
    obtain ⟨x, rfl⟩ := S.pure_iff.1 hα
    by_cases h : x.1 ≤ O.perp P
    · exact absurd (S.fil_zero h) hn
    obtain ⟨y, hy, e⟩ := S.fil_foot h
    have p0 : S.effC P (S.rho x) ≠ 0 := by rw [effC_rho]; exact fun k => h ((S.trans.zero_iff x P).1 k)
    have ee : S.states.e (S.fil P (S.rho x)) = S.effC P (S.rho x) := S.e_fil P _
    rw [ee, e, inv_smul_smul₀ p0, pfil_apply, map_smul, (S.rho_state y).2, rho_vec, rho_vec, smul_eq_mul, mul_one, effC_rho]
    have := S.trans.chain x P y.1 (by rw [hy]; exact inf_le_right) h y hy
    beta_reduce at this
    rw [S.self, mul_one] at this
    rw [← this, real_inner_comm]

theorem fil_inj : Function.Injective S.fil := fun P Q h => S.effC_inj (ContinuousLinearMap.ext fun v => by rw [← e_fil, h, e_fil])

section finite

variable [FiniteDimensional ℝ V]

/-- **every filter is one of them** -/
theorem filter_fil {φ : S.W →ₗ[ℝ] S.W} (h : S.states.IsFilter S.pfil φ) : ∃ P, S.fil P = φ := by
  classical
  -- the effect `e ∘ φ` as a vector
  have ef : S.states.e.comp h.toIsOperation.cont ∈ S.states.effects := fun v hv => ⟨e_nonneg (h.pos v hv), h.le v hv⟩
  obtain ⟨X, h0, h1, val⟩ := S.effect_vector ef
  have val : ∀ v, S.states.e (φ v) = ⟪S.vec v, X⟫_ℝ := val
  obtain ⟨n, x, c, hc, o, s, e'⟩ := h0.spec
  have c1 : ∀ i, c i ≤ 1 := fun i => by
    have := h1 (x i)
    rw [inner_sub_left, real_inner_comm (S.E (x i).1) (S.E ⊤), show ⟪S.E (x i).1, S.E ⊤⟫_ℝ = 1 from S.tr_pt _, e', S.coeff o] at this
    linarith
  set P := (Finset.univ.filter fun i => c i = 1).sup fun i => (x i).1 with hP
  have EP : S.E P = ∑ i, (if c i = 1 then 1 else 0 : ℝ) • S.E (x i).1 := by
    rw [hP, S.E_sup o, Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ => by by_cases k : c i = 1 <;> simp [k]
  have sum1 : ∀ z : Point L, ∑ i, ⟪S.E z.1, S.E (x i).1⟫_ℝ = 1 := fun z => by rw [← inner_sum, s]; exact S.tr_pt z
  have valX : ∀ z : Point L, ⟪S.E z.1, X⟫_ℝ = ∑ i, c i * ⟪S.E z.1, S.E (x i).1⟫_ℝ := fun z => by
    rw [e', inner_sum]; exact Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _
  have valP : ∀ z : Point L, ⟪S.E z.1, S.E P⟫_ℝ = ∑ i, (if c i = 1 then 1 else 0 : ℝ) * ⟪S.E z.1, S.E (x i).1⟫_ℝ := fun z => by
    rw [EP, inner_sum]; exact Finset.sum_congr rfl fun i _ => real_inner_smul_right _ _ _
  -- the vector is at least the element
  have ge : ∀ z : Point L, ⟪S.E z.1, S.E P⟫_ℝ ≤ ⟪S.E z.1, X⟫_ℝ := fun z => by
    rw [valX, valP]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (S.trans.nonneg z (x i).1)
    by_cases k : c i = 1
    · rw [if_pos k, k]
    · rw [if_neg k]; exact hc i
  -- where it is one, the point lies below the element
  have mP : ∀ z : Point L, ⟪S.E z.1, X⟫_ℝ = 1 → z.1 ≤ P := by
    intro z hz
    refine (S.trans.one_iff z P).1 ?_
    rw [valP]
    have d : ∑ i, (1 - c i) * ⟪S.E z.1, S.E (x i).1⟫_ℝ = 0 := by
      have : ∑ i, (1 - c i) * ⟪S.E z.1, S.E (x i).1⟫_ℝ = ∑ i, ⟪S.E z.1, S.E (x i).1⟫_ℝ - ∑ i, c i * ⟪S.E z.1, S.E (x i).1⟫_ℝ := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, sum1, ← valX, hz, sub_self]
    have each := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (by linarith [c1 i]) (S.trans.nonneg z (x i).1)).1 d
    refine Eq.trans ?_ (sum1 z)
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases k : c i = 1
    · rw [if_pos k, one_mul]
    · rw [if_neg k, zero_mul]
      exact ((mul_eq_zero.1 (each i hi)).resolve_left fun j => k (by linarith)).symm
  refine ⟨P, S.ext_rho fun z => ?_⟩
  have a1 : S.states.e (φ (S.rho z)) = ⟪S.E z.1, X⟫_ℝ := by rw [val, rho_vec]
  obtain ⟨r, r0, β, hβ, eβ⟩ := h.P1 _ (S.pure_iff.2 ⟨z, rfl⟩)
  have rv : r = ⟪S.E z.1, X⟫_ℝ := by rw [← a1, eβ, map_smul, pure_e hβ, smul_eq_mul, mul_one]
  by_cases rz : r = 0
  · -- both are zero
    have pz : z.1 ≤ O.perp P := (S.trans.zero_iff z P).1 (le_antisymm (by rw [← rz, rv]; exact ge z) (S.trans.nonneg z P))
    rw [S.fil_zero pz, eβ, rz, zero_smul]
  · obtain ⟨t, rfl⟩ := S.pure_iff.1 hβ
    -- (F2) puts `t` below `P`
    have f2 := h.F2 _ (S.pure_iff.2 ⟨z, rfl⟩)
    rw [eβ, map_smul, map_smul, map_smul, pure_e hβ, smul_eq_mul, smul_eq_mul, mul_one, val, rho_vec] at f2
    have tP : t.1 ≤ P := mP t (mul_left_cancel₀ rz (by rw [f2, mul_one]))
    -- (I1) gives the value
    have n0 : φ (S.rho z) ≠ 0 := fun k => rz (by rw [rv, ← a1, k, map_zero])
    have i1 := h.I1 _ (S.pure_iff.2 ⟨z, rfl⟩) n0
    rw [a1, ← rv, eβ, inv_smul_smul₀ rz, pfil_apply, map_smul, pure_e hβ, rho_vec, rho_vec, smul_eq_mul, mul_one, real_inner_comm] at i1
    have zP : ¬ z.1 ≤ O.perp P := fun k => rz (by
      rw [i1]; exact (S.trans.zero_iff z t.1).2 (k.trans (O.anti tP)))
    obtain ⟨y, hy, e⟩ := S.fil_foot zP
    have ch := S.trans.chain z P t.1 tP zP y hy
    beta_reduce at ch
    -- all the inequalities are equalities
    have g := ge z
    rw [← rv, i1, ch] at g
    have pp : 0 < ⟪S.E z.1, S.E P⟫_ℝ := lt_of_le_of_ne (S.trans.nonneg z P) fun k => zP ((S.trans.zero_iff z P).1 k.symm)
    have y1 : ⟪S.E y.1, S.E t.1⟫_ℝ = 1 := by
      have l1 := S.trans.le_one y t.1
      beta_reduce at l1
      nlinarith
    have yt : y = t := Subtype.ext ((t.2.le_iff.1 ((S.trans.one_iff y t.1).1 y1)).resolve_left y.2.1)
    rw [e, eβ, i1, ch, y1, mul_one, yt, effC_rho]

/-- **The projection postulate**: the lattice with these states, effects and filters is a model of Axioms 2, 4
    and 7. -/
def model : Postulate S.states O where
  sub := subset_rfl
  weak_compact := effects_weak_compact
  convex := effects_convex
  rest _ _ _ h := h
  plane _ _ _ h _ := h
  eff := S.effC
  range := by
    ext f
    constructor
    · rintro ⟨P, rfl⟩
      by_cases P0 : P = ⊥
      · rw [P0, effC_bot]; exact Set.mem_insert _ _
      · -- there is a point below `P`
        obtain ⟨x, hx⟩ : ∃ x : Point L, x.1 ≤ P := by
          by_contra k
          push Not at k
          exact P0 (le_bot_iff.1 (S.atomistic P ⊥ fun x hx => absurd hx (k x)))
        exact Set.mem_insert_of_mem _ ⟨S.effC_extreme P, _, S.pure_iff.2 ⟨x, rfl⟩, (S.effC_one P x).2 hx⟩
    · rintro (rfl | ⟨h, -⟩)
      · exact ⟨⊥, S.effC_bot⟩
      · obtain ⟨P, rfl⟩ := S.extreme_effC h; exact ⟨P, rfl⟩
  le_iff P Q := S.effC_le
  perp := S.effC_perp
  modular := S.modular
  atomistic := S.atomistic
  strong P Q _ h := S.atomistic P Q fun x hx => (S.effC_one Q x).1 (h _ (S.pure_iff.2 ⟨x, rfl⟩) ((S.effC_one P x).2 hx))
  fil := S.pfil
  S1 α hα := by
    obtain ⟨x, rfl⟩ := S.pure_iff.1 hα
    refine ⟨by rw [← fil_pt]; exact S.fil_filter _, fun β hβ => ?_⟩
    obtain ⟨y, rfl⟩ := S.pure_iff.1 hβ
    rw [← fil_pt, e_fil, effC_one]
    constructor
    · intro m; rw [Subtype.ext ((x.2.le_iff.1 m).resolve_left y.2.1)]
    · intro e
      have e := congrArg S.vec e
      rw [rho_vec, rho_vec] at e
      refine (S.trans.one_iff y x.1).1 ?_
      rw [e, S.self]
  S2 φ hφ := by
    obtain ⟨P, rfl⟩ := S.filter_fil hφ
    refine ⟨S.fil (O.perp P), S.fil_filter _, fun v => ?_⟩
    rw [e_fil, e_fil, effC_perp]; rfl
  Φ := S.fil
  Φ_inj := S.fil_inj
  Φ_range := by
    ext φ
    constructor
    · rintro ⟨P, rfl⟩; exact S.fil_filter P
    · intro h; exact S.filter_fil h
  Φ_eff P α _ := (S.e_fil P α).symm

theorem model_st (x : Point L) : S.model.st x = S.rho x :=
  ((S.model.st_iff x (S.pure_iff.2 ⟨x, rfl⟩)).1 ((S.effC_one _ x).2 le_rfl)).symm

/-- its probabilities -/
theorem model_p (x : Point L) (P : L) : S.model.p x P = ⟪S.E x.1, S.E P⟫_ℝ := by
  unfold PostulateRest.p; rw [model_st]; exact S.effC_rho P x

end finite

end Spectral

end ChainLaw
