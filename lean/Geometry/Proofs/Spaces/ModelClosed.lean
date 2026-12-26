import Geometry.Proofs.Spaces.Main
import Geometry.Proofs.Spaces.ModelChain
import Geometry.Proofs.Spaces.ModelEffects
import Shared.Space.Converse

/-!
# In finite dimension the scalars are complete

The opening step of `Geometry.postulate_spaces`: if the state space has finite dimension, the embedding of the
scalars in `ℝ`, `ℂ` or `ℍ` is onto.  A limit of pure states of a plane is a pure state, because the faces of the
planes are smooth.
-/

set_option autoImplicit false

open scoped RightActions
open Filter Topology

namespace ChainLaw

namespace Scalars

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]

/-- twice the real part of `b̄ a` in the lengths of `1 + ν b̄ a` and of `a - b` -/
theorem lengths (a b : K) : ∃ T : ℝ, (∀ ν : ℝ, ‖1 + algebraMap ℝ K ν * (star b * a)‖ ^ 2 = 1 + ν ^ 2 * (‖b‖ * ‖a‖) ^ 2 + ν * T) ∧
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - T := by
  set z := star b * a with hz
  have sz : star z = star a * b := by rw [hz, StarMul.star_mul, star_star]
  refine ⟨‖1 + z‖ ^ 2 - 1 - ‖z‖ ^ 2, fun ν => ?_, ?_⟩
  · have h1 := two_re (algebraMap ℝ K ν * z)
    have h2 := two_re z
    have h3 : algebraMap ℝ K ν * z + star (algebraMap ℝ K ν * z) = algebraMap ℝ K ν * (z + star z) := by
      rw [StarMul.star_mul, star_real, ← comm_real, mul_add]
    rw [h1, h2, ← map_mul] at h3
    have h4 := real_inj h3
    have h5 : ‖algebraMap ℝ K ν * z‖ ^ 2 = ν ^ 2 * (‖b‖ * ‖a‖) ^ 2 := by
      rw [norm_mul, norm_algebraMap', Real.norm_eq_abs, mul_pow, sq_abs, hz, norm_mul, norm_star]
    rw [h5] at h4
    linarith
  · refine real_inj (K := K) ?_
    rw [← star_mul, map_sub, map_add, ← star_mul, ← star_mul, ← two_re, sz, star_sub]
    noncomm_ring

/-- **the Born weight between two lines `(1, a)` and `(1, b)`** of a plane with the form `x̄x + ν ȳy` -/
noncomputable def lineKer (ν : ℝ) (a b : K) : ℝ :=
  ‖1 + algebraMap ℝ K ν * (star b * a)‖ ^ 2 / ((1 + ν * ‖b‖ ^ 2) * (1 + ν * ‖a‖ ^ 2))

theorem lineKer_den {ν : ℝ} (h : 0 < ν) (a b : K) : 0 < (1 + ν * ‖b‖ ^ 2) * (1 + ν * ‖a‖ ^ 2) := by positivity

theorem lineKer_self {ν : ℝ} (h : 0 < ν) (a : K) : lineKer ν a a = 1 := by
  obtain ⟨T, h1, h2⟩ := lengths a a
  unfold lineKer
  rw [div_eq_one_iff_eq (lineKer_den h a a).ne', h1]
  rw [sub_self, norm_zero] at h2
  have : T = ‖a‖ ^ 2 + ‖a‖ ^ 2 := by linarith
  rw [this]; ring

/-- it is one only for equal lines -/
theorem lineKer_eq {ν : ℝ} (h : 0 < ν) {a b : K} (e : lineKer ν a b = 1) : a = b := by
  obtain ⟨T, h1, h2⟩ := lengths a b
  unfold lineKer at e
  rw [div_eq_one_iff_eq (lineKer_den h a b).ne', h1] at e
  have : ν * ‖a - b‖ ^ 2 = 0 := by rw [h2]; linarith
  rcases mul_eq_zero.1 this with z | z
  · exact absurd z h.ne'
  · exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 z))

theorem lineKer_cont {ν : ℝ} (h : 0 < ν) : Continuous fun p : K × K => lineKer ν p.1 p.2 := by
  unfold lineKer
  have := star_cont (K := K)
  exact Continuous.div (by fun_prop) (by fun_prop) fun p => (lineKer_den h p.1 p.2).ne'

theorem lineKer_def (ν : ℝ) (a b : K) : lineKer ν a b =
    ‖1 + algebraMap ℝ K ν * (star b * a)‖ ^ 2 / ((1 + ν * ‖b‖ ^ 2) * (1 + ν * ‖a‖ ^ 2)) := rfl

attribute [irreducible] lineKer

theorem lineKer_lim {ν : ℝ} (h : 0 < ν) {a b : ℕ → K} {x y : K} (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun n => lineKer ν (a n) (b n)) atTop (𝓝 (lineKer ν x y)) := by
  have p : Tendsto (fun n => (a n, b n)) atTop (𝓝 (x, y)) := ha.prodMk_nhds hb
  exact Tendsto.comp (g := fun p : K × K => lineKer ν p.1 p.2) ((lineKer_cont (K := K) h).tendsto (x, y)) p

/-- the kernel in its second argument -/
theorem lineKer_cont₂ {ν : ℝ} (h : 0 < ν) (a : K) : Continuous fun c => lineKer ν a c :=
  Continuous.comp (g := fun p : K × K => lineKer ν p.1 p.2) (lineKer_cont h) (Continuous.prodMk_right a)

end Scalars

namespace Postulate

open StateSpace

section general

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L]
variable {O : Ortho L} (A : Postulate M O)

omit [FiniteDimensional ℝ W] in
theorem effects_closed : IsClosed M.effects := by
  have : M.effects = ⋂ w ∈ M.cone, {f : W →L[ℝ] ℝ | 0 ≤ f w ∧ f w ≤ M.e w} := by ext f; rw [Set.mem_iInter₂]; rfl
  rw [this]
  refine isClosed_biInter fun w _ => ?_
  have c : Continuous fun f : W →L[ℝ] ℝ => f w := (ContinuousLinearMap.apply ℝ ℝ w).continuous
  exact (isClosed_le continuous_const c).inter (isClosed_le c continuous_const)

theorem effects_compact : IsCompact M.effects := by
  have : ProperSpace (W →L[ℝ] ℝ) := FiniteDimensional.proper ℝ _
  refine (isCompact_closedBall (0 : W →L[ℝ] ℝ) 1).of_isClosed_subset effects_closed fun f hf => ?_
  rw [mem_closedBall_zero_iff]; exact effect_norm hf

theorem face_compact (T : L) : IsCompact (A.face T) := states_compact.inter_right (isClosed_eq (A.eff T).continuous continuous_const)

omit [FiniteDimensional ℝ W] in
theorem eval_tendsto {f : ℕ → W →L[ℝ] ℝ} {g : W →L[ℝ] ℝ} {α : ℕ → W} {β : W} (hf : Tendsto f atTop (𝓝 g)) (hα : Tendsto α atTop (𝓝 β)) :
    Tendsto (fun n => f n (α n)) atTop (𝓝 (g β)) := by
  have c : Continuous fun p : (W →L[ℝ] ℝ) × W => p.1 p.2 := by fun_prop
  exact (c.tendsto (g, β)).comp (hf.prodMk_nhds hα)

/-- **A limit of pure states of a plane is pure**, if its values at the atoms of the sequence tend to one. -/
theorem limit_pure {T : L} (hT : IsHeightTwo T) {z : ℕ → Point L} (zT : ∀ n, (z n).1 ≤ T) {β : W} (hβ : β ∈ A.face T)
    (one : Tendsto (fun n => A.eff (z n).1 β) atTop (𝓝 1)) : ∃ y : Point L, y.1 ≤ T ∧ β = A.st y := by
  have hH := A.H_of_finite
  have d := hH.dense
  -- the parts of `β`
  have parts : ∀ {γ δ : W}, γ ∈ A.face T → δ ∈ A.face T → ∀ {a b : ℝ}, 0 < a → 0 < b → a + b = 1 → a • γ + b • δ = β →
      Tendsto (fun n => A.eff (z n).1 γ) atTop (𝓝 1) := by
    intro γ δ hγ hδ a b a0 b0 ab e
    have lim : Tendsto (fun n => 1 - (1 - A.eff (z n).1 β) / a) atTop (𝓝 1) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (((tendsto_const_nhds (x := (1 : ℝ))).sub one).div_const a))
      simpa using this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds (fun n => ?_) fun n => (effect_state (A.eff_effect _) hγ.1).2
    have ev : a * A.eff (z n).1 γ + b * A.eff (z n).1 δ = A.eff (z n).1 β := by rw [← e, map_add, map_smul, map_smul]; rfl
    have h2 := (effect_state (A.eff_effect (z n).1) hδ.1).2
    show 1 - (1 - A.eff (z n).1 β) / a ≤ A.eff (z n).1 γ
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ a0]
    nlinarith
  -- two states on which the atoms tend to one are equal
  have single : ∀ {γ δ : W}, γ ∈ A.face T → δ ∈ A.face T → Tendsto (fun n => A.eff (z n).1 γ) atTop (𝓝 1) →
      Tendsto (fun n => A.eff (z n).1 δ) atTop (𝓝 1) → γ = δ := by
    intro γ δ hγ hδ lγ lδ
    obtain ⟨f, hf, u, hu, lf⟩ := (effects_compact (M := M)).tendsto_subseq fun n => A.eff_effect (z n).1
    have fone : ∀ {γ : W}, Tendsto (fun n => A.eff (z n).1 γ) atTop (𝓝 1) → f γ = 1 := fun {γ} lγ =>
      tendsto_nhds_unique (eval_tendsto lf (tendsto_const_nhds (x := γ))) (lγ.comp hu.tendsto_atTop)
    -- the part of the face where `f` is one
    let Q : Set W := A.face T ∩ {α | f α = 1}
    have cQ : IsCompact Q := (A.face_compact T).inter_right (isClosed_eq f.continuous continuous_const)
    have vQ : Convex ℝ Q := by
      intro s hs t ht a b ha hb ab
      refine ⟨A.face_convex T hs.1 ht.1 ha hb ab, ?_⟩
      show f (a • s + b • t) = 1
      rw [map_add, map_smul, map_smul, hs.2, ht.2]; show a * 1 + b * 1 = 1; linarith
    have eQ : ∀ {α : W}, α ∈ Q.extremePoints ℝ → ∃ y : Point L, y.1 ≤ T ∧ α = A.st y := by
      intro α hα
      refine A.face_extreme T ⟨hα.1.1, fun s hs t ht hst => ?_⟩
      obtain ⟨a, b, a0, b0, ab, e⟩ := hst
      have ev : a * f s + b * f t = 1 := by
        have := congrArg f e
        rw [map_add, map_smul, map_smul] at this
        rw [← hα.1.2, ← this]; rfl
      have h1 := (effect_state hf hs.1).2
      have h2 := (effect_state hf ht.1).2
      exact hα.2 ⟨hs, by show f s = 1; nlinarith⟩ ⟨ht, by show f t = 1; nlinarith⟩ ⟨a, b, a0, b0, ab, e⟩
    have km := closure_convexHull_extremePoints cQ vQ
    obtain ⟨η, hη⟩ := cQ.extremePoints_nonempty ⟨γ, hγ, fone lγ⟩
    by_cases k : ∃ θ ∈ Q.extremePoints ℝ, θ ≠ η
    · -- then `f` is one on the face
      exfalso
      obtain ⟨θ, hθ, ne⟩ := k
      obtain ⟨v, vT, rfl⟩ := eQ hη
      obtain ⟨w, wT, rfl⟩ := eQ hθ
      have all : ∀ α ∈ A.face T, f α = 1 := by
        intro α hα
        have := A.constant_of_two d hT vT wT (fun e => ne (by rw [e])) (f.comp (A.spanFace T).subtypeL) (m := 1)
          (fun α hα => (effect_state hf hα.1).2) (fun α hα => by show f α = 1; rw [hα]; exact hη.1.2) (fun α hα => by show f α = 1; rw [hα]; exact hθ.1.2)
          ⟨α, A.mem_spanFace hα⟩ hα ((hH.good T hT).π_id A (A.mem_spanFace hα))
        exact this
      -- but the partners of the atoms give the value zero
      choose z' hz' _ using fun n => A.plane_split hT (zT n)
      have z'T : ∀ n, (z' n).1 ≤ T := fun n => by rw [hz']; exact inf_le_left
      obtain ⟨ω, hω, u', hu', lω⟩ := (A.face_compact T).tendsto_subseq fun n => A.st_face (z'T (u n))
      have l1 := eval_tendsto (lf.comp hu'.tendsto_atTop) lω
      have l2 : (fun n => ((fun n => A.eff (z n).1) ∘ u) ∘ u' <| n) = fun n => A.eff (z (u (u' n))).1 := rfl
      have zero : ∀ n, A.eff (z (u (u' n))).1 (A.st (z' (u (u' n)))) = 0 := fun n =>
        (A.p_zero (z' (u (u' n))) (z (u (u' n))).1).2 (by rw [hz']; exact inf_le_right)
      have : f ω = 0 := tendsto_nhds_unique l1 (by
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr fun n => ?_
        exact (zero n).symm)
      rw [all ω hω] at this; exact one_ne_zero this
    · push Not at k
      have e1 : Q.extremePoints ℝ = {η} := Set.eq_singleton_iff_unique_mem.2 ⟨hη, k⟩
      rw [e1, convexHull_singleton, closure_singleton] at km
      have h1 : γ ∈ Q := ⟨hγ, fone lγ⟩
      have h2 : δ ∈ Q := ⟨hδ, fone lδ⟩
      rw [← km] at h1 h2
      rw [Set.mem_singleton_iff.1 h1, Set.mem_singleton_iff.1 h2]
  -- so `β` is extreme
  refine A.face_extreme T ⟨hβ, fun γ hγ δ hδ hs => ?_⟩
  obtain ⟨a, b, a0, b0, ab, e⟩ := hs
  exact single hγ hβ (parts hγ hδ a0 b0 ab e) one

end general

/-! ### The scalars -/

section scalars

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] {H : Herm D V}
variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {φ : D →+* K}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {M : StateSpace W}

open Herm

/-- **the values on the lines of a plane** -/
theorem _root_.ChainLaw.Herm.Fits.plane_values {p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ} (h : H.Fits p φ) {e₁ e₂ : V} (h₁ : e₁ ≠ 0) (h₂ : e₂ ≠ 0)
    (o : H.form e₁ e₂ = 0) : ∃ ν : ℝ, 0 < ν ∧ ∃ ne : ∀ t : D, e₁ + e₂ <• t ≠ 0,
      (∀ t s : D, p (line D _ (ne t)) (line D _ (ne s)).1 = Scalars.lineKer ν (φ t) (φ s)) ∧
      ∀ t : D, p (line D _ (ne t)) (line D _ h₂).1 = ν * ‖φ t‖ ^ 2 / (1 + ν * ‖φ t‖ ^ 2) := by
  obtain ⟨N, W', hN, add⟩ := h.pos.weight h₁
  have r := (h.pos.reads_iff h₁ hN W').1 h.born
  have q1 := H.q_ne h₁
  have N1 : N e₁ = 1 := Scalars.real_inj (K := K) (by rw [← hN, inv_mul_cancel₀ q1, map_one, map_one])
  have ν0 := W'.pos h₂
  have ot : ∀ t : D, H.form e₁ (e₂ <• t) = 0 := fun t => by rw [H.smul_right, o, zero_mul]
  have Nt : ∀ t : D, N (e₁ + e₂ <• t) = 1 + N e₂ * ‖φ t‖ ^ 2 := fun t => by rw [add _ _ (ot t), N1, W'.scale]
  have ne : ∀ t : D, e₁ + e₂ <• t ≠ 0 := fun t k => by
    have := Nt t
    rw [k, (W'.zero_iff 0).2 rfl] at this
    have : 0 ≤ N e₂ * ‖φ t‖ ^ 2 := mul_nonneg ν0.le (sq_nonneg _)
    linarith
  refine ⟨N e₂, ν0, ne, fun t s => ?_, fun t => ?_⟩
  · set v := e₁ + e₂ <• t with hv
    set w := e₁ + e₂ <• s with hw
    rw [r _ (ne t) _ _ (H.isProj_line (ne s) v), W'.scale]
    -- the coefficient
    have f : H.form w v = H.q e₁ + star s * H.q e₂ * t := by
      rw [hw, hv, H.add_left, H.add_right, H.add_right, H.smul_left, H.smul_left, H.smul_right, H.smul_right, o, H.symm0 o]
      show H.q e₁ + 0 * t + (star s * 0 + star s * (H.q e₂ * t)) = _
      rw [zero_mul, mul_zero, add_zero, zero_add, mul_assoc]
    have k1 : φ ((H.q e₁)⁻¹ * H.form w v) = 1 + algebraMap ℝ K (N e₂) * (star (φ s) * φ t) := by
      rw [f, mul_add, inv_mul_cancel₀ q1, map_add, map_one]
      congr 1
      have st := h.pos.star_eq h₁ s
      calc φ ((H.q e₁)⁻¹ * (star s * H.q e₂ * t)) = φ ((H.q e₁)⁻¹ * star s * H.q e₁ * ((H.q e₁)⁻¹ * H.q e₂) * t) := by
            congr 1
            simp only [mul_assoc]
            rw [mul_inv_cancel_left₀ q1]
        _ = star (φ s) * algebraMap ℝ K (N e₂) * φ t := by rw [map_mul, map_mul, st, hN]
        _ = _ := by rw [← Scalars.comm_real, mul_assoc]
    have k2 : φ (H.co w v) = algebraMap ℝ K (N w)⁻¹ * (1 + algebraMap ℝ K (N e₂) * (star (φ s) * φ t)) := by
      have e : H.co w v = ((H.q e₁)⁻¹ * H.q w)⁻¹ * ((H.q e₁)⁻¹ * H.form w v) := by
        unfold co; rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left₀ q1]
      rw [e, map_mul, map_inv₀, hN, k1, map_inv₀]
    have Nw := W'.pos (ne s)
    have Nv := W'.pos (ne t)
    rw [k2, norm_mul, norm_algebraMap', Real.norm_eq_abs, abs_of_pos (inv_pos.2 Nw)]
    rw [Scalars.lineKer_def, ← Nt s, ← Nt t]
    show N w * (((N w)⁻¹ * _) ^ 2) / N v = _ / (N w * N v)
    have Nw : N w ≠ 0 := Nw.ne'
    have Nv : N v ≠ 0 := Nv.ne'
    field_simp
  · rw [r _ (ne t) _ _ (H.isProj_line h₂ _), W'.scale, Nt]
    have : H.co e₂ (e₁ + e₂ <• t) = t := by
      unfold co
      rw [H.add_right, H.symm0 o, H.smul_right, zero_add]
      show (H.q e₂)⁻¹ * (H.q e₂ * t) = t
      rw [inv_mul_cancel_left₀ (H.q_ne h₂)]
    rw [this]

/-- **The scalars of a finite-dimensional model are all of `ℝ`, `ℂ` or `ℍ`.** -/
theorem surjective (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) (A : Postulate M H.ortho) (h : H.Fits A.p φ) : Function.Surjective φ := by
  intro k
  obtain ⟨e₁, h₁, -⟩ := H.big_of_dim dim 0 0
  obtain ⟨e₂, h₂, o, -⟩ := H.big_of_dim dim e₁ e₁
  obtain ⟨ν, ν0, ne, val, val₂⟩ := h.plane_values h₁ h₂ o
  set X : D → Point (Submodule Dᵐᵒᵖ V) := fun t => line D _ (ne t) with hX
  set T := (line D _ h₁).1 ⊔ (line D _ h₂).1 with hTe
  have hT : IsHeightTwo T := A.plane_sup (by
    rw [H.ortho_perp, line_le]; exact H.mem_perp_span.2 (H.symm0 o))
  have XT : ∀ t, (X t).1 ≤ T := fun t => (line_le _).2 (Submodule.add_mem_sup (Submodule.mem_span_singleton_self _)
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)))
  -- numbers that tend to `k`
  obtain ⟨u, hu, lu⟩ := mem_closure_iff_seq_limit.1 (h.dense k)
  choose t ht using hu
  obtain ⟨β, hβ, r, hr, lβ⟩ := (A.face_compact T).tendsto_subseq fun n => A.st_face (XT (t n))
  have lk : Tendsto (fun n => φ (t (r n))) atTop (𝓝 k) := by
    have := lu.comp hr.tendsto_atTop
    refine this.congr fun n => (ht (r n)).symm
  -- the values of the limit
  have vβ : ∀ s : D, A.eff (X s).1 β = Scalars.lineKer ν k (φ s) := by
    intro s
    have l1 := ((A.eff (X s).1).continuous.tendsto β).comp lβ
    have l2 : Tendsto (fun n => Scalars.lineKer ν (φ (t (r n))) (φ s)) atTop (𝓝 (Scalars.lineKer ν k (φ s))) :=
      Scalars.lineKer_lim ν0 lk tendsto_const_nhds
    have l3 : ∀ n, Scalars.lineKer ν (φ (t (r n))) (φ s) = A.eff (X s).1 (A.st (X (t (r n)))) := fun n => (val (t (r n)) s).symm
    exact tendsto_nhds_unique l1 (l2.congr l3)
  have v₂ : A.eff (line D _ h₂).1 β = ν * ‖k‖ ^ 2 / (1 + ν * ‖k‖ ^ 2) := by
    have l1 := ((A.eff (line D _ h₂).1).continuous.tendsto β).comp lβ
    have c : Continuous fun a : K => ν * ‖a‖ ^ 2 / (1 + ν * ‖a‖ ^ 2) := Continuous.div (by fun_prop) (by fun_prop) fun a => by positivity
    have l2 : Tendsto (fun n => ν * ‖φ (t (r n))‖ ^ 2 / (1 + ν * ‖φ (t (r n))‖ ^ 2)) atTop (𝓝 (ν * ‖k‖ ^ 2 / (1 + ν * ‖k‖ ^ 2))) :=
      (c.tendsto k).comp lk
    have l3 : ∀ n, ν * ‖φ (t (r n))‖ ^ 2 / (1 + ν * ‖φ (t (r n))‖ ^ 2) = A.eff (line D _ h₂).1 (A.st (X (t (r n)))) := fun n => (val₂ (t (r n))).symm
    exact tendsto_nhds_unique l1 (l2.congr l3)
  -- the limit is a pure state
  obtain ⟨y, yT, rfl⟩ := A.limit_pure hT (z := fun n => X (t (r n))) (fun n => XT _) hβ (by
    have : Tendsto (fun n => Scalars.lineKer ν k (φ (t (r n)))) atTop (𝓝 (Scalars.lineKer ν k k)) :=
      Scalars.lineKer_lim ν0 tendsto_const_nhds lk
    rw [Scalars.lineKer_self ν0] at this
    have l3 : ∀ n, Scalars.lineKer ν k (φ (t (r n))) = A.eff (X (t (r n))).1 β := fun n => (vβ (t (r n))).symm
    exact this.congr l3)
  -- its line is one of the lines `X s`
  obtain ⟨v, hv, rfl⟩ := exists_line y
  obtain ⟨a', ha', b', hb', e⟩ := Submodule.mem_sup.1 ((line_le hv).1 yT)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 ha'
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hb'
  by_cases a0 : a = 0
  · -- the line of `e₂` is excluded by its value
    exfalso
    rw [a0, zero_smul, zero_add] at e
    have le : (line D v hv).1 ≤ (line D _ h₂).1 := (line_le hv).2 (by rw [← e]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    have one : A.eff (line D _ h₂).1 (A.st (line D v hv)) = 1 := (A.p_one _ _).2 le
    rw [v₂, div_eq_one_iff_eq (by positivity)] at one
    linarith
  · have a1 : a.unop ≠ 0 := fun k => a0 (by rw [← MulOpposite.op_unop a, k, MulOpposite.op_zero])
    have ev : v = (e₁ + e₂ <• (b.unop * a.unop⁻¹)) <• a.unop := by
      rw [smul_add, ← smul_mul, mul_assoc, inv_mul_cancel₀ a1, mul_one, ← e, MulOpposite.op_unop, MulOpposite.op_unop]
    have el : line D v hv = X (b.unop * a.unop⁻¹) := by
      have := line_smul (ne (b.unop * a.unop⁻¹)) a1
      show line D v hv = line D _ (ne (b.unop * a.unop⁻¹))
      rw [← this]
      exact Subtype.ext (by show Submodule.span _ _ = Submodule.span _ _; rw [ev])
    refine ⟨b.unop * a.unop⁻¹, ?_⟩
    -- the two kernels agree on a dense set, so everywhere
    have same : ∀ c : K, Scalars.lineKer ν (φ (b.unop * a.unop⁻¹)) c = Scalars.lineKer ν k c := by
      intro c
      refine h.dense.induction_on (p := fun c => Scalars.lineKer ν (φ (b.unop * a.unop⁻¹)) c = Scalars.lineKer ν k c) c ?_ fun s => ?_
      · exact isClosed_eq (Scalars.lineKer_cont₂ ν0 _) (Scalars.lineKer_cont₂ ν0 _)
      · rw [← val, ← vβ s, el]; rfl
    exact Scalars.lineKer_eq ν0 (by rw [same, Scalars.lineKer_self ν0])

end scalars

end Postulate

end ChainLaw
