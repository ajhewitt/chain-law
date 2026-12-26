import Geometry.Proofs.Planes.Coordinatize
import Geometry.Proofs.Planes.OctModel
import Geometry.Proofs.Spaces.ModelUnique

/-!
# The axioms of Cassinelli and Lahti at height three

`Geometry.standard_models_planes`: a model of Axioms 2, 4 and 7 with
a state space of finite dimension whose propositions form an orthocomplemented projective plane is the
standard model of `H₃(ℝ)`, `H₃(ℂ)`, `H₃(ℍ)` or `H₃(𝕆)`.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion RightActions
open Filter Topology

universe u v

namespace ChainLaw

namespace Postulate

open StateSpace

variable {W : Type v} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {M : StateSpace W} {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}

/-- points whose value at `q` tends to one tend to `q` -/
theorem _root_.ChainLaw.tendsto_pt {z : ℕ → OPt} {q : OPt} (h : Tendsto (fun n => ⟪EO (z n).1, EO q.1⟫_ℝ) atTop (𝓝 1)) :
    Tendsto (fun n => EO (z n).1) atTop (𝓝 (EO q.1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have e : ∀ n, ‖EO (z n).1 - EO q.1‖ = √(2 - 2 * ⟪EO (z n).1, EO q.1⟫_ℝ) := fun n => by
    have : ‖EO (z n).1 - EO q.1‖ ^ 2 = 2 - 2 * ⟪EO (z n).1, EO q.1⟫_ℝ := by
      rw [norm_sub_sq_real, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, EO_self, EO_self]; ring
    rw [← this, Real.sqrt_sq (norm_nonneg _)]
  simp only [e]
  have : Tendsto (fun n => √(2 - 2 * ⟪EO (z n).1, EO q.1⟫_ℝ)) atTop (𝓝 (√(2 - 2 * 1))) := ((h.const_mul 2).const_sub 2).sqrt
  rwa [mul_one, sub_self, Real.sqrt_zero] at this

/-- **In finite dimension a dense part of the octonion plane is the whole plane.** -/
theorem octonion_onto (A : Postulate M O) (h : O.IsPlane) {φ : Point L → OPt} (val : ∀ x y : Point L, A.p x y.1 = ⟪EO (φ x).1, EO (φ y).1⟫_ℝ)
    (dense : ∀ (q : OPt) (ε : ℝ), 0 < ε → ∃ x, 1 - ε < ⟪EO (φ x).1, EO q.1⟫_ℝ) : Function.Surjective φ := by
  have T := A.H_of_finite.transition
  have T' := OL_transition
  have orth : ∀ x y : Point L, x.1 ≤ O.perp y.1 ↔ (φ x).1 ≤ OL.perp (φ y).1 := fun x y => by
    rw [← T.zero_iff, val]; exact T'.zero_iff (φ x) (φ y).1
  -- begin with the points of a line of the plane
  have key : ∀ (t : Point L) (q : OPt), q.1 ≤ OL.perp (φ t).1 → ∃ y, φ y = q := by
    intro t q hq
    set P := O.perp t.1 with hP
    -- points of the line near `q`
    have near : ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ z : Point L, z.1 ≤ P ∧ 1 - ε < ⟪EO (φ z).1, EO q.1⟫_ℝ := by
      intro ε h0 h1
      obtain ⟨x, hx⟩ := dense q ε h0
      have xt : x ≠ t := by
        intro e
        have : ⟪EO q.1, EO (φ t).1⟫_ℝ = 0 := (T'.zero_iff q (φ t).1).2 hq
        rw [e, real_inner_comm, this] at hx; linarith
      have n : ¬ x.1 ≤ O.perp P := fun k => xt (point_le (by rwa [hP, O.invol] at k))
      let z : Point L := ⟨_, h.feet.atom x P n⟩
      have zP : z.1 ≤ P := inf_le_right
      have xt' : φ x ≠ φ t := fun e => xt (by
        have := val x t
        rw [e, EO_self] at this
        exact point_le ((T.one_iff x t.1).1 this))
      have n' : ¬ (φ x).1 ≤ OL.perp (OL.perp (φ t).1) := fun k => xt' (point_le (by rwa [OL.invol] at k))
      let z' : OPt := ⟨_, OL_feet.atom (φ x) (OL.perp (φ t).1) n'⟩
      -- the foot goes to the foot
      have zz : z' = φ z := by
        have zo : (φ z).1 ≤ OL.perp (φ t).1 := (orth z t).1 zP
        have c1 := T.chain x P z.1 zP n z rfl
        have c2 := T'.chain (φ x) (OL.perp (φ t).1) (φ z).1 zo n' z' rfl
        beta_reduce at c2
        rw [(T.one_iff z z.1).2 le_rfl, mul_one, val] at c1
        have a1 := T.add x t.1
        have a2 := T'.add (φ x) (φ t).1
        beta_reduce at a2
        have e : A.p x P = ⟪EO (φ x).1, EO (OL.perp (φ t).1)⟫_ℝ := by rw [val] at a1; linarith
        rw [c1, e] at c2
        have p0 : ⟪EO (φ x).1, EO (OL.perp (φ t).1)⟫_ℝ ≠ 0 := fun j => n' ((T'.zero_iff _ _).1 j)
        have : ⟪EO z'.1, EO (φ z).1⟫_ℝ = 1 := mul_left_cancel₀ p0 (by rw [← c2, mul_one])
        exact point_le ((T'.one_iff z' (φ z).1).1 this)
      refine ⟨z, zP, ?_⟩
      have c := T'.chain (φ x) (OL.perp (φ t).1) q.1 hq n' z' rfl
      beta_reduce at c
      rw [zz] at c
      have b1 := T'.le_one (φ x) (OL.perp (φ t).1)
      have b2 := T'.nonneg (φ z) q.1
      beta_reduce at b1 b2
      rw [c] at hx
      nlinarith
    -- a sequence, and a limit of its states
    choose! z zP hz using fun n : ℕ => near (1 / ((n : ℝ) + 2)) (by positivity) (by rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    have lim : Tendsto (fun n => ⟪EO (φ (z n)).1, EO q.1⟫_ℝ) atTop (𝓝 1) := by
      have l1 : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) := by
          have := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 2)
          refine this.congr fun n => ?_
          show 1 / ((n + 2 : ℕ) : ℝ) = _
          push_cast; rfl
        simpa using this.const_sub 1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le l1 tendsto_const_nhds (fun n => (hz n).le) fun n => T'.le_one _ _
    have conv := tendsto_pt lim
    have mem : ∀ n, A.st (z n) ∈ A.face P := fun n => ⟨pure_state (A.st_pure _), (A.p_one (z n) P).2 (zP n)⟩
    obtain ⟨β, hβ, s, sm, hs⟩ := (face_compact A P).isSeqCompact mem
    -- the values of the limit at the points of the sequence
    have vβ : ∀ y : Point L, A.eff y.1 β = ⟪EO q.1, EO (φ y).1⟫_ℝ := by
      intro y
      have l1 : Tendsto (fun k => A.eff y.1 (A.st (z (s k)))) atTop (𝓝 (A.eff y.1 β)) := ((A.eff y.1).continuous.tendsto β).comp hs
      have l2 : Tendsto (fun k => A.eff y.1 (A.st (z (s k)))) atTop (𝓝 ⟪EO q.1, EO (φ y).1⟫_ℝ) := by
        have c : Continuous fun v : HO => ⟪v, EO (φ y).1⟫_ℝ := continuous_id.inner continuous_const
        refine ((c.tendsto _).comp (conv.comp sm.tendsto_atTop)).congr fun k => ?_
        exact (val (z (s k)) y).symm
      exact tendsto_nhds_unique l1 l2
    have two : IsHeightTwo P := by
      obtain ⟨x, -, -, -, -, -, hx, -, -⟩ := h.points.three_on t
      have hx : x.1 ≤ P := hx
      refine ⟨x.1, x.2, lt_of_le_of_ne hx fun e => ?_, fun b hb1 hb2 => ?_⟩
      · exact h.not_both x.2 (by rw [e]; exact O.perp_atom t.2)
      · rcases h.cases b with rfl | ⟨y, rfl⟩ | ⟨y, rfl⟩ | rfl
        · exact absurd hb1 not_lt_bot
        · exact hb1.ne ((y.2.le_iff.1 hb1.le).resolve_left x.2.1)
        · exact (O.perp_atom y.2).2 _ hb2 |> fun k => (O.perp_atom t.2).1 k
        · exact absurd hb2 not_top_lt
    obtain ⟨y, yP, e⟩ := A.limit_pure two zP hβ (by
      have : ∀ n, A.eff (z n).1 β = ⟪EO (φ (z n)).1, EO q.1⟫_ℝ := fun n => by rw [vβ, real_inner_comm]
      simp only [this]; exact lim)
    refine ⟨y, ?_⟩
    have : ⟪EO q.1, EO (φ y).1⟫_ℝ = 1 := by rw [← vβ, e]; exact A.st_one y
    exact (point_le ((T'.one_iff q (φ y).1).1 this)).symm
  intro q
  obtain ⟨t, -⟩ := h.points.triple
  by_cases qt : q = φ t
  · exact ⟨t, qt.symm⟩
  · -- the pole of the line of `q` and `t`
    have o1 := OL_plane.points.left qt
    have o2 := OL_plane.points.right qt
    obtain ⟨s, hs⟩ := key t _ o2
    exact key s q (by rw [hs]; exact OL_plane.points.symm o1)

/-- **the standard model of `H₃(𝕆)`**: `e` identifies the propositions with the idempotents, and `Θ` the state
    space with `H₃(𝕆)`, so that the states are the matrices of trace one with nonnegative values at the points,
    the proposition `P` is `ρ ↦ tr(ρ ∘ P)` and its filter is `U_P = 2 L_P² - L_P`. -/
structure IsOctonionic (A : Postulate M O) (e : L ≃o JIdem octData) (Θ : W ≃ₗ[ℝ] HO) : Prop where
  perp : ∀ P, e (O.perp P) = OL.perp (e P)
  states : ∀ w, w ∈ M.states ↔ (∀ x : OPt, 0 ≤ ⟪Θ w, EO x.1⟫_ℝ) ∧ ⟪Θ w, EO ⊤⟫_ℝ = 1
  eff : ∀ P w, A.eff P w = ⟪Θ w, EO (e P)⟫_ℝ
  filter : ∀ P w, Θ (A.Φ P w) = (2 : ℝ) • jo (EO (e P)) (jo (EO (e P)) (Θ w)) - jo (EO (e P)) (Θ w)

/-- **Theorem on the models at height three.** -/
theorem plane_model (A : Postulate M O) (h : O.IsPlane) : O.IsTransition A.p ∧
    ((∃ (F : L → Submodule ℝᵐᵒᵖ (Fin 3 → ℝ)) (Θ : W ≃ₗ[ℝ] HermMat ℝ (Fin 3)), IsStandard A F Θ) ∨
     (∃ (F : L → Submodule ℂᵐᵒᵖ (Fin 3 → ℂ)) (Θ : W ≃ₗ[ℝ] HermMat ℂ (Fin 3)), IsStandard A F Θ) ∨
     (∃ (F : L → Submodule ℍᵐᵒᵖ (Fin 3 → ℍ)) (Θ : W ≃ₗ[ℝ] HermMat ℍ (Fin 3)), IsStandard A F Θ) ∨
     ∃ (e : L ≃o JIdem octData) (Θ : W ≃ₗ[ℝ] HO), IsOctonionic A e Θ) := by
  have T := A.H_of_finite.transition
  refine ⟨T, ?_⟩
  rcases h.associative_or_dense T with ⟨F, C, _, _, J, as, e, he⟩ | ⟨Φ, val, dense⟩
  · -- associative coordinates: the lattice of subspaces of a Hermitian space
    obtain ⟨D, _, _, H, e', he'⟩ := Ortho.IsPlane.subspaces_of_assoc J as e he
    have dim : Module.finrank Dᵐᵒᵖ (Fin 3 → D) = 3 := by rw [finrank_std, Fintype.card_fin]
    have : FiniteDimensional Dᵐᵒᵖ (Fin 3 → D) := Module.finite_of_finrank_pos (by rw [dim]; norm_num)
    have B := A.map (O' := H.ortho) e' he'
    -- transport the standard form back
    have back : ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] (F : Submodule Dᵐᵒᵖ (Fin 3 → D) → Submodule Kᵐᵒᵖ (Fin 3 → K))
        (Θ : W ≃ₗ[ℝ] HermMat K (Fin 3)), IsStandard (A.map (O' := H.ortho) e' he') F Θ → IsStandard A (fun P => F (e' P)) Θ := by
      intro K _ _ _ _ F Θ S
      refine ⟨S.emb.trans (Ortho.Emb.of_iso e' he'), S.sur.comp e'.surjective, S.states, fun P w => ?_, fun P w => ?_⟩
      · rw [← S.eff]; show A.eff P w = A.eff (e'.symm (e' P)) w; rw [e'.symm_apply_apply]
      · rw [← S.filter]; show _ = (Θ (A.Φ (e'.symm (e' P)) w)).1; rw [e'.symm_apply_apply]
    have fm := (finite_model (H := H) (by rw [dim]) (A.map (O' := H.ortho) e' he')).2
    rw [dim] at fm
    rcases fm with ⟨-, -, F, Θ, S⟩ | ⟨-, -, F, Θ, S⟩ | ⟨-, -, F, Θ, S⟩
    · exact Or.inl ⟨_, Θ, back F Θ S⟩
    · exact Or.inr (Or.inl ⟨_, Θ, back F Θ S⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Θ, back F Θ S⟩))
  · -- octonions
    have TT : ∀ x y : JPt Oct, octData.T x y = ⟪EO (pt x).1, EO (pt y).1⟫_ℝ := fun x y => by rw [EO_inner, JData.T_eq]; rfl
    have val' : ∀ x y : Point L, A.p x y.1 = ⟪EO (pt (Φ x)).1, EO (pt (Φ y)).1⟫_ℝ := fun x y => by rw [val, TT]
    have sur := octonion_onto A h (φ := fun x => pt (Φ x)) val' (fun q ε hε => by
      obtain ⟨x, hx⟩ := dense (pt.symm q) ε hε
      exact ⟨x, by rw [TT, Equiv.apply_symm_apply] at hx; exact hx⟩)
    have inj : Function.Injective fun x => pt (Φ x) := by
      intro x y e
      have h1 := val' x y
      have e : pt (Φ x) = pt (Φ y) := e
      rw [e, EO_self] at h1
      exact point_le ((T.one_iff x y.1).1 h1)
    obtain ⟨e, he, ex⟩ := h.exists_iso OL_plane ⟨inj, sur⟩ fun x y => by
      rw [← T.zero_iff, val']; exact OL_transition.zero_iff _ _
    have hp : ∀ x P, A.p x P = octModel.p (ptMap e x) (e P) := by
      have t := (Ortho.Emb.of_iso e he).restrict h OL_plane OL_transition
      intro x P
      have := h.prob_ext T t (fun x y => by
        show A.p x y.1 = ⟪EO (e x.1), EO (e y.1)⟫_ℝ
        rw [ex, ex, val']) x P
      rw [this]
      exact (octSpectral.model_p (ptMap e x) (e P)).symm
    obtain ⟨Θ, h1, h2, -, h4, h5⟩ := A.unique octModel e hp
    refine Or.inr (Or.inr (Or.inr ⟨e, Θ.trans octSpectral.vec, he, fun w => ?_, fun P w => ?_, fun P w => ?_⟩))
    · show w ∈ M.cone ∧ M.e w = 1 ↔ _
      rw [h1, h2]; exact octSpectral.mem_states
    · rw [h4]; exact octSpectral.effC_apply _ _
    · show octSpectral.vec (Θ (A.Φ P w)) = _
      rw [h5]; exact octSpectral.fil_vec _ _

end Postulate

end ChainLaw
