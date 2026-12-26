import Geometry.Proofs.Spaces.HermMore
import Geometry.Proofs.Spaces.ModelClosed

/-!
# In finite dimension the model is the standard one

A part of `Geometry.postulate_spaces`: a model of finite dimension whose propositions are the subspaces of a
Hermitian space of dimension at least three is the model of the Hermitian matrices over `ℝ`, `ℂ` or `ℍ`.
-/

set_option autoImplicit false

open scoped RightActions Quaternion

namespace ChainLaw

open Scalars

/-- **the standard model**: `F` identifies the propositions with the subspaces of `Kⁿ`, and `Θ` the state space
    with the Hermitian matrices, so that the states are the density matrices, the proposition `a` is
    `ρ ↦ Re tr(ρ P)` and its filter is `ρ ↦ P ρ P`, where `P` is the orthogonal projection on `F a`. -/
structure IsStandard {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L}
    (A : Postulate M O) {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : L → Submodule Kᵐᵒᵖ (ι → K)) (Θ : W ≃ₗ[ℝ] HermMat K ι) : Prop where
  emb : O.Emb (std K ι).ortho F
  sur : Function.Surjective F
  states : Θ '' M.states = {ρ | Psd ρ ∧ htr ρ = 1}
  eff : ∀ a w, A.eff a w = inn (Θ w) (prj (F a))
  filter : ∀ a w, (Θ (A.Φ a w)).1 = (prj (F a)).1 * (Θ w).1 * (prj (F a)).1

namespace Postulate

open StateSpace

section general

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L]
variable {O : Ortho L} (A : Postulate M O)

/-- **the propositions separate the vectors** of a finite-dimensional state space -/
theorem separates {w : W} (h : ∀ a, A.eff a w = 0) : w = 0 := by
  -- the extreme effects vanish at `w`
  let C : Set (W →L[ℝ] ℝ) := {f | ∀ v ∈ ({w} : Set W), f v = (fun _ => (0 : ℝ)) v}
  have cvC : Convex ℝ C := by
    intro f hf g hg a b _ _ _ v hv
    show a * f v + b * g v = 0
    rw [hf v hv, hg v hv]; ring
  have ext : M.effects.extremePoints ℝ ⊆ C := by
    intro g hg v hv
    rw [Set.mem_singleton_iff.1 hv]
    show g w = 0
    by_cases g0 : g = 0
    · rw [g0]; rfl
    -- the maximum on the states is one
    have ne : M.states.Nonempty := by
      by_contra k
      apply g0
      refine ext_cone (M := M) fun w hw => ?_
      by_cases e0 : M.e w = 0
      · rw [eq_zero hw e0, map_zero]
      · exact absurd ⟨(M.e w)⁻¹ • w, M.smul_mem (inv_nonneg.2 (e_nonneg hw)) hw, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ e0]⟩ k
    obtain ⟨α, hα, mx⟩ := (states_compact (M := M)).exists_isMaxOn ne g.continuous.continuousOn
    have bound : ∀ v ∈ M.cone, g v ≤ g α * M.e v := by
      intro v hv
      by_cases e0 : M.e v = 0
      · rw [eq_zero hv e0, map_zero, map_zero, mul_zero]
      have ep : 0 < M.e v := lt_of_le_of_ne (e_nonneg hv) (Ne.symm e0)
      have := mx (show (M.e v)⁻¹ • v ∈ M.states from ⟨M.smul_mem (inv_nonneg.2 ep.le) hv, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ e0]⟩)
      have this : g ((M.e v)⁻¹ • v) ≤ g α := this
      rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ ep] at this
      linarith
    have b1 := effect_state hg.1 hα
    have m1 : g α = 1 := by
      by_contra k
      have lt : g α < 1 := lt_of_le_of_ne b1.2 k
      by_cases z : g α = 0
      · apply g0
        refine ext_cone (M := M) fun v hv => le_antisymm ?_ (hg.1 v hv).1
        have := bound v hv; rwa [z, zero_mul] at this
      have mp : 0 < g α := lt_of_le_of_ne b1.1 (Ne.symm z)
      have mem : (g α)⁻¹ • g ∈ M.effects := fun v hv => by
        show 0 ≤ (g α)⁻¹ * g v ∧ (g α)⁻¹ * g v ≤ M.e v
        exact ⟨mul_nonneg (inv_nonneg.2 mp.le) (hg.1 v hv).1, by rw [inv_mul_le_iff₀ mp]; exact bound v hv⟩
      have := hg.2 mem zero_effect ⟨g α, 1 - g α, mp, by linarith, by ring, by rw [smul_zero, add_zero, smul_inv_smul₀ z]⟩
      apply g0
      ext v
      have e : (g α)⁻¹ * g v = g v := congrArg (fun f : W →L[ℝ] ℝ => f v) this
      have : ((g α)⁻¹ - 1) * g v = 0 := by linear_combination e
      rcases mul_eq_zero.1 this with y | y
      · have : (g α)⁻¹ = 1 := by linarith
        rw [inv_eq_one] at this; exact absurd this k
      · exact y
    -- it is attained at a pure state
    let Q : Set W := M.states ∩ {β | g β = 1}
    have cQ : IsCompact Q := states_compact.inter_right (isClosed_eq g.continuous continuous_const)
    obtain ⟨β, hβ⟩ := cQ.extremePoints_nonempty ⟨α, hα, m1⟩
    have pβ : β ∈ M.pure := by
      refine ⟨hβ.1.1, fun s hs t ht hst => ?_⟩
      obtain ⟨a, b, a0, b0, ab, e⟩ := hst
      have ev : a * g s + b * g t = 1 := by
        have := congrArg g e
        rw [map_add, map_smul, map_smul] at this
        rw [← hβ.1.2, ← this]; rfl
      have h1 := (effect_state hg.1 hs).2
      have h2 := (effect_state hg.1 ht).2
      exact hβ.2 ⟨hs, by show g s = 1; nlinarith⟩ ⟨ht, by show g t = 1; nlinarith⟩ ⟨a, b, a0, b0, ab, e⟩
    obtain ⟨a, rfl⟩ := A.exists_prop hg ⟨β, pβ, hβ.1.2⟩
    exact h a
  have all := subset_of_extreme (fun f hf => hf) wclosed_effects effects_convex (wclosed_eq _ _) cvC ext
  have ew : M.e w = 0 := by rw [← A.eff_top]; exact h ⊤
  -- every functional is a combination of an effect and the intensity
  by_contra w0
  obtain ⟨f, hf⟩ := SeparatingDual.exists_ne_zero (R := ℝ) w0
  set r := ‖f‖ + 1 with hr
  have r0 : 0 < r := by have := norm_nonneg f; linarith
  have mem : (2 * r)⁻¹ • (f + r • M.e) ∈ M.effects := by
    intro v hv
    have b1 := f.le_opNorm v
    have b2 := norm_le_e hv
    rw [Real.norm_eq_abs] at b1
    have b3 := abs_le.1 b1
    have b4 := norm_nonneg f
    have b5 := e_nonneg hv
    have b6 : ‖f‖ * ‖v‖ ≤ r * M.e v := by nlinarith
    show 0 ≤ (2 * r)⁻¹ * (f v + r * M.e v) ∧ (2 * r)⁻¹ * (f v + r * M.e v) ≤ M.e v
    exact ⟨mul_nonneg (inv_nonneg.2 (by linarith)) (by linarith), by rw [inv_mul_le_iff₀ (by linarith)]; linarith⟩
  have := all mem w rfl
  have this : (2 * r)⁻¹ * (f w + r * M.e w) = 0 := this
  rw [ew, mul_zero, add_zero] at this
  rcases mul_eq_zero.1 this with y | y
  · exact (inv_ne_zero (by linarith : (2 * r) ≠ 0)) y
  · exact hf y

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : L → Submodule Kᵐᵒᵖ (ι → K)}

/-- **The model is the standard one**: if the propositions are the subspaces of `Kⁿ`, with the Born weight
    as probabilities, then the model is the standard one. -/
theorem standard (E : O.Emb (std K ι).ortho F) (sur : Function.Surjective F)
    (born : ∀ (x : Point L) (u : ι → K) (hu : u ≠ 0), F x.1 = (line K u hu).1 → ∀ P, A.p x P = Herm.lenSq (prv (F P) u) / Herm.lenSq u) :
    ∃ Θ : W ≃ₗ[ℝ] HermMat K ι, IsStandard A F Θ := by
  classical
  have d := A.H_of_finite.dense
  -- the lattice map
  have mono : ∀ {a b : L}, a ≤ b ↔ F a ≤ F b := fun {a b} => by
    rw [← sup_eq_right, ← sup_eq_right (a := F a), ← E.sup]; exact E.inj.eq_iff.symm
  have Fbot : F ⊥ = ⊥ := by
    have h := O.disj (⊥ : L)
    have := congrArg F h
    rw [E.inf, E.perp] at this
    rw [← this]; exact (std K ι).ortho.disj _
  have Ftop : F ⊤ = ⊤ := by
    have h : F (O.perp ⊥) = (std K ι).ortho.perp ⊥ := by rw [E.perp, Fbot]
    rwa [O.perp_bot, (std K ι).ortho.perp_bot] at h
  have atom : ∀ x : Point L, ∃ u, ∃ hu : u ≠ 0, F x.1 = (line K u hu).1 := by
    intro x
    have ax : IsAtom (F x.1) := by
      refine ⟨fun k => x.2.1 (E.inj (by rw [k, Fbot])), fun S hS => ?_⟩
      obtain ⟨b, rfl⟩ := sur S
      have : b < x.1 := lt_of_le_of_ne (mono.2 hS.le) fun k => hS.ne (by rw [k])
      rw [x.2.2 b this, Fbot]
    obtain ⟨u, hu, e⟩ := exists_line ⟨F x.1, ax⟩
    exact ⟨u, hu, congrArg Subtype.val e⟩
  have back : ∀ (u : ι → K) (hu : u ≠ 0), ∃ x : Point L, F x.1 = (line K u hu).1 := by
    intro u hu
    obtain ⟨a, ha⟩ := sur (line K u hu).1
    refine ⟨⟨a, fun k => ?_, fun b hb => ?_⟩, ha⟩
    · rw [k, Fbot] at ha; exact (line K u hu).2.1 ha.symm
    · have : F b < (line K u hu).1 := by
        rw [← ha]; exact lt_of_le_of_ne (mono.1 hb.le) fun k => hb.ne (E.inj k)
      exact E.inj (by rw [(line K u hu).2.2 _ this, Fbot])
  -- the probabilities in terms of projections
  have pin : ∀ (x : Point L) (P : L), A.eff P (A.st x) = inn (prj (F x.1)) (prj (F P)) := by
    intro x P
    obtain ⟨u, hu, e⟩ := atom x
    rw [e, inn_born]; exact born x u hu e P
  -- the matrix of a vector
  let R : W → HermMat K ι → Prop := fun w B => ∀ P, A.eff P w = inn B (prj (F P))
  have uniq : ∀ {w : W} {B B' : HermMat K ι}, R w B → R w B' → B = B' := by
    intro w B B' h h'
    refine quad_ext fun u => ?_
    by_cases hu : u = 0
    · rw [hu]; unfold quad; rw [mform_eq, mform_eq, (std K ι).zero_left, (std K ι).zero_left]
    obtain ⟨x, hx⟩ := back u hu
    have h1 := h x.1; have h2 := h' x.1
    rw [h1, hx, inn_symm, inn_line, inn_symm, inn_line] at h2
    have := (lenSq_pos hu).ne'
    field_simp at h2; exact h2
  have Radd : ∀ {w w' : W} {B B' : HermMat K ι}, R w B → R w' B' → R (w + w') (B + B') := fun h h' P => by
    rw [map_add, h P, h' P, inn_add_left]
  have Rsmul : ∀ (r : ℝ) {w : W} {B : HermMat K ι}, R w B → R (r • w) (r • B) := fun r w B h P => by
    rw [map_smul, h P, inn_smul_left]; rfl
  have span : ∀ S : Submodule ℝ W, (∀ x, A.st x ∈ S) → S = ⊤ := by
    intro S hS
    have cl : IsClosed (S : Set W) := S.closed_of_finiteDimensional
    refine eq_top_iff.2 fun w _ => ?_
    have h : closure (Submodule.span ℝ M.pure : Set W) ⊆ S := closure_minimal (Submodule.span_le.2 fun α hα => by
      obtain ⟨x, rfl⟩ := A.exists_st hα; exact hS x) cl
    exact h (by rw [d.closure_eq]; exact Set.mem_univ w)
  have ex : ∀ w, ∃ B, R w B := by
    let S : Submodule ℝ W :=
      { carrier := {w | ∃ B, R w B}
        add_mem' := fun {u v} ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨B + B', Radd hB hB'⟩
        zero_mem' := ⟨0, fun P => by rw [map_zero, inn_zero_left]⟩
        smul_mem' := fun r w ⟨B, hB⟩ => ⟨r • B, Rsmul r hB⟩ }
    have : S = ⊤ := span S fun x => ⟨prj (F x.1), pin x⟩
    intro w
    have hw : w ∈ S := by rw [this]; exact Submodule.mem_top
    exact hw
  choose θ hθ using ex
  let Θ₀ : W →ₗ[ℝ] HermMat K ι :=
    { toFun := θ
      map_add' := fun u v => uniq (hθ _) (Radd (hθ u) (hθ v))
      map_smul' := fun r w => uniq (hθ _) (Rsmul r (hθ w)) }
  have θst : ∀ x, θ (A.st x) = prj (F x.1) := fun x => uniq (hθ _) (pin x)
  have inj : Function.Injective Θ₀ := by
    refine (injective_iff_map_eq_zero Θ₀).2 fun w hw => A.separates fun a => ?_
    rw [hθ w a, show θ w = 0 from hw, inn_zero_left]
  -- it is onto
  have surj : Function.Surjective Θ₀ := by
    refine LinearMap.range_eq_top.1 (eq_top_of_lines fun u hu => ?_)
    obtain ⟨x, hx⟩ := back u hu
    exact ⟨A.st x, by rw [← hx]; exact θst x⟩
  let Θ : W ≃ₗ[ℝ] HermMat K ι := LinearEquiv.ofBijective Θ₀ ⟨inj, surj⟩
  have Θv : ∀ w, Θ w = θ w := fun _ => rfl
  refine ⟨Θ, E, sur, ?_, fun a w => hθ w a, fun a w => ?_⟩
  · -- the states
    ext ρ
    constructor
    · rintro ⟨α, hα, rfl⟩
      refine ⟨fun u => ?_, ?_⟩
      · by_cases hu : u = 0
        · rw [hu]; unfold quad; rw [mform_eq, (std K ι).zero_left, re_zero]
        obtain ⟨x, hx⟩ := back u hu
        have := (effect_state (A.eff_effect x.1) hα).1
        rw [hθ α, hx, inn_symm, inn_line] at this
        have k := mul_nonneg this (lenSq_pos hu).le
        rwa [div_mul_cancel₀ _ (lenSq_pos hu).ne'] at k
      · have := hθ α ⊤
        rw [Ftop, prj_top, ← htr_eq, A.eff_top, hα.2] at this
        exact this.symm
    · rintro ⟨h1, h2⟩
      obtain ⟨l, hl, e⟩ := h1.decomp
      -- the state with this matrix
      have key : ∀ l : List (ι → K), (∀ u ∈ l, u ≠ 0) → ∃ α ∈ M.cone, θ α = (l.map outer).sum ∧ M.e α = (l.map Herm.lenSq).sum := by
        intro l
        induction l with
        | nil => intro _; exact ⟨0, zero_mem, show Θ₀ 0 = _ from map_zero Θ₀, map_zero M.e⟩
        | cons u l ih =>
          intro hl
          obtain ⟨α, hα, e1, e2⟩ := ih fun v hv => hl v (List.mem_cons_of_mem _ hv)
          have hu := hl u List.mem_cons_self
          obtain ⟨x, hx⟩ := back u hu
          refine ⟨Herm.lenSq u • A.st x + α, M.add_mem (M.smul_mem (lenSq_nonneg u) (pure_cone (A.st_pure x))) hα, ?_, ?_⟩
          · have h3 : Θ₀ (Herm.lenSq u • A.st x + α) = Herm.lenSq u • θ (A.st x) + θ α := by rw [map_add, map_smul]; rfl
            refine h3.trans ?_
            rw [θst, hx, ← outer_eq hu, e1, List.map_cons, List.sum_cons]
          · rw [map_add, map_smul, pure_e (A.st_pure x), e2, List.map_cons, List.sum_cons, smul_eq_mul, mul_one]
      obtain ⟨α, hα, e1, e2⟩ := key l hl
      refine ⟨α, ⟨hα, ?_⟩, by rw [Θv, e1, e]⟩
      have t := hθ α ⊤
      rw [Ftop, prj_top, ← htr_eq, A.eff_top, e1, ← e, h2] at t
      exact t
  · -- the filters
    have lin : ∀ w, Θ₀ (A.Φ a w) = sand (prj (F a)) (Θ₀ w) := by
      have : Θ₀ ∘ₗ A.Φ a = sand (prj (F a)) ∘ₗ Θ₀ := by
        have S : LinearMap.eqLocus (Θ₀ ∘ₗ A.Φ a) (sand (prj (F a)) ∘ₗ Θ₀) = ⊤ := span _ fun x => by
          show Θ₀ (A.Φ a (A.st x)) = sand (prj (F a)) (θ (A.st x))
          obtain ⟨u, hu, hx⟩ := atom x
          have pu := prv_spec (F a) u
          rw [θst, hx, prj_line hu, map_smul, sand_outer, prj_mulVec]
          by_cases k : x.1 ≤ O.perp a
          · have z : prv (F a) u = 0 := by
              have : (line K u hu).1 ≤ (std K ι).perp (F a) := by
                rw [← hx, ← (std K ι).ortho_perp, ← E.perp]; exact mono.1 k
              exact ((std K ι).line_perp hu pu).1 this
            rw [A.Φ_zero k, map_zero, z]
            rw [outer_zero, smul_zero]
          · obtain ⟨y, hy, -, e⟩ := A.proj k
            have n0 : prv (F a) u ≠ 0 := fun z => k (by
              have := ((std K ι).line_perp hu pu).2 z
              rw [← hx, ← (std K ι).ortho_perp, ← E.perp] at this; exact mono.2 this)
            have hFy : F y.1 = (line K _ n0).1 := by
              rw [hy]
              unfold Ortho.foot
              rw [E.inf, E.sup, E.perp, hx]
              exact (std K ι).foot_line hu n0 pu
            rw [e, map_smul]
            show A.p x a • θ (A.st y) = _
            rw [θst, hFy, prj_line n0, born x u hu hx a, smul_smul]
            congr 1
            have := (lenSq_pos n0).ne'
            field_simp
        exact LinearMap.eqLocus_eq_top.1 S
      intro w
      exact congrArg (fun f : W →ₗ[ℝ] HermMat K ι => f w) this
    exact congrArg Subtype.val (lin w)

end general

/-! ### The standard models -/

section corollary

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] {H : Herm D V}
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {M : StateSpace W}

open Herm

theorem standard_of_fits {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {φ : D →+* K}
    (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) (A : Postulate M H.ortho) (h : H.Fits A.p φ) :
    Function.Bijective φ ∧ ∃ (F : Submodule Dᵐᵒᵖ V → Submodule Kᵐᵒᵖ (Fin (Module.finrank Dᵐᵒᵖ V) → K))
      (Θ : W ≃ₗ[ℝ] HermMat K (Fin (Module.finrank Dᵐᵒᵖ V))), IsStandard A F Θ := by
  have sφ := surjective dim A h
  refine ⟨⟨h.inj, sφ⟩, ?_⟩
  obtain ⟨b, B⟩ := H.exists_basis
  obtain ⟨e, he, -⟩ := H.big_of_dim dim 0 0
  choose d d0 hd using fun i => h.pos (b i) e (B.ne i) he
  have E := toStd_emb B h.pos he d0 hd
  have S := toStdSub_surj B d0 sφ
  refine ⟨H.toStdSub φ b d, ?_⟩
  refine A.standard E S fun x u hu hx P => ?_
  -- the vector of `x`
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨w, hw⟩ := exists_isProj (H := H) P v
  have born := toStd_born B h.pos he d0 hd h.born hv hw
  rw [show A.p (line D v hv) P = _ from born]
  have tv : H.toStd φ b d v ≠ 0 := fun k => hv (toStd_inj B h.pos he d0 hd (by
    rw [k]
    have := toStd_smul (H := H) (φ := φ) (b := b) (d := d) (0 : V) (0 : D)
    rw [smul_zero', map_zero, smul_zero'] at this; exact this.symm))
  have mem : H.toStd φ b d v ∈ (line K u hu).1 := by
    rw [← hx]; exact mem_toStdSub (Submodule.mem_span_singleton_self v)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 mem
  have c0 : c.unop ≠ 0 := fun k => tv (by rw [← hc, ← MulOpposite.op_unop c, k, MulOpposite.op_zero, zero_smul])
  have hc : H.toStd φ b d v = u <• c.unop := by rw [MulOpposite.op_unop]; exact hc.symm
  have pw : H.toStd φ b d w = prv (H.toStdSub φ b d P) u <• c.unop := by
    rw [← prv_smul, ← hc]
    exact IsProj.unique (std K _) (toStd_proj B h.pos he d0 hd hw) (prv_spec _ _)
  rw [pw, hc, lenSq_smul, lenSq_smul, mul_div_mul_right _ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 c0))]

/-- **`Geometry.postulate_spaces`**: a model of finite dimension whose propositions are the subspaces of an
    anisotropic Hermitian space of dimension `n ≥ 3` has the scalars `ℝ`, `ℂ` or `ℍ`, and it is the model of the
    Hermitian `n × n` matrices over them. -/
theorem finite_model (dim : 3 ≤ Module.finrank Dᵐᵒᵖ V) (A : Postulate M H.ortho) :
    H.ortho.IsTransition A.p ∧
    ((∃ φ : D →+* ℝ, Function.Bijective φ ∧ ∃ (F : Submodule Dᵐᵒᵖ V → Submodule ℝᵐᵒᵖ (Fin (Module.finrank Dᵐᵒᵖ V) → ℝ)) (Θ : W ≃ₗ[ℝ] HermMat ℝ _), IsStandard A F Θ) ∨
     (∃ φ : D →+* ℂ, Function.Bijective φ ∧ ∃ (F : Submodule Dᵐᵒᵖ V → Submodule ℂᵐᵒᵖ (Fin (Module.finrank Dᵐᵒᵖ V) → ℂ)) (Θ : W ≃ₗ[ℝ] HermMat ℂ _), IsStandard A F Θ) ∨
     ∃ φ : D →+* ℍ, Function.Bijective φ ∧ ∃ (F : Submodule Dᵐᵒᵖ V → Submodule ℍᵐᵒᵖ (Fin (Module.finrank Dᵐᵒᵖ V) → ℍ)) (Θ : W ≃ₗ[ℝ] HermMat ℍ _), IsStandard A F Θ) := by
  have T : H.ortho.IsTransition A.p := A.H_of_finite.transition
  refine ⟨T, ?_⟩
  obtain ⟨-, ⟨φ, h⟩ | ⟨φ, h⟩ | ⟨φ, h⟩⟩ := main dim T
  · exact Or.inl ⟨φ, standard_of_fits dim A h⟩
  · exact Or.inr (Or.inl ⟨φ, standard_of_fits dim A h⟩)
  · exact Or.inr (Or.inr ⟨φ, standard_of_fits dim A h⟩)

end corollary

end Postulate

end ChainLaw
