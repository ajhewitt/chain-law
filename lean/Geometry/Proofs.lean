import Geometry.Further
import Geometry.Limits
import Geometry.Proofs.Grades.ChartSpace
import Geometry.Proofs.Grades.SharpMain
import Geometry.Proofs.Planes.InfiniteTests
import Geometry.Proofs.Planes.OctJordan
import Geometry.Proofs.Planes.TestExample
import Geometry.Proofs.Planes.TestOfLattice
import Geometry.Proofs.Spaces.FiniteStates
import Geometry.Proofs.Spaces.JordanMatrix
import Geometry.Proofs.Spaces.ModelSmooth
import Geometry.Proofs.Spaces.NoFilter
import Geometry.Proofs.Spaces.ProductFormula
import Geometry.Proofs.Spaces.RenormDual
import Geometry.Proofs.Spaces.StandardModel
import Geometry.Proofs.Spaces.TypesMore
import Geometry.Proofs.States.Complementary
import Geometry.Proofs.States.Cones
import Geometry.Proofs.States.Occur
import Geometry.Proofs.States.Parts
import Geometry.Proofs.States.Pillow
import Geometry.Proofs.States.TwoStates

/-!
# Geometry: the proofs

For every statement `foo` of `Results.lean`, `Further.lean` and `Limits.lean` the theorem `foo_proved` proves
it.  The work is done in the folder `Geometry/Proofs/` and in `Shared/`.  At the end Lean prints the axioms that
each proof uses.
-/

set_option autoImplicit false

universe u v w

namespace Geometry

/-! ### Spaces -/

section Spaces

open scoped RightActions Quaternion InnerProductSpace

open ChainLaw ChainLaw.Herm

theorem spaces_proved : spaces.{u, v} := fun _ _ dim hp => Herm.main dim hp

theorem spaces_unique_proved : spaces_unique.{u, v} := by
  intro D V _ _ _ _ _ H p K K' _ _ _ _ _ _ _ _ _ _ φ ψ dim h h'
  exact ⟨h.norm_eq dim h', Herm.completion_unique h.dense h'.dense (h.norm_eq dim h')⟩

/-- the weight read through `φ` is determined by `φ` -/
theorem born_unique {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] {H : Herm D V}
    {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {φ : D →+* K} {p p' : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ}
    (h : H.Born φ p) (h' : H.Born φ p') : p' = p := by
  funext x P
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
  exact Scalars.real_inj (K := K) ((h' v hv P u hu).trans (h v hv P u hu).symm)

theorem born_weight_proved : born_weight.{u, v} := fun _ _ _ _ _ _ _ pos => by
  obtain ⟨p, h, t⟩ := pos.exists_transition
  exact ⟨p, h, t, fun p' h' => born_unique h h'⟩

theorem born_weight_conjugation_proved : born_weight_conjugation.{u, v} :=
  fun _ _ _ _ _ _ _ pos _ a hv => pos.star_eq hv a

theorem born_weight_same_proved : born_weight_same.{u, v} :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dim pos pos' h h' => pos.same_iff dim pos' h h'

theorem into_the_standard_space_proved : into_the_standard_space.{u, v} := by
  intro D V _ _ _ _ _ H K _ _ _ _ φ p F ι _ b e B he
  choose d d0 hd using fun i => F.pos (b i) e (B.ne i) he
  refine ⟨d, fun i => ⟨d0 i, hd i⟩, Herm.toStd_sum B, Herm.toStd_inj B F.pos he d0 hd, Herm.toStd_add, Herm.toStd_smul, Herm.toStd_form B F.pos he d0 hd,
    fun P v u h => Herm.toStd_proj B F.pos he d0 hd h, fun v hv P u h => Herm.toStd_born B F.pos he d0 hd F.born hv h, fun sur => ⟨Herm.toStd_surj B d0 sur, ?_⟩⟩
  have E := Herm.toStd_emb B F.pos he d0 hd
  have le : ∀ {P Q}, H.toStdSub φ b d P ≤ H.toStdSub φ b d Q ↔ P ≤ Q := by
    intro P Q
    rw [← sup_eq_right, ← sup_eq_right (a := P), ← E.sup]
    exact E.inj.eq_iff
  let e' : Submodule Dᵐᵒᵖ V ≃ Submodule Kᵐᵒᵖ (ι → K) := Equiv.ofBijective _ ⟨E.inj, Herm.toStdSub_surj B d0 sur⟩
  exact ⟨{ e' with map_rel_iff' := le }, fun P => rfl, fun P => E.perp P⟩

theorem symmetric_proved : symmetric.{u, v} := fun _ _ dim hp x y => by
  obtain ⟨-, ⟨φ, F⟩ | ⟨φ, F⟩ | ⟨φ, F⟩⟩ := Herm.main dim hp <;> exact F.symm x y

theorem sums_proved : sums.{u, v} := fun H _ hp x P Q h => hp.sup H.feet x (by
  have := H.ortho.anti h; rwa [H.ortho.invol] at this)

theorem dimension_two_proved : dimension_two.{u, v} := by
  obtain ⟨h1, h2, h3, p, h4, h5, h6⟩ := Herm.three_example
  exact ⟨fun H dim => ⟨fun p T add => (Herm.rankTwo dim).transition T.bounds T.one_iff T.zero_iff add, Herm.dim_two dim⟩, h1, h2, h3, p, h4, _, _, h5, h6⟩

theorem sums_and_chain_law_proved : sums_and_chain_law := ⟨Herm.Indep.ex_a, Herm.Indep.ex_b, by
  obtain ⟨h1, h2, h3⟩ := Herm.Indep.ex_c; exact ⟨h1, h2, _, _, h3⟩⟩

theorem no_numbers_proved : no_numbers.{u, v} :=
  ⟨Herm.none_rational, fun H dim h => Herm.none_sum H dim h, fun ℓ _ => Herm.padic_sum_sq ℓ, Herm.none_functions.{u}.1, Herm.none_functions.{u}.2⟩

theorem two_embeddings_proved : two_embeddings :=
  ⟨Herm.exactly_two, ⟨Herm.cjIso, Herm.cjIso_perp, fun x P => Herm.exchange x P⟩, ⟨_, _, Herm.two_values⟩, Herm.exactly_one⟩

theorem standard_spaces_proved : standard_spaces := by
  intro K _ _ _ _ ι _ _ dim p
  -- the Born weight of `Kⁿ`
  have B := (std_positive (K := K) ι).exists_transition.choose_spec
  have q : ∀ v : ι → K, (std K ι).q v = algebraMap ℝ K (∑ i, ‖v i‖ ^ 2) := fun v => Scalars.sum_eq v
  have val : ∀ v (hv : v ≠ 0) P u, (std K ι).IsProj P v u → stdProb K ι (line K v hv) P = (∑ i, ‖u i‖ ^ 2) / ∑ i, ‖v i‖ ^ 2 := fun v hv P u h => by
    refine Scalars.real_inj (K := K) ((B.1 v hv P u h).trans ?_)
    rw [q, q]
    show (algebraMap ℝ K (∑ i, ‖v i‖ ^ 2))⁻¹ * algebraMap ℝ K (∑ i, ‖u i‖ ^ 2) = _
    rw [← map_inv₀, ← map_mul]; congr 1; ring
  constructor
  · intro hp; rw [Herm.standard_only dim hp]; exact val
  · intro h
    have : p = stdProb K ι := by
      funext x P
      obtain ⟨v, hv, rfl⟩ := exists_line x
      obtain ⟨u, hu⟩ := exists_isProj (H := std K ι) P v
      rw [h v hv P u hu, val v hv P u hu]
    rw [this]; exact B.2

theorem lattices_proved : lattices.{u} := fun _ T m at' cov irr _ hn ht => T.exists_space m at' cov irr hn ht

theorem automorphisms_proved : automorphisms.{u} := fun _ T e he => T.invariant e he

theorem infinite_dimension_proved : infinite_dimension.{u, v} := fun _ _ dim hp => Herm.main_orthomodular dim hp

theorem orthomodular_spaces_proved : orthomodular_spaces.{u, v} := by
  intro D V _ _ _ _ H K _ _ _ _ _ φ om inf pos dense
  exact Herm.isHilbert_of_infinite om inf pos dense

theorem no_rational_space_proved : no_rational_space.{v} := by
  intro V _ _ H pos inf om
  have P : H.Positive (Rat.castHom ℝ) := fun v w hv hw => ⟨((H.q w)⁻¹ * H.q v : ℚ), by exact_mod_cast mul_pos (inv_pos.2 (pos w hw)) (pos v hv), rfl⟩
  obtain ⟨r, hr⟩ := (Herm.isHilbert_of_infinite om inf P Rat.denseRange_cast).bij.2 (√2)
  exact irrational_sqrt_two ⟨r, hr⟩

theorem average_proved : average := by
  obtain ⟨h1, h2, h3⟩ := Herm.NoFilter.avg_not_chain
  exact ⟨Herm.pAvg_T1, Herm.pAvg_add, Herm.pAvg_sup, Herm.pAvg_symm, fun _ _ _ hQ hx _ hy => Herm.pAvg_defect hQ hx hy,
    ⟨_, _, _, _, le_sup_left, Herm.NoFilter.foot, h1, h2⟩, h3⟩

theorem average_states_proved : average_states :=
  ⟨fun _ hs _ h => Herm.pAvg_T1.pure_of_one hs h, Herm.pAvg_T1.extreme, Herm.pAvg_T1.pure_inj, Herm.pAvg_T1.order_of Herm.atomistic,
    fun _ _ _ hy => Herm.pAvg_T1.minimal R2.feet.mod Herm.pAvg_sup hy⟩

theorem average_no_filter_proved : average_no_filter := ⟨_, Herm.NoFilter.no_filter⟩

theorem bohnenblust_proved : bohnenblust := fun _ h => h.bohnenblust

theorem law_of_the_whole_proved : law_of_the_whole.{u, v} := fun _ _ _ h b zero top chain law =>
  h.dichotomy (fun x P => (b x P).1) (fun x P => (b x P).2) zero top chain law

theorem spaces_with_a_law_proved : spaces_with_a_law.{u, v} :=
  fun _ _ _ dim h T chain law => Herm.main_law dim T chain h law

theorem chain_law_gives_proved : chain_law_gives.{u, v} := fun H _ _ b zero chain law =>
  chain_law_of_whole (fun x P => (b x P).1) (fun x P => (b x P).2) zero (fun x P h => ⟨⟨_, H.feet.atom x P h⟩, rfl⟩) chain law

theorem gauge_gives_possibility_proved : gauge_gives_possibility.{u, v} := fun _ _ _ G => by
  obtain ⟨p, h, t⟩ := G.possibility
  exact ⟨p, h, t, fun _ h' => h'.ext h⟩

theorem possibility_has_gauge_proved : possibility_has_gauge.{u, v} := fun _ _ dim hp => by
  obtain ⟨N, c, G, h⟩ := Herm.exists_gauge dim hp
  exact ⟨N, c, G, h, fun _ _ G' h' => G.toIsWeight.unique dim G'.toIsWeight h h'⟩

theorem scale_of_a_gauge_proved : scale_of_a_gauge.{u, v} := fun _ _ _ dim G => G.scale_props dim

theorem trivial_scale_proved : trivial_scale.{u, v} := fun _ _ _ _ dim G tr h => G.support dim tr h

theorem scale_preserved_proved : scale_preserved.{u, v} := fun _ _ _ dim h => Herm.not_scale dim h

theorem rational_scales_proved : rational_scales.{v} := by
  intro V _ _ _ H ι _ b dim B
  obtain ⟨e₁, e₂, e₃, h₁, h₂, h₃, o₁₂, o₁₃, o₂₃⟩ := Herm.exists_three (H := H) dim
  refine ⟨fun N c G tr => ?_, fun ℓ _ odd nz τ t0 => Herm.padic_gauge B odd nz t0⟩
  obtain ⟨ℓ, hℓ, σ, s0, hc⟩ := Herm.scale_padic G h₁ h₂ h₃ o₁₂ o₁₃ o₂₃ tr
  exact ⟨ℓ, hℓ, σ, s0, hc, Herm.scale_odd G h₁ h₂ h₃ o₁₂ o₁₃ o₂₃ s0 hc, fun x hx => Herm.no_zero B G s0 hc x hx⟩

theorem two_types_proved : two_types := by
  refine ⟨fun v => ?_, fun t t0 => Herm.Nt_gauge_iff t0, fun t t1 t2 p h => ?_, Herm.Nt_all⟩
  · unfold Nt; split_ifs <;> simp
  · have t0 : 0 < t := by linarith
    obtain ⟨c, G⟩ := (Herm.Nt_gauge_iff t0).2 ⟨t1, t2⟩
    exact Herm.Nt_values t0 G h

theorem three_rational_forms_proved : three_rational_forms := by
  have dim : ∀ d : Fin 3 → ℚ, 3 ≤ Module.finrank ℚᵐᵒᵖ (Fin 3 → ℚ) := fun _ => by rw [Herm.finrank_vecs, Fintype.card_fin]
  have g1 : ∀ {H : Herm ℚ (Fin 3 → ℚ)}, H.IsGauge (fun v => lad 3 (H.q v) ^ (1 : ℝ)) (fun a => lad 3 a ^ (2 * (1 : ℝ))) → ∃ c, H.IsGauge (fun v => lad 3 (H.q v)) c := fun G =>
    ⟨_, by simpa only [Real.rpow_one] using G⟩
  exact ⟨⟨fun p hp => Herm.Q111_support hp, Herm.rational_unique _ (dim 0) fun v hv => Herm.Q111_pos hv⟩,
    ⟨Herm.rational_unique _ (dim 0) fun v hv => Herm.Q113_pos hv, fun N c G tr => Herm.Q113_prime G tr, g1 (Herm.Q113_gauge one_pos)⟩,
    ⟨Herm.none_rational, fun N c G tr => Herm.Q11m3_prime G tr, g1 (Herm.Q11m3_gauge one_pos)⟩⟩

theorem dense_or_power_proved : dense_or_power.{u, v} := fun {D V} _ _ _ _ _ _ _ _ dim G tr => by
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := Dᵐᵒᵖ) (by omega)
  exact Herm.dense_or_power G.toIsWeight tr

theorem gauges_of_a_scale_proved : gauges_of_a_scale.{u, v} := fun H _ _ dim G => by
  obtain ⟨e₁, e₂, -, h₁, h₂, -, o₁₂, -⟩ := Herm.exists_three (H := H) dim
  exact ⟨Herm.formGauge_gauge G h₁ h₂ o₁₂, fun d => Herm.dense_types G h₁ h₂ o₁₂ d,
    fun γ P => ⟨Herm.power_types G h₁ h₂ o₁₂ P, fun t t1 t2 => Herm.typeGauge_gauge G h₁ h₂ o₁₂ P t1 t2⟩⟩

theorem types_differ_proved : types_differ.{u, v} := fun _ _ _ _ dim G P =>
  ⟨fun ev od _ _ _ t1 t2 t1' t2' h h' => Herm.types_different dim G P t1 t2 t1' t2' h h' ev od rfl, fun one => Herm.types_one dim G P one⟩

theorem rational_dimension_five_proved : rational_dimension_five.{v} := fun _ _ dim hp => Herm.rational_five dim hp

theorem rational_primes_proved : rational_primes.{v} := by
  intro V _ _ _ H ι _ b ℓ _ σ dim B odd s0 nz
  exact Herm.rational_types dim odd s0 B nz

theorem size_gives_map_proved : size_gives_map.{u, v} := fun _ _ _ W => by
  obtain ⟨p, h, t⟩ := W.weighting
  exact ⟨p, h, t, fun _ h' => h'.ext h⟩

theorem map_has_size_proved : map_has_size.{u, v} := fun _ _ dim hp => by
  obtain ⟨N, c, W, h⟩ := Herm.exists_weight hp dim
  exact ⟨N, c, W, h, fun _ _ W' h' => W.unique dim W' h h'⟩

theorem at_most_one_proved : at_most_one.{u, v} := fun _ _ _ _ W h =>
  ⟨h.le_one_iff W, fun le _ _ uw hu => W.le_scale ((h.le_one_iff W).1 le) uw hu⟩

theorem non_archimedean_proved : non_archimedean.{u, v} := fun _ _ _ _ dim W h le A => by
  have G := W.gauge_of_nonarch A h le
  obtain ⟨p', h', t⟩ := G.possibility
  exact ⟨G, h'.ext h ▸ t, fun tr => (G.support dim tr h).2⟩

theorem another_law_proved : another_law :=
  ⟨Herm.lawQ_le, Herm.lawQ_grade, Herm.lawQ_one_iff, fun x _ _ h => Herm.lawQ_sup x h, Herm.lawF_props, Herm.law_values, Herm.lawF_not_power⟩

theorem another_law_kinds_proved : another_law_kinds :=
  ⟨Herm.law_not_transition, Herm.law_not_possibility, Herm.law_weight, fun _ h x P => Herm.law_product h x P⟩

theorem symmetric_part_proved : symmetric_part.{u, v} := fun H _ _ _ dim G h => by
  obtain ⟨e₁, e₂, -, h₁, h₂, -, o₁₂, -⟩ := Herm.exists_three (H := H) dim
  exact ⟨fun v w hv hw => ⟨Herm.gauge_lines G h₁ h₂ o₁₂ h hv hw, Herm.gauge_balance G h₁ h₂ o₁₂ h hv hw⟩, Herm.gauge_cycle G h₁ h₂ o₁₂ h⟩

theorem symmetric_or_two_types_proved : symmetric_or_two_types.{u, v} :=
  fun _ _ _ _ dim G tr h => Herm.symmetry_cases dim G tr h

theorem type_reversed_proved : type_reversed.{u, v} :=
  fun _ _ _ _ _ _ _ dim G P t1 t2 h h' => (Herm.reversed dim G P t1 t2 h h').2

theorem symmetric_possibilities_proved : symmetric_possibilities.{u, v} := fun _ _ dim hp =>
  ⟨Herm.symm_iff_size dim hp, fun _ _ _ A val G h => Herm.IsSizeOf.scale dim ⟨A, val⟩ G h, fun _ _ G h d => Herm.symm_of_dense dim G h d⟩

theorem product_formula_proved : product_formula := tied_by_product

theorem orders_of_magnitude_proved : orders_of_magnitude := fun _ _ a ha _ σ0 =>
  ⟨(Herm.functionForm_possibility ha σ0).1, (Herm.functionForm_possibility ha σ0).2, fun _ hs pos => Herm.functionForm_transition ha hs pos, fun _ _ h => Herm.functionForm_limit ha h⟩

open StateSpace

theorem states_add_proved : states_add.{u, w} :=
  fun A => ⟨fun _ _ h => A.eff_sup h, fun x a => ⟨A.p_one x a, A.p_zero x a⟩⟩

theorem filters_of_points_proved : filters_of_points.{u, w} :=
  fun A => ⟨fun _ _ h => A.proj h, fun _ _ h => A.Φ_zero h, fun _ _ h => A.covering h⟩

theorem chain_law_of_filters_proved : chain_law_of_filters.{u, w} :=
  fun A d _ _ hb => ⟨A.chain_iff_eff d hb, A.chain_iff_filter d hb, A.chain_comp d hb⟩

theorem functionals_on_a_face_proved : functionals_on_a_face.{u, w} :=
  fun A h T hT _ hw g h1 h0 => (h.good T hT).smooth_span A h.dense hT hw g h1 h0

theorem functionals_on_a_face_weaker_proved : functionals_on_a_face_weaker.{u, w} := by
  intro W _ _ M L _ _ O A
  refine ⟨fun h => ⟨h.dense, fun T hT α hα => ?_⟩, fun d T hT id w hw g h1 h0 => A.smooth_span_free d id hT hw g h1 h0⟩
  have cl : IsClosed {v | A.π T v = v} := isClosed_eq (A.π T).continuous continuous_id
  refine (h.good T hT).hull.trans (closure_minimal (convexHull_min ?_ ?_) cl) hα
  · rintro _ ⟨x, hx, rfl⟩; exact A.π_of_le T hx
  · exact (LinearMap.eqLocus (A.π T).toLinearMap LinearMap.id).convex

theorem postulate_proved : postulate.{u, w} := fun A =>
  ⟨fun a b hb w => A.undisturbed hb (A.after_effect a b) w, fun a b hb => A.chain_free hb (A.after_effect a b), A.transition⟩

theorem postulate_spaces_proved : postulate_spaces.{u, v, w} := by
  intro D V _ _ _ _ _ H W _ _ _ M A dim
  have : FiniteDimensional ℝ W := Postulate.finite_of_subspaces (H := H) A (OrderIso.refl _) (fun _ => rfl) dim
  exact ⟨this, A.H_of_finite, Postulate.finite_model dim A⟩

theorem postulate_height_proved : postulate_height.{u, w} := fun A irr _ hn ht => A.irreducible_finite irr hn ht

theorem standard_models_proved : standard_models := fun n =>
  ⟨⟨stdModel ℝ (Fin n), Postulate.H_of_finite _, stdModel_standard⟩, ⟨stdModel ℂ (Fin n), Postulate.H_of_finite _, stdModel_standard⟩,
    ⟨stdModel ℍ (Fin n), Postulate.H_of_finite _, stdModel_standard⟩⟩

theorem postulate_infinite_H_proved : postulate_infinite_H.{u, v, w} := by
  intro D V _ _ _ _ H W _ _ M L _ _ O A E h hE om inf
  exact Postulate.infinite_model A h E hE om inf

theorem postulate_infinite_proved : postulate_infinite.{u, v, w} := by
  intro D V _ _ _ _ H W _ _ _ M L _ _ O A E hE om inf
  exact Postulate.infinite_model_free A E hE om inf

theorem effects_are_determined_proved : effects_are_determined.{u, w} :=
  fun A => ⟨fun _ _ hf h1 h0 => A.effect_unique hf h1 h0, fun _ hf h => A.effect_zero hf h, fun _ h1 h2 h => A.no_summand h1 h2 h⟩

theorem maximum_on_a_face_proved : maximum_on_a_face.{u, w} := by
  intro W _ _ M L _ _ O A d T hT v w hv hw vw g m hm h1 h2
  have key : ∀ α ∈ A.face T, A.Φ T α = α → g α = m := fun α hα k =>
    A.constant_of_two d hT hv hw vw (g.comp (A.spanFace T).subtypeL) (fun β hβ => hm _ hβ) (fun β hβ => by show g β = m; rw [hβ]; exact h1)
      (fun β hβ => by show g β = m; rw [hβ]; exact h2) ⟨α, A.mem_spanFace hα⟩ hα k
  refine ⟨key, fun hull α hα => key α hα ?_⟩
  -- the filter is the identity at the pure states of the face, and so on the closed convex hull
  have cl : IsClosed {β | A.π T β = β} := isClosed_eq (A.π T).continuous continuous_id
  have cv : Convex ℝ {β | A.π T β = β} := by
    intro β hβ γ hγ a b _ _ _
    show A.π T (a • β + b • γ) = _
    rw [map_add, map_smul, map_smul, show A.π T β = β from hβ, show A.π T γ = γ from hγ]
  exact closure_minimal (convexHull_min (by rintro _ ⟨x, hx, rfl⟩; exact A.π_of_le T hx) cv) cl (hull hα)

theorem faces_of_pure_states_proved : faces_of_pure_states.{u, v, w} := by
  intro W _ _ M L _ _ O A
  refine ⟨fun h => h.good, fun d G => ⟨fun T hT w hw g h1 h0 => (G T hT).smooth_span A d hT hw g h1 h0, A.transition_of_good d G, ?_⟩⟩
  intro D V _ _ _ _ H E hE om inf
  exact Postulate.infinite_model_of_good A d G E hE om inf

theorem fewer_effects_proved : fewer_effects.{u, w} := by
  intro W _ _ M L _ _ O E B h1 h2
  refine ⟨{ B with
    rest := fun a b h _ => h1 a b h
    plane := fun T hT f hf e => h2 T hT f (fun α hα _ => ?_) f fun w => (e w).symm }, rfl, ?_⟩
  · have := hf α hα.1
    rw [hα.2] at this; exact this
  · generalize (⟨⟨B, _⟩, _⟩ : PostulateOn M O E) = A
    exact ⟨⟨fun _ _ h => A.eff_sup h, fun x a => ⟨A.p_one x a, A.p_zero x a⟩⟩, ⟨fun _ _ h => A.proj h, fun _ _ h => A.Φ_zero h, fun _ _ h => A.covering h⟩,
      fun d _ _ hb => ⟨A.chain_iff_eff d hb, A.chain_iff_filter d hb, A.chain_comp d hb⟩,
      fun h => ⟨fun T hT _ hw g h1 h0 => (h.good T hT).smooth_span A h.dense hT hw g h1 h0, fun _ _ hb => A.chain_all h.dense h.good hb, h.transition⟩⟩

theorem fewer_effects_free_proved : fewer_effects_free.{u, w} := by
  intro W _ _ M L _ _ O E B h1 h2
  let A : PostulateRest M O E := ⟨B, fun a b h _ => h1 a b h⟩
  have mem : ∀ a b, b ≤ a → (A.eff b).comp (A.π a) ∈ E := fun a b hb => h2 a b hb _ fun _ => rfl
  exact ⟨A, rfl, fun a b hb w => A.undisturbed hb (mem a b hb) w, A.transition_free mem⟩

theorem balls_proved : balls.{u} := by
  intro X _ _ _ dim smooth
  have : Nontrivial X := by
    by_contra k
    rw [not_nontrivial_iff_subsingleton] at k
    rw [rank_subsingleton'] at dim
    exact absurd dim (by simp)
  refine ⟨fun w => Iff.rfl, fun w => rfl, fun w => rfl, fun x => ⟨NBall.nf_norm x, NBall.nf_self x⟩, fun w => NBall.pure_iff, NBall.span_pure, fun f => ?_⟩
  rw [NBall.props_iff smooth]
  refine or_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun x => ⟨fun k w => by rw [k]; rfl, fun k => ContinuousLinearMap.ext k⟩))

theorem balls_as_models_proved : balls_as_models.{u} := by
  intro X _ _ _ dim smooth
  refine ⟨fun φ => ?_, NBall.model dim smooth, NBall.irred dim, NBall.plane_iff dim, NBall.transition dim smooth, NBall.p_atom dim smooth, fun h h0 x hx => NBall.face_smooth dim smooth h h0 x hx,
    NBall.H_iff dim smooth⟩
  rw [NBall.filter_iff dim]
  exact or_congr Iff.rfl (or_congr Iff.rfl (exists_congr fun x => ⟨fun k w => by rw [k]; rfl, fun k => LinearMap.ext k⟩))

theorem balls_of_lp_proved : balls_of_lp := fun p ι _ hp two p2 => ⟨BallLp.fact hp, by
  have := BallLp.fact hp
  exact BallLp.lp_model hp two p2⟩

theorem smooth_norm_proved : smooth_norm :=
  ⟨⟨Renorm.equiv C0.j C0.T⟩, C0.X_smooth, Renorm.strictConvex C0.j C0.T C0.T_inj, C0.not_compact, fun x => by
    rw [Renorm.norm_up, Renorm.nrm_sq, (C0.T_norm x).tsum_eq], fun f _ hC => C0.dual_eta f hC⟩

theorem H_can_fail_proved : H_can_fail := C0.model_without_H

theorem jordan_filters_proved : jordan_filters.{v} := fun J _ _ hP hx n => J.U_minimal hP hx n

theorem jordan_lattice_proved : jordan_lattice.{v} := by
  intro V _ _ _ J
  refine ⟨fun P Q => ⟨Iff.rfl, rfl⟩, EuclideanJordan.Idem.modular, EuclideanJordan.Idem.atomistic,
    fun c => ⟨EuclideanJordan.Idem.minimal_point, fun ⟨x, hx⟩ => hx ▸ EuclideanJordan.Idem.point_minimal x⟩, _, _, _, _, _, _, J.isModel, fun w => EuclideanJordan.Idem.pos_iff J, fun f => ⟨fun hf => ?_, ?_⟩,
    fun w => ⟨fun hw => ?_, fun hw => ?_⟩, fun φ => ⟨fun hφ => ?_, ?_⟩⟩
  · obtain ⟨X, h0, h1, val⟩ := J.spectral.effect_vector hf
    exact ⟨X, (EuclideanJordan.Idem.pos_iff J).1 h0, (EuclideanJordan.Idem.pos_iff J).1 h1, val⟩
  · rintro ⟨X, h0, h1, val⟩
    exact J.spectral.vector_effect ((EuclideanJordan.Idem.pos_iff J).2 h0) ((EuclideanJordan.Idem.pos_iff J).2 h1) val
  · obtain ⟨x, rfl⟩ := J.spectral.pure_iff.1 hw
    rw [Spectral.rho_vec]; exact EuclideanJordan.Idem.point_minimal x
  · obtain ⟨x, hx⟩ := EuclideanJordan.Idem.minimal_point hw
    refine J.spectral.pure_iff.2 ⟨x, J.spectral.vec.injective ?_⟩
    rw [Spectral.rho_vec]; exact hx.symm
  · obtain ⟨P, rfl⟩ := J.spectral.filter_fil hφ
    exact ⟨P, J.isModel.filter P⟩
  · rintro ⟨P, hP⟩
    have : φ = J.spectral.fil P := LinearMap.ext fun w => J.spectral.vec.injective ((hP w).trans (J.isModel.filter P w).symm)
    rw [this]; exact J.spectral.fil_filter P

theorem jordan_model_proved : jordan_model.{u, v, w} := by
  intro V _ _ _ J W _ _ _ M L _ _ O A e he hp
  obtain ⟨Θ, h⟩ := J.model_unique A e he hp
  refine ⟨Θ, h, fun Θ' h' => LinearMap.eqLocus_eq_top.1 (A.span_st _ fun x => ?_)⟩
  show Θ' (A.st x) = Θ (A.st x)
  rw [h', h.pure]

theorem matrices_jordan_proved : matrices_jordan := fun n =>
  ⟨⟨MatSp ℝ (Fin n), _, _, MatSp.finite ℝ (Fin n), hermJordan ℝ (Fin n), MatSp.mat ℝ (Fin n), fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨MatSp ℂ (Fin n), _, _, MatSp.finite ℂ (Fin n), hermJordan ℂ (Fin n), MatSp.mat ℂ (Fin n), fun _ _ => rfl, fun _ _ => rfl⟩,
    ⟨MatSp ℍ (Fin n), _, _, MatSp.finite ℍ (Fin n), hermJordan ℍ (Fin n), MatSp.mat ℍ (Fin n), fun _ _ => rfl, fun _ _ => rfl⟩⟩

end Spaces

/-! ### Planes -/

section Planes

open scoped RightActions Quaternion InnerProductSpace

open ChainLaw

theorem orth_symm {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} {P Q : L} (h : P ≤ O.perp Q) : Q ≤ O.perp P :=
  by
  have := O.anti h; rwa [O.invol] at this

theorem plane_sums_proved : plane_sums.{u} := fun _ h hp x _ _ k => hp.sup h.regular.feet x (orth_symm k)

theorem planes_proved : planes.{u} := fun h => ⟨h.main, fun _ hp => ⟨h.symm hp, h.standard hp⟩⟩

theorem subplanes_proved : subplanes.{u, v} :=
  fun _ _ h h' e hp => ⟨fun x => ⟨_, e.atom h h' x⟩, fun _ => rfl, e.restrict h h' hp⟩

theorem idempotent_planes_proved : idempotent_planes.{u, v} := fun J =>
  ⟨JIdem.isPlane J, fun _ _ => Iff.rfl, fun _ => rfl, JIdem.isAtom_iff_tr, JIdem.isCoatom_iff_tr⟩

theorem octAdmissible : octData.Admissible (RingHom.id ℝ) := by
  refine ⟨fun c hc => ?_, .inl fun i => one_pos⟩
  show 0 < octData.n c
  rw [octData_n]; have := norm_pos_iff.2 hc; positivity

theorem octonion_plane_proved : octonion_plane := by
  refine ⟨JIdem.isPlane _, fun p => ?_⟩
  rw [JData.transition_iff]
  constructor
  · rintro ⟨φ, ⟨-, h⟩, -⟩; rw [h, Subsingleton.elim φ (RingHom.id ℝ)]; rfl
  · intro h; exact ⟨RingHom.id ℝ, ⟨octAdmissible, h⟩, fun ψ _ => Subsingleton.elim _ _⟩

theorem octonion_weight_proved : octonion_weight.{u, v} := by
  intro F C _ _ _ _ J φ h1 h2
  exact JData.Admissible.restricts (J := J) (φ := φ) ⟨h1, h2⟩

theorem octonion_weight_only_proved : octonion_weight_only.{u, v} := fun J =>
  ⟨J.transition_iff, fun ⟨p, hp⟩ => by obtain ⟨φ, ⟨h, -⟩, -⟩ := (J.transition_iff p).1 hp; exact ⟨φ, h⟩, fun ⟨_, h⟩ => ⟨_, h.restricts.1⟩⟩

theorem octonions_over_a_field_proved : octonions_over_a_field.{u, v, w} := by
  refine ⟨?_, ?_⟩
  · intro F _ φ₀
    refine ⟨OctOver.finrank, OctOver.isPlane φ₀, OctOver.transition_iff φ₀, ?_⟩
    intro D V _ _ _ _ _ H d3
    have hp := (OctOver.admissible φ₀ φ₀).restricts.1
    exact (OctOver.data φ₀).not_subspaces OctOver.finrank hp H d3
  · exact ⟨_, (OctOver.rational _).2 rfl, fun p hp => (OctOver.rational p).1 hp⟩

theorem coordinates_proved : coordinates.{u} := by
  intro L _ _ O p h hp
  obtain ⟨F, C, i1, i2, J, fin, pos, g0, gp, e, he, val⟩ := h.coordinatize hp
  refine ⟨F, C, i1, i2, J, fin, pos, g0, gp, ⟨e, he, val⟩, fun assoc => ?_, fun na => ?_⟩
  · let _ := J.toCompAlg.toDivisionRing assoc
    let _ := J.toCompAlg.toStarRing assoc
    have r : J.IsRing := ⟨fun _ _ => rfl, rfl, fun _ => rfl⟩
    obtain ⟨e2, h2⟩ := JData.exists_iso_subspaces r
    refine ⟨C, inferInstance, inferInstance, Equiv.refl C, JData.herm r, fun x y => rfl, fun x y => r.mul x y, fun x => r.conj x, ?_,
      (e.trans J.idemIso.symm).trans e2, fun P => ?_⟩
    · intro u v
      show ∑ i, J.g i • (star (u i) * v i) = ∑ i, (J.g i • J.one) * (star (u i) * v i)
      have : ∀ i, J.g i • (star (u i) * v i) = (J.g i • J.one) * (star (u i) * v i) := fun i => by rw [r.smul_mul, r.one, one_mul]
      exact Finset.sum_congr rfl fun i _ => this i
    · show e2 (J.idemIso.symm (e (O.perp P))) = _
      have : J.idemIso.symm (e (O.perp P)) = J.plane.lat.perp (J.idemIso.symm (e P)) := by
        rw [OrderIso.symm_apply_eq, JIdem.iso_perp, OrderIso.apply_symm_apply, he]
      rw [this, h2]; rfl
  · exact (assoc_or_eight J.toCompAlg F.subtype pos).resolve_left na

theorem translation_lines_proved : translation_lines.{u} :=
  fun _ h hp => ⟨h.moufang hp, h.moufang hp, h.main.1 ⟨_, hp⟩⟩

theorem positive_kernel_proved : positive_kernel.{u} :=
  fun h => ⟨fun _ hp _ x r => h.psd hp Finset.univ x r, h.none_of_not_moufang⟩

theorem standard_models_planes_proved : standard_models_planes.{u, w} := by
  intro W _ _ _ M L _ _ O A h
  exact A.plane_model h

theorem postulate_planes_proved : postulate_planes.{u, w} := fun A h =>
  ⟨A.transition, h.main.1 ⟨_, A.transition⟩, h.symm A.transition, h.standard A.transition⟩

theorem octonion_model_proved : octonion_model := by
  refine ⟨octSpectral.W, inferInstance, inferInstance, Module.Finite.equiv octSpectral.vec.symm, octSpectral.states, octModel, octSpectral.vec, fun P => rfl, fun w => ?_, fun P w => ?_, fun P w => ?_⟩
  · show octSpectral.Pos (octSpectral.vec w) ∧ octSpectral.effC ⊤ w = 1 ↔ _
    rw [octSpectral.effC_apply]; exact Iff.rfl
  · exact octSpectral.effC_apply P w
  · rfl

theorem octonions_jordan_proved : octonions_jordan := ⟨octJordan, fun _ _ => rfl, rfl⟩

theorem standard_models_only_proved : standard_models_only.{u, w} := by
  intro W _ _ _ M L _ _ O A irr n hn ht
  exact A.irreducible_model irr hn ht

theorem octonions_apart_proved : octonions_apart.{u, v, w} := by
  intro F C _ _ _ _ J p dim hp
  refine ⟨J.only_octonions dim hp, ?_⟩
  intro D V _ _ _ _ _ H d3
  exact J.not_subspaces dim hp H d3

open TestSpace

theorem test_spaces_proved : test_spaces.{u} := fun _ _ => exists_family_iff

theorem test_space_family_proved : test_space_family.{u} := by
  classical
  intro X S h r F _ _ O R δ fac D
  have feet : ∀ i, (O i).Feet := fun i => (fac i).regular.1.feet
  have T := D.transition R fun i => (feet i).mod
  refine ⟨⟨R.point D.sep, fun x => R.point_val D.sep x, D.prob R, T, D.prob_eq R, fun i => ?_, fun i j x P ij => ?_⟩, fun E hE => D.height_eq R hE, fun x z A hA pos hz hc => ?_⟩
  · convert T.factor feet i using 3
  · rw [T.zero_iff]
    intro k
    show (Ortho.incl i x).1 k ≤ (O k).perp ((Function.update ⊥ j P : ∀ i, F i) k)
    by_cases ki : k = i
    · subst ki
      rw [Function.update_of_ne ij]
      show _ ≤ (O k).perp ⊥
      have : (O k).perp ⊥ = ⊤ := top_le_iff.1 (by have := (O k).anti (bot_le : ⊥ ≤ (O k).perp ⊤); rwa [(O k).invol] at this)
      rw [this]; exact le_top
    · have : (Ortho.incl i x).1 k = ⊥ := Ortho.incl_ne ki x
      rw [this]; exact bot_le
  · refine D.foot_eq R (fun i => (feet i).mod) pos hz ?_
    rw [hc z hz, D.self, mul_one]

theorem test_space_converse_proved : test_space_converse.{u} := by
  classical
  constructor
  · intro X S h r F _ _ O R fac sep w hw
    have T := Ortho.IsTransition.pi hw
    refine ⟨_, R.family sep (fun i => (fac i).regular.1.feet) T, fun x y i a hx => ?_⟩
    have e : R.point sep x = Ortho.incl i a := Subtype.ext ((R.point_val sep x).trans (by rw [hx]))
    show Ortho.piProb w (R.point sep x) _ = _
    rw [e]; exact Ortho.piProb_incl (dec := _) w i a _
  · intro L _ _ O h g g0 g1 g2
    exact ⟨h.ext g, h.trans g0 g1 (fun x y => g2 x y _ rfl), h.ext_atom g⟩

theorem finite_test_spaces_proved : finite_test_spaces.{u} := fun _ _ _ _ _ _ _ ⟨R⟩ sep fac i => R.finite sep fac i

theorem condition_a_needed_proved : condition_a_needed :=
  ⟨TwoTests.S, TwoTests.algebraic, by ext E; rfl, TwoTests.below.1, TwoTests.no_family, _, _, _, _, fun _ => TwoTests.two_isTwo, ⟨TwoTests.rep⟩⟩

theorem tests_of_a_lattice_proved : tests_of_a_lattice := by
  classical
  intro L _ _ O p hO hp
  have fac : O.IsFactor ∨ O.IsPlane := hO.symm.imp (fun h => .inr (.inr (.inr h))) id
  have reg : O.Regular := fac.elim (fun h => h.regular.1) fun h => h.regular
  have ne : (⊥ : L) ≠ ⊤ := by
    intro k
    rcases hO with h | h
    · obtain ⟨a, -, -, -, ha, -⟩ := h.quad
      exact ha.1 (le_bot_iff.1 (le_top.trans k.symm.le))
    · obtain ⟨D, V, _, _, _, _, _, H, dim, -, e, -⟩ := h
      have : (⊥ : Submodule Dᵐᵒᵖ V) = ⊤ := by rw [← map_bot e, k, map_top]
      have := finrank_top Dᵐᵒᵖ V
      rw [← ‹(⊥ : Submodule Dᵐᵒᵖ V) = ⊤›, finrank_bot] at this
      omega
  refine ⟨ofLattice reg ne, ofLattice_algebraic reg ne, fun A => ofLattice_event reg ne, fun A => Iff.rfl, ofLattice_family reg ne hp, ⟨ofLattice_rep reg ne⟩⟩

theorem zero_and_one_proved : zero_and_one.{u} := by
  classical
  intro X S h δ D x A hA
  obtain ⟨C, hC⟩ := hA.exists_compl
  have one := D.val_compl hC x
  refine ⟨D.out_le.symm, ?_, fun pos => ?_⟩
  · rw [compl_cls h hC, D.out_le]; constructor <;> intro k <;> linarith
  · obtain ⟨z, hz, hc⟩ := D.cond x A hA pos
    refine ⟨z, ⟨hz, by rw [hc z hz, D.self, mul_one]⟩, fun y ⟨hy, e⟩ => ?_⟩
    have := hc y hy
    rw [e] at this
    exact (D.sharp z y).1 (mul_left_cancel₀ pos.ne' (by rw [← this, mul_one]))

theorem height_three_proved : height_three.{u} := fun irr at' cov ht => Ortho.isPlane_of_height ht at' cov irr

theorem infinite_tests_proved : infinite_tests.{u} := by
  intro K _ _ _ H _ _ _ _ R
  exact ⟨fun _ => Iff.rfl, RightMul.testSpace_algebraic, fun hv hw nv nw h => RightMul.weight_part hv hw nv nw h, RightMul.weight_family, fun inf _ hE => RightMul.tests_infinite inf hE⟩

theorem compact_outcomes_proved : compact_outcomes.{u} := by
  intro X _ _ tests δ nonneg weight self cont
  exact no_infinite_tests tests δ nonneg weight self cont

theorem two_lines_proved : two_lines.{u} := fun _ h hp _ _ _ _ _ T => h.column hp T

theorem line_space_proved : line_space.{u, v, w} := by
  intro L _ _ O p h hp l
  refine ⟨Ortho.exists_lineSpace (h.symm hp) l, fun S₁ S₂ => ?_⟩
  exact Ortho.exists_isometry S₁.nondeg S₂.nondeg S₁.span S₂.span fun x y => by rw [S₁.form, S₂.form]

theorem foot_maps_proved : foot_maps.{u, v, w} := by
  intro L _ _ O p h hp g m c a b T φ ψ hφ hψ E₁ E₂ _ _ _ _ B₁ β₁ B₂ β₂ S₁ S₂
  have e1 : φ = h.step T.hm T.np := funext fun x => Ortho.IsPlane.on_ext (hφ x)
  have e2 : ψ = h.step T.hg T.np' := funext fun x => Ortho.IsPlane.on_ext (hψ x)
  subst e1 e2
  obtain ⟨A, iso, hA⟩ := h.map_linear hp T S₁ S₂
  exact ⟨fun x nx => h.map_norm hp T S₁ S₂ nx, fun x y nx ny => h.map_pair hp T S₁ S₂ nx ny, fun x nx => h.map_twice hp T S₁ S₂ nx, A, iso, fun x nx => ⟨_, rfl, hA x nx⟩⟩

theorem foot_chains_proved : foot_chains.{u, v, w} := by
  intro L _ _ O p h hp l m f T u u' w w' hu hw uw E₁ E₂ _ _ _ _ B₁ β₁ B₂ β₂ S₁ S₂
  obtain ⟨hl, hm, f', P⟩ := T.paired h hp
  have e1 : u' = h.mate hl u := Ortho.IsPlane.on_ext hu
  have e2 : w' = h.mate hm w := Ortho.IsPlane.on_ext hw
  subst e1 e2
  obtain ⟨ne, e₀, A, val, mid⟩ := h.affine hp hl hm P uw S₁ S₂
  refine ⟨ne, e₀, A, fun x hx => ⟨_, rfl, val x hx⟩, fun x x' hx xu hx' => ?_⟩
  have e3 : x' = h.mate hl x := Ortho.IsPlane.on_ext hx'
  subst e3
  exact mid x hx xu

end Planes

/-! ### Grades -/

section Grades

open scoped RightActions Quaternion ENNReal

open ChainLaw

theorem grade_rules_proved : grade_rules.{u} := by
  intro L _ _ O g h hg
  have F := h.feet
  refine ⟨fun x P => hg.of_le F.mod, fun x y => ⟨?_, hg.zero_iff x y.1⟩, fun x P k => ?_⟩
  · rw [hg.zero_iff, hg.zero_iff]; exact O.perp_le
  · exact ⟨⟨_, F.atom x P k⟩, rfl, hg.foot F.mod k rfl⟩

theorem three_cases_proved : three_cases.{u} := by
  intro L _ _ O g h hg
  rcases h.trichotomy hg with k | ⟨α, k⟩ | k
  · exact .inl ⟨k.h, k.m, k.max⟩
  · obtain ⟨t, un, sy, st⟩ := h.caseA_full hg k
    refine .inr (.inl ⟨⟨α, ⟨k.pos, t⟩, fun β hβ => un β hβ.1 hβ.2⟩, fun β β0 tβ => ?_⟩)
    obtain rfl := un β β0 tβ
    exact ⟨k.h, k.m, sy, k.strict, h.main.1 ⟨_, t⟩, st⟩
  · exact .inr (.inr ⟨k.h, k.m⟩)

/-- a number whose power is one -/
theorem eq_one_of_rpow {t α : ℝ} (h : 0 ≤ t) (α0 : 0 < α) (e : t ^ α = 1) : t = 1 :=
  (Real.rpow_left_inj h zero_le_one α0.ne').1 (by rw [e, Real.one_rpow])

/-- case (A), as a transition probability -/
theorem caseA_iff {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} {g : Point L → L → ℝ} (h : O.IsPlane) (hg : O.IsGrade g) :
    (∃ α, O.CaseA g α) ↔ ∃ α : ℝ, 0 < α ∧ O.IsTransition fun x P => g x P ^ α := by
  constructor
  · rintro ⟨α, k⟩; exact ⟨α, k.pos, (h.caseA_full hg k).1⟩
  · rintro ⟨α, α0, T⟩
    have strict : ∀ x P, g x P = 1 → x.1 ≤ P := fun x P e => (T.one_iff x P).1 (by show g x P ^ α = 1; rw [e, Real.one_rpow])
    rcases h.trichotomy hg with k | k | k
    · exact absurd k (h.strict_not_max hg strict)
    · exact k
    · exfalso
      obtain ⟨a, b, c, ab, -, -⟩ := h.points.triple
      have ab : a.1 ≤ O.perp b.1 := ab
      have ne : Nonempty {x : Point L // x.1 ≤ a.1 ⊔ b.1} := ⟨⟨a, le_sup_left⟩⟩
      have low : (2 : ℝ) ^ (-1 / α) ≤ O.mPair g a b := le_ciInf fun x => by
        refine Ortho.half_le α0 (hg.nonneg _ _) (hg.nonneg _ _) ?_
        have e : g x.1 (a.1 ⊔ b.1) ^ α = g x.1 a.1 ^ α + g x.1 b.1 ^ α := T.sup h.feet x.1 ab
        rw [← e]; exact (T.one_iff x.1 _).2 x.2
      rw [k.m a b ab] at low
      exact absurd low (not_le.2 (by positivity))

theorem one_line_decides_proved : one_line_decides.{u} := by
  intro L _ _ O g h hg a l hl al
  obtain ⟨d1, d2, d3⟩ := h.decide hg hl al
  exact ⟨d1, (caseA_iff h hg).symm.trans d2, d3⟩

/-- there is a point on a line -/
theorem exists_flag {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (h : O.IsPlane) : ∃ (a : Point L) (l : L), IsLine l ∧ a.1 ≤ l :=
  by
  obtain ⟨p, -, -, -, hp, -⟩ := h.quad
  obtain ⟨l, hl, al⟩ := h.exists_line ⟨p, hp⟩
  exact ⟨⟨p, hp⟩, l, hl, al⟩

theorem strict_grades_proved : strict_grades.{u} := by
  intro L _ _ O g h hg strict
  refine ⟨h.strict_not_max hg strict, fun k => (caseA_iff h hg).1 ?_⟩
  rcases h.trichotomy hg with c | c | c
  · exact absurd c (h.strict_not_max hg strict)
  · exact c
  · exfalso
    rcases k with ⟨a, l, hl, al, k⟩ | ⟨a, b, ab, k⟩
    · rw [c.h a l hl al] at k; exact lt_irrefl _ k
    · rw [c.m a b ab] at k; exact lt_irrefl _ k

theorem one_half_proved : one_half.{u} := by
  intro L _ _ O g h hg
  have all : O.IsTransition g → ∀ a l, IsLine l → a.1 ≤ l → O.hRow g a l = 1 / 2 := fun t a l hl al => (h.transition_iff hg hl al).1 t
  obtain ⟨a, l, hl, al⟩ := exists_flag h
  exact ⟨⟨fun t => ⟨a, l, hl, al, all t a l hl al⟩, fun ⟨a, l, hl, al, e⟩ => (h.transition_iff hg hl al).2 e⟩,
    ⟨all, fun k => (h.transition_iff hg hl al).2 (k a l hl al)⟩⟩

theorem order_decides_proved : order_decides.{u} :=
  fun _ h hg _ _ hl al => (caseA_iff h hg).symm.trans (h.order_iff hg hl al)

theorem three_cases_high_proved : three_cases_high.{u} := by
  intro L _ O g H hg
  rcases H.trichotomy hg with k | ⟨α, k⟩ | k
  · exact .inl ⟨k.h, k.m, k.max⟩
  · refine .inr (.inl ⟨α, k.pos, k.h, k.m, k.sum, fun x P e => k.strict x P ?_⟩)
    exact eq_one_of_rpow (hg.nonneg x P) k.pos e
  · exact .inr (.inr ⟨k.h, k.m⟩)

theorem table_geometry_proved : table_geometry.{u} := by
  intro X g h
  refine ⟨h.geometry, h.self, fun x y z yz hx => OSpace.spanned h.exists_tri x y z yz hx, fun T => ⟨(OSpace.plane T).isPlane, fun x y => Iff.rfl, h.ext_grade T, fun hx hy => h.ext_pt T hx hy⟩⟩

theorem table_cases_proved : table_cases.{u} := by
  intro X g h
  rcases h.cases with k | ⟨α, k⟩ | k
  · exact .inl k
  · obtain ⟨a, b, c, T⟩ := h.exists_tri
    have α0 := (k T).pos
    have root : ∀ x y, g x y ^ α = 1 → g x y = 1 := fun x y e =>
      eq_one_of_rpow (h.nonneg x y) α0 e
    refine .inr (.inl ⟨α, α0, fun T => ⟨k T, ?_, ?_⟩, fun x y => by rw [h.symm k x y], fun x y e => h.strict k (root x y e), ?_⟩)
    · exact (OSpace.plane T).isPlane.main.1 ⟨_, ((OSpace.plane T).isPlane.caseA_full (h.ext_grade T) (k T)).1⟩
    · exact ((OSpace.plane T).isPlane.caseA_full (h.ext_grade T) (k T)).2.2.2
    · intro x a z xa hz xz e y hy
      exact h.single_sum k xa hz xz e hy
  · exact .inr (.inr k)

theorem not_classical_proved : not_classical :=
  ⟨CG.ShL, inferInstance, inferInstance, CG.Sh.lat, CG.shG, CG.Sh.isPlane, CG.sh_card, CG.sh_not_moufang, CG.shG_grade, CG.shG_symm, CG.shG_strict,
    fun _ γ0 => ⟨CG.sh_real γ0, CG.sh_complex γ0, CG.sh_quat γ0, CG.sh_oct γ0⟩, CG.sh_caseV.h, CG.sh_caseV.m⟩

theorem powers_of_grades_proved : powers_of_grades.{u} := by
  intro L _ _ O g hg γ γ0
  refine ⟨fun x P => Real.rpow_nonneg (hg.nonneg _ _) _, fun x P => Real.rpow_le_one (hg.nonneg _ _) (hg.le_one _ _) γ0.le, fun x P => ?_, fun x P Q QP nx y hy => ?_⟩
  · rw [Real.rpow_eq_zero (hg.nonneg _ _) γ0.ne', hg.zero_iff]
  · show g x Q ^ γ = g x P ^ γ * g y Q ^ γ
    rw [hg.chain x P Q QP nx y hy, Real.mul_rpow (hg.nonneg _ _) (hg.nonneg _ _)]

theorem chain_constant_proved : chain_constant.{u} := by
  intro L _ _ O g h hg l c hl cl
  have row : ∀ (a : Point L) (m : L), IsLine m → a.1 ≤ m → (O.chainF g l c ≠ ⊤ ↔ 0 < O.hRow g a m) := fun a m hm am => h.chain_ne_top_iff hg hm am hl cl
  -- the two comparisons vanish together
  have pair : ∀ a b : Point L, a.1 ≤ O.perp b.1 → (O.chainF g l c ≠ ⊤ ↔ 0 < O.mPair g a b) := fun a b ab => by
    obtain ⟨m, hm, am, eb⟩ : ∃ m, IsLine m ∧ a.1 ≤ m ∧ b.1 = m ⊓ O.perp a.1 := by
      refine ⟨a.1 ⊔ b.1, ⟨a, b, fun e => O.point_ne (x := b) (by rw [← e] at ab ⊢; exact ab), rfl⟩, le_sup_left, ?_⟩
      exact (h.modular a.1 b.1 (O.perp_le.1 ab)).symm
    have e := (h.returns_three hg hm am eb).2.1
    have m0 : 0 ≤ O.mPair g a b := Real.iInf_nonneg fun y => (hg.nonneg _ _).trans (le_max_left _ _)
    have h0 : 0 ≤ O.hRow g a m := Real.iInf_nonneg fun y => (hg.nonneg _ _).trans (le_max_left _ _)
    rw [row a m hm am, (pow_left_inj₀ h0 m0 two_ne_zero).1 e]
  obtain ⟨a, m, hm, am⟩ := exists_flag h
  obtain ⟨p, q, -, pq, -, -⟩ := h.points.triple
  exact ⟨⟨fun k => ⟨a, m, hm, am, (row a m hm am).1 k⟩, fun ⟨a, m, hm, am, k⟩ => (row a m hm am).2 k⟩,
    ⟨fun k a m hm am => (row a m hm am).1 k, fun k => (row a m hm am).2 (k a m hm am)⟩,
    ⟨fun k => ⟨p, q, pq, (pair p q pq).1 k⟩, fun ⟨a, b, ab, k⟩ => (pair a b ab).2 k⟩,
    ⟨fun k a b ab => (pair a b ab).1 k, fun k => (pair p q pq).2 (k p q pq)⟩⟩

theorem moufang_proved : moufang.{u} := fun _ h hg _ _ hl bl h1 h2 => h.moufang_of_chain hg hl bl h1 h2

theorem ptolemy_proved : ptolemy.{u} := fun pt int o => exists_hilbert pt int o

theorem line_as_space_proved : line_as_space.{u} := fun _ h hg _ _ hl bl o h1 h2 => h.chart_group hg hl bl o h1 h2

theorem partner_as_origin_proved : partner_as_origin.{u} :=
  fun _ h hg _ _ _ hl bl ha h1 h2 => h.chart_space hg hl bl ha h1 h2

theorem larger_return_proved : larger_return.{u} := fun _ h hg _ _ _ hl al hb => h.returns_three hg hl al hb

theorem rank_two_proved : rank_two.{u} := fun _ r n l z one top => Ortho.rankTwo_grade r n l z one top

theorem products_proved : products.{u, v} := fun _ _ h₁ h₂ _ _ g₁ g₂ => Ortho.prod_grade h₁ h₂ g₁ g₂

/-- a transition possibility on a plane is a grade in case (M) -/
theorem possibility_max {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} {g : Point L → L → ℝ} (h : O.IsPlane) (p : O.IsPossibility g) : O.IsGrade g ∧ O.CaseM g :=
  by
  have hg : O.IsGrade g := ⟨p.nonneg, p.le_one, p.zero_iff, p.chain⟩
  refine ⟨hg, ?_⟩
  obtain ⟨a, l, hl, al⟩ := exists_flag h
  rw [(h.decide hg hl al).1]
  obtain ⟨c, rfl⟩ := h.line_pole hl
  have ne : Nonempty {y : Point L // y.1 ≤ O.perp c.1} := ⟨⟨a, al⟩⟩
  have e : ∀ y : {y : Point L // y.1 ≤ O.perp c.1}, max (g a y.1.1) (g a (O.perp c.1 ⊓ O.perp y.1.1)) = 1 := fun y => by
    have : g a (O.perp y.1.1) = g a (O.perp c.1 ⊓ O.perp y.1.1) := by
      rw [h.partner_eq y.2]; exact h.dist_eq hg al y.2
    rw [← this]; exact p.max a y.1.1
  show ⨅ y : {y : Point L // y.1 ≤ O.perp c.1}, max (g a y.1.1) (g a (O.perp c.1 ⊓ O.perp y.1.1)) = 1
  rw [iInf_congr e, ciInf_const]

open Herm in
theorem maximum_occurs_proved : maximum_occurs.{u} := by
  refine ⟨fun h => ⟨h.supp_max.1, h.supp_max.2, fun x P => ⟨fun k => if_pos k, fun k => if_neg k⟩⟩, fun _ h p => possibility_max h p, ?_⟩
  obtain ⟨c, G⟩ := (Nt_gauge_iff (t := 1) one_pos).2 (by norm_num)
  obtain ⟨p, rp, hp⟩ := G.possibility
  obtain ⟨hg, k⟩ := possibility_max Vanishing.vanishing.1 hp
  exact ⟨p, Vanishing.vanishing.1, hg, k, _, _, (Nt_values one_pos G rp).1⟩

open Vanishing Herm in
theorem vanishing_occurs_proved : vanishing_occurs := by
  obtain ⟨v1, v2, v3, v4, -, -, v7, v8⟩ := vanishing
  refine ⟨v1, v2, fun x P => ?_, v3, v4, fun k hk => ⟨y_le k, (partner k).symm, g_y hk, g_y' hk⟩, v7, v8⟩
  show ((lawQ x P : ℚ) : ℝ) = _
  unfold lawQ hThree abs3; push_cast; rfl

end Grades

/-! ### A test for every pure state -/

section States

open scoped RightActions Quaternion InnerProductSpace

open ChainLaw ChainLaw.StateSpace

theorem purity_proved : purity.{w} := fun _ hS _ hx _ hy ne => Tests.purity hS hx hy ne

theorem jordan_algebra_proved : jordan_algebra.{w} := fun _ hS => Tests.exists_algebra hS

theorem postulate_from_tests_proved : postulate_from_tests.{w} := by
  intro W _ _ _ M T hS
  obtain ⟨V, _, _, _, J, φ, A, -, -, link⟩ := Tests.exists_postulate hS
  exact ⟨J.Idem, inferInstance, inferInstance, _, A, fun x hx => (link x hx).imp fun p h => h.2⟩

theorem algebras_proved : algebras.{w} := fun _ hS hw h3 => Tests.algebras hS hw h3

theorem algebras_occur_proved : algebras_occur :=
  ⟨fun _ hn => ⟨matrices_have_tests ℝ hn, matrices_have_tests ℂ hn, matrices_have_tests ℍ hn⟩, octonions_have_tests⟩

theorem symmetric_or_pure_proved : symmetric_or_pure.{w} := fun T =>
  ⟨fun h => Tests.symmetric_iff_pure h, fun hS hw h3 => Tests.noTwo_of_three hS hw h3⟩

theorem filters_compose_proved : filters_compose.{u, w} := by
  intro W _ _ M L _ _ O A a φ hop he F1
  refine ⟨fun b hb => A.compose hb hop he F1, fun P1 => ⟨fun x h => ?_, A.second hop he F1 P1, A.ideal hop he F1 P1⟩⟩
  obtain ⟨r, -, β, hβ, e⟩ := P1 _ (A.st_pure x)
  obtain ⟨y, hy, rfl, rfl, -, -⟩ := A.foot_of_pure h hop he F1 hβ e
  exact ⟨y, hy, e⟩

theorem only_itself_proved : only_itself.{w} := fun T _ hx _ hy h => T.only hx hy h

theorem complementary_filters_proved : complementary_filters.{w} := tests_iff_filters

theorem postulate_has_tests_proved : postulate_has_tests.{u, w} := fun A => ⟨A.tests, A.tests_link, A.tests_pure_left⟩

theorem two_states_proved : two_states.{w} := fun _ hS h2 h3 => Tests.ball hS h2 h3

theorem jordan_has_tests_proved : jordan_has_tests.{v} := by
  intro V _ _ _ J
  refine ⟨J.spectral.W, inferInstance, inferInstance, J.spectral.states, J.spectral.vec, J.tests, J.tests_symmetric,
    fun w => EuclideanJordan.Idem.pos_iff J, fun w => J.spectral.e_apply w, J.tests_pure, fun x hx w => J.tests_formulas hx w⟩

theorem every_body_proved : every_body.{v} := fun B => ⟨B.Space, _, _, B.states, B.vec, fun _ => Iff.rfl, fun _ => rfl⟩

theorem cones_proved : cones.{v} := by
  intro V _ _ _ C one h1 h2 h3 h4 h5 h6
  have D : ConeFrames.Data C one := ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨D.stateCone.jordan, rfl, D.stateCone.mem_iff_square⟩

theorem symmetry_needed_proved : symmetry_needed :=
  ⟨Pillow.body.Space, _, _, Pillow.body.states, by
    show Module.finrank ℝ ((Fin 3 → ℝ) × ℝ) = 4
    simp [Module.finrank_prod], Pillow.exists_tests, Pillow.not_pure⟩

end States

end Geometry

/-! ### The axioms on which the proofs rest -/

#print axioms Geometry.spaces_proved
#print axioms Geometry.spaces_unique_proved
#print axioms Geometry.born_weight_proved
#print axioms Geometry.born_weight_conjugation_proved
#print axioms Geometry.born_weight_same_proved
#print axioms Geometry.into_the_standard_space_proved
#print axioms Geometry.symmetric_proved
#print axioms Geometry.sums_proved
#print axioms Geometry.dimension_two_proved
#print axioms Geometry.sums_and_chain_law_proved
#print axioms Geometry.no_numbers_proved
#print axioms Geometry.two_embeddings_proved
#print axioms Geometry.standard_spaces_proved
#print axioms Geometry.lattices_proved
#print axioms Geometry.automorphisms_proved
#print axioms Geometry.infinite_dimension_proved
#print axioms Geometry.orthomodular_spaces_proved
#print axioms Geometry.no_rational_space_proved
#print axioms Geometry.average_proved
#print axioms Geometry.average_states_proved
#print axioms Geometry.average_no_filter_proved
#print axioms Geometry.bohnenblust_proved
#print axioms Geometry.law_of_the_whole_proved
#print axioms Geometry.spaces_with_a_law_proved
#print axioms Geometry.chain_law_gives_proved
#print axioms Geometry.gauge_gives_possibility_proved
#print axioms Geometry.possibility_has_gauge_proved
#print axioms Geometry.scale_of_a_gauge_proved
#print axioms Geometry.trivial_scale_proved
#print axioms Geometry.scale_preserved_proved
#print axioms Geometry.rational_scales_proved
#print axioms Geometry.two_types_proved
#print axioms Geometry.three_rational_forms_proved
#print axioms Geometry.dense_or_power_proved
#print axioms Geometry.gauges_of_a_scale_proved
#print axioms Geometry.types_differ_proved
#print axioms Geometry.rational_dimension_five_proved
#print axioms Geometry.rational_primes_proved
#print axioms Geometry.size_gives_map_proved
#print axioms Geometry.map_has_size_proved
#print axioms Geometry.at_most_one_proved
#print axioms Geometry.non_archimedean_proved
#print axioms Geometry.another_law_proved
#print axioms Geometry.another_law_kinds_proved
#print axioms Geometry.symmetric_part_proved
#print axioms Geometry.symmetric_or_two_types_proved
#print axioms Geometry.type_reversed_proved
#print axioms Geometry.symmetric_possibilities_proved
#print axioms Geometry.product_formula_proved
#print axioms Geometry.orders_of_magnitude_proved
#print axioms Geometry.states_add_proved
#print axioms Geometry.filters_of_points_proved
#print axioms Geometry.chain_law_of_filters_proved
#print axioms Geometry.functionals_on_a_face_proved
#print axioms Geometry.functionals_on_a_face_weaker_proved
#print axioms Geometry.postulate_proved
#print axioms Geometry.postulate_spaces_proved
#print axioms Geometry.postulate_height_proved
#print axioms Geometry.standard_models_proved
#print axioms Geometry.postulate_infinite_H_proved
#print axioms Geometry.postulate_infinite_proved
#print axioms Geometry.effects_are_determined_proved
#print axioms Geometry.maximum_on_a_face_proved
#print axioms Geometry.faces_of_pure_states_proved
#print axioms Geometry.fewer_effects_proved
#print axioms Geometry.fewer_effects_free_proved
#print axioms Geometry.balls_proved
#print axioms Geometry.balls_as_models_proved
#print axioms Geometry.balls_of_lp_proved
#print axioms Geometry.smooth_norm_proved
#print axioms Geometry.H_can_fail_proved
#print axioms Geometry.jordan_filters_proved
#print axioms Geometry.jordan_lattice_proved
#print axioms Geometry.jordan_model_proved
#print axioms Geometry.matrices_jordan_proved
#print axioms Geometry.plane_sums_proved
#print axioms Geometry.planes_proved
#print axioms Geometry.subplanes_proved
#print axioms Geometry.idempotent_planes_proved
#print axioms Geometry.octonion_plane_proved
#print axioms Geometry.octonion_weight_proved
#print axioms Geometry.octonion_weight_only_proved
#print axioms Geometry.octonions_over_a_field_proved
#print axioms Geometry.coordinates_proved
#print axioms Geometry.translation_lines_proved
#print axioms Geometry.positive_kernel_proved
#print axioms Geometry.standard_models_planes_proved
#print axioms Geometry.postulate_planes_proved
#print axioms Geometry.octonion_model_proved
#print axioms Geometry.octonions_jordan_proved
#print axioms Geometry.standard_models_only_proved
#print axioms Geometry.octonions_apart_proved
#print axioms Geometry.test_spaces_proved
#print axioms Geometry.test_space_family_proved
#print axioms Geometry.test_space_converse_proved
#print axioms Geometry.finite_test_spaces_proved
#print axioms Geometry.condition_a_needed_proved
#print axioms Geometry.tests_of_a_lattice_proved
#print axioms Geometry.zero_and_one_proved
#print axioms Geometry.height_three_proved
#print axioms Geometry.infinite_tests_proved
#print axioms Geometry.compact_outcomes_proved
#print axioms Geometry.two_lines_proved
#print axioms Geometry.line_space_proved
#print axioms Geometry.foot_maps_proved
#print axioms Geometry.foot_chains_proved
#print axioms Geometry.grade_rules_proved
#print axioms Geometry.three_cases_proved
#print axioms Geometry.one_line_decides_proved
#print axioms Geometry.strict_grades_proved
#print axioms Geometry.one_half_proved
#print axioms Geometry.order_decides_proved
#print axioms Geometry.three_cases_high_proved
#print axioms Geometry.table_geometry_proved
#print axioms Geometry.table_cases_proved
#print axioms Geometry.not_classical_proved
#print axioms Geometry.powers_of_grades_proved
#print axioms Geometry.chain_constant_proved
#print axioms Geometry.moufang_proved
#print axioms Geometry.ptolemy_proved
#print axioms Geometry.line_as_space_proved
#print axioms Geometry.partner_as_origin_proved
#print axioms Geometry.larger_return_proved
#print axioms Geometry.rank_two_proved
#print axioms Geometry.products_proved
#print axioms Geometry.maximum_occurs_proved
#print axioms Geometry.vanishing_occurs_proved
#print axioms Geometry.purity_proved
#print axioms Geometry.jordan_algebra_proved
#print axioms Geometry.postulate_from_tests_proved
#print axioms Geometry.algebras_proved
#print axioms Geometry.algebras_occur_proved
#print axioms Geometry.symmetric_or_pure_proved
#print axioms Geometry.filters_compose_proved
#print axioms Geometry.only_itself_proved
#print axioms Geometry.complementary_filters_proved
#print axioms Geometry.postulate_has_tests_proved
#print axioms Geometry.two_states_proved
#print axioms Geometry.jordan_has_tests_proved
#print axioms Geometry.every_body_proved
#print axioms Geometry.symmetry_needed_proved
#print axioms Geometry.cones_proved
