import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import Rankings.Proofs.ImpliedRays
import Rankings.Results
import Shared.Space.UnitVectors

/-!
# Spaces that satisfy the conditions

The rays of a Hermitian space of dimension at least four, over any division ring, satisfy (X1)–(X3).  For a
division ring `F` that is embedded densely in `K = ℝ`, `ℂ` or `ℍ`, with the conjugation of `K` as involution,
the rays of `Fⁿ` are a set of states in the space `Kⁿ` as in `Rankings.hilbert_space`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw

open Excl Herm

namespace Herm

section any

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] (H : Herm D V)

/-- any two rays are joined by a sequence -/
theorem joined (x y : Point (Submodule Dᵐᵒᵖ V)) : Nonempty (H.excl.Seq x y) := by
  obtain ⟨u, hu, rfl⟩ := exists_line x
  obtain ⟨v, hv, rfl⟩ := exists_line y
  by_cases h : H.form v u = 0
  · have h1 : H.form (u + v) u ≠ 0 := by rw [H.add_left, h, add_zero]; exact H.q_ne hu
    have h2 : H.form v (u + v) ≠ 0 := by rw [H.add_right, h, zero_add]; exact H.q_ne hv
    exact ⟨(stp h1).app (stp h2)⟩
  · exact ⟨stp h⟩

/-- **(X1)–(X3) hold on a Hermitian space with four orthogonal vectors.** -/
theorem rich {a b c d : V} (a0 : a ≠ 0) (b0 : b ≠ 0) (c0 : c ≠ 0) (d0 : d ≠ 0) (ab : H.form a b = 0) (ac : H.form a c = 0)
    (ad : H.form a d = 0) (bc : H.form b c = 0) (bd : H.form b d = 0) (cd : H.form c d = 0) : H.excl.Rich where
  conn := H.joined
  leaves {x z} ne := by
    obtain ⟨u, hu, rfl⟩ := exists_line x
    obtain ⟨v, hv, rfl⟩ := exists_line z
    exact ⟨_, H.leaves_rest hv hu (H.rest_ne hv hu ne.symm)⟩
  four := ⟨line D a a0, line D b b0, line D c c0, line D d d0, (H.perp_line _ _).2 ab, (H.perp_line _ _).2 ac,
    (H.perp_line _ _).2 ad, (H.perp_line _ _).2 bc, (H.perp_line _ _).2 bd, (H.perp_line _ _).2 cd⟩

/-- a vector on a ray -/
def rep (x : Point (Submodule Dᵐᵒᵖ V)) : V := ((Submodule.ne_bot_iff x.1).1 x.2.1).choose

theorem point_eq_line {x : Point (Submodule Dᵐᵒᵖ V)} {w : V} (h : w ∈ x.1) (h0 : w ≠ 0) : x = line D w h0 := by
  obtain ⟨v, hv, rfl⟩ := exists_line x
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  have e : w = v <• a.unop := by rw [MulOpposite.op_unop]; exact ha.symm
  have a0 : a.unop ≠ 0 := fun k => h0 (by rw [e, k, smul_zero'])
  subst e
  exact (line_smul (D := D) hv a0).symm

theorem rep_spec (x : Point (Submodule Dᵐᵒᵖ V)) : ∃ h : rep x ≠ 0, x = line D (rep x) h := by
  have h := ((Submodule.ne_bot_iff x.1).1 x.2.1).choose_spec
  exact ⟨h.2, point_eq_line h.1 h.2⟩

/-- every vector is a multiple of the one that is chosen on its ray -/
theorem rep_line {v : V} (hv : v ≠ 0) : ∃ a : D, a ≠ 0 ∧ v = rep (line D v hv) <• a := by
  obtain ⟨h, e⟩ := rep_spec (line D v hv)
  exact line_eq hv h e

theorem perp_rep (x y : Point (Submodule Dᵐᵒᵖ V)) : H.excl.perp x y ↔ H.form (rep x) (rep y) = 0 := by
  obtain ⟨hx, ex⟩ := rep_spec x
  obtain ⟨hy, ey⟩ := rep_spec y
  nth_rw 1 [ex, ey]
  exact H.perp_line hx hy

end any

/-! ### The standard space over a dense division ring -/

variable {F K : Type*} [DivisionRing F] [StarRing F] [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  (σ : F →+* K) (hs : ∀ a, σ (star a) = star (σ a)) (ι : Type*) [Fintype ι]

omit [Fintype ι] in
variable {ι} in
/-- a vector read in `K` -/
def mapv (v : ι → F) : ι → K := fun i => σ (v i)

/-- **The space `Fⁿ` with the form `∑ uᵢ* wᵢ`** -/
def stdF : Herm F (ι → F) where
  form u w := ∑ i, star (u i) * w i
  add_right u v w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
  smul_right u v a := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  symm u v := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [star_mul, star_star]
  aniso v h := by
    have h1 : (std K ι).form (mapv σ v) (mapv σ v) = 0 := by
      show ∑ i, star (σ (v i)) * σ (v i) = 0
      have := congrArg σ h
      rw [map_sum, map_zero] at this
      rw [← this]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hs]
    have h2 := (std K ι).aniso _ h1
    funext i
    exact σ.injective ((congrFun h2 i).trans (map_zero σ).symm)

variable {ι}

theorem std_map (u w : ι → F) : (std K ι).form (mapv σ u) (mapv σ w) = σ ((stdF σ hs ι).form u w) := by
  show ∑ i, star (σ (u i)) * σ (w i) = σ (∑ i, star (u i) * w i)
  rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hs]

omit [StarRing F] [Fintype ι] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] in
theorem mapv_smul (v : ι → F) (a : F) : mapv σ (v <• a) = mapv σ v <• σ a := by
  funext i; exact map_mul σ _ _

omit [StarRing F] [Fintype ι] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] in
theorem mapv_inj {u w : ι → F} (h : mapv σ u = mapv σ w) : u = w := by
  funext i; exact σ.injective (congrFun h i)

theorem std_inner : (std K ι).Inner := by
  intro v v0
  refine ⟨∑ i, ‖v i‖ ^ 2, ?_, Scalars.sum_eq v⟩
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg _) fun k => v0 ?_
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖v i‖).1 k.symm i (Finset.mem_univ i)
  exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this)

theorem std_len (v : ι → K) : (std K ι).len v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  apply rk_inj (K := K)
  rw [← q_eq std_inner]; exact Scalars.sum_eq v

theorem norm_le_len (v : ι → K) (i : ι) : ‖v i‖ ≤ (std K ι).len v := by
  refine le_of_sq_le_sq ?_ (len_nonneg _)
  rw [std_len]
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

/-- a vector with small components is short -/
theorem len_lt_of {v : ι → K} {ε : ℝ} (hε : 0 < ε) (h : ∀ i, ‖v i‖ < ε / (Fintype.card ι + 1)) : (std K ι).len v < ε := by
  have c0 : (0 : ℝ) < Fintype.card ι + 1 := by positivity
  refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
  rw [std_len]
  have h1 : ∀ i ∈ Finset.univ, ‖v i‖ ^ 2 ≤ (ε / (Fintype.card ι + 1)) ^ 2 := fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i).le 2
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans_lt ?_
  rw [nsmul_eq_mul, Finset.card_univ, div_pow, mul_div_assoc', div_lt_iff₀ (by positivity)]
  have h2 : (0 : ℝ) ≤ Fintype.card ι := by positivity
  have h3 : (Fintype.card ι : ℝ) < (Fintype.card ι + 1) ^ 2 := by nlinarith
  rw [mul_comm]; exact mul_lt_mul_of_pos_left h3 (by positivity)

theorem std_complete [CompleteSpace K] : (std K ι).Complete := by
  intro s hs
  have cs : ∀ i, CauchySeq fun n => s n i := by
    intro i
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact (norm_le_len (s m - s n) i).trans_lt (hN m n hm hn)
  choose v hv using fun i => cauchySeq_tendsto_of_complete (cs i)
  refine ⟨v, fun ε hε => ?_⟩
  have h1 : ∀ i, ∃ N, ∀ n ≥ N, ‖s n i - v i‖ < ε / (Fintype.card ι + 1) := fun i => by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hv i) (ε / (Fintype.card ι + 1)) (by positivity)
    exact ⟨N, fun n hn => by rw [← dist_eq_norm]; exact hN n hn⟩
  choose N hN using h1
  refine ⟨Finset.univ.sup N, fun n hn => len_lt_of hε fun i => hN i n ((Finset.le_sup (Finset.mem_univ i)).trans hn)⟩

variable (ι) in
/-- the vectors with components in the image of `F` -/
def imF : AddSubgroup (ι → K) where
  carrier := Set.range (mapv σ)
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨w, rfl⟩
    exact ⟨u + w, by funext i; exact map_add σ _ _⟩
  zero_mem' := ⟨0, by funext i; exact map_zero σ⟩
  neg_mem' := by
    rintro _ ⟨u, rfl⟩
    exact ⟨-u, by funext i; exact map_neg σ _⟩

/-- **The rays of `Fⁿ` are states in `Kⁿ` as in `Rankings.hilbert_space`.** -/
theorem stdF_isSpace [CompleteSpace K] (dense : DenseRange σ) :
    (stdF σ hs ι).excl.IsSpace (std K ι) σ.fieldRange (imF σ ι) (fun x => mapv σ (rep x)) where
  inner := std_inner
  complete := std_complete
  star_mem := by
    rintro _ ⟨c, rfl⟩
    exact ⟨star c, hs c⟩
  dense_C z ε hε := by
    obtain ⟨c, hc⟩ := (Metric.denseRange_iff.1 dense) z ε hε
    exact ⟨σ c, ⟨c, rfl⟩, by rw [← dist_eq_norm]; exact hc⟩
  smul_mem := by
    rintro _ ⟨u, rfl⟩ _ ⟨c, rfl⟩
    exact ⟨u <• c, mapv_smul σ u c⟩
  form_mem := by
    rintro _ ⟨u, rfl⟩ _ ⟨w, rfl⟩
    exact ⟨_, (std_map σ hs u w).symm⟩
  dense v ε hε := by
    choose c hc using fun i => (Metric.denseRange_iff.1 dense) (v i) (ε / (Fintype.card ι + 1)) (by positivity)
    exact ⟨mapv σ c, ⟨c, rfl⟩, len_lt_of hε fun i => by have := hc i; rw [dist_eq_norm] at this; exact this⟩
  mem x := ⟨⟨_, rfl⟩, fun k => (rep_spec x).1 (mapv_inj σ (k.trans (by funext i; exact (map_zero σ).symm)))⟩
  ray := by
    rintro _ ⟨u, rfl⟩ u0
    have h0 : u ≠ 0 := fun k => u0 (by rw [k]; funext i; exact map_zero σ)
    obtain ⟨a, -, e⟩ := rep_line (D := F) h0
    exact ⟨line F u h0, σ a, ⟨a, rfl⟩, by rw [← mapv_smul, ← e]⟩
  inj x y c e := by
    -- the factor is in the image
    obtain ⟨hx, ex⟩ := rep_spec x
    obtain ⟨hy, ey⟩ := rep_spec y
    obtain ⟨i, hi⟩ : ∃ i, rep y i ≠ 0 := by
      by_contra k; push Not at k; exact hy (funext k)
    have e1 : σ (rep x i) = σ (rep y i) * c := congrFun e i
    have hi' : σ (rep y i) ≠ 0 := fun k => hi (σ.injective (k.trans (map_zero σ).symm))
    have ec : c = σ ((rep y i)⁻¹ * rep x i) := by rw [map_mul, map_inv₀, e1, inv_mul_cancel_left₀ hi']
    rw [ec, ← mapv_smul] at e
    have e2 := mapv_inj σ e
    have a0 : (rep y i)⁻¹ * rep x i ≠ 0 := fun k => hx (by rw [e2, k, smul_zero'])
    rw [ex, ey]
    have := line_smul (D := F) hy a0
    rw [← this]; congr 1
  perp x y := by
    rw [perp_rep, std_map σ hs]
    exact ⟨fun h => by rw [h, map_zero], fun h => σ.injective (h.trans (map_zero σ).symm)⟩

/-- the weight of a step in `Fⁿ` -/
theorem stdF_bw {u w : ι → F} (hu : u ≠ 0) (hw : w ≠ 0) :
    bw (std K ι) (fun x => mapv σ (rep x)) (line F u hu) (line F w hw) = (std K ι).wt (mapv σ u) (mapv σ w) := by
  obtain ⟨a, a0, e1⟩ := rep_line (D := F) hu
  obtain ⟨b, b0, e2⟩ := rep_line (D := F) hw
  have a0' : σ a ≠ 0 := fun k => a0 (σ.injective (k.trans (map_zero σ).symm))
  have b0' : σ b ≠ 0 := fun k => b0 (σ.injective (k.trans (map_zero σ).symm))
  have := wt_smul (H := std K ι) (u := mapv σ (rep (line F u hu))) (v := mapv σ (rep (line F w hw))) a0' b0'
  rw [← mapv_smul, ← mapv_smul, ← e1, ← e2] at this
  exact this.symm

/-- (X1)–(X3) hold in dimension at least four -/
theorem stdF_rich (n : ℕ) : (stdF σ hs (Fin (n + 4))).excl.Rich := by
  classical
  let e : Fin (n + 4) → Fin (n + 4) → F := fun i => Pi.single i 1
  have ne : ∀ i, e i ≠ 0 := fun i k => by
    have h1 := congrFun k i
    have h2 : e i i = 1 := Pi.single_eq_same (M := fun _ => F) i 1
    rw [h2] at h1; exact one_ne_zero h1
  have o : ∀ i j, i ≠ j → (stdF σ hs (Fin (n + 4))).form (e i) (e j) = 0 := by
    intro i j ij
    show ∑ k, star ((Pi.single i 1 : Fin (n + 4) → F) k) * (Pi.single j 1 : Fin (n + 4) → F) k = 0
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h : k = i
    · subst h; rw [Pi.single_eq_of_ne ij, mul_zero]
    · rw [Pi.single_eq_of_ne h, star_zero, zero_mul]
  have k : ∀ i j (hi : i < n + 4) (hj : j < n + 4), i ≠ j → (stdF σ hs (Fin (n + 4))).form (e ⟨i, hi⟩) (e ⟨j, hj⟩) = 0 :=
    fun i j hi hj ij => o _ _ fun h => ij (congrArg Fin.val h)
  exact (stdF σ hs _).rich (ne ⟨0, by omega⟩) (ne ⟨1, by omega⟩) (ne ⟨2, by omega⟩) (ne ⟨3, by omega⟩) (k 0 1 _ _ (by decide))
    (k 0 2 _ _ (by decide)) (k 0 3 _ _ (by decide)) (k 1 2 _ _ (by decide)) (k 1 3 _ _ (by decide)) (k 2 3 _ _ (by decide))

end Herm

/-- the basis vector with number `0` -/
theorem e1_ne {F : Type*} [Field F] : (![1, 0, 0, 0] : Fin 4 → F) ≠ 0 := fun k => one_ne_zero (congrFun k 0)

/-- `⟨e₁⟩` -/
def e1 (F : Type*) [Field F] : Point (Submodule Fᵐᵒᵖ (Fin 4 → F)) := line F ![1, 0, 0, 0] e1_ne

end ChainLaw
