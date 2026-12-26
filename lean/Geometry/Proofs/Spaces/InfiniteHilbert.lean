import Geometry.Proofs.Spaces.GrossKeller
import Shared.Space.AmemiyaAraki

/-!
# The space is a Hilbert space

If the homomorphism `φ` of the scalars of an orthomodular space `V` is an isomorphism onto `K = ℝ, ℂ, ℍ`, then
`V` is a right `K`-space with an inner product, and by the theorem of Piron, Amemiya and Araki it is
complete.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions InnerProductSpace

open Filter Topology UniformSpace

universe u v

namespace ChainLaw

namespace Herm

variable {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V]
  {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]

/-- the data that make `V` an inner product space over `K` -/
structure HilData (H : Herm D V) (K : Type) [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] where
  φ : D →+* K
  bij : Function.Bijective φ
  pos : H.Positive φ
  e : V
  he : e ≠ 0

variable {H : Herm D V} (S : HilData H K)

/-- the space, with the multiplication by the numbers of `K` -/
def Hil (_ : HilData H K) : Type v := V

namespace HilData

instance : AddCommGroup (Hil S) := inferInstanceAs (AddCommGroup V)

/-- a vector, in the new space -/
def inj (v : V) : Hil S := v
/-- a vector of the new space -/
def out (v : Hil S) : V := v

/-- the scalar of a number of `K` -/
def ψ (k : K) : D := (S.bij.2 k).choose

theorem φψ (k : K) : S.φ (S.ψ k) = k := (S.bij.2 k).choose_spec

theorem ψ_eq {k : K} {a : D} (h : S.φ a = k) : S.ψ k = a := S.bij.1 (by rw [S.φψ, h])

theorem ψ_add (k l : K) : S.ψ (k + l) = S.ψ k + S.ψ l := S.ψ_eq (by rw [map_add, S.φψ, S.φψ])
theorem ψ_mul (k l : K) : S.ψ (k * l) = S.ψ k * S.ψ l := S.ψ_eq (by rw [map_mul, S.φψ, S.φψ])
theorem ψ_one : S.ψ 1 = 1 := S.ψ_eq (map_one _)
theorem ψ_zero : S.ψ 0 = 0 := S.ψ_eq (map_zero _)

instance : Module ℝ (Hil S) where
  smul r v := S.inj (S.out v <• S.ψ (algebraMap ℝ K r))
  one_smul v := by show S.out v <• S.ψ (algebraMap ℝ K 1) = _; rw [map_one, S.ψ_one, smul_one']; rfl
  mul_smul r s v := by
    show S.out v <• S.ψ (algebraMap ℝ K (r * s)) = (S.out v <• S.ψ (algebraMap ℝ K s)) <• S.ψ (algebraMap ℝ K r)
    rw [← smul_mul, ← S.ψ_mul, ← map_mul, mul_comm]
  smul_zero r := smul_zero (A := V) _
  smul_add r u v := smul_add (A := V) _ _ _
  add_smul r s v := by
    show S.out v <• S.ψ (algebraMap ℝ K (r + s)) = S.out v <• S.ψ (algebraMap ℝ K r) + S.out v <• S.ψ (algebraMap ℝ K s)
    rw [map_add, S.ψ_add, MulOpposite.op_add, add_smul]
  zero_smul v := by show S.out v <• S.ψ (algebraMap ℝ K 0) = _; rw [map_zero, S.ψ_zero, smul_zero']; rfl

theorem smul_def (r : ℝ) (v : Hil S) : r • v = S.inj (S.out v <• S.ψ (algebraMap ℝ K r)) := rfl

/-- the form with values in `K` -/
def ip (u v : Hil S) : K := hh H S.φ S.e (S.out u) (S.out v)

theorem ip_self (v : Hil S) : S.ip v v = algebraMap ℝ K (nn H S.φ S.e (S.out v)) := nn_eq S.pos S.he _

/-- the real inner product -/
@[instance_reducible]
def core : InnerProductSpace.Core ℝ (Hil S) where
  inner u v := Scalars.re (S.ip u v)
  conj_inner_symm u v := by
    show Scalars.re (hh H S.φ S.e (S.out v) (S.out u)) = Scalars.re (hh H S.φ S.e (S.out u) (S.out v))
    rw [hh_symm S.pos S.he, Scalars.re_star]
  re_inner_nonneg v := by
    show 0 ≤ Scalars.re (S.ip v v)
    rw [ip_self, Scalars.re_real]; exact nn_nonneg S.pos S.he _
  add_left u v w := by
    show Scalars.re (hh H S.φ S.e (S.out u + S.out v) (S.out w)) = _
    rw [hh_add_left, Scalars.re_add]; rfl
  smul_left u v r := by
    rw [conj_trivial]
    show Scalars.re (hh H S.φ S.e (S.out u <• S.ψ (algebraMap ℝ K r)) (S.out v)) = r * Scalars.re (S.ip u v)
    rw [hh_smul_left S.pos S.he, S.φψ, Scalars.star_real, ← Algebra.smul_def, Scalars.re_smul]; rfl
  definite v h := by
    have h : Scalars.re (S.ip v v) = 0 := h
    rw [ip_self, Scalars.re_real] at h
    by_contra k
    exact (nn_pos S.pos S.he (v := S.out v) k).ne' h

instance : NormedAddCommGroup (Hil S) := @InnerProductSpace.Core.toNormedAddCommGroup ℝ (Hil S) _ _ _ S.core
instance : InnerProductSpace ℝ (Hil S) := InnerProductSpace.ofCore S.core.toCore

theorem inner_def (u v : Hil S) : ⟪u, v⟫_ℝ = Scalars.re (S.ip u v) := rfl

theorem norm_sq (v : Hil S) : ‖v‖ ^ 2 = nn H S.φ S.e (S.out v) := by
  rw [← real_inner_self_eq_norm_sq, inner_def, ip_self, Scalars.re_real]

theorem ip_smul_right (u v : Hil S) (k : K) : S.ip u (S.inj (S.out v <• S.ψ k)) = S.ip u v * k := by
  show hh H S.φ S.e _ (S.out v <• S.ψ k) = _; rw [hh_smul_right, S.φψ]; rfl

theorem ip_smul_left (u v : Hil S) (k : K) : S.ip (S.inj (S.out u <• S.ψ k)) v = star k * S.ip u v := by
  show hh H S.φ S.e (S.out u <• S.ψ k) _ = _; rw [hh_smul_left S.pos S.he, S.φψ]; rfl

/-- **the multiplication by the numbers of `K` from the right** -/
def rm : RightMul K (Hil S) where
  rt :=
    { toFun := fun k =>
        { toFun := fun v => S.inj (S.out v <• S.ψ k)
          map_add' := fun u v => smul_add (A := V) _ _ _
          map_smul' := fun r v => by
            show (S.out v <• S.ψ (algebraMap ℝ K r)) <• S.ψ k = (S.out v <• S.ψ k) <• S.ψ (algebraMap ℝ K r)
            rw [← smul_mul, ← smul_mul, ← S.ψ_mul, ← S.ψ_mul, Algebra.commutes] }
      map_add' := fun k l => LinearMap.ext fun v => by
        show S.out v <• S.ψ (k + l) = S.out v <• S.ψ k + S.out v <• S.ψ l
        rw [S.ψ_add, MulOpposite.op_add, add_smul]
      map_smul' := fun r k => LinearMap.ext fun v => by
        show S.out v <• S.ψ (r • k) = (S.out v <• S.ψ k) <• S.ψ (algebraMap ℝ K r)
        rw [← smul_mul, ← S.ψ_mul, ← Algebra.commutes, Algebra.smul_def] }
  one v := by show S.out v <• S.ψ 1 = _; rw [S.ψ_one, smul_one']; rfl
  mul k l v := by show S.out v <• S.ψ (k * l) = (S.out v <• S.ψ k) <• S.ψ l; rw [← smul_mul, S.ψ_mul]
  norm k v := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
    show ‖S.inj (S.out v <• S.ψ k)‖ ^ 2 = _
    have h : S.ip (S.inj (S.out v <• S.ψ k)) (S.inj (S.out v <• S.ψ k)) = algebraMap ℝ K (‖v‖ ^ 2 * ‖k‖ ^ 2) := by
      rw [S.ip_smul_right, S.ip_smul_left, ip_self, ← S.norm_sq, ← Algebra.commutes (‖v‖ ^ 2) (star k), mul_assoc, Scalars.star_mul_self', ← map_mul]
    rw [ip_self, ← S.norm_sq] at h
    rw [mul_pow]; exact Scalars.real_inj (K := K) h

theorem rm_apply (k : K) (v : Hil S) : S.rm.rt k v = S.inj (S.out v <• S.ψ k) := rfl

variable [FiniteDimensional ℝ K]

/-- the inner product on the completion is that of the space -/
theorem inn_coe (u v : Hil S) : S.rm.complete.inn (u : Completion (Hil S)) v = S.ip u v := by
  refine S.rm.complete.inn_of fun k => ?_
  rw [S.rm.complete_coe, Completion.inner_coe, inner_def, rm_apply, ip_smul_left S u v k]
  -- the real part of `k̄ z` from the norms
  unfold RightMul.dot
  by_cases hk : k = 0
  · rw [hk, star_zero, zero_mul, Scalars.re_zero, zero_add, norm_zero]; ring
  · have e : k + S.ip u v = k * (1 + k⁻¹ * S.ip u v) := by rw [mul_add, mul_one, mul_inv_cancel_left₀ hk]
    have s : star k * S.ip u v = algebraMap ℝ K (‖k‖ ^ 2) * (k⁻¹ * S.ip u v) := by
      rw [← Scalars.star_mul_self', mul_assoc, mul_inv_cancel_left₀ hk]
    rw [s, ← Algebra.smul_def, Scalars.re_smul, e, norm_mul]
    have n : ‖S.ip u v‖ = ‖k‖ * ‖k⁻¹ * S.ip u v‖ := by rw [← norm_mul, mul_inv_cancel_left₀ hk]
    rw [n]
    unfold Scalars.re; ring

/-- **the theorem of Piron, Amemiya and Araki** for the space: every vector of the completion is a vector of the
    space -/
theorem surj (om : H.IsOrthomodular) (x : Completion (Hil S)) : ∃ v : Hil S, (v : Completion (Hil S)) = x := by
  let R := S.rm.complete
  let _ := R.module
  let G : Herm K (Completion (Hil S)) := R.herm
  have form : ∀ u v : Hil S, G.form (u : Completion (Hil S)) v = S.ip u v := S.inn_coe
  -- the space as a subspace of its completion
  let H₀ : Submodule Kᵐᵒᵖ (Completion (Hil S)) :=
    { carrier := Set.range ((↑) : Hil S → Completion (Hil S))
      add_mem' := by rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩; exact ⟨u + v, Completion.coe_add _ _⟩
      zero_mem' := ⟨0, Completion.coe_zero⟩
      smul_mem' := by rintro k _ ⟨v, rfl⟩; exact ⟨S.rm.rt k.unop v, (S.rm.complete_coe k.unop v).symm⟩ }
  have zero : ∀ u v : Hil S, S.ip u v = 0 ↔ H.form (S.out u) (S.out v) = 0 := fun u v => hh_zero S.he
  have P : G.Projects H₀ := by
    rintro T hT _ ⟨g, rfl⟩
    obtain ⟨m, m1, m2⟩ := om.set {s : V | ((S.inj s : Hil S) : Completion (Hil S)) ∈ T} (S.out g)
    refine ⟨((S.inj m : Hil S) : Completion (Hil S)), ⟨_, rfl⟩, fun s hs => ?_, ?_⟩
    · obtain ⟨s, rfl⟩ := hT hs
      rw [form, zero]; exact m1 s hs
    · rintro _ ⟨y, rfl⟩ hy
      rw [← Completion.coe_sub, form, zero]
      refine m2 _ fun s hs => ?_
      have := hy _ hs
      rwa [form, zero] at this
  have dense : ∀ v, ∀ ε > 0, ∃ h ∈ H₀, G.len (v - h) < ε := by
    intro v ε hε
    obtain ⟨w, hw⟩ := (Metric.denseRange_iff.1 (Completion.denseRange_coe (α := Hil S))) v ε hε
    refine ⟨w, ⟨w, rfl⟩, ?_⟩
    have : G.len (v - w) = ‖v - w‖ := R.herm_len _
    rw [this, ← dist_eq_norm]; exact hw
  exact Projects.eq_top R.herm_inner R.herm_complete P dense x

end HilData

/-- **a Hilbert space over `K`**: `φ` is an isomorphism of the scalars onto `K` with (i) and (ii), and the space
    is complete for the distance with the square `φ(q(e)⁻¹ q(u - v))`, for some and so for every `e ≠ 0` -/
structure IsHilbert (H : Herm D V) (φ : D →+* K) : Prop where
  bij : Function.Bijective φ
  pos : H.Positive φ
  star : ∀ v (a : D), v ≠ 0 → φ ((H.q v)⁻¹ * star a * H.q v) = star (φ a)
  complete : ∀ e : V, e ≠ 0 → ∀ s : ℕ → V, (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → nn H φ e (s m - s n) < ε) →
    ∃ v, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → nn H φ e (s n - v) < ε

/-- **`Geometry.orthomodular_spaces`**: an orthomodular space of infinite dimension with a homomorphism `φ` with dense
    image and (i) is a Hilbert space. -/
theorem isHilbert_of_infinite [FiniteDimensional ℝ K] (om : H.IsOrthomodular) (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) {φ : D →+* K} (pos : H.Positive φ) (dense : DenseRange φ) :
    H.IsHilbert φ := by
  have bij : Function.Bijective φ := ⟨φ.injective, surjective_of_infinite pos om inf dense⟩
  refine ⟨bij, pos, fun v a hv => pos.star_eq hv a, fun e he s hs => ?_⟩
  let S : HilData H K := ⟨φ, bij, pos, e, he⟩
  have len : ∀ v : V, ‖S.inj v‖ ^ 2 = nn H φ e v := fun v => S.norm_sq (S.inj v)
  -- the sequence converges in the completion
  have cau : CauchySeq fun n => ((S.inj (s n) : Hil S) : Completion (Hil S)) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := hs (ε ^ 2) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m n hm hn
    rw [← len] at h
    rw [dist_eq_norm, ← Completion.coe_sub, Completion.norm_coe]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le h
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete cau
  obtain ⟨v, rfl⟩ := S.surj om x
  refine ⟨S.out v, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hx (√ε) (Real.sqrt_pos.2 hε)
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [dist_eq_norm, ← Completion.coe_sub, Completion.norm_coe] at h
  rw [← len]
  have := pow_lt_pow_left₀ h (norm_nonneg _) two_ne_zero
  rw [Real.sq_sqrt hε.le] at this
  exact this

end Herm

end ChainLaw
