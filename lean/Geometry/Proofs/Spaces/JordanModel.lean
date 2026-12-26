import Geometry.Proofs.Planes.SpectralModel
import Geometry.Proofs.Spaces.JordanLattice
import Geometry.Proofs.Spaces.ModelUnique

/-!
# Euclidean Jordan algebras are models of the projection postulate

`Geometry.jordan_filters` and `Geometry.jordan_model`, for every Euclidean Jordan algebra.  The map `U_P` takes
a minimal idempotent `x` to a multiple of a minimal idempotent below `P`.  This follows from `x² = x` and
`U_x P = ⟨x, P⟩ x`.
-/

set_option autoImplicit false

noncomputable section

universe u v w

open scoped InnerProductSpace

namespace ChainLaw

namespace EuclideanJordan

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {J : EuclideanJordan V}

/-! ### The maps `U_P` -/

theorem U_sym (P v w : V) : ⟪J.U P v, w⟫_ℝ = ⟪v, J.U P w⟫_ℝ := by
  have s : ∀ a b, ⟪J.mul P a, b⟫_ℝ = ⟪a, J.mul P b⟫_ℝ := J.symmetric P
  rw [U_apply, U_apply, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, s, s, s]

theorem U_of_one {P v : V} (h : J.mul P v = v) : J.U P v = v := by rw [U_apply, h, h]; module
theorem U_of_zero {P v : V} (h : J.mul P v = 0) : J.U P v = 0 := by rw [U_apply, h, map_zero]; module
theorem U_of_half {P v : V} (h : J.mul P v = (1 / 2 : ℝ) • v) : J.U P v = 0 := by rw [U_apply, h, map_smul, h]; module

theorem mul_U {P : V} (hP : J.mul P P = P) (v : V) : J.mul P (J.U P v) = J.U P v := by
  have := cubic hP v
  rw [U_apply, map_sub, map_smul]
  linear_combination (norm := module) this

theorem U_mul {P : V} (hP : J.mul P P = P) (v : V) : J.U P (J.mul P v) = J.U P v := by
  have := cubic hP v
  rw [U_apply, U_apply]
  linear_combination (norm := module) this

theorem U_one {P : V} (hP : J.mul P P = P) : J.U P J.one = P := by rw [U_apply, J.mul_one, hP]; module

namespace Idem

variable [FiniteDimensional ℝ V]

/-! ### Points -/

theorem point_ne (x : Point J.Idem) : x.1.1 ≠ 0 := fun k => x.2.1 (Subtype.ext k)

/-- **the points are the minimal idempotents** -/
theorem point_minimal (x : Point J.Idem) : J.IsMinimal x.1.1 where
  idem := x.1.2
  ne := point_ne x
  min d hd h := by
    let D : J.Idem := ⟨d, hd⟩
    have le : D ≤ x.1 := (J.comm _ _).trans h
    rcases x.2.le_iff.1 le with k | k
    · exact .inl (congrArg (fun X : J.Idem => X.1) k)
    · exact .inr (congrArg (fun X : J.Idem => X.1) k)

theorem minimal_point {c : V} (h : J.IsMinimal c) : ∃ x : Point J.Idem, x.1.1 = c := by
  refine ⟨⟨⟨c, h.idem⟩, fun k => h.ne (congrArg Subtype.val k), fun d hd => ?_⟩, rfl⟩
  rcases h.min d.1 d.2 ((J.comm _ _).trans hd.le) with k | k
  · exact Subtype.ext k
  · exact absurd (Subtype.ext k) hd.ne

theorem point_trace (x : Point J.Idem) : ⟪x.1.1, J.one⟫_ℝ = 1 := J.trace _ x.1.2 (point_ne x) (point_minimal x).min

theorem point_self (x : Point J.Idem) : ⟪x.1.1, x.1.1⟫_ℝ = 1 := by rw [J.inner_one, x.1.2, point_trace]

/-- the part of a point is a line -/
theorem point_line (x : Point J.Idem) {v : V} (hv : J.mul x.1.1 v = v) : v = ⟪v, x.1.1⟫_ℝ • x.1.1 := by
  classical
  obtain ⟨S, F, mul, one, id', ext, key⟩ := J.calculus_part v
  have mem : v ∈ Submodule.span ℝ {x.1.1} := by
    have e : v = ∑ μ ∈ S, μ • F (Pi.single μ 1) := by
      conv_lhs => rw [← id']
      rw [← Finset.sum_congr rfl fun μ _ => map_smul F μ _, ← map_sum]
      refine ext _ _ fun μ hμ => ?_
      rw [Finset.sum_apply, Finset.sum_eq_single μ]
      · simp
      · intro ν _ h; simp [Pi.single_apply, h.symm]
      · intro h; exact absurd hμ h
    rw [e]
    refine Submodule.sum_mem _ fun μ _ => ?_
    by_cases μ0 : μ = 0
    · rw [μ0, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ ?_
      have idem : J.mul (F (Pi.single μ 1)) (F (Pi.single μ 1)) = F (Pi.single μ 1) := by
        rw [mul]; congr 1; funext ν
        by_cases h : ν = μ
        · subst h; simp
        · simp [Pi.single_apply, h]
      rcases (point_minimal x).min _ idem (key _ x.1.2 hv _ (by simp [Pi.single_apply, Ne.symm μ0])) with k | k
      · rw [k]; exact Submodule.zero_mem _
      · rw [k]; exact Submodule.mem_span_singleton_self _
  obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 mem
  rw [← hk, real_inner_smul_left, point_self, _root_.mul_one]

/-- **`U_P x` for a minimal idempotent `x`** is a multiple of an idempotent -/
theorem U_point_sq (x : Point J.Idem) (P : J.Idem) : J.mul (J.U P.1 x.1.1) (J.U P.1 x.1.1) = ⟪x.1.1, P.1⟫_ℝ • J.U P.1 x.1.1 := by
  set X := x.1.1 with hX
  set l := ⟪X, P.1⟫_ℝ with hl
  have hP := P.2
  -- the three parts of `x`
  set a := J.mul P.1 X with ha
  set b := J.mul P.1 a with hb
  have c : (2 : ℝ) • J.mul P.1 b = (3 : ℝ) • b - a := cubic hP X
  set z := J.U P.1 X with hz
  have z' : z = (2 : ℝ) • b - a := rfl
  set h := (4 : ℝ) • a - (4 : ℝ) • b with hh
  set w := X - z - h with hw
  have Xe : X = z + h + w := by rw [hw]; abel
  have ae : a = z + (1 / 2 : ℝ) • h := by rw [z', hh]; module
  have Pz : J.mul P.1 z = z := mul_U hP X
  have Ph : J.mul P.1 h = (1 / 2 : ℝ) • h := by
    rw [hh, map_sub, map_smul, map_smul, ← hb]
    linear_combination (norm := module) (-2 : ℝ) • c
  have Pw : J.mul P.1 w = 0 := by
    rw [hw, map_sub, map_sub, Pz, Ph, ← ha, ae]; module
  -- products of the parts
  have zw : J.mul z w = 0 := mul_eq_zero hP Pz Pw
  have Uzz : J.U P.1 (J.mul z z) = J.mul z z := U_of_one (by rw [← peirce_comm hP (.inl Pz), Pz])
  have Uzh : J.U P.1 (J.mul z h) = 0 := U_of_half (by rw [← peirce_comm hP (.inl Pz), Ph, map_smul])
  have Uwh : J.U P.1 (J.mul w h) = 0 := U_of_half (by rw [← peirce_comm hP (.inr Pw), Ph, map_smul])
  have Uww : J.U P.1 (J.mul w w) = 0 := U_of_zero (by rw [← peirce_comm hP (.inr Pw), Pw, map_zero])
  -- `x² = x`
  have e1 : J.mul z z + J.U P.1 (J.mul h h) = z := by
    have k : J.U P.1 (J.mul X X) = z := by rw [x.1.2]
    rw [Xe] at k
    simp only [map_add, LinearMap.add_apply, J.comm h z, J.comm w z, J.comm h w, zw, Uzz, Uzh, Uwh, Uww, map_zero] at k
    linear_combination (norm := module) k
  -- `U_x P = ⟨x, P⟩ x`
  have e2 : (2 : ℝ) • J.mul X a - a = l • X := by
    have k := point_line x (mul_U x.1.2 P.1)
    rw [U_sym, U_of_one x.1.2, real_inner_comm, U_apply, J.comm x.1.1 P.1] at k
    exact k
  have e3 : (2 : ℝ) • J.mul z z + J.U P.1 (J.mul h h) - z = l • z := by
    have k := congrArg (J.U P.1) e2
    rw [map_sub, map_smul, map_smul, ha, U_mul hP, ← ha, ← hz] at k
    rw [ae] at k
    conv_lhs at k => rw [Xe]
    simp only [map_add, map_smul, LinearMap.add_apply, J.comm h z, J.comm w z, zw, Uzz, Uzh, Uwh, map_zero] at k
    linear_combination (norm := module) k
  linear_combination (norm := module) e3 - e1

/-- **`U_P x` is a multiple of a point below `P`**, and this point is the Sasaki projection of `x` -/
theorem U_point (x : Point J.Idem) (P : J.Idem) (n : ¬ x.1 ≤ ortho.perp P) : ∃ y : Point J.Idem, y.1 = ortho.foot x.1 P ∧ J.U P.1 x.1.1 = ⟪x.1.1, P.1⟫_ℝ • y.1.1 := by
  set l := ⟪x.1.1, P.1⟫_ℝ with hl
  have l0 : l ≠ 0 := fun k => n (le_perp.2 ((J.comm _ _).trans (mul_idem_eq_zero x.1.2 P.2 k)))
  set z := J.U P.1 x.1.1 with hz
  have sq := U_point_sq x P
  rw [← hz, ← hl] at sq
  let C : J.Idem := ⟨l⁻¹ • z, by rw [map_smul, map_smul, LinearMap.smul_apply, sq, smul_smul, smul_smul]; congr 1; field_simp⟩
  have Cv : C.1 = l⁻¹ • z := rfl
  have CP : C ≤ P := by
    show J.mul C.1 P.1 = C.1
    rw [J.comm, Cv, map_smul, mul_U P.2]
  have tr : ⟪C.1, J.one⟫_ℝ = 1 := by rw [Cv, real_inner_smul_left, hz, U_sym, U_one P.2, ← hl, inv_mul_cancel₀ l0]
  have atom : IsAtom C := by
    refine ⟨fun k => ?_, fun B hB => ?_⟩
    · rw [k, coe_bot, inner_zero_left] at tr; exact zero_ne_one tr
    · by_contra B0
      obtain ⟨m, hm⟩ := exists_point B0
      have mC := hm.trans hB.le
      have d := (diff mC).2
      have d0 : (diff mC).1 = 0 := by
        rw [← inner_self_eq_zero (𝕜 := ℝ), J.inner_one, d]
        show ⟪C.1 - m.1.1, J.one⟫_ℝ = 0
        rw [inner_sub_left, tr, point_trace, sub_self]
      have : C = m.1 := Subtype.ext (sub_eq_zero.1 d0)
      exact absurd (hm.trans hB.le) (by rw [← this]; exact fun _ => hB.not_ge (by rw [this]; exact hm))
  refine ⟨⟨C, atom⟩, le_antisymm (le_inf ?_ CP) ?_, by rw [Cv, smul_smul, mul_inv_cancel₀ l0, one_smul]⟩
  · -- below the join
    set R := x.1 ⊔ ortho.perp P with hR
    have KP : ortho.perp R ≤ P := by
      have := ortho.anti (le_sup_right : ortho.perp P ≤ R)
      rwa [ortho.invol] at this
    have xK : J.mul x.1.1 (ortho.perp R).1 = 0 := by
      have : x.1 ≤ ortho.perp (ortho.perp R) := by rw [ortho.invol]; exact le_sup_left
      exact le_perp.1 this
    have i : ⟪C.1, (ortho.perp R).1⟫_ℝ = 0 := by
      rw [Cv, real_inner_smul_left, hz, U_sym, U_of_one ((J.comm _ _).trans KP), J.inner_one, xK, inner_zero_left, mul_zero]
    have := le_perp.2 ((J.comm _ _).trans (mul_idem_eq_zero C.2 (ortho.perp R).2 i))
    rwa [ortho.invol] at this
  · -- above the projection
    have CP' : C ≤ ortho.perp (ortho.perp P) := by rw [ortho.invol]; exact CP
    have m := modular (ortho.perp P) C CP'
    rw [ortho.invol] at m
    show (x.1 ⊔ ortho.perp P) ⊓ P ≤ C
    conv_rhs => rw [← m]
    refine inf_le_inf_right _ (sup_le ?_ le_sup_left)
    -- `⟨x, P - c⟩ = 0`
    have xC : ⟪x.1.1, C.1⟫_ℝ = l := by
      have e : J.U P.1 C.1 = C.1 := U_of_one ((J.comm _ _).trans CP)
      rw [← e, ← U_sym, ← hz, show z = l • C.1 by rw [Cv, smul_smul, mul_inv_cancel₀ l0, one_smul], real_inner_smul_left]
      rw [J.inner_one, C.2, tr, _root_.mul_one]
    have i : ⟪x.1.1, (diff CP).1⟫_ℝ = 0 := by
      show ⟪x.1.1, P.1 - C.1⟫_ℝ = 0
      rw [inner_sub_right, xC, ← hl, sub_self]
    have k : J.mul x.1.1 (P.1 - C.1) = 0 := (J.comm _ _).trans (mul_idem_eq_zero x.1.2 (diff CP).2 i)
    show J.mul x.1.1 (ortho.perp P ⊔ C).1 = x.1.1
    rw [sup_comm, coe_sup CP', coe_perp, map_add, map_sub, J.mul_one]
    rw [map_sub] at k
    linear_combination (norm := module) -k

/-! ### The spectral theorem with points -/

/-- **every element is a combination of points that exclude one another** and add up to one -/
theorem exists_frame (v : V) : ∃ s : Finset (Point J.Idem), (∀ x ∈ s, ∀ y ∈ s, x ≠ y → J.mul x.1.1 y.1.1 = 0) ∧ ∑ x ∈ s, x.1.1 = J.one ∧ ∑ x ∈ s, ⟪v, x.1.1⟫_ℝ • x.1.1 = v := by
  classical
  obtain ⟨S, F, mul, one, id', ext, -⟩ := J.calculus_part v
  have idem : ∀ μ : ℝ, J.mul (F (Pi.single μ 1)) (F (Pi.single μ 1)) = F (Pi.single μ 1) := fun μ => by
    rw [mul]; congr 1; funext ν
    by_cases h : ν = μ
    · subst h; simp
    · simp [Pi.single_apply, h]
  let e : ℝ → J.Idem := fun μ => ⟨F (Pi.single μ 1), idem μ⟩
  have orth : ∀ μ ν, μ ≠ ν → J.mul (e μ).1 (e ν).1 = 0 := fun μ ν h => by
    show J.mul (F _) (F _) = 0
    rw [mul, ← map_zero F]; congr 1; funext τ
    by_cases k : τ = μ
    · subst k; simp [Pi.single_apply, h]
    · simp [Pi.single_apply, k]
  have sum1 : ∑ μ ∈ S, (e μ).1 = J.one := by
    show ∑ μ ∈ S, F (Pi.single μ 1) = _
    rw [← one, ← map_sum]
    refine ext _ _ fun μ hμ => ?_
    rw [Finset.sum_apply, Finset.sum_eq_single μ]
    · simp
    · intro ν _ h; simp [Pi.single_apply, h.symm]
    · intro h; exact absurd hμ h
  have sumv : ∑ μ ∈ S, μ • (e μ).1 = v := by
    show ∑ μ ∈ S, μ • F (Pi.single μ 1) = _
    conv_rhs => rw [← id']
    rw [← Finset.sum_congr rfl fun μ _ => map_smul F μ _, ← map_sum]
    refine ext _ _ fun μ hμ => ?_
    rw [Finset.sum_apply, Finset.sum_eq_single μ]
    · simp
    · intro ν _ h; simp [Pi.single_apply, h.symm]
    · intro h; exact absurd hμ h
  choose s h1 h2 h3 using fun μ => (e μ).exists_points
  -- points below different parts exclude one another
  have cross : ∀ μ ν, μ ≠ ν → ∀ x ∈ s μ, ∀ y ∈ s ν, J.mul x.1.1 y.1.1 = 0 := fun μ ν h x hx y hy => by
    have a : x.1 ≤ ortho.perp (e ν) := (h2 μ x hx).trans (le_perp.2 (orth μ ν h))
    exact le_perp.1 (a.trans (ortho.anti (h2 ν y hy)))
  have self : ∀ x : Point J.Idem, J.mul x.1.1 x.1.1 ≠ 0 := fun x k => point_ne x (by rw [x.1.2] at k; exact k)
  have disj : (S : Set ℝ).PairwiseDisjoint s := fun μ _ ν _ h => by
    rw [Function.onFun, Finset.disjoint_left]
    exact fun x hx hx' => self x (cross μ ν h x hx x hx')
  refine ⟨S.biUnion s, ?_, ?_, ?_⟩
  · intro x hx y hy xy
    obtain ⟨μ, -, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨ν, -, hy⟩ := Finset.mem_biUnion.1 hy
    by_cases h : μ = ν
    · subst h; exact h1 μ x hx y hy xy
    · exact cross μ ν h x hx y hy
  · rw [Finset.sum_biUnion disj, Finset.sum_congr rfl fun μ _ => h3 μ, sum1]
  · have val : ∀ μ ∈ S, ∀ x ∈ s μ, ⟪v, x.1.1⟫_ℝ = μ := fun μ hμ x hx => by
      conv_lhs => rw [← sumv]
      rw [sum_inner, Finset.sum_eq_single μ]
      · have le : J.mul x.1.1 (e μ).1 = x.1.1 := h2 μ x hx
        rw [real_inner_smul_left, J.inner_one, J.comm, le, point_trace, _root_.mul_one]
      · intro ν _ h
        have : J.mul x.1.1 (e ν).1 = 0 := le_perp.1 ((h2 μ x hx).trans (le_perp.2 (orth μ ν h.symm)))
        rw [real_inner_smul_left, J.inner_one, J.comm, this, inner_zero_left, mul_zero]
      · intro h; exact absurd hμ h
    rw [Finset.sum_biUnion disj]
    conv_rhs => rw [← sumv]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    rw [Finset.sum_congr rfl fun x hx => by rw [val μ hμ x hx], ← Finset.smul_sum, h3]

/-! ### The transition probability and the model -/

theorem transition : (ortho (J := J)).IsTransition fun x P => ⟪x.1.1, P.1⟫_ℝ where
  nonneg x P := inner_idem_nonneg x.1.2 P.2
  le_one x P := by
    have h1 := inner_idem_nonneg x.1.2 (ortho.perp P).2
    rw [coe_perp, inner_sub_right, point_trace] at h1
    linarith
  one_iff x P := by
    constructor
    · intro h
      have h1 : ⟪x.1.1, (ortho.perp P).1⟫_ℝ = 0 := by rw [coe_perp, inner_sub_right, point_trace, h, sub_self]
      have := le_perp.2 ((J.comm _ _).trans (mul_idem_eq_zero x.1.2 (ortho.perp P).2 h1))
      rwa [ortho.invol] at this
    · intro h
      have h : J.mul x.1.1 P.1 = x.1.1 := h
      show ⟪x.1.1, P.1⟫_ℝ = 1
      rw [J.inner_one, h, point_trace]
  zero_iff x P := by
    constructor
    · intro h; exact le_perp.2 ((J.comm _ _).trans (mul_idem_eq_zero x.1.2 P.2 h))
    · intro h; show ⟪x.1.1, P.1⟫_ℝ = 0; rw [J.inner_one, le_perp.1 h, inner_zero_left]
  add x P := by show ⟪x.1.1, P.1⟫_ℝ + ⟪x.1.1, (ortho.perp P).1⟫_ℝ = 1; rw [coe_perp, inner_sub_right, point_trace]; ring
  chain x P Q hQ n y hy := by
    obtain ⟨y', hy', e⟩ := U_point x P n
    have : y' = y := Subtype.ext (hy'.trans hy.symm)
    subst this
    show ⟪x.1.1, Q.1⟫_ℝ = ⟪x.1.1, P.1⟫_ℝ * ⟪y'.1.1, Q.1⟫_ℝ
    rw [← real_inner_smul_left, ← e, U_sym, U_of_one ((J.comm _ _).trans hQ)]

variable (J)

/-- **A Euclidean Jordan algebra has the spectral theorem and the filters that a model needs.** -/
def _root_.ChainLaw.EuclideanJordan.spectral : Spectral (ortho (J := J)) V where
  E P := P.1
  bot := rfl
  perp _ := rfl
  join _ _ h := coe_sup h
  trans := transition
  modular := modular
  atomistic := atomistic
  spec v := by
    obtain ⟨s, h1, h2, h3⟩ := exists_frame (J := J) v
    let f := s.equivFin.symm
    refine ⟨s.card, fun i => (f i).1, fun i => ⟪v, (f i).1.1.1⟫_ℝ, fun i j ij => ?_, ?_, ?_⟩
    · exact le_perp.2 (h1 _ (f i).2 _ (f j).2 fun k => ij (f.injective (Subtype.ext k)))
    · rw [Equiv.sum_comp f fun x : s => x.1.1.1, Finset.sum_coe_sort s fun x => x.1.1, h2]; rfl
    · rw [Equiv.sum_comp f fun x : s => ⟪v, x.1.1.1⟫_ℝ • x.1.1.1, Finset.sum_coe_sort s fun x => ⟪v, x.1.1⟫_ℝ • x.1.1, h3]
  U P := J.U P.1
  U_zero x P h := U_of_zero ((J.comm _ _).trans (le_perp.1 h))
  foot := U_point

/-- **positive elements are squares** -/
theorem pos_iff {v : V} : J.spectral.Pos v ↔ ∃ b, v = J.mul b b := by
  constructor
  · intro h
    obtain ⟨s, h1, h2, h3⟩ := exists_frame (J := J) v
    have h : ∀ x : Point J.Idem, 0 ≤ ⟪v, x.1.1⟫_ℝ := h
    refine ⟨∑ x ∈ s, √⟪v, x.1.1⟫_ℝ • x.1.1, ?_⟩
    rw [map_sum J.mul, LinearMap.sum_apply]
    conv_lhs => rw [← h3]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [map_sum, Finset.sum_eq_single x]
    · rw [map_smul, map_smul J.mul, LinearMap.smul_apply, x.1.2, smul_smul, Real.mul_self_sqrt (h x)]
    · intro y hy yx; rw [map_smul, map_smul J.mul, LinearMap.smul_apply, h1 x hx y hy yx.symm, smul_zero, smul_zero]
    · intro k; exact absurd hx k
  · rintro ⟨b, rfl⟩ x
    show 0 ≤ ⟪J.mul b b, x.1.1⟫_ℝ
    rw [J.assoc, J.comm b x.1.1, real_inner_comm]; exact inner_mul_nonneg x.1.2 b

end Idem

/-! ### The models that belong to a Euclidean Jordan algebra -/

/-- **The model `A` is the one of `J`**, by the isomorphism `e` of its lattice of propositions onto the
    idempotents and the linear isomorphism `Θ` of `W` onto `V`: `e(a^⊥) = 1 - e(a)`; `Θ` carries the states onto
    the squares of trace one and the pure state of the atom `x` to `e(x)`; the proposition `a` is the effect
    `α ↦ ⟨Θ α, e(a)⟩`, and its filter is `U_{e(a)}`. -/
structure IsModel (J : EuclideanJordan V) [FiniteDimensional ℝ V] {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}
    (A : Postulate M O) (e : L ≃o J.Idem) (Θ : W ≃ₗ[ℝ] V) : Prop where
  perp : ∀ a, (e (O.perp a)).1 = J.one - (e a).1
  states : ∀ α, α ∈ M.states ↔ (∃ b, Θ α = J.mul b b) ∧ ⟪Θ α, J.one⟫_ℝ = 1
  pure : ∀ x, Θ (A.st x) = (e x.1).1
  eff : ∀ a α, A.eff a α = ⟪Θ α, (e a).1⟫_ℝ
  filter : ∀ a α, Θ (A.Φ a α) = J.U (e a).1 (Θ α)

variable [FiniteDimensional ℝ V]

/-- **`Geometry.jordan_lattice`.**  Every Euclidean Jordan algebra has a model, with the idempotents as
    propositions. -/
theorem isModel (J : EuclideanJordan V) : J.IsModel J.spectral.model (OrderIso.refl _) J.spectral.vec where
  perp _ := rfl
  states α := by rw [Spectral.mem_states, Idem.pos_iff]; rfl
  pure x := by rw [Spectral.model_st, Spectral.rho_vec]; rfl
  eff a α := Spectral.effC_apply _ a α
  filter a α := Spectral.fil_vec _ a α

/-- **`Geometry.jordan_model`.**  A model of finite dimension whose propositions are the idempotents of a Euclidean
    Jordan algebra, with the probabilities `⟨e(x), e(a)⟩`, is the model of that algebra. -/
theorem model_unique (J : EuclideanJordan V) {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {M : StateSpace W} {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}
    (A : Postulate M O) (e : L ≃o J.Idem) (he : ∀ a, (e (O.perp a)).1 = J.one - (e a).1) (hp : ∀ x a, A.p x a = ⟪(e x.1).1, (e a).1⟫_ℝ) : ∃ Θ, J.IsModel A e Θ := by
  obtain ⟨Θ, h1, h2, h3, h4, h5⟩ := A.unique J.spectral.model e fun x a => by rw [hp, Spectral.model_p]; rfl
  have S := J.isModel
  refine ⟨Θ.trans J.spectral.vec, he, fun α => ?_, fun x => ?_, fun a α => ?_, fun a α => ?_⟩
  · have : α ∈ M.states ↔ Θ α ∈ J.spectral.states.states := by
      show α ∈ M.cone ∧ M.e α = 1 ↔ Θ α ∈ J.spectral.states.cone ∧ J.spectral.states.e (Θ α) = 1
      rw [h1, h2]
    rw [this, S.states]; rfl
  · show J.spectral.vec (Θ (A.st x)) = _
    rw [h3, S.pure]; rfl
  · rw [h4, S.eff]; rfl
  · show J.spectral.vec (Θ (A.Φ a α)) = _
    rw [h5, S.filter]; rfl

/-- **`Geometry.jordan_filters`.**  `U_P x = ⟨x, P⟩ c` for a minimal idempotent `c` below `P`, and
    `⟨x, y⟩ < ⟨x, P⟩` for the other minimal idempotents `y` below `P`. -/
theorem U_minimal (J : EuclideanJordan V) {P x : V} (hP : J.mul P P = P) (hx : J.IsMinimal x) (n : ⟪x, P⟫_ℝ ≠ 0) :
    ∃ c, J.IsMinimal c ∧ J.mul P c = c ∧ J.U P x = ⟪x, P⟫_ℝ • c ∧ ∀ y, J.IsMinimal y → J.mul P y = y → y ≠ c → ⟪x, y⟫_ℝ < ⟪x, P⟫_ℝ := by
  obtain ⟨x, rfl⟩ := Idem.minimal_point hx
  let Q : J.Idem := ⟨P, hP⟩
  have pos : 0 < ⟪x.1.1, P⟫_ℝ := lt_of_le_of_ne (Idem.transition.nonneg x Q) (Ne.symm n)
  obtain ⟨c, hc, e⟩ := Idem.U_point x Q fun k => n ((Idem.transition.zero_iff x Q).2 k)
  have cP : c.1 ≤ Q := by rw [hc]; exact inf_le_right
  refine ⟨c.1.1, Idem.point_minimal c, (J.comm _ _).trans cP, e, fun y hy yP yc => ?_⟩
  obtain ⟨y, rfl⟩ := Idem.minimal_point hy
  have h1 : ⟪x.1.1, y.1.1⟫_ℝ = ⟪x.1.1, P⟫_ℝ * ⟪c.1.1, y.1.1⟫_ℝ := by
    rw [← real_inner_smul_left, ← e, U_sym, U_of_one yP]
  have h2 : ⟪c.1.1, y.1.1⟫_ℝ < 1 := lt_of_le_of_ne (Idem.transition.le_one c y.1) fun k => yc (by
    have := (Idem.transition.one_iff c y.1).1 k
    have := (y.2.le_iff.1 this).resolve_left c.2.1
    rw [this])
  rw [h1]; exact mul_lt_of_lt_one_right pos h2

end EuclideanJordan

end ChainLaw
