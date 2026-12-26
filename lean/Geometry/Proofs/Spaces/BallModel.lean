import Geometry.Proofs.Planes.HeightTwo
import Geometry.Proofs.Spaces.Balls
import Geometry.Proofs.Spaces.ModelLattice

/-!
# Balls: filters, and the model

`Geometry.balls_as_models`: the filters of the ball are `0`, the identity and the maps
`φ_x(w) = a_x(w) (1, x)`, Axiom 7 holds, the lattice is irreducible of height two with `e` as its only plane,
the chain law holds, and the hypothesis (H) holds exactly if the unit ball is weakly compact.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace NBall

theorem nontrivial_of_dim (dim : 1 < Module.rank ℝ X) : Nontrivial X := by
  by_contra k
  rw [not_nontrivial_iff_subsingleton] at k
  rw [rank_subsingleton'] at dim
  exact absurd dim (by simp)

/-- in dimension at least two there is a second pair of unit vectors -/
theorem exists_second (dim : 1 < Module.rank ℝ X) (x : UnitVec X) : ∃ y : UnitVec X, y ≠ x ∧ y ≠ neg x := by
  obtain ⟨y, hy⟩ := exists_linearIndependent_pair_of_one_lt_rank dim (unit_ne x.2)
  rw [LinearIndependent.pair_iff] at hy
  have y0 : y ≠ 0 := fun k => by have := (hy 0 1 (by rw [k, smul_zero, zero_smul, add_zero])).2; exact one_ne_zero this
  have n := norm_pos_iff.2 y0
  refine ⟨⟨(‖y‖)⁻¹ • y, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne']⟩, fun k => ?_, fun k => ?_⟩
  · have k : (‖y‖)⁻¹ • y = x.1 := congrArg Subtype.val k
    have := (hy 1 (-(‖y‖)⁻¹) (by rw [neg_smul, k, one_smul, add_neg_cancel])).1
    exact one_ne_zero this
  · have k : (‖y‖)⁻¹ • y = -x.1 := congrArg Subtype.val k
    have := (hy 1 (‖y‖)⁻¹ (by rw [k, one_smul, add_neg_cancel])).1
    exact one_ne_zero this

/-! ### The filters -/

/-- **`φ_x(w) = a_x(w) (1, x)`** -/
def phi (x : UnitVec X) : ℝ × X →ₗ[ℝ] ℝ × X := (eff x : ℝ × X →ₗ[ℝ] ℝ).smulRight (pt x)

theorem phi_apply (x : UnitVec X) (w : ℝ × X) : phi x w = eff x w • pt x := rfl

theorem e_phi (x : UnitVec X) (w : ℝ × X) : (states X).e (phi x w) = eff x w := by
  show eff x w * 1 = _; rw [mul_one]

theorem phi_self (x : UnitVec X) : phi x (pt x) = pt x := by rw [phi_apply, eff_self, one_smul]

open Classical in
/-- the filter of the support of a pure state -/
def fil (w : ℝ × X) : ℝ × X →ₗ[ℝ] ℝ × X := if h : ‖w.2‖ = 1 then phi ⟨w.2, h⟩ else 0

theorem fil_pt (x : UnitVec X) : fil (pt x) = phi x := dif_pos x.2

variable [StrictConvexSpace ℝ X]

theorem filter_zero [Nontrivial X] : (states X).IsFilter fil 0 where
  pos w hw := by show ‖(0 : X)‖ ≤ 0; rw [norm_zero]
  le w hw := by show (0 : ℝ) ≤ w.1; exact (norm_nonneg _).trans hw
  P1 α hα := ⟨0, le_rfl, α, hα, by rw [zero_smul]; rfl⟩
  F1 α hα h := absurd (h : (0 : ℝ) = 1) zero_ne_one
  F2 α hα := rfl
  I1 α hα h := absurd rfl h

theorem filter_id [Nontrivial X] : (states X).IsFilter fil LinearMap.id where
  pos w hw := hw
  le w hw := le_rfl
  P1 α hα := ⟨1, zero_le_one, α, hα, (one_smul _ _).symm⟩
  F1 α hα h := rfl
  F2 α hα := rfl
  I1 α hα h := by
    obtain ⟨x, rfl⟩ := exists_pt hα
    have e : (states X).e (LinearMap.id (R := ℝ) (pt x)) = 1 := rfl
    rw [e, inv_one, one_smul, LinearMap.id_apply, fil_pt, e_phi, eff_self]

theorem filter_phi [Nontrivial X] (x : UnitVec X) : (states X).IsFilter fil (phi x) where
  pos w hw := (states X).smul_mem (eff_bounds x hw).1 (show ‖x.1‖ ≤ 1 from x.2.le)
  le w hw := by rw [e_phi]; exact (eff_bounds x hw).2
  P1 α hα := ⟨eff x α, (eff_bounds x (mem_states.1 hα.1 |> fun h => by show ‖α.2‖ ≤ α.1; rw [h.1]; exact h.2)).1, pt x, pt_pure x, rfl⟩
  F1 α hα h := by
    obtain ⟨y, rfl⟩ := exists_pt hα
    rw [e_phi] at h
    rw [eff_one h, phi_self]
  F2 α hα := by rw [e_phi, e_phi, phi_apply, map_smul, eff_self, smul_eq_mul, mul_one]
  I1 α hα h := by
    rw [phi_apply] at h ⊢
    have k : eff x α ≠ 0 := fun j => h (by rw [j, zero_smul])
    have e : (states X).e (eff x α • pt x) = eff x α := by show eff x α * 1 = _; rw [mul_one]
    rw [e, smul_smul, inv_mul_cancel₀ k, one_smul, fil_pt, e_phi]

/-- **(c)** the filters are `0`, the identity and the maps `φ_x` -/
theorem filter_iff (dim : 1 < Module.rank ℝ X) {φ : ℝ × X →ₗ[ℝ] ℝ × X} :
    (states X).IsFilter fil φ ↔ φ = 0 ∨ φ = LinearMap.id ∨ ∃ x : UnitVec X, φ = phi x := by
  have : Nontrivial X := nontrivial_of_dim dim
  constructor
  · intro F
    by_cases zero : ∀ x : UnitVec X, φ (pt x) = 0
    · exact .inl (ext_pt zero)
    right
    push Not at zero
    obtain ⟨x₀, hx₀⟩ := zero
    -- the effect of the filter
    let a : ℝ × X →ₗ[ℝ] ℝ := (states X).e.toLinearMap ∘ₗ φ
    have ha : ∀ w, a w = (states X).e (φ w) := fun _ => rfl
    have a01 : ∀ y : X, ‖y‖ ≤ 1 → 0 ≤ a (1, y) ∧ a (1, y) ≤ 1 := fun y hy =>
      ⟨(norm_nonneg _).trans (F.pos (1, y) hy), F.le (1, y) hy⟩
    set c := a (1, 0) with hc
    have split : ∀ y : X, a (1, y) = c + a (0, y) := fun y => by
      rw [hc, ← map_add]; congr 1; exact Prod.ext (show (1 : ℝ) = 1 + 0 by rw [add_zero]) (show y = 0 + y by rw [zero_add])
    have odd : ∀ y : X, a (0, -y) = -a (0, y) := fun y => by
      rw [← map_neg]; congr 1; exact Prod.ext (show (0 : ℝ) = -0 by rw [neg_zero]) rfl
    have bound : ∀ y : X, ‖y‖ ≤ 1 → |a (0, y)| ≤ c ∧ |a (0, y)| ≤ 1 - c := by
      intro y hy
      obtain ⟨h1, h2⟩ := a01 y hy
      obtain ⟨h3, h4⟩ := a01 (-y) (by rw [norm_neg]; exact hy)
      rw [split] at h1 h2 h3 h4
      rw [odd] at h3 h4
      rw [abs_le, abs_le]
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    have c0 : 0 ≤ c := (abs_nonneg _).trans (bound 0 (by rw [norm_zero]; exact zero_le_one)).1
    have c1 : 0 ≤ 1 - c := (abs_nonneg _).trans (bound 0 (by rw [norm_zero]; exact zero_le_one)).2
    -- the linear part, as a continuous functional
    let ψ : X →L[ℝ] ℝ := (a ∘ₗ LinearMap.inr ℝ ℝ X).mkContinuous (1 - c) fun y => by
      show ‖a (0, y)‖ ≤ _
      by_cases y0 : y = 0
      · rw [y0, show ((0, 0) : ℝ × X) = 0 from rfl, map_zero, norm_zero, norm_zero, mul_zero]
      · have n := norm_pos_iff.2 y0
        have := (bound ((‖y‖)⁻¹ • y) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])).2
        have e : ((0, (‖y‖)⁻¹ • y) : ℝ × X) = (‖y‖)⁻¹ • ((0, y) : ℝ × X) := Prod.ext (show (0 : ℝ) = (‖y‖)⁻¹ * 0 by rw [mul_zero]) rfl
        rw [e, map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm, inv_mul_le_iff₀ n] at this
        rw [Real.norm_eq_abs]; linarith
    have hψ : ∀ y, ψ y = a (0, y) := fun _ => rfl
    -- where the filter does not vanish it goes to a pure state at which the effect is one
    have image : ∀ x : UnitVec X, φ (pt x) ≠ 0 → ∃ s : UnitVec X, φ (pt x) = a (pt x) • pt s ∧ a (pt x) ≠ 0 ∧ a (pt s) = 1 ∧ a (pt x) = eff s (pt x) := by
      intro x hx
      obtain ⟨r, -, β, hβ, e⟩ := F.P1 _ (pt_pure x)
      obtain ⟨s, rfl⟩ := exists_pt hβ
      have r0 : r ≠ 0 := fun k => hx (by rw [e, k, zero_smul])
      have ar : a (pt x) = r := by rw [ha, e]; show r * 1 = r; rw [mul_one]
      have h2 := F.F2 _ (pt_pure x)
      have a1 : a (pt s) = 1 := by
        have h3 : a (φ (pt x)) = a (pt x) := h2
        rw [e, map_smul, ar, smul_eq_mul] at h3
        exact mul_left_cancel₀ r0 (by rw [h3, mul_one])
      refine ⟨s, by rw [ar, e], by rw [ar]; exact r0, a1, ?_⟩
      have h4 := F.I1 _ (pt_pure x) hx
      have h4 : a (pt x) = (states X).e (fil ((a (pt x))⁻¹ • φ (pt x)) (pt x)) := h4
      conv_lhs => rw [h4]
      rw [ar, e, smul_smul, inv_mul_cancel₀ r0, one_smul, fil_pt, e_phi]
    obtain ⟨s, -, -, as, -⟩ := image x₀ hx₀
    have ps : ψ s.1 = 1 - c := by
      have := split s.1
      have as : a (1, s.1) = 1 := as
      rw [as] at this; rw [hψ]; linarith
    rcases c1.eq_or_lt with k | k
    · -- the effect is `e`
      left
      have one : ∀ x : UnitVec X, a (pt x) = 1 := fun x => by
        have h0 := (bound x.1 x.2.le).2
        rw [← k] at h0
        have := abs_eq_zero.1 (le_antisymm h0 (abs_nonneg _))
        show a (1, x.1) = 1
        rw [split, this]; linarith
      refine ext_pt fun x => ?_
      have nz : φ (pt x) ≠ 0 := fun j => by have := one x; rw [ha, j, map_zero] at this; exact zero_ne_one this
      obtain ⟨t, h1, -, -, h4⟩ := image x nz
      rw [one x] at h4
      rw [h1, one x, one_smul, ← eff_one h4.symm]; rfl
    · right
      refine ⟨s, ?_⟩
      have mx : ∀ y : X, ‖y‖ ≤ 1 → ψ y ≤ 1 - c := fun y hy => (le_abs_self _).trans (bound y hy).2
      -- the pure state is the same for all
      have same : ∀ x : UnitVec X, φ (pt x) ≠ 0 → φ (pt x) = a (pt x) • pt s ∧ a (pt x) = eff s (pt x) := by
        intro x hx
        obtain ⟨t, h1, -, h3, h4⟩ := image x hx
        have pt' : ψ t.1 = 1 - c := by
          have := split t.1
          have h3 : a (1, t.1) = 1 := h3
          rw [h3] at this; rw [hψ]; linarith
        have : t = s := Subtype.ext (unique_max k mx t.2.le s.2.le pt' ps)
        rw [this] at h1 h4; exact ⟨h1, h4⟩
      -- the effect vanishes at most at the opposite point
      have vanish : ∀ x : UnitVec X, a (pt x) = 0 → x = neg s := by
        intro x hx
        have hx : a (1, x.1) = 0 := hx
        rw [split] at hx
        have h1 := (bound x.1 x.2.le).2
        have e : a (0, x.1) = -c := by linarith
        rw [e, abs_neg, abs_of_nonneg c0] at h1
        have h2 := (bound s.1 s.2.le).1
        rw [← hψ, ps, abs_of_pos k] at h2
        have cc : c = 1 - c := le_antisymm h1 h2
        have : (neg x).1 = s.1 := unique_max k mx (neg x).2.le s.2.le (by rw [hψ]; show a (0, -x.1) = _; rw [odd, e, _root_.neg_neg]; exact cc) ps
        have e2 : neg x = s := Subtype.ext this
        rw [← e2, neg_neg']
      -- the effect is `a_s` at the pure states
      have agree : ∀ x : UnitVec X, x ≠ neg s → a (pt x) = eff s (pt x) := by
        intro x hx
        exact (same x fun j => hx (vanish x (by rw [ha, j, map_zero]))).2
      have pair : ∀ x : UnitVec X, pt x + pt (neg x) = ((2, 0) : ℝ × X) := fun x => Prod.ext (show (1 : ℝ) + 1 = 2 by norm_num) (show x.1 + -x.1 = 0 from add_neg_cancel _)
      have agree' : ∀ x : UnitVec X, a (pt x) = eff s (pt x) := by
        intro x
        by_cases j : x = neg s
        · obtain ⟨u, u1, u2⟩ := exists_second dim s
          have n1 : neg u ≠ neg s := fun e => u1 (by rw [← neg_neg' u, e, neg_neg'])
          have t1 : a (2, 0) = eff s (2, 0) := by rw [← pair u, map_add, map_add, agree u u2, agree (neg u) n1]
          have t2 := t1
          rw [← pair s, map_add, map_add, agree s (ne_neg s)] at t2
          rw [j]; linarith
        · exact agree x j
      refine ext_pt fun x => ?_
      rw [phi_apply, ← agree' x]
      by_cases j : φ (pt x) = 0
      · rw [j, ha, j, map_zero, zero_smul]
      · exact (same x j).1
  · rintro (rfl | rfl | ⟨x, rfl⟩)
    · exact filter_zero
    · exact filter_id
    · exact filter_phi x

/-! ### The model -/

variable (X) in
/-- the lattice of the ball: `0`, `1` and the unit vectors, with `x^⊥ = -x` -/
abbrev Lat : Type u := MOLat (UnitVec X) neg

variable (X) in
/-- its orthocomplementation -/
def lat : Ortho (Lat X) := MOLat.ortho neg neg_neg' ne_neg

/-- the propositions as effects -/
def prop : Lat X → (ℝ × X →L[ℝ] ℝ)
  | .bot => 0
  | .pt x => eff x
  | .top => (states X).e

/-- the filters of the propositions -/
def Phi : Lat X → (ℝ × X →ₗ[ℝ] ℝ × X)
  | .bot => 0
  | .pt x => phi x
  | .top => LinearMap.id

omit [StrictConvexSpace ℝ X] in
theorem pt_cone (x : UnitVec X) : pt x ∈ (states X).cone := x.2.le

omit [StrictConvexSpace ℝ X] in
/-- `a_x` vanishes at the opposite state -/
theorem eff_opp (x : UnitVec X) : eff x (pt (neg x)) = 0 := by
  rw [eff_apply]; show 1 / 2 * (1 + nf x (-x.1)) = 0; rw [map_neg, nf_self]; norm_num

omit [StrictConvexSpace ℝ X] in
theorem e_pt (x : UnitVec X) : (states X).e (pt x) = 1 := rfl

section order

variable [Nontrivial X]

/-- the order of the propositions as effects, read at the pure states -/
theorem prop_le {P Q : Lat X} (h : ∀ x : UnitVec X, prop P (pt x) ≤ prop Q (pt x)) : P ≤ Q := by
  obtain ⟨u₀, hu₀⟩ := exists_unit X
  cases P with
  | bot => exact MOLat.bot_le' _
  | pt x =>
    have hx := h x
    have hx : eff x (pt x) ≤ _ := hx
    rw [eff_self] at hx
    cases Q with
    | bot => have hx : (1 : ℝ) ≤ 0 := hx; exact absurd hx (by norm_num)
    | pt y =>
      have hx : 1 ≤ eff y (pt x) := hx
      have := eff_one (le_antisymm (eff_bounds y (pt_cone x)).2 hx)
      rw [this]
    | top => exact MOLat.le_top' _
  | top =>
    cases Q with
    | bot => have hx : (1 : ℝ) ≤ 0 := h ⟨u₀, hu₀⟩; exact absurd hx (by norm_num)
    | pt y =>
      have hx : (1 : ℝ) ≤ eff y (pt (neg y)) := h (neg y)
      rw [eff_opp] at hx; exact absurd hx (by norm_num)
    | top => exact le_rfl

omit [StrictConvexSpace ℝ X] [Nontrivial X] in
theorem prop_mono {P Q : Lat X} (h : P ≤ Q) {w : ℝ × X} (hw : w ∈ (states X).cone) : prop P w ≤ prop Q w := by
  have w0 : 0 ≤ w.1 := (norm_nonneg _).trans hw
  cases P with
  | bot => cases Q with
    | bot => exact le_rfl
    | pt y => exact (eff_bounds y hw).1
    | top => exact w0
  | pt x => cases Q with
    | bot => exact (h : False).elim
    | pt y => rw [show x = y from h]
    | top => exact (eff_bounds x hw).2
  | top => cases Q with
    | bot => exact (h : False).elim
    | pt y => exact (h : False).elim
    | top => exact le_rfl

end order

variable (dim : 1 < Module.rank ℝ X) (smooth : IsSmoothNorm X)

/-- **(b), (c)** the model of Axioms 2, 4 and 7 -/
def model : Postulate (states X) (lat X) where
  sub := subset_rfl
  weak_compact := StateSpace.effects_weak_compact
  convex := StateSpace.effects_convex
  rest _ _ _ h := h
  plane _ _ _ h _ := h
  eff := prop
  range := by
    have : Nontrivial X := nontrivial_of_dim dim
    ext f
    rw [props_iff smooth]
    constructor
    · rintro ⟨P, rfl⟩
      cases P with
      | bot => exact .inl rfl
      | pt x => exact .inr (.inr ⟨x, rfl⟩)
      | top => exact .inr (.inl rfl)
    · rintro (rfl | rfl | ⟨x, rfl⟩)
      · exact ⟨.bot, rfl⟩
      · exact ⟨.top, rfl⟩
      · exact ⟨.pt x, rfl⟩
  le_iff P Q := by
    have : Nontrivial X := nontrivial_of_dim dim
    exact ⟨fun h _ hw => prop_mono h hw, fun h => prop_le fun x => h _ (pt_cone x)⟩
  perp P := by
    cases P with
    | bot => exact (sub_zero _).symm
    | pt x => exact eff_neg smooth x
    | top => exact (sub_self _).symm
  modular := MOLat.modular neg_neg' ne_neg
  atomistic := by
    have : Nontrivial X := nontrivial_of_dim dim
    have : Nonempty (UnitVec X) := by obtain ⟨u, hu⟩ := exists_unit X; exact ⟨⟨u, hu⟩⟩
    exact MOLat.atomistic neg_neg' ne_neg
  strong P Q h1 h2 := by
    have : Nontrivial X := nontrivial_of_dim dim
    cases P with
    | bot => exact MOLat.bot_le' _
    | pt x =>
      have h3 := h2 _ (pt_pure x) (eff_self x)
      cases Q with
      | bot => exact absurd (h3 : (0 : ℝ) = 1) zero_ne_one
      | pt y => rw [eff_one (h3 : eff y (pt x) = 1)]
      | top => exact MOLat.le_top' _
    | top =>
      refine prop_le fun x => ?_
      rw [h2 _ (pt_pure x) rfl]; exact le_rfl
  fil := fil
  S1 α hα := by
    have : Nontrivial X := nontrivial_of_dim dim
    obtain ⟨x, rfl⟩ := exists_pt hα
    rw [fil_pt]
    refine ⟨filter_phi x, fun β hβ => ?_⟩
    obtain ⟨y, rfl⟩ := exists_pt hβ
    rw [e_phi]
    exact ⟨fun h => by rw [eff_one h], fun h => by rw [h, eff_self]⟩
  S2 φ hφ := by
    have : Nontrivial X := nontrivial_of_dim dim
    rcases (filter_iff dim).1 hφ with rfl | rfl | ⟨x, rfl⟩
    · exact ⟨LinearMap.id, filter_id, fun w => by rw [LinearMap.zero_apply, map_zero, sub_zero]; rfl⟩
    · exact ⟨0, filter_zero, fun w => by rw [LinearMap.zero_apply, map_zero]; exact (sub_self _).symm⟩
    · refine ⟨phi (neg x), filter_phi _, fun w => ?_⟩
      rw [e_phi, e_phi, eff_neg smooth]; rfl
  Φ := Phi
  Φ_inj P Q h := by
    have : Nontrivial X := nontrivial_of_dim dim
    refine le_antisymm (prop_le fun x => ?_) (prop_le fun x => ?_)
    all_goals
      have key : ∀ P : Lat X, prop P (pt x) = (states X).e (Phi P (pt x)) := fun P => by
        cases P with
        | bot => rfl
        | pt y => exact (e_phi y _).symm
        | top => rfl
      rw [key, key, h]
  Φ_range := by
    ext φ
    rw [Set.mem_ofPred_eq, filter_iff dim]
    constructor
    · rintro ⟨P, rfl⟩
      cases P with
      | bot => exact .inl rfl
      | pt x => exact .inr (.inr ⟨x, rfl⟩)
      | top => exact .inr (.inl rfl)
    · rintro (rfl | rfl | ⟨x, rfl⟩)
      · exact ⟨.bot, rfl⟩
      · exact ⟨.top, rfl⟩
      · exact ⟨.pt x, rfl⟩
  Φ_eff P α _ := by
    cases P with
    | bot => rfl
    | pt x => exact (e_phi x α).symm
    | top => rfl

omit [StrictConvexSpace ℝ X] in
include dim in
/-- **(b)** the lattice is irreducible -/
theorem irred : (lat X).IsIrred := by
  have : Nontrivial X := nontrivial_of_dim dim
  have : Nonempty (UnitVec X) := by obtain ⟨u, hu⟩ := exists_unit X; exact ⟨⟨u, hu⟩⟩
  exact MOLat.irred _ _ (exists_second dim)

omit [StrictConvexSpace ℝ X] in
include dim in
/-- **(b)** `e` is the only plane -/
theorem plane_iff (T : Lat X) : IsHeightTwo T ↔ T = ⊤ := by
  have : Nontrivial X := nontrivial_of_dim dim
  have : Nonempty (UnitVec X) := by obtain ⟨u, hu⟩ := exists_unit X; exact ⟨⟨u, hu⟩⟩
  constructor
  · rintro ⟨u, hu, h⟩
    obtain ⟨x, rfl⟩ := MOLat.isAtom_iff.1 hu
    exact (MOLat.covers_iff x T).1 h
  · rintro rfl
    obtain ⟨x⟩ := ‹Nonempty (UnitVec X)›
    exact ⟨.pt x, MOLat.isAtom_pt x, (MOLat.covers_iff x _).2 rfl⟩

/-! ### The probabilities -/

/-- the point of a unit vector -/
def atom (x : UnitVec X) : Point (Lat X) := ⟨.pt x, MOLat.isAtom_pt x⟩

theorem st_atom (x : UnitVec X) : (model dim smooth).st (atom x) = pt x := by
  have : Nontrivial X := nontrivial_of_dim dim
  exact (((model dim smooth).st_iff (atom x) (pt_pure x)).1 (eff_self x)).symm

/-- `p(x, a_y) = ½ (1 + f_y(x))` -/
theorem p_atom (x y : UnitVec X) : (model dim smooth).p (atom x) (.pt y) = 1 / 2 * (1 + nf y x.1) := by
  show eff y ((model dim smooth).st (atom x)) = _
  rw [st_atom]; rfl

/-- **(d)** the chain law holds -/
theorem transition : (lat X).IsTransition (model dim smooth).p := by
  have : Nontrivial X := nontrivial_of_dim dim
  have : Nonempty (UnitVec X) := by obtain ⟨u, hu⟩ := exists_unit X; exact ⟨⟨u, hu⟩⟩
  have t := MOLat.isTransition (σ := neg (X := X)) neg_neg' ne_neg (g := fun x y => 1 / 2 * (1 + nf y x.1)) (fun x y => (eff_bounds y (pt_cone x)).1)
    (fun x y => ⟨fun h => eff_one (y := x) (x := y) h, fun h => by rw [h]; exact eff_self y⟩) (fun x y => by rw [nf_neg smooth]; show 1 / 2 * (1 + nf y x.1) + 1 / 2 * (1 + -(nf y x.1)) = 1; ring)
  have e : MOLat.ext (σ := neg) (fun x y : UnitVec X => 1 / 2 * (1 + nf y x.1)) = (model dim smooth).p := by
    funext x P
    obtain ⟨x, rfl⟩ := (MOLat.ptEquiv (neg (X := X))).surjective x
    cases P with
    | bot => exact (show (0 : ℝ) = prop .bot _ from rfl)
    | pt y => rw [MOLat.ext_pt]; exact (p_atom dim smooth x y).symm
    | top =>
      show (1 : ℝ) = (states X).e ((model dim smooth).st (atom x))
      rw [st_atom]; rfl
  rw [← e]; exact t

/-- **(d)** the smoothness of the face of the plane: a functional that is nonnegative on the states and vanishes
    at `(1, x)` is a multiple of `a_x^⊥` -/
theorem face_smooth (h : ℝ × X →L[ℝ] ℝ) (pos : ∀ w ∈ (states X).states, 0 ≤ h w) (x : UnitVec X) (zero : h (pt x) = 0) :
    ∃ c : ℝ, h = c • (model dim smooth).eff ((lat X).perp (.pt x)) := by
  set c := h (1, 0) with hc
  have split : ∀ y : X, h (1, y) = c + h (0, y) := fun y => by
    rw [hc, ← map_add]; congr 1; exact Prod.ext (show (1 : ℝ) = 1 + 0 by rw [add_zero]) (show y = 0 + y by rw [zero_add])
  have odd : ∀ y : X, h (0, -y) = -h (0, y) := fun y => by
    rw [← map_neg]; congr 1; exact Prod.ext (show (0 : ℝ) = -0 by rw [neg_zero]) rfl
  have bound : ∀ y : X, ‖y‖ ≤ 1 → |h (0, y)| ≤ c := fun y hy => by
    have h1 := pos (1, y) (mem_states.2 ⟨rfl, hy⟩)
    have h2 := pos (1, -y) (mem_states.2 ⟨rfl, by show ‖-y‖ ≤ 1; rw [norm_neg]; exact hy⟩)
    rw [split] at h1 h2
    rw [odd] at h2
    rw [abs_le]; constructor <;> linarith
  have zero : h (1, x.1) = 0 := zero
  rw [split] at zero
  have c0 : 0 ≤ c := (abs_nonneg _).trans (bound x.1 x.2.le)
  refine ⟨2 * c, effect_ext ?_ fun y => ?_⟩
  · show c = 2 * c * (1 / 2 * (1 + nf (neg x) 0)); rw [map_zero]; ring
  · show h (0, y) = 2 * c * (1 / 2 * (0 + nf (neg x) y))
    rcases c0.eq_or_lt with k | k
    · by_cases y0 : y = 0
      · rw [y0, ← k, show ((0, 0) : ℝ × X) = 0 from rfl, map_zero]; ring
      · have n := norm_pos_iff.2 y0
        have := bound ((‖y‖)⁻¹ • y) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n.ne'])
        rw [← k] at this
        have h0 := abs_eq_zero.1 (le_antisymm this (abs_nonneg _))
        have e : ((0, (‖y‖)⁻¹ • y) : ℝ × X) = (‖y‖)⁻¹ • ((0, y) : ℝ × X) := Prod.ext (show (0 : ℝ) = (‖y‖)⁻¹ * 0 by rw [mul_zero]) rfl
        rw [e, map_smul, smul_eq_mul] at h0
        rw [(mul_eq_zero.1 h0).resolve_left (inv_ne_zero n.ne'), ← k]; ring
    · let ψ : X →L[ℝ] ℝ := h.comp (ContinuousLinearMap.inr ℝ ℝ X)
      have ψe : ψ = c • nf (neg x) := eq_nf smooth k bound (neg x) (by show h (0, -x.1) = c; rw [odd]; linarith)
      have := congrArg (fun g : X →L[ℝ] ℝ => g y) ψe
      have : h (0, y) = c * nf (neg x) y := this
      rw [this]; ring

/-! ### The hypothesis (H) -/

theorem face_top : (model dim smooth).face ⊤ = (states X).states := by
  ext w
  exact ⟨fun h => h.1, fun h => ⟨h, h.2⟩⟩

omit [StrictConvexSpace ℝ X] in
/-- **(e)** the states are weakly compact exactly if the unit ball is -/
theorem compact_iff : IsCompact (toWeakSpace ℝ (ℝ × X) '' (states X).states) ↔ IsCompact (toWeakSpace ℝ X '' Metric.closedBall 0 1) := by
  constructor
  · intro h
    have k := h.image (WeakSpace.map (ContinuousLinearMap.snd ℝ ℝ X)).continuous
    have e : WeakSpace.map (ContinuousLinearMap.snd ℝ ℝ X) '' (toWeakSpace ℝ (ℝ × X) '' (states X).states) = toWeakSpace ℝ X '' Metric.closedBall 0 1 := by
      ext y
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact ⟨w.2, by rw [mem_closedBall_zero_iff]; exact (mem_states.1 hw).2, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        exact ⟨_, ⟨(1, y), mem_states.2 ⟨rfl, by rwa [mem_closedBall_zero_iff] at hy⟩, rfl⟩, rfl⟩
    rwa [e] at k
  · intro h
    have cont : Continuous fun w => toWeakSpace ℝ (ℝ × X) (1, 0) + w := continuous_const.add continuous_id
    have k := (h.image (WeakSpace.map (ContinuousLinearMap.inr ℝ ℝ X)).continuous).image cont
    have e : (fun w => toWeakSpace ℝ (ℝ × X) (1, 0) + w) '' (WeakSpace.map (ContinuousLinearMap.inr ℝ ℝ X) '' (toWeakSpace ℝ X '' Metric.closedBall 0 1)) =
        toWeakSpace ℝ (ℝ × X) '' (states X).states := by
      have add : ∀ y : X, toWeakSpace ℝ (ℝ × X) (1, 0) + WeakSpace.map (ContinuousLinearMap.inr ℝ ℝ X) (toWeakSpace ℝ X y) = toWeakSpace ℝ (ℝ × X) (1, y) := fun y => by
        have : ((1, y) : ℝ × X) = (1, 0) + (0, y) := Prod.ext (show (1 : ℝ) = 1 + 0 by rw [add_zero]) (show y = 0 + y by rw [zero_add])
        rw [this, map_add]; rfl
      ext w
      constructor
      · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
        exact ⟨(1, y), mem_states.2 ⟨rfl, by rwa [mem_closedBall_zero_iff] at hy⟩, (add y).symm⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨h1, h2⟩ := mem_states.1 hw
        exact ⟨_, ⟨_, ⟨w.2, by rw [mem_closedBall_zero_iff]; exact h2, rfl⟩, rfl⟩, (add w.2).trans (congrArg _ (Prod.ext h1.symm rfl))⟩
    rwa [e] at k

/-- **(e)** (H) holds exactly if the unit ball is weakly compact -/
theorem H_iff : (model dim smooth).H ↔ IsCompact (toWeakSpace ℝ X '' Metric.closedBall 0 1) := by
  have : Nontrivial X := nontrivial_of_dim dim
  rw [← compact_iff]
  constructor
  · intro h
    have := h.compact ⊤ ((plane_iff dim _).2 rfl)
    rwa [face_top] at this
  · intro h
    refine ⟨?_, fun T hT => ?_⟩
    · rw [span_pure]; exact dense_univ
    · rw [(plane_iff dim T).1 hT, face_top]; exact h

end NBall

end ChainLaw
