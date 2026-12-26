import Geometry.Proofs.Planes.Factors

/-!
# Lines of a plane with a transition probability, and the foot maps between them

`Geometry.two_lines`, `Geometry.foot_maps` and `Geometry.foot_chains`.  They are read off from the symmetry
`p(x, y) = p(y, x)`, which is proved in another way.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

/-- the points of `l` -/
abbrev On {L : Type*} [Lattice L] [BoundedOrder L] (l : L) := {x : Point L // x.1 ≤ l}

namespace Ortho

/-! ### The space of a line -/

section space

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- **The space `E_ℓ` of a line** `l`: a real vector space with a symmetric bilinear form that is not
    degenerate, spanned by vectors `β(x)` for the points `x` of `l` with `p(x, y) = (1 + ⟨β(x), β(y)⟩)/2`. -/
structure IsLineSpace (p : Point L → L → ℝ) (l : L) {E : Type*} [AddCommGroup E] [Module ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (β : On l → E) : Prop where
  symm : ∀ e f, B e f = B f e
  nondeg : ∀ e, (∀ f, B e f = 0) → e = 0
  span : Submodule.span ℝ (Set.range β) = ⊤
  val : ∀ x y : On l, p x.1 y.1.1 = (1 + B (β x) (β y)) / 2

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `F_{ℓ,u}`: the vectors orthogonal to `β(u)` -/
def lineF (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (e : E) : Submodule ℝ E := LinearMap.ker (B.flip e)

theorem mem_lineF {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {e v : E} : v ∈ lineF B e ↔ B v e = 0 := Iff.rfl

/-- **the chart** `z_{ℓ,u}(x) = (β(x) - c β(u))/(1 + c)` with `c = ⟨β(x), β(u)⟩` -/
def lineZ {l : L} (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (β : On l → E) (u x : On l) : E := (1 + B (β x) (β u))⁻¹ • (β x - B (β x) (β u) • β u)

end space

/-! ### Linear maps from families of vectors -/

section families

variable {ι E E' : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E']

/-- a map of a spanning family is linear if it respects the relations -/
theorem exists_linear {v : ι → E} (span : Submodule.span ℝ (Set.range v) = ⊤) {w : ι → E'}
    (rel : ∀ c : ι →₀ ℝ, Finsupp.linearCombination ℝ v c = 0 → Finsupp.linearCombination ℝ w c = 0) : ∃ T : E →ₗ[ℝ] E', ∀ i, T (v i) = w i := by
  have sur : Function.Surjective (Finsupp.linearCombination ℝ v) := LinearMap.range_eq_top.1 (by rw [Finsupp.range_linearCombination, span])
  let e := (Finsupp.linearCombination ℝ v).quotKerEquivOfSurjective sur
  let T := (LinearMap.ker (Finsupp.linearCombination ℝ v)).liftQ (Finsupp.linearCombination ℝ w) fun c hc => rel c hc
  refine ⟨T ∘ₗ e.symm.toLinearMap, fun i => ?_⟩
  have h : e (Submodule.Quotient.mk (Finsupp.single i 1)) = v i := by
    show Finsupp.linearCombination ℝ v (Finsupp.single i 1) = v i
    rw [Finsupp.linearCombination_single, one_smul]
  show T (e.symm (v i)) = w i
  rw [← h, LinearEquiv.symm_apply_apply]
  show Finsupp.linearCombination ℝ w (Finsupp.single i 1) = w i
  rw [Finsupp.linearCombination_single, one_smul]

/-- a vector that pairs to zero with a spanning family is zero -/
theorem pair_zero {C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} (nd : ∀ e, (∀ f, C e f = 0) → e = 0) {t : ι → E} (sp : Submodule.span ℝ (Set.range t) = ⊤) {e : E} (he : ∀ i, C e (t i) = 0) : e = 0 := by
  refine nd e fun f => ?_
  have : f ∈ Submodule.span ℝ (Set.range t) := by rw [sp]; exact Submodule.mem_top
  have le : Submodule.span ℝ (Set.range t) ≤ LinearMap.ker (C e) := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact he i)
  exact le this

/-- **two spanning families with the same products are isometric**, for forms that are not degenerate -/
theorem exists_isometry {B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ} {B' : E' →ₗ[ℝ] E' →ₗ[ℝ] ℝ} (nd : ∀ e, (∀ f, B e f = 0) → e = 0) (nd' : ∀ e, (∀ f, B' e f = 0) → e = 0) {v : ι → E} {w : ι → E'}
    (span : Submodule.span ℝ (Set.range v) = ⊤) (span' : Submodule.span ℝ (Set.range w) = ⊤) (eq : ∀ i j, B (v i) (v j) = B' (w i) (w j)) :
    ∃ A : E ≃ₗ[ℝ] E', (∀ i, A (v i) = w i) ∧ ∀ e f, B' (A e) (A f) = B e f := by
  have pair : ∀ (c : ι →₀ ℝ) (j : ι), B (Finsupp.linearCombination ℝ v c) (v j) = B' (Finsupp.linearCombination ℝ w c) (w j) := by
    intro c j
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, map_sum, map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, eq]
  have r1 : ∀ c : ι →₀ ℝ, Finsupp.linearCombination ℝ v c = 0 → Finsupp.linearCombination ℝ w c = 0 := fun c hc =>
    pair_zero nd' span' fun j => by rw [← pair, hc, map_zero, LinearMap.zero_apply]
  have r2 : ∀ c : ι →₀ ℝ, Finsupp.linearCombination ℝ w c = 0 → Finsupp.linearCombination ℝ v c = 0 := fun c hc =>
    pair_zero nd span fun j => by rw [pair, hc, map_zero, LinearMap.zero_apply]
  obtain ⟨T, hT⟩ := exists_linear span r1
  obtain ⟨T', hT'⟩ := exists_linear span' r2
  have e1 : T' ∘ₗ T = LinearMap.id := LinearMap.ext_on_range span fun i => by show T' (T (v i)) = v i; rw [hT, hT']
  have e2 : T ∘ₗ T' = LinearMap.id := LinearMap.ext_on_range span' fun i => by show T (T' (w i)) = w i; rw [hT', hT]
  refine ⟨LinearEquiv.ofLinearMap T T' e2 e1, hT, ?_⟩
  -- the forms agree on the family, so everywhere
  have key : B'.compl₁₂ T T = B := by
    refine LinearMap.ext_on_range span fun i => LinearMap.ext_on_range span fun j => ?_
    show B' (T (v i)) (T (v j)) = _
    rw [hT, hT, eq]
  intro e f
  exact congrArg (fun C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ => C e f) key

end families

namespace IsPlane

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} {p : Point L → L → ℝ} (h : O.IsPlane)

/-! ### Partners and feet -/

include h in
theorem partner_atom {l : L} (hl : IsCoatom l) {x : Point L} (hx : x.1 ≤ l) : IsAtom (l ⊓ O.perp x.1) :=
  h.meet l _ hl (O.perp_atom x.2) fun e => O.point_ne (x := x) (hx.trans e.le)

/-- the partner of a point on a line -/
def mate {l : L} (hl : IsCoatom l) (x : On l) : On l := ⟨⟨_, h.partner_atom hl x.2⟩, inf_le_left⟩

theorem mate_val {l : L} (hl : IsCoatom l) (x : On l) : (h.mate hl x).1.1 = l ⊓ O.perp x.1.1 := rfl

/-- a point of `g` is not orthogonal to `m`, if `g` and `m` are not perpendicular -/
theorem _root_.ChainLaw.Ortho.not_perp_of {g m : L} (hm : IsCoatom m) (n : ¬ O.perp m ≤ g) (x : On g) : ¬ x.1.1 ≤ O.perp m := fun k =>
  n (((((O.perp_coatom hm).le_iff.1 k).resolve_left x.1.2.1).symm).le.trans x.2)

/-- **the foot map** `x ↦ (x ∨ m^⊥) ∧ m` from the points of `g` to those of `m` -/
def step {g m : L} (hm : IsCoatom m) (n : ¬ O.perp m ≤ g) (x : On g) : On m := ⟨⟨_, h.regular.feet.atom x.1 m (Ortho.not_perp_of hm n x)⟩, inf_le_right⟩

theorem step_val {g m : L} (hm : IsCoatom m) (n : ¬ O.perp m ≤ g) (x : On g) : (h.step hm n x).1.1 = O.foot x.1.1 m := rfl

theorem on_ext {l : L} {x y : On l} (e : x.1.1 = y.1.1) : x = y := Subtype.ext (Subtype.ext e)

variable (hp : O.IsTransition p)

include hp

/-- `p(x, a) + p(x, a') = 1` for a point `x` of the line of `a` and its partner `a'` -/
theorem mate_add {l : L} (hl : IsCoatom l) (x a : On l) : p x.1 a.1.1 + p x.1 (h.mate hl a).1.1 = 1 := by
  have o : a.1.1 ≤ O.perp (h.mate hl a).1.1 := O.perp_le.1 inf_le_right
  rw [← hp.sup h.regular.feet x.1 o, mate_val, h.regular.feet.mod.split a.2]
  exact (hp.one_iff _ _).2 x.2

theorem mate_mate {l : L} (hl : IsCoatom l) (x : On l) : h.mate hl (h.mate hl x) = x := by
  refine Subtype.ext (point_le ?_)
  refine (hp.one_iff _ _).1 ?_
  have h1 := h.mate_add hp hl (h.mate hl (h.mate hl x)) x
  have h2 : p (h.mate hl (h.mate hl x)).1 (h.mate hl x).1.1 = 0 := (hp.zero_iff _ _).2 inf_le_right
  linarith

theorem p_mate {l : L} (hl : IsCoatom l) (x a : On l) : p (h.mate hl x).1 a.1.1 = p x.1 (h.mate hl a).1.1 := by
  have h1 := h.mate_add hp hl a x
  have h2 := h.mate_add hp hl x a
  rw [h.symm hp, h.symm hp x.1 a.1] at *
  linarith

theorem p_self (x : Point L) : p x x.1 = 1 := (hp.one_iff x x.1).2 le_rfl

/-- `p(x, y) = p(x, m) p(x_m, y)` for `y` on `m` -/
theorem p_step {g m : L} (hm : IsCoatom m) (n : ¬ O.perp m ≤ g) (x : On g) (y : On m) : p x.1 y.1.1 = p x.1 m * p (h.step hm n x).1 y.1.1 :=
  hp.chain x.1 m y.1.1 y.2 (Ortho.not_perp_of hm n x) _ rfl

theorem p_line_pos {g m : L} (hm : IsCoatom m) (n : ¬ O.perp m ≤ g) (x : On g) : 0 < p x.1 m :=
  lt_of_le_of_ne (hp.nonneg _ _) fun k => Ortho.not_perp_of hm n x ((hp.zero_iff _ _).1 k.symm)

/-- **the way back**: the foot map from `m` to `g`, taken between partners, undoes the one from `g` to `m` -/
theorem step_back {g m : L} (hg : IsCoatom g) (hm : IsCoatom m) (n : ¬ O.perp m ≤ g) (n' : ¬ O.perp g ≤ m) (x : On g) :
    h.mate hg (h.step hg n' (h.mate hm (h.step hm n x))) = x := by
  refine Subtype.ext (point_le ((hp.one_iff _ _).1 ?_))
  set y := h.step hm n x with hy
  set z := h.step hg n' (h.mate hm y) with hz
  have h0 : p (h.mate hm y).1 x.1.1 = 0 := by
    rw [h.symm hp, h.p_step hp hm n x (h.mate hm y), ← hy, h.symm hp y.1]
    rw [(hp.zero_iff (h.mate hm y).1 y.1.1).2 inf_le_right, mul_zero]
  have h1 := h.p_step hp hg n' (h.mate hm y) x
  rw [h0, ← hz] at h1
  have h2 : p z.1 x.1.1 = 0 := (mul_eq_zero.1 h1.symm).resolve_left (p_line_pos hp hg n' _).ne'
  have h3 := h.mate_add hp hg x z
  rw [h.symm hp x.1 z.1, h2, zero_add, h.symm hp] at h3
  exact h3

end IsPlane

end Ortho

end ChainLaw
