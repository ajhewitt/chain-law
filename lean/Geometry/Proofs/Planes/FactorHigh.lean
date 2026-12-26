import Shared.Grade.Split
import Shared.Space.TableSpace

/-!
# Tables of height at least four

A table with single exclusion in which the probabilities of at least four outcomes that exclude one another add up
to one is, by the coordinatization in `Shared/Space/TableSpace.lean`, the set of the lines of an anisotropic
Hermitian space of finite dimension that carries a transition probability.
-/

set_option autoImplicit false

noncomputable section

universe u v

open scoped RightActions Quaternion

namespace ChainLaw

/-! ### Hermitian spaces of finite dimension -/

namespace Herm

variable {D V : Type*} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] [FiniteDimensional Dᵐᵒᵖ V] (H : Herm D V)

/-- the lattice of subspaces is orthomodular, and the Sasaki projection of a line is a line or zero -/
theorem feet : H.ortho.Feet where
  mod P Q hQ := by
    refine le_antisymm ?_ (le_inf le_sup_right hQ)
    rintro v ⟨h1, h2⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 h1
    have hq' : q ∈ H.perp P := hQ hq
    have : p ∈ H.perp P := by have := (H.perp P).sub_mem h2 hq'; rwa [add_sub_cancel_right] at this
    rw [H.disj hp this, zero_add]; exact hq
  atom x P hx := by
    obtain ⟨v, hv, rfl⟩ := exists_line x
    obtain ⟨u, hu⟩ := exists_isProj (H := H) P v
    have u0 : u ≠ 0 := fun k => hx ((H.line_perp hv hu).2 k)
    rw [H.foot_line hv u0 hu]; exact (line D u u0).2

omit [FiniteDimensional Dᵐᵒᵖ V] in
theorem atomistic (P Q : Submodule Dᵐᵒᵖ V) (h : ∀ x : Point (Submodule Dᵐᵒᵖ V), x.1 ≤ P → x.1 ≤ Q) : P ≤ Q := fun v hv => by
  by_cases v0 : v = 0
  · rw [v0]; exact Q.zero_mem
  · exact (line_le v0).1 (h (line D v v0) ((line_le v0).2 hv))

omit [FiniteDimensional Dᵐᵒᵖ V] in
/-- an orthogonal basis gives the dimension -/
theorem OrthoBasis.finrank_eq {H : Herm D V} {ι : Type*} [Fintype ι] {b : ι → V} (B : H.OrthoBasis b) :
    Module.finrank Dᵐᵒᵖ V = Fintype.card ι ∧ FiniteDimensional Dᵐᵒᵖ V := by
  classical
  have li : LinearIndependent Dᵐᵒᵖ b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have := B.co_sum (fun j => (g j).unop) i
    have e : ∑ j, b j <• (g j).unop = 0 := by simpa using hg
    rw [e] at this
    have z : H.co (b i) 0 = 0 := by unfold co; rw [H.zero_right, mul_zero]
    rw [z] at this
    exact (MulOpposite.unop_eq_zero_iff _).1 this.symm
  have sp : ⊤ ≤ Submodule.span Dᵐᵒᵖ (Set.range b) := fun v _ => by
    rw [← B.sum v]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let bb := Module.Basis.mk li sp
  exact ⟨Module.finrank_eq_card_basis bb, Module.Finite.of_basis bb⟩

end Herm

/-! ### The subspace of the states -/

namespace IsSpaceOf

variable {X : Type u} {perp : X → X → Prop} {K : Type v} {V : Type u} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] [AddCommGroup V]
    [Module Kᵐᵒᵖ V] {H : Herm K V} {C : Subfield K} {H₀ : AddSubgroup V} {φ : X → V} (S : IsSpaceOf perp H C H₀ φ)

/-- the involution of the smaller division ring -/
@[reducible] def starC : StarRing C where
  star c := ⟨star c.1, S.star_mem c.1 c.2⟩
  star_involutive c := Subtype.ext (star_star c.1)
  star_mul c d := Subtype.ext (star_mul c.1 d.1)
  star_add c d := Subtype.ext (star_add c.1 d.1)

/-- the vectors as a right space over the smaller division ring -/
@[reducible] def modC : Module Cᵐᵒᵖ H₀ where
  smul c h := ⟨h.1 <• (c.unop : K), S.smul_mem h.1 h.2 c.unop c.unop.2⟩
  one_smul h := Subtype.ext (one_smul _ h.1)
  mul_smul c d h := Subtype.ext (by
    show h.1 <• ((d.unop : K) * (c.unop : K)) = (h.1 <• (d.unop : K)) <• (c.unop : K)
    rw [← mul_smul]; rfl)
  smul_zero c := Subtype.ext (smul_zero _)
  smul_add c h k := Subtype.ext (smul_add _ _ _)
  add_smul c d h := Subtype.ext (by
    show h.1 <• ((c.unop : K) + (d.unop : K)) = h.1 <• (c.unop : K) + h.1 <• (d.unop : K)
    rw [← add_smul]; rfl)
  zero_smul h := Subtype.ext (zero_smul _ h.1)

/-- the form on it -/
def hermC : @Herm C H₀ _ S.starC _ S.modC :=
  letI := S.starC
  letI := S.modC
  { form := fun u v => ⟨H.form u.1 v.1, S.form_mem u.1 u.2 v.1 v.2⟩
    add_right := fun u v w => Subtype.ext (H.add_right _ _ _)
    smul_right := fun u v a => Subtype.ext (H.smul_right _ _ _)
    symm := fun u v => Subtype.ext (H.symm _ _)
    aniso := fun v hv => Subtype.ext (H.aniso _ (congrArg Subtype.val hv)) }

end IsSpaceOf

/-- **`L(V)` for an anisotropic Hermitian space of finite dimension at least four that carries a transition
    probability** -/
def Ortho.IsHermitian {F : Type u} [Lattice F] [BoundedOrder F] (O : Ortho F) : Prop :=
  ∃ (D : Type) (V : Type u) (_ : DivisionRing D) (_ : StarRing D) (_ : AddCommGroup V) (_ : Module Dᵐᵒᵖ V) (_ : FiniteDimensional Dᵐᵒᵖ V)
    (H : Herm D V), 4 ≤ Module.finrank Dᵐᵒᵖ V ∧ (∃ p, H.ortho.IsTransition p) ∧ ∃ e : F ≃o Submodule Dᵐᵒᵖ V, ∀ P, e (O.perp P) = H.ortho.perp (e P)

/-- **A table of height at least four is the set of the lines of a Hermitian space.** -/
theorem Table.exists_high {X : Type u} (T : Table X) (sym : ∀ x y, T.p x y = T.p y x) {B : Finset X} (orth : ∀ a ∈ B, ∀ b ∈ B, a ≠ b → T.p a b = 0)
    (sum : ∀ x, ∑ b ∈ B, T.p x b = 1) (card : 4 ≤ B.card) :
    ∃ (D : Type) (V : Type u) (_ : DivisionRing D) (_ : StarRing D) (_ : AddCommGroup V) (_ : Module Dᵐᵒᵖ V) (_ : FiniteDimensional Dᵐᵒᵖ V)
      (H : Herm D V) (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ) (e : X ≃ Point (Submodule Dᵐᵒᵖ V)), 4 ≤ Module.finrank Dᵐᵒᵖ V ∧
        H.ortho.IsTransition p ∧ ∀ x y, p (e x) (e y).1 = T.p x y := by
  classical
  -- four outcomes that exclude one another
  obtain ⟨a, b, c, d, ha, hb, hc, hd, ab, ac, ad, bc, bd, cd⟩ : ∃ a b c d, a ∈ B ∧ b ∈ B ∧ c ∈ B ∧ d ∈ B ∧ a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
    obtain ⟨S, sub, hS⟩ := Finset.exists_subset_card_eq card
    obtain ⟨a, b, c, d, ab, ac, ad, bc, bd, cd, rfl⟩ := Finset.card_eq_four.1 hS
    exact ⟨a, b, c, d, sub (by simp), sub (by simp), sub (by simp), sub (by simp), ab, ac, ad, bc, bd, cd⟩
  have oab := orth a ha b hb ab
  have oac := orth a ha c hc ac
  have oad := orth a ha d hd ad
  have obc := orth b hb c hc bc
  have obd := orth b hb d hd bd
  have ocd := orth c hc d hd cd
  -- the space over `ℝ`, `ℂ` or `ℍ` and the subspace of the states
  have key : ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] [FiniteDimensional ℝ K], T.Rays K →
      ∃ (D : Type) (V : Type u) (_ : DivisionRing D) (_ : StarRing D) (_ : AddCommGroup V) (_ : Module Dᵐᵒᵖ V) (_ : FiniteDimensional Dᵐᵒᵖ V)
        (H : Herm D V) (p : Point (Submodule Dᵐᵒᵖ V) → Submodule Dᵐᵒᵖ V → ℝ) (e : X ≃ Point (Submodule Dᵐᵒᵖ V)), 4 ≤ Module.finrank Dᵐᵒᵖ V ∧
          H.ortho.IsTransition p ∧ ∀ x y, p (e x) (e y).1 = T.p x y := by
    intro K _ _ _ _ _ R
    obtain ⟨V, _, _, H, C, H₀, φ, S, w⟩ := T.exists_space (perp := fun x y => T.p x y = 0) (fun _ _ => Iff.rfl) sym
      ⟨a, b, c, d, oab, oac, oad, obc, obd, ocd⟩ a R
    let := S.starC
    let := S.modC
    let G : Herm C H₀ := S.hermC
    let f : X → H₀ := fun x => ⟨φ x, (S.mem x).1⟩
    have f0 : ∀ x, f x ≠ 0 := fun x k => (S.mem x).2 (congrArg Subtype.val k)
    have Gf : ∀ x y, ((G.form (f x) (f y) : C) : K) = H.form (φ x) (φ y) := fun x y => rfl
    -- the lengths are positive real numbers
    have len : ∀ v : H₀, v ≠ 0 → ∃ r : ℝ, 0 < r ∧ ((G.q v : C) : K) = algebraMap ℝ K r := fun v hv => S.inner v.1 fun k => hv (Subtype.ext k)
    have pos : G.Positive (Subfield.subtype C) := by
      intro v w hv hw
      obtain ⟨r, r0, hr⟩ := len v hv
      obtain ⟨s, s0, hs⟩ := len w hw
      refine ⟨s⁻¹ * r, by positivity, ?_⟩
      show ((G.q w : C) : K)⁻¹ * ((G.q v : C) : K) = _
      rw [hr, hs, ← map_inv₀, ← map_mul]
    have wt : ∀ x y, T.p x y = ‖H.form (φ x) (φ y)‖ ^ 2 / (‖H.q (φ x)‖ * ‖H.q (φ y)‖) := fun x y => (w x y).symm
    -- the outcomes of `B` give an orthogonal basis
    have basis : G.OrthoBasis fun b : B => f b.1 := by
      refine ⟨fun b => f0 _, fun a b ab => Subtype.ext ((S.perp a.1 b.1).1 (orth _ a.2 _ b.2 fun k => ab (Subtype.ext k))), ?_⟩
      -- the coefficients of a sum
      have form0 : ∀ (b : B) (v : H₀), G.form (f b.1) (v - ∑ i : B, f i.1 <• G.co (f i.1) v) = 0 := by
        intro b v
        rw [G.sub_right, Herm.form_sum_right, Finset.sum_eq_single b]
        · rw [G.smul_right]
          show _ - G.q (f b.1) * ((G.q (f b.1))⁻¹ * _) = 0
          rw [mul_inv_cancel_left₀ (G.q_ne (f0 _)), sub_self]
        · intro i _ ib
          have : G.form (f b.1) (f i.1) = 0 := Subtype.ext ((S.perp b.1 i.1).1 (orth _ b.2 _ i.2 fun k => ib (Subtype.ext k).symm))
          rw [G.smul_right, this, zero_mul]
        · intro k; exact absurd (Finset.mem_univ b) k
      -- begin with the outcomes
      have key : ∀ x, ∑ i : B, f i.1 <• G.co (f i.1) (f x) = f x := by
        intro x
        by_contra k
        have u0 : f x - ∑ i : B, f i.1 <• G.co (f i.1) (f x) ≠ 0 := fun j => k (sub_eq_zero.1 j).symm
        set u := f x - ∑ i : B, f i.1 <• G.co (f i.1) (f x) with hu
        -- `u` lies on the ray of some outcome, which excludes every outcome of `B`
        obtain ⟨z, c, -, hz⟩ := S.ray u.1 u.2 fun j => u0 (Subtype.ext j)
        have zb : ∀ b ∈ B, T.p z b = 0 := by
          intro b hb
          have h1 := congrArg Subtype.val (form0 ⟨b, hb⟩ (f x))
          have h1 : H.form (φ b) u.1 = 0 := h1
          rw [hz, H.smul_right] at h1
          have c0 : c ≠ 0 := fun j => u0 (Subtype.ext (by rw [hz, j]; simp))
          have := (S.perp b z).2 ((mul_eq_zero.1 h1).resolve_right c0)
          exact T.symm0 this
        have := sum z
        rw [Finset.sum_eq_zero zb] at this
        exact zero_ne_one this
      intro v
      by_cases v0 : v = 0
      · have z : ∀ i : B, G.co (f i.1) (0 : H₀) = 0 := fun i => by unfold Herm.co; rw [G.zero_right, mul_zero]
        rw [v0]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [z]; simp
      · obtain ⟨x, c, hc, hx⟩ := S.ray v.1 v.2 fun j => v0 (Subtype.ext j)
        have e : v = f x <• (⟨c, hc⟩ : C) := Subtype.ext hx
        have co : ∀ i : B, G.co (f i.1) v = G.co (f i.1) (f x) * ⟨c, hc⟩ := fun i => by rw [e]; unfold Herm.co; rw [G.smul_right, mul_assoc]
        calc ∑ i : B, f i.1 <• G.co (f i.1) v = (∑ i : B, f i.1 <• G.co (f i.1) (f x)) <• (⟨c, hc⟩ : C) := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [co, MulOpposite.op_mul, mul_smul]
          _ = v := by rw [key x, ← e]
    obtain ⟨dim, fin⟩ := basis.finrank_eq
    have dim4 : 4 ≤ Module.finrank Cᵐᵒᵖ H₀ := by rw [dim, Fintype.card_coe]; exact card
    have : Nontrivial H₀ := ⟨f a, 0, f0 a⟩
    obtain ⟨p, born, tr⟩ := pos.exists_transition
    -- the outcomes are the lines
    let e : X → Point (Submodule Cᵐᵒᵖ H₀) := fun x => line C (f x) (f0 x)
    have val : ∀ x y, p (e x) (e y).1 = T.p x y := by
      intro x y
      have h1 := born (f x) (f0 x) (e y).1 _ (G.isProj_line (f0 y) (f x))
      obtain ⟨r, r0, hr⟩ := len (f x) (f0 x)
      obtain ⟨s, s0, hs⟩ := len (f y) (f0 y)
      have hr' : H.q (φ x) = algebraMap ℝ K r := hr
      have hs' : H.q (φ y) = algebraMap ℝ K s := hs
      refine Scalars.real_inj (K := K) (h1.trans ?_)
      rw [wt, hr', hs', norm_algebraMap', norm_algebraMap', Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos r0, abs_of_pos s0]
      show ((G.q (f x) : C) : K)⁻¹ * ((G.q (f y <• G.co (f y) (f x)) : C) : K) = _
      have q1 : ((G.q (f y <• G.co (f y) (f x)) : C) : K) = star (((G.co (f y) (f x)) : C) : K) * ((G.q (f y) : C) : K) * ((G.co (f y) (f x) : C) : K) := by
        rw [G.q_smul]; rfl
      have q2 : ((G.co (f y) (f x) : C) : K) = algebraMap ℝ K s⁻¹ * H.form (φ y) (φ x) := by
        show ((G.q (f y) : C) : K)⁻¹ * _ = _; rw [hs, map_inv₀]; rfl
      rw [q1, q2, hr, hs, StarMul.star_mul, Scalars.star_real, ← map_inv₀]
      have m : star (H.form (φ y) (φ x)) * H.form (φ y) (φ x) = algebraMap ℝ K (‖H.form (φ x) (φ y)‖ ^ 2) := by
        rw [Scalars.star_mul_self', H.symm (φ x) (φ y), Scalars.norm_star]
      have cm : ∀ (r : ℝ) (z : K), algebraMap ℝ K r * z = z * algebraMap ℝ K r := fun r z => Algebra.commutes r z
      have g : ∀ (a t : ℝ) (z w : K), algebraMap ℝ K a * (z * (algebraMap ℝ K t * w)) = algebraMap ℝ K (a * t) * (z * w) := fun a t z w => by
        rw [map_mul, ← mul_assoc z, ← cm t z]; simp only [mul_assoc]
      calc algebraMap ℝ K r⁻¹ * (star (H.form (φ y) (φ x)) * algebraMap ℝ K s⁻¹ * algebraMap ℝ K s * (algebraMap ℝ K s⁻¹ * H.form (φ y) (φ x)))
          = algebraMap ℝ K r⁻¹ * (star (H.form (φ y) (φ x)) * (algebraMap ℝ K (s⁻¹ * s * s⁻¹) * H.form (φ y) (φ x))) := by
            rw [map_mul, map_mul]; simp only [mul_assoc]
        _ = algebraMap ℝ K (r⁻¹ * (s⁻¹ * s * s⁻¹)) * (star (H.form (φ y) (φ x)) * H.form (φ y) (φ x)) := by
            exact g _ _ _ _
        _ = _ := by
            rw [m, ← map_mul]
            congr 1; field_simp
    have inj : Function.Injective e := by
      intro x y h
      have h1 := val x y
      rw [h, (tr.one_iff _ _).2 le_rfl] at h1
      exact T.eq_of_one h1.symm
    have sur : Function.Surjective e := by
      intro P
      obtain ⟨v, hv, rfl⟩ := exists_line P
      obtain ⟨x, c, hc, hx⟩ := S.ray v.1 v.2 fun j => hv (Subtype.ext j)
      have c0 : (⟨c, hc⟩ : C) ≠ 0 := fun j => hv (Subtype.ext (by rw [hx, show c = 0 from congrArg Subtype.val j]; simp))
      have ev : v = f x <• (⟨c, hc⟩ : C) := Subtype.ext hx
      refine ⟨x, ?_⟩
      have := line_smul (D := C) (f0 x) c0
      show line C (f x) (f0 x) = _
      rw [← this]; congr 1; exact ev.symm
    exact ⟨C, H₀, inferInstance, S.starC, inferInstance, S.modC, fin, G, p, Equiv.ofBijective e ⟨inj, sur⟩, dim4, tr, val⟩
  rcases T.kinds oab oac obc with k | k | k | ⟨-, k⟩
  · exact key k
  · exact key k
  · exact key k
  · exact absurd (T.symm0 ocd) (k d oad obd)

end ChainLaw
