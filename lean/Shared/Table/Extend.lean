import Shared.Table.System

/-!
# From the changes along one state to all changes

A linear map of `N_a` that multiplies lengths by a number, and commutes with
the products of projections, extends to all changes and commutes with all the projections `pr v`
(`extend`), in one way (`unique`).  The imaginary unit is the case that `Answers.hilbert_space` needs
(`exists_I`), the multiplications from the right are the one that `Answers.from_premise1` needs.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw.Sys

variable {X : Type*} {T : Table X} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {c : X} (S : Sys T c E)

/-- Every state can be moved to the line of `a` and `d`. -/
theorem reduce {a d v : X} (ha : T.p a c = 0) (hd : T.p d c = 0) (had : T.p a d = 0)
    (hv : T.p v c = 0) : ∃ v' : X, T.p v' a + T.p v' d = 1 ∧ ∃ μ : ℝ,
      (∀ u, T.p u a + T.p u d = 1 →
        S.pr u * (S.pr v * S.pr a) = μ • (S.pr u * (S.pr v' * S.pr a))) ∧
      ∀ u, T.p u a + T.p u d = 1 →
        S.pr a * (S.pr v * S.pr u) = μ • (S.pr a * (S.pr v' * S.pr u)) := by
  by_cases on : T.p v a + T.p v d = 1
  · exact ⟨v, on, 1, fun u _ => (one_smul _ _).symm, fun u _ => (one_smul _ _).symm⟩
  by_cases hva : T.p v a = 0
  · refine ⟨a, by rw [T.self, had, add_zero], 0, fun u _ => ?_, fun u _ => ?_⟩
    · rw [S.nul hv ha (T.symm0 hva)]; simp
    · rw [← mul_assoc, S.nul ha hv hva]; simp
  obtain ⟨s, sa, sd, hs, hlt, hall⟩ := T.line_rem had on
  have sc : T.p s c = 0 := by
    have k := hall c (T.symm0 ha) (T.symm0 hd)
    rw [hv] at k
    exact (mul_eq_zero.1 k.symm).resolve_left (by intro q; linarith)
  have hvs : v ≠ s := T.ne_of_ne hva sa
  have as := T.symm0 sa
  have ds := T.symm0 sd
  set w := T.lv s v with hw
  have ws : T.p w s = 0 := T.lv_perp hvs
  have wc : T.p w c = 0 := T.perp_lv hvs (T.symm0 sc) hv
  have k1 := T.single hvs as
  have k2 := T.single hvs ds
  have pos : 1 - T.p v s ≠ 0 := by have := T.lt_one hvs; intro k; linarith
  have won : T.p w a + T.p w d = 1 := by
    refine mul_left_cancel₀ pos ?_
    rw [mul_add, ← k1, ← k2, hs]; ring
  have von : T.p v w + T.p v s = 1 := by rw [hw, T.p_lv hvs]; ring
  have us : ∀ u, T.p u a + T.p u d = 1 → T.p u c = 0 ∧ S.pr u * S.pr s = 0 ∧
      S.pr s * S.pr u = 0 := by
    intro u hu
    have uc := perp_of ha hd had hu
    have usz := (T.line_iff had u).1 hu s sa sd
    exact ⟨uc, S.nul uc sc usz, S.nul sc uc (T.symm0 usz)⟩
  have l1 := S.line wc sc ws von
  have l2 := S.line' wc sc ws von
  have aon : T.p a a + T.p a d = 1 := by rw [T.self, had, add_zero]
  obtain ⟨_, as0, sa0⟩ := us a aon
  refine ⟨w, won, T.p w v, fun u hu => ?_, fun u hu => ?_⟩
  · obtain ⟨uc, us0, su0⟩ := us u hu
    have e1 : S.pr v * S.pr a = S.pr v * (S.pr w * S.pr a) := by
      conv_lhs => rw [← l1]
      rw [add_mul, mul_assoc, mul_assoc, sa0, mul_zero, add_zero]
    have e2 : S.pr u * S.pr v = S.pr u * (S.pr w * S.pr v) := by
      conv_lhs => rw [← l2]
      rw [mul_add, ← mul_assoc (S.pr u) (S.pr s), us0, zero_mul, add_zero]
    calc S.pr u * (S.pr v * S.pr a) = (S.pr u * S.pr v) * S.pr a := by rw [mul_assoc]
      _ = S.pr u * (S.pr w * (S.pr v * S.pr a)) := by rw [e2]; simp only [mul_assoc]
      _ = S.pr u * (S.pr w * (S.pr v * (S.pr w * S.pr a))) := by rw [e1]
      _ = _ := by rw [S.sand wc hv, mul_smul_comm]
  · obtain ⟨uc, us0, su0⟩ := us u hu
    have e1 : S.pr v * S.pr u = S.pr v * (S.pr w * S.pr u) := by
      conv_lhs => rw [← l1]
      rw [add_mul, mul_assoc, mul_assoc, su0, mul_zero, add_zero]
    have e2 : S.pr a * S.pr v = S.pr a * (S.pr w * S.pr v) := by
      conv_lhs => rw [← l2]
      rw [mul_add, ← mul_assoc (S.pr a) (S.pr s), as0, zero_mul, add_zero]
    calc S.pr a * (S.pr v * S.pr u) = (S.pr a * S.pr v) * S.pr u := by rw [mul_assoc]
      _ = S.pr a * (S.pr w * (S.pr v * S.pr u)) := by rw [e2]; simp only [mul_assoc]
      _ = S.pr a * (S.pr w * (S.pr v * (S.pr w * S.pr u))) := by rw [e1]
      _ = _ := by rw [S.sand wc hv, mul_smul_comm]

/-- If the products along the line of `a` and `g` are in a space `V` of maps, so are those along the
    line of `a` and `d`, for any `d` that `g` does not exclude. -/
theorem transfer {a d g : X} (ha : T.p a c = 0) (hd : T.p d c = 0) (hg : T.p g c = 0)
    (had : T.p a d = 0) (hag : T.p a g = 0) (hdg : T.p d g ≠ 0)
    {V : Submodule ℝ (Module.End ℝ E)} (hP : S.pr a ∈ V)
    (num : ∀ u v, T.p u a + T.p u g = 1 → T.p v a + T.p v g = 1 →
      S.pr a * (S.pr u * (S.pr v * S.pr a)) ∈ V) :
    ∀ u v, T.p u a + T.p u d = 1 → T.p v a + T.p v d = 1 →
      S.pr a * (S.pr u * (S.pr v * S.pr a)) ∈ V := by
  intro u v hu hv
  have uc := perp_of ha hd had hu
  have vc := perp_of ha hd had hv
  have ag := S.nul ha hg (T.symm0 hag)
  have ga := S.nul hg ha hag
  have gon : T.p g a + T.p g g = 1 := by rw [T.self, T.symm0 hag, zero_add]
  -- by way of `d` is, up to a number, by way of `g`
  have e1 : S.pr d = (T.p d g)⁻¹ • (S.pr d * (S.pr g * S.pr d)) := by
    rw [S.pr_mul hd hg, smul_smul, inv_mul_cancel₀ hdg, one_smul]
  have e2 : S.pr u * (S.pr d * S.pr g) = S.pr u * S.pr g := by
    conv_rhs => rw [← S.line ha hd had hu]
    rw [add_mul, mul_assoc, mul_assoc, ag, mul_zero, zero_add]
  have e3 : S.pr g * (S.pr d * S.pr v) = S.pr g * S.pr v := by
    conv_rhs => rw [← S.line' ha hd had hv]
    rw [mul_add, ← mul_assoc (S.pr g) (S.pr a), ga, zero_mul, zero_add]
  have e4 : S.G a d u v = (T.p d g)⁻¹ •
      ((S.pr a * (S.pr u * S.pr g)) * (S.pr g * (S.pr v * S.pr a))) := by
    calc S.G a d u v = S.pr a * (S.pr u * (((T.p d g)⁻¹ • (S.pr d * (S.pr g * S.pr d))) *
          (S.pr v * S.pr a))) := by rw [← e1]; rfl
      _ = (T.p d g)⁻¹ • ((S.pr a * (S.pr u * (S.pr d * S.pr g))) *
          ((S.pr g * (S.pr d * S.pr v)) * S.pr a)) := by
            simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, S.idem' hg]
      _ = _ := by rw [e2, e3]; simp only [mul_assoc]
  obtain ⟨u', hu', μ, _, h1⟩ := S.reduce ha hg hag uc
  obtain ⟨v', hv', ν, h2, _⟩ := S.reduce ha hg hag vc
  have hu'c := perp_of ha hg hag hu'
  have e5 : S.G a d u v = ((T.p d g)⁻¹ * (μ * ν)) • S.G a g u' v' := by
    rw [e4, h1 g gon, h2 g gon]
    unfold G
    simp only [smul_mul_assoc, mul_smul_comm, mul_assoc, S.idem' hg, smul_smul]
    congr 1; ring
  have e6 : S.G a g u' v' = S.pr a * (S.pr u' * (S.pr v' * S.pr a)) +
      (-(T.p a u' * T.p a v')) • S.pr a := by
    rw [S.C_eq ha hg hag hu'c hv']; module
  rw [S.C_eq ha hd had uc hv, e5, e6]
  exact V.add_mem (V.smul_mem _ hP)
    (V.smul_mem _ (V.add_mem (num u' v' hu' hv') (V.smul_mem _ hP)))

/-- So all the products are in `V`. -/
theorem all_in {a b : X} (ha : T.p a c = 0) (hb : T.p b c = 0) (hab : T.p a b = 0)
    {V : Submodule ℝ (Module.End ℝ E)} (hP : S.pr a ∈ V)
    (num : ∀ u v, T.p u a + T.p u b = 1 → T.p v a + T.p v b = 1 →
      S.pr a * (S.pr u * (S.pr v * S.pr a)) ∈ V) :
    ∀ u v, T.p u c = 0 → T.p v c = 0 → S.pr a * (S.pr u * (S.pr v * S.pr a)) ∈ V := by
  have every : ∀ d, T.p d c = 0 → T.p a d = 0 → ∀ u v, T.p u a + T.p u d = 1 →
      T.p v a + T.p v d = 1 → S.pr a * (S.pr u * (S.pr v * S.pr a)) ∈ V := by
    intro d hd had
    by_cases hdb : T.p d b = 0
    · obtain ⟨g, hg, hgb, hgd⟩ := T.third (T.symm0 hdb)
      have gc := perp_of hb hd (T.symm0 hdb) hg
      have hag : T.p a g = 0 := (T.line_iff (T.symm0 hdb) g).1 hg a hab had
      exact S.transfer ha hd gc had hag (fun k => hgd (T.symm0 k)) hP
        (S.transfer ha gc hb hag hab hgb hP num)
    · exact S.transfer ha hd hb had hab hdb hP num
  intro u v hu hv
  by_cases hua : u = a
  · subst hua
    rw [S.idem' ha, S.pr_mul ha hv]; exact V.smul_mem _ hP
  by_cases h0 : T.p u a = 0
  · rw [← mul_assoc, S.nul ha hu h0, zero_mul]
    exact V.zero_mem
  have da0 : T.p (T.lv a u) a = 0 := T.lv_perp hua
  have hd : T.p (T.lv a u) c = 0 := T.perp_lv hua (T.symm0 ha) hu
  have on : T.p u a + T.p u (T.lv a u) = 1 := by rw [T.p_lv hua]; ring
  obtain ⟨v', hv', μ, h1, _⟩ := S.reduce ha hd (T.symm0 da0) hv
  rw [h1 u on, mul_smul_comm]
  exact V.smul_mem _ (every _ hd (T.symm0 da0) u v' on hv')

/-- For two states that exclude one another and a third state of their line, with its opposite. -/
theorem pair_sum {a u : X} (ha : T.p a c = 0) (hu : T.p u c = 0) (hua : T.p u a = 0) :
    ∃ g g', T.p g c = 0 ∧ T.p g' c = 0 ∧ T.p a g ≠ 0 ∧ T.p a g' ≠ 0 ∧ T.p g u ≠ 0 ∧
      S.pr u = S.pr g + S.pr g' - S.pr a := by
  have hau := T.symm0 hua
  obtain ⟨g, hg, hga, hgu⟩ := T.third hau
  have gc := perp_of ha hu hau hg
  obtain ⟨g', h1, _, h3⟩ := T.opp hau hg
  have hg' := (h3 g').1 (by rw [T.self, T.symm0 h1, zero_add])
  have g'c := perp_of ha hu hau hg'
  have hsum := (h3 a).2 (by rw [T.self, hau, add_zero])
  have usum := (h3 u).2 (by rw [T.self, hua, zero_add])
  have l1 := S.line' gc g'c h1 hsum
  have l2 := S.line' gc g'c h1 usum
  have l3 := S.line ha hu hau hg
  have l4 := S.line ha hu hau hg'
  have hag' : T.p a g' ≠ 0 := by
    intro k
    rw [k, add_zero] at hsum
    have := T.eq_of_one hsum
    subst this
    exact hgu hau
  refine ⟨g, g', gc, g'c, fun k => hga (T.symm0 k), hag', hgu, ?_⟩
  have e : S.pr a + S.pr u = S.pr g + S.pr g' := by
    calc S.pr a + S.pr u = (S.pr g * S.pr a + S.pr g' * S.pr a) +
          (S.pr g * S.pr u + S.pr g' * S.pr u) := by rw [l1, l2]
      _ = (S.pr g * S.pr a + S.pr g * S.pr u) + (S.pr g' * S.pr a + S.pr g' * S.pr u) := by abel
      _ = _ := by rw [l3, l4]
  rw [← e]; abel

include S in
/-- The projections of two states give the same number, in either order. -/
theorem p_comm {a v : X} (ha : T.p a c = 0) (hv : T.p v c = 0) (hva : T.p v a ≠ 0) :
    T.p v a = T.p a v := by
  by_cases hz : S.pr v = 0
  · exfalso
    obtain ⟨x, hx, hxc, hx0⟩ := S.nu_ne hv
    exact hx0 (by rw [← S.pr_nu hv hx hxc, hz]; rfl)
  · have h3 : S.pr v * (S.pr a * (S.pr v * S.pr a)) = T.p v a • (S.pr v * S.pr a) := by
      rw [S.sand hv ha]
    have h4 : S.pr v * (S.pr a * (S.pr v * S.pr a)) = T.p a v • (S.pr v * S.pr a) := by
      rw [S.pr_mul ha hv, mul_smul_comm]
    have h5 : (T.p v a - T.p a v) • (S.pr v * S.pr a) = 0 := by
      rw [sub_smul, ← h3, ← h4, sub_self]
    rcases smul_eq_zero.1 h5 with h6 | h6
    · linarith
    · exfalso
      have h7 := S.pr_mul hv ha
      rw [← mul_assoc, h6, zero_mul] at h7
      exact (smul_ne_zero hva hz) h7.symm

/-- The vectors `pr v ω` with `ω` along `a` span everything. -/
theorem span_all {a : X} (ha : T.p a c = 0) (g : E) :
    g ∈ Submodule.span ℝ {w | ∃ v, T.p v c = 0 ∧ ∃ x, S.pr v (S.pr a x) = w} := by
  set M := Submodule.span ℝ {w | ∃ v, T.p v c = 0 ∧ ∃ x, S.pr v (S.pr a x) = w} with hM
  have mem1 : ∀ v, T.p v c = 0 → T.p a v ≠ 0 → ∀ ω, S.pr v ω ∈ M := by
    intro v hv hav ω
    have hva : T.p v a ≠ 0 := fun k => hav (T.symm0 k)
    have h1 : S.pr v (S.pr a (S.pr v ω)) = T.p v a • S.pr v ω :=
      congrArg (fun A : Module.End ℝ E => A ω) (S.pr_mul hv ha)
    have h2 : S.pr v ω = (T.p v a)⁻¹ • S.pr v (S.pr a (S.pr v ω)) := by
      rw [h1, smul_smul, inv_mul_cancel₀ hva, one_smul]
    rw [h2]
    exact M.smul_mem _ (Submodule.subset_span ⟨v, hv, _, rfl⟩)
  refine Submodule.span_le.2 ?_ (S.top g)
  rintro _ ⟨x, hxc, hne, rfl⟩
  have vc : T.p (T.lv c x) c = 0 := T.lv_perp hne
  have on : T.p x c + T.p x (T.lv c x) = 1 := by rw [T.p_lv hne]; ring
  have fix := S.pr_nu vc on hxc
  by_cases hav : T.p a (T.lv c x) = 0
  · obtain ⟨g, g', gc, g'c, h1, h2, _, h4⟩ := S.pair_sum ha vc (T.symm0 hav)
    have e : S.nu x = S.pr g (S.nu x) + S.pr g' (S.nu x) - S.pr a (S.nu x) := by
      conv_lhs => rw [← fix, h4]
      rfl
    rw [e]
    exact M.sub_mem (M.add_mem (mem1 g gc h1 _) (mem1 g' g'c h2 _))
      (mem1 a ha (by rw [T.self]; exact one_ne_zero) _)
  · rw [← fix]; exact mem1 _ vc hav _

/-- A linear map is known from its values at the vectors `pr v ω` with `ω` along `a`. -/
theorem test {a : X} (ha : T.p a c = 0) {A B : Module.End ℝ E}
    (h : ∀ v, T.p v c = 0 → ∀ x, A (S.pr v (S.pr a x)) = B (S.pr v (S.pr a x))) : A = B := by
  ext g
  refine Submodule.span_induction (p := fun g _ => A g = B g) ?_ ?_ ?_ ?_ (S.span_all ha g)
  · rintro _ ⟨v, hv, x, rfl⟩; exact h v hv x
  · rw [map_zero, map_zero]
  · intro x y _ _ h1 h2; rw [map_add, map_add, h1, h2]
  · intro r x _ h1; rw [map_smul, map_smul, h1]

/-- Two maps that commute with all the projections are the same if they are along `a`. -/
theorem unique {a : X} (ha : T.p a c = 0) {A B : Module.End ℝ E}
    (hA : ∀ v, T.p v c = 0 → A * S.pr v = S.pr v * A)
    (hB : ∀ v, T.p v c = 0 → B * S.pr v = S.pr v * B) (h : A * S.pr a = B * S.pr a) : A = B := by
  refine S.test ha fun v hv x => ?_
  have h1 : A (S.pr v (S.pr a x)) = S.pr v (A (S.pr a x)) :=
    congrArg (fun C : Module.End ℝ E => C (S.pr a x)) (hA v hv)
  have h2 : B (S.pr v (S.pr a x)) = S.pr v (B (S.pr a x)) :=
    congrArg (fun C : Module.End ℝ E => C (S.pr a x)) (hB v hv)
  have h3 : A (S.pr a x) = B (S.pr a x) := congrArg (fun C : Module.End ℝ E => C x) h
  rw [h1, h2, h3]

/-- Let `J` be a linear map of the changes along `a` that multiplies inner products by
    the number `κ` and commutes with all the products of projections.  It extends to all changes, and
    the extension commutes with all the projections. -/
theorem extend {a : X} (ha : T.p a c = 0) {J : Module.End ℝ E} {κ : ℝ} (PJ : S.pr a * J = J)
    (JP : J * S.pr a = J) (iso : ∀ x y, ⟪J x, J y⟫_ℝ = κ * ⟪S.pr a x, S.pr a y⟫_ℝ)
    (com : ∀ u v, T.p u c = 0 → T.p v c = 0 →
      J * (S.pr a * (S.pr u * (S.pr v * S.pr a))) =
        S.pr a * (S.pr u * (S.pr v * S.pr a)) * J) :
    ∃ I : Module.End ℝ E, (∀ x y, ⟪I x, I y⟫_ℝ = κ * ⟪x, y⟫_ℝ) ∧
      (∀ v, T.p v c = 0 → I * S.pr v = S.pr v * I) ∧ I * S.pr a = J := by
  classical
  have aJ : ∀ x, S.pr a (J x) = J x := fun x => congrArg (fun A : Module.End ℝ E => A x) PJ
  have Ja : ∀ x, J (S.pr a x) = J x := fun x => congrArg (fun A : Module.End ℝ E => A x) JP
  have fixa : ∀ x, S.pr a (S.pr a x) = S.pr a x := fun x =>
    congrArg (fun A : Module.End ℝ E => A x) (S.idem ha)
  let ι := {v : X // T.p v c = 0}
  let S₁ : (ι →₀ E) →ₗ[ℝ] E := Finsupp.lsum ℝ fun v : ι => (S.pr v.1 * S.pr a : Module.End ℝ E)
  let S₂ : (ι →₀ E) →ₗ[ℝ] E := Finsupp.lsum ℝ fun v : ι => (S.pr v.1 * J : Module.End ℝ E)
  have s1 : ∀ (v : ι) (x : E), S₁ (Finsupp.single v x) = S.pr v.1 (S.pr a x) := by
    intro v x; simp [S₁]
  have s2 : ∀ (v : ι) (x : E), S₂ (Finsupp.single v x) = S.pr v.1 (J x) := by
    intro v x; simp [S₂]
  have iso2 : ∀ x y, ⟪S₂ x, S₂ y⟫_ℝ = κ * ⟪S₁ x, S₁ y⟫_ℝ := by
    intro x y
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x x' h1 h2 => rw [map_add, map_add, inner_add_left, inner_add_left, h1, h2]; ring
    | single u ω =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y y' h1 h2 => rw [map_add, map_add, inner_add_right, inner_add_right, h1, h2]; ring
      | single v ω' =>
        rw [s1, s1, s2, s2, S.adj u.2, S.adj u.2]
        have e1 : S.pr a (S.pr u.1 (S.pr v.1 (S.pr a (J ω')))) =
            J (S.pr a (S.pr u.1 (S.pr v.1 (S.pr a ω')))) :=
          (congrArg (fun A : Module.End ℝ E => A ω') (com u.1 v.1 u.2 v.2)).symm
        rw [← aJ ω, S.adj ha, ← aJ ω', e1, iso, fixa, S.adj ha ω, S.adj ha ω, fixa]
  have onto : ∀ g, ∃ x, S₁ x = g := by
    intro g
    refine Submodule.span_induction (p := fun g _ => ∃ x, S₁ x = g) ?_ ?_ ?_ ?_ (S.span_all ha g)
    · rintro _ ⟨v, hv, x, rfl⟩; exact ⟨Finsupp.single ⟨v, hv⟩ x, s1 _ _⟩
    · exact ⟨0, map_zero _⟩
    · rintro _ _ _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨x + y, map_add _ _ _⟩
    · rintro r _ _ ⟨x, rfl⟩; exact ⟨r • x, map_smul _ _ _⟩
  have surj : LinearMap.range S₁ = ⊤ := LinearMap.range_eq_top.2 onto
  obtain ⟨R, hR⟩ := S₁.exists_rightInverse_of_surjective surj
  have ker : ∀ x, S₁ x = 0 → S₂ x = 0 := by
    intro x hx
    rw [← inner_self_eq_zero (𝕜 := ℝ), iso2, hx, inner_zero_left, mul_zero]
  let I : Module.End ℝ E := S₂.comp R
  have hI : ∀ x, I (S₁ x) = S₂ x := by
    intro x
    have h0 : S₁ (R (S₁ x) - x) = 0 := by
      have := congrArg (fun A : E →ₗ[ℝ] E => A (S₁ x)) hR
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [map_sub, this, sub_self]
    have := ker _ h0
    rw [map_sub, sub_eq_zero] at this
    exact this
  have hIv : ∀ v, T.p v c = 0 → ∀ x, I (S.pr v (S.pr a x)) = S.pr v (J x) := by
    intro v hv x
    have := hI (Finsupp.single ⟨v, hv⟩ x)
    rwa [s1, s2] at this
  have com1 : ∀ u, T.p u c = 0 → T.p a u ≠ 0 → I * S.pr u = S.pr u * I := by
    intro u hu hau
    refine S.test ha fun v hv x => ?_
    show I (S.pr u (S.pr v (S.pr a x))) = S.pr u (I (S.pr v (S.pr a x)))
    rw [hIv v hv]
    -- `pr u` is a multiple of `pr u * pr a * pr u`
    have e1 : ∀ z, T.p u a • S.pr u z = S.pr u (S.pr a (S.pr u z)) := by
      intro z
      have := congrArg (fun A : Module.End ℝ E => A z) (S.pr_mul hu ha)
      simp only [Module.End.mul_apply, LinearMap.smul_apply] at this
      exact this.symm
    have hua : T.p u a ≠ 0 := fun k => hau (T.symm0 k)
    refine smul_right_injective E hua ?_
    show T.p u a • I (S.pr u (S.pr v (S.pr a x))) = T.p u a • S.pr u (S.pr v (J x))
    rw [← map_smul, e1, e1, hIv u hu]
    congr 1
    -- along `a`
    have h1 : J (S.pr a (S.pr u (S.pr v (S.pr a x)))) =
        S.pr a (S.pr u (S.pr v (S.pr a (J x)))) :=
      congrArg (fun A : Module.End ℝ E => A x) (com u v hu hv)
    rw [← Ja, h1, aJ]
  have comI : ∀ u, T.p u c = 0 → I * S.pr u = S.pr u * I := by
    intro u hu
    by_cases hau : T.p a u = 0
    · obtain ⟨g, g', gc, g'c, h1, h2, _, h4⟩ := S.pair_sum ha hu (T.symm0 hau)
      rw [h4, mul_sub, mul_add, sub_mul, add_mul, com1 g gc h1, com1 g' g'c h2,
        com1 a ha (by rw [T.self]; exact one_ne_zero)]
    · exact com1 u hu hau
  refine ⟨I, fun x y => ?_, comI, ?_⟩
  · obtain ⟨x, rfl⟩ := onto x
    obtain ⟨y, rfl⟩ := onto y
    rw [hI, hI, iso2]
  · ext z
    show I (S.pr a z) = J z
    have := hIv a ha z
    rw [fixa, aJ] at this
    exact this

include S in
/-- What holds of the changes along `a` holds of those along `v`, if it goes from one state to
    another that does not exclude it. -/
theorem spread {a : X} (ha : T.p a c = 0) {Pr : X → Prop} (base : Pr a)
    (go : ∀ v w, T.p v c = 0 → T.p w c = 0 → T.p w v ≠ 0 → Pr v → Pr w) :
    ∀ v, T.p v c = 0 → Pr v := by
  intro v hv
  by_cases hva : T.p v a = 0
  · obtain ⟨g, g', gc, _, h1, _, h3, _⟩ := S.pair_sum ha hv hva
    exact go g v gc hv (fun k => h3 (T.symm0 k)) (go a g ha gc (fun k => h1 (T.symm0 k)) base)
  · exact go a v ha hv hva base

/-- **What the proof of `Answers.hilbert_space` takes from this.** -/
theorem exists_I {a b : X} (ha : T.p a c = 0) (hb : T.p b c = 0) (hab : T.p a b = 0)
    (comm : ∀ u v w z, T.p u a + T.p u b = 1 → T.p v a + T.p v b = 1 →
      T.p w a + T.p w b = 1 → T.p z a + T.p z b = 1 →
      (S.pr a * (S.pr u * (S.pr v * S.pr a))) * (S.pr a * (S.pr w * (S.pr z * S.pr a))) =
      (S.pr a * (S.pr w * (S.pr z * S.pr a))) * (S.pr a * (S.pr u * (S.pr v * S.pr a))))
    (some : ∃ u v, T.p u a + T.p u b = 1 ∧ T.p v a + T.p v b = 1 ∧
      S.pr a * (S.pr u * (S.pr v * S.pr a)) ≠ S.pr a * (S.pr v * (S.pr u * S.pr a))) :
    ∃ I : Module.End ℝ E, I * I = -1 ∧ (∀ x y, ⟪I x, I y⟫_ℝ = ⟪x, y⟫_ℝ) ∧
      (∀ v, T.p v c = 0 → I * S.pr v = S.pr v * I) ∧
      ∀ v, T.p v c = 0 → ∀ ω ω', S.pr v ω = ω → ω ≠ 0 → S.pr v ω' = ω' →
        ω' ∈ Submodule.span ℝ {ω, I ω} := by
  obtain ⟨J, JJ, PJ, JP, Jadj, num0⟩ := S.exists_J ha hb hab comm some
  -- `J` commutes with all the products
  let V : Submodule ℝ (Module.End ℝ E) :=
    { carrier := {A | J * A = A * J}
      zero_mem' := by show J * 0 = 0 * J; rw [mul_zero, zero_mul]
      add_mem' := fun {A B} h1 h2 => by
        show J * (A + B) = (A + B) * J
        rw [mul_add, add_mul, show J * A = A * J from h1, show J * B = B * J from h2]
      smul_mem' := fun r A h1 => by
        show J * (r • A) = (r • A) * J
        rw [mul_smul_comm, smul_mul_assoc, show J * A = A * J from h1] }
  have com := S.all_in ha hb hab (V := V) (show J * S.pr a = S.pr a * J by rw [JP, PJ])
    (fun u v hu hv => by
      obtain ⟨α, β, h⟩ := num0 u v hu hv
      show J * _ = _ * J
      rw [h, mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, JP, PJ])
  have aa : ∀ x, S.pr a (S.pr a x) = S.pr a x := fun x =>
    congrArg (fun A : Module.End ℝ E => A x) (S.idem ha)
  obtain ⟨I, iso, comI, IJ⟩ := S.extend ha (κ := 1) PJ JP (fun x y => by
    have : J (J y) = -S.pr a y := congrArg (fun A : Module.End ℝ E => A y) JJ
    rw [Jadj, this, inner_neg_right, neg_neg, one_mul, S.adj ha, aa]) com
  have iIv : ∀ z, S.pr a z = z → I z = J z := by
    intro z hz
    have := congrArg (fun A : Module.End ℝ E => A z) IJ
    simp only [Module.End.mul_apply, hz] at this
    exact this
  refine ⟨I, ?_, fun x y => by rw [iso, one_mul], comI, ?_⟩
  · refine S.unique ha (fun v hv => ?_) (fun v hv => by rw [neg_one_mul, mul_neg_one]) ?_
    · rw [mul_assoc, comI v hv, ← mul_assoc, comI v hv, mul_assoc]
    · rw [mul_assoc, IJ, ← PJ, ← mul_assoc, IJ, JJ, neg_one_mul]
  · refine S.spread ha (Pr := fun v => ∀ ω ω', S.pr v ω = ω → ω ≠ 0 → S.pr v ω' = ω' →
      ω' ∈ Submodule.span ℝ {ω, I ω}) ?_ ?_
    · intro ω ω' h1 h0 h2
      rw [iIv ω h1]
      exact S.two_dim ha hb hab JJ num0 h1 h0 h2
    · intro v w hv hw hwv h ω ω' h1 h0 h2
      have e : ∀ z, S.pr w z = z → S.pr w (S.pr v z) = T.p w v • z := by
        intro z hz
        have := congrArg (fun A : Module.End ℝ E => A z) (S.pr_mul hw hv)
        simp only [Module.End.mul_apply, LinearMap.smul_apply, hz] at this
        exact this
      have fixv : ∀ z, S.pr v (S.pr v z) = S.pr v z := fun z =>
        congrArg (fun A : Module.End ℝ E => A z) (S.idem hv)
      have n0 : S.pr v ω ≠ 0 := by
        intro k
        have := e ω h1
        rw [k, map_zero] at this
        exact (smul_ne_zero hwv h0) this.symm
      obtain ⟨α, β, h3⟩ := Submodule.mem_span_pair.1 (h _ _ (fixv ω) n0 (fixv ω'))
      have h4 := congrArg (fun z => S.pr w z) h3
      have cI : ∀ z, I (S.pr v z) = S.pr v (I z) := fun z =>
        congrArg (fun A : Module.End ℝ E => A z) (comI v hv)
      have cIw : ∀ z, I (S.pr w z) = S.pr w (I z) := fun z =>
        congrArg (fun A : Module.End ℝ E => A z) (comI w hw)
      have h5 : S.pr w (I ω) = I ω := by rw [← cIw, h1]
      simp only [map_add, map_smul, cI] at h4
      rw [e _ h1, e _ h2, e _ h5] at h4
      rw [Submodule.mem_span_pair]
      refine ⟨α, β, smul_right_injective E hwv ?_⟩
      show T.p w v • (α • ω + β • I ω) = T.p w v • ω'
      rw [← h4]; module

end ChainLaw.Sys
