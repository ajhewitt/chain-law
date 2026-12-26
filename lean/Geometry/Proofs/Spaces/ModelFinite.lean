import Geometry.Proofs.Spaces.ModelStates

/-!
# A model on a space of finite dimension has a state space of finite dimension

The state space `W` has finite dimension if the propositions are the subspaces of a space `V` of
finite dimension `n ≥ 3`.  To begin with, let the scalars of `V` be `ℝ`, `ℂ` or `ℍ`.  By the parallelogram law
every state has the weights of a sum of pure states, and there is only one such sum.  The map to it is an
operation that is the identity on the pure states, so by Axiom 7 it is the identity.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

universe u v w

namespace ChainLaw

namespace Postulate

open StateSpace Herm Herm.Closed Scalars

section finite

variable {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Herm D V}
  {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}
  (S : HilData H K) (A : Postulate M (Herm.Closed.ortho H)) (F : H.FitsAll A.p S.φ) (dim : 3 ≤ Module.rank Dᵐᵒᵖ V)

include F dim in
/-- the parallelogram law for the pure states -/
theorem pst_par (u v : Hil S) : pst S A (u + v) + pst S A (u - v) = (2 : ℝ) • pst S A u + (2 : ℝ) • pst S A v := by
  have fg := (span_fg (D := D) (S.out u)).sup (span_fg (D := D) (S.out v))
  set Q : H.Closed := ofFG _ fg with hQ
  have fin : FiniteDimensional Dᵐᵒᵖ Q.1 := Submodule.fg_iff_finiteDimensional _ |>.1 fg
  have uQ : S.out u ∈ Q.1 := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have vQ : S.out v ∈ Q.1 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  rw [← sub_eq_zero]
  set κ := pst S A (u + v) + pst S A (u - v) - ((2 : ℝ) • pst S A u + (2 : ℝ) • pst S A v) with hκ
  have fix : A.π Q κ = κ := by
    rw [hκ, map_sub, map_add, map_add, map_smul, map_smul, π_pst_of_mem S A uQ, π_pst_of_mem S A vQ, π_pst_of_mem S A (v := u + v) (Q.1.add_mem uQ vQ),
      π_pst_of_mem S A (v := u - v) (Q.1.sub_mem uQ vQ)]
  rw [← fix]
  refine filter_of_wt S A (pair_ne_top S dim _ _) fun y _ => ?_
  rw [hκ, map_sub, map_add, map_add, map_smul, map_smul, wt_pst S A F, wt_pst S A F, wt_pst S A F, wt_pst S A F, S.ip_add_right, S.ip_sub_right, smul_eq_mul, smul_eq_mul]
  have h := norm_mix (S.ip y u) (S.ip y v) (t := 1) one_ne_zero
  -- the parallelogram law in `K`
  have par : ∀ a b : K, ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    intro a b
    refine Scalars.real_inj (K := K) ?_
    rw [map_add, map_add, map_mul, map_mul, ← star_mul_self', ← star_mul_self', ← star_mul_self', ← star_mul_self', star_add, star_sub, map_ofNat]
    noncomm_ring
  rw [par]; ring

/-- the pure state of a multiple -/
theorem pst_scale (v : Hil S) (k : K) : pst S A (S.rm.rt k v) = ‖k‖ ^ 2 • pst S A v := by
  by_cases h : v = 0
  · rw [h, map_zero, pst_zero, smul_zero]
  by_cases k0 : k = 0
  · rw [k0, map_zero, LinearMap.zero_apply, pst_zero, norm_zero]; simp
  have ψ0 : S.ψ k ≠ 0 := fun e => k0 (by rw [← S.φψ k, e, map_zero])
  have h1 : S.out v ≠ 0 := h
  have h' : S.out (S.rm.rt k v) ≠ 0 := smul_ne h1 ψ0
  have e : cline H (S.out (S.rm.rt k v)) h' = cline H (S.out v) h1 := cline_smul h1 ψ0
  rw [pst_ne S A h', pst_ne S A h1, e, S.rm.norm, smul_smul]; congr 1; ring

variable [FiniteDimensional ℝ K] [fin : FiniteDimensional Dᵐᵒᵖ V]

include F dim fin in
/-- **a combination of pure states is determined by its weights** -/
theorem eq_zero_of_wt {κ : W} (mem : κ ∈ Submodule.span ℝ M.pure) (h : ∀ u : Hil S, wt S A u κ = 0) : κ = 0 := by
  refine effects_separate (M := M) fun g hg => ?_
  obtain ⟨l, -, hl⟩ := S.sum_of_squares (N := fun v => g (pst S A v))
    (fun u v => by have := congrArg g (pst_par S A F dim u v); simpa only [map_add, map_smul, smul_eq_mul] using this) (B := 1)
    (fun v => by
      have b := hg _ (pst_cone S A v)
      rw [e_pst] at b
      rw [abs_of_nonneg b.1, one_mul]; exact b.2)
    (fun v k => by show g _ = _; rw [pst_scale, map_smul, smul_eq_mul]) _ (⊤ : Submodule Dᵐᵒᵖ V) rfl fun v _ => (hg _ (pst_cone S A v)).1
  -- so `g` is a sum of weights on the pure states
  have key : ∀ κ ∈ Submodule.span ℝ M.pure, g κ = (l.map fun v => wt S A v κ).sum := by
    intro κ mem
    induction mem using Submodule.span_induction with
    | mem α hα =>
      obtain ⟨x, rfl⟩ := A.exists_st hα
      obtain ⟨v, hv, rfl⟩ := exists_cline x
      have n0 : ‖S.inj v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
      have h1 := hl (S.inj v) Submodule.mem_top
      have h2 : (l.map fun u => ‖S.ip (S.inj v) u‖ ^ 2) = l.map fun u => wt S A u (pst S A (S.inj v)) := List.map_congr_left fun u _ => by
        rw [wt_pst S A F, S.ip_symm u, Scalars.norm_star]
      rw [h2] at h1
      have p : pst S A (S.inj v) = ‖S.inj v‖ ^ 2 • A.st (cline H v hv) := pst_ne S A (v := S.inj v) hv
      have h1 : g (pst S A (S.inj v)) = (l.map fun u => wt S A u (pst S A (S.inj v))).sum := h1
      rw [p, map_smul, smul_eq_mul] at h1
      have h3 : (l.map fun u => wt S A u (‖S.inj v‖ ^ 2 • A.st (cline H v hv))).sum = ‖S.inj v‖ ^ 2 * (l.map fun u => wt S A u (A.st (cline H v hv))).sum := by
        rw [← List.sum_map_mul_left]
        exact congrArg List.sum (List.map_congr_left fun u _ => by rw [map_smul, smul_eq_mul])
      rw [h3] at h1
      exact mul_left_cancel₀ n0 h1
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, ha, hb, ← List.sum_map_add]
      exact congrArg List.sum (List.map_congr_left fun u _ => (map_add _ _ _).symm)
    | smul r a _ ha =>
      rw [map_smul, ha, smul_eq_mul, ← List.sum_map_mul_left]
      exact congrArg List.sum (List.map_congr_left fun u _ => by rw [map_smul, smul_eq_mul])
  rw [key κ mem, show (l.map fun v => wt S A v κ) = l.map fun _ => (0 : ℝ) from List.map_congr_left fun v _ => h v]
  simp

include F dim fin in
/-- **the pure states span the state space** -/
theorem span_pure : Submodule.span ℝ M.pure = ⊤ := by
  -- every state has the weights of a sum of pure states
  have ex₁ : ∀ α ∈ M.cone, ∃ β ∈ Submodule.span ℝ M.pure, β ∈ M.cone ∧ ∀ u : Hil S, wt S A u β = wt S A u α := by
    intro α hα
    obtain ⟨l, -, hl⟩ := S.sum_of_squares (N := fun v => wt S A v α) (fun u v => wt_par S A F dim u v α) (B := M.e α) (fun v => (wt_bound S A v hα).2) (fun v k => wt_scale S A v k α)
      _ (⊤ : Submodule Dᵐᵒᵖ V) rfl fun v _ => (wt_bound S A v hα).1
    refine ⟨(l.map (pst S A)).sum, list_sum_mem fun u hu => ?_, ?_, fun u => ?_⟩
    · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hu; exact pst_span S A v
    · have : ∀ l : List (Hil S), (l.map (pst S A)).sum ∈ M.cone := fun l => by
        induction l with
        | nil => exact M.zero_mem
        | cons a l ih => rw [List.map_cons, List.sum_cons]; exact M.add_mem (pst_cone S A a) ih
      exact this l
    · rw [map_list_sum, List.map_map, hl u Submodule.mem_top]
      exact congrArg List.sum (List.map_congr_left fun v _ => wt_pst S A F u v)
  have ex : ∀ w : W, ∃ β ∈ Submodule.span ℝ M.pure, ∀ u : Hil S, wt S A u β = wt S A u w := by
    intro w
    obtain ⟨a, ha, b, hb, rfl, -⟩ := M.norm_lt (w := w) (r := ‖w‖ + 1) (by linarith)
    obtain ⟨a', m1, -, h1⟩ := ex₁ a ha
    obtain ⟨b', m2, -, h2⟩ := ex₁ b hb
    exact ⟨a' - b', Submodule.sub_mem _ m1 m2, fun u => by rw [map_sub, map_sub, h1, h2]⟩
  -- there is only one
  have un : ∀ {a b : W}, a ∈ Submodule.span ℝ M.pure → b ∈ Submodule.span ℝ M.pure → (∀ u : Hil S, wt S A u a = wt S A u b) → a = b := by
    intro a b ha hb h
    exact sub_eq_zero.1 (eq_zero_of_wt S A F dim (Submodule.sub_mem _ ha hb) fun u => by rw [map_sub, h, sub_self])
  choose g hg1 hg2 using ex
  let φ : W →ₗ[ℝ] W :=
    { toFun := g
      map_add' := fun a b => un (hg1 _) (Submodule.add_mem _ (hg1 a) (hg1 b)) fun u => by rw [hg2, map_add, map_add, hg2, hg2]
      map_smul' := fun r a => un (hg1 _) (Submodule.smul_mem _ _ (hg1 a)) fun u => by rw [hg2, map_smul, RingHom.id_apply, map_smul, hg2] }
  have cone : ∀ α ∈ M.cone, φ α ∈ M.cone := by
    intro α hα
    obtain ⟨β, m, c, h⟩ := ex₁ α hα
    have : g α = β := un (hg1 α) m fun u => by rw [hg2, h]
    show g α ∈ M.cone
    rw [this]; exact c
  have intens : ∀ w : W, M.e (φ w) = M.e w := by
    intro w
    have z : A.eff ⊤ (φ w - w) = 0 := by
      have f' : FiniteDimensional Dᵐᵒᵖ (⊤ : H.Closed).1 := Module.Finite.equiv (Submodule.topEquiv (R := Dᵐᵒᵖ) (M := V)).symm
      refine eff_zero_of_atoms A _ ⊤ rfl fun y _ => ?_
      obtain ⟨u, hu, rfl⟩ := exists_cline y
      have := hg2 w (S.inj u)
      rw [← sub_eq_zero, ← map_sub, wt_ne S A (v := S.inj u) hu] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.2 hu))
    rw [A.eff_top, map_sub, sub_eq_zero] at z; exact z
  have op : M.IsOperation φ := ⟨cone, fun w _ => (intens w).le⟩
  have idp : ∀ α ∈ M.pure, φ α = α := fun α hα => un (hg1 α) (Submodule.subset_span hα) fun u => hg2 α u
  have one : M.IsOperation (LinearMap.id : W →ₗ[ℝ] W) := ⟨fun _ h => h, fun _ _ => le_rfl⟩
  have eq : φ = LinearMap.id := (A.eq_filter_top op idp).trans (A.eq_filter_top one fun _ _ => rfl).symm
  refine eq_top_iff.2 fun w _ => ?_
  have : g w = w := congrArg (fun f : W →ₗ[ℝ] W => f w) eq
  rw [← this]; exact hg1 w

include F dim fin in
/-- **the state space has finite dimension**: its elements are given by their weights, and these are quadratic
    forms on a real space of finite dimension -/
theorem finite_dim : FiniteDimensional ℝ W := by
  have fX : FiniteDimensional ℝ (Hil S) := by
    obtain ⟨R, fR, hR⟩ := S.exists_real (Q := (⊤ : Submodule Dᵐᵒᵖ V)) (Module.finite_def.1 fin)
    have : R = ⊤ := Submodule.eq_top_iff'.2 fun v => (hR v).2 Submodule.mem_top
    rw [this] at fR
    exact Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := Hil S))
  let N : W →ₗ[ℝ] Hil S → ℝ :=
    { toFun := fun κ u => wt S A u κ
      map_add' := fun a b => funext fun u => map_add _ _ _
      map_smul' := fun r a => funext fun u => by rw [map_smul]; rfl }
  let Diag : (Hil S →ₗ[ℝ] Hil S →ₗ[ℝ] ℝ) →ₗ[ℝ] Hil S → ℝ :=
    { toFun := fun B y => B y y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective N := by
    refine (injective_iff_map_eq_zero N).2 fun κ hκ => ?_
    exact eq_zero_of_wt S A F dim (by rw [span_pure S A F dim]; exact Submodule.mem_top) fun u => congrFun hκ u
  -- the weights of a pure state are the values of a bilinear form
  have rl : ∀ (r : ℝ) (y v : Hil S), S.ip (r • y) v = r • S.ip y v := fun r y v => by rw [← S.rt_real, S.rt_ip, Scalars.star_real, ← Algebra.smul_def]
  have st : ∀ (r : ℝ) (x : K), star (r • x) = r • star x := fun r x => by
    rw [Algebra.smul_def, StarMul.star_mul, Scalars.star_real, ← Algebra.commutes, ← Algebra.smul_def]
  have form : ∀ v : Hil S, ∃ B, Diag B = fun y => ‖S.ip y v‖ ^ 2 := fun v =>
    ⟨LinearMap.mk₂ ℝ (fun y z => re (S.ip y v * star (S.ip z v))) (fun y y' z => by rw [S.ip_add_left, add_mul, re_add]) (fun r y z => by rw [rl, smul_mul_assoc, re_smul, smul_eq_mul])
      (fun y z z' => by rw [S.ip_add_left, star_add, mul_add, re_add]) (fun r y z => by rw [rl, st, mul_smul_comm, re_smul, smul_eq_mul]), funext fun y => re_mul_star _⟩
  have rg : ∀ κ : W, N κ ∈ LinearMap.range Diag := by
    intro κ
    have mem : κ ∈ Submodule.span ℝ M.pure := by rw [span_pure S A F dim]; exact Submodule.mem_top
    induction mem using Submodule.span_induction with
    | mem α hα =>
      obtain ⟨x, rfl⟩ := A.exists_st hα
      obtain ⟨v, hv, rfl⟩ := exists_cline x
      have n0 : ‖S.inj v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
      have p : pst S A (S.inj v) = ‖S.inj v‖ ^ 2 • A.st (cline H v hv) := pst_ne S A (v := S.inj v) hv
      obtain ⟨B, hB⟩ := form (S.inj v)
      refine ⟨(‖S.inj v‖ ^ 2)⁻¹ • B, ?_⟩
      have e : N (pst S A (S.inj v)) = Diag B := by rw [hB]; exact funext fun u => wt_pst S A F u _
      rw [p, map_smul] at e
      rw [map_smul, ← e, smul_smul, inv_mul_cancel₀ n0, one_smul]
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  exact FiniteDimensional.of_injective (N.codRestrict (LinearMap.range Diag) rg) fun a b h => inj (congrArg Subtype.val h)

end finite

end Postulate

end ChainLaw
