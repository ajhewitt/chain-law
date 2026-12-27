import Geometry.Proofs.States.Tests

/-!
# Frames: pure states that exclude one another

Pure states that exclude one another belong to a *frame*, whose tests add to the intensity (`exists_frame`), and every linear
form is a combination of the tests of a frame (`spectral`).  From there on the probabilities are symmetric.  Then every vector is
a combination of the pure states of a frame (`decompose`), the probabilities are those of an inner product (`form`), and a no is
an orthogonal projection (`no_symm`).
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw.StateSpace.Tests

universe w

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {T : M.Tests}

variable (T) in
/-- the test for `x`, as a linear form -/
def hat (x : W) : W →ₗ[ℝ] ℝ := (T.test x).toLinearMap

theorem hat_apply (x v : W) : T.hat x v = T.test x v := rfl

theorem hat_self {x : W} (hx : x ∈ M.pure) : T.hat x x = 1 := T.sure x hx

theorem hat_nonneg {x v : W} (hx : x ∈ M.pure) (hv : v ∈ M.cone) : 0 ≤ T.hat x v := T.test_nonneg hx hv

theorem no_mem {x v : W} (hx : x ∈ M.pure) (hv : v ∈ M.cone) : T.no x v ∈ M.cone := T.maps x hx v hv

variable [FiniteDimensional ℝ W]

theorem hat_no {x : W} (hx : x ∈ M.pure) : T.hat x ∘ₗ T.no x = 0 := T.test_no hx

theorem form_no {x : W} (hx : x ∈ M.pure) {b : W →ₗ[ℝ] ℝ} (hb : ∀ v ∈ M.cone, 0 ≤ b v) (h : b x = 0) : b ∘ₗ T.no x = b := T.forms hx hb h

theorem u_no {x : W} (hx : x ∈ M.pure) : M.e.toLinearMap ∘ₗ T.no x = M.e.toLinearMap - T.hat x := T.e_no hx

/-! ### States that exclude one another -/

variable (T) in
/-- pure states that exclude one another -/
def Excl (t : Finset W) : Prop := (∀ x ∈ t, x ∈ M.pure) ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → T.hat x y = 0

theorem Excl.sub {t s : Finset W} (ht : T.Excl t) (h : s ⊆ t) : T.Excl s :=
  ⟨fun x hx => ht.1 x (h hx), fun x hx y hy => ht.2 x (h hx) y (h hy)⟩

theorem hat_sum {t : Finset W} (ht : T.Excl t) (c : W → ℝ) {y : W} (hy : y ∈ t) : T.hat y (∑ x ∈ t, c x • x) = c y := by
  rw [map_sum, Finset.sum_eq_single_of_mem y hy fun x hx hne => ?_]
  · rw [map_smul, hat_self (ht.1 y hy), smul_eq_mul, mul_one]
  · rw [map_smul, ht.2 y hy x hx hne.symm, smul_zero]

theorem sum_hat {t : Finset W} (ht : T.Excl t) (c : W → ℝ) {y : W} (hy : y ∈ t) : (∑ x ∈ t, c x • T.hat x) y = c y := by
  rw [LinearMap.sum_apply, Finset.sum_eq_single_of_mem y hy fun x hx hne => ?_]
  · rw [LinearMap.smul_apply, hat_self (ht.1 y hy), smul_eq_mul, mul_one]
  · rw [LinearMap.smul_apply, ht.2 x hx y hy hne, smul_zero]

theorem card_le {t : Finset W} (ht : T.Excl t) : t.card ≤ Module.finrank ℝ W := by
  classical
  have : LinearIndependent ℝ (fun x : t => (x : W)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h : ∑ x ∈ t, (fun x => if hx : x ∈ t then g ⟨x, hx⟩ else 0) x • x = 0 := by
      rw [← hg, ← Finset.sum_coe_sort t]
      exact Finset.sum_congr rfl fun x _ => by simp
    have h2 := hat_sum ht (fun x => if hx : x ∈ t then g ⟨x, hx⟩ else 0) i.2
    rw [h, map_zero] at h2
    simpa using h2.symm
  simpa using this.fintype_card_le_finrank

/-- a form that some noes leave as it is, as a combination of the forms of other states -/
theorem greedy (n : ℕ) : ∀ (s : Finset W) (h : W →ₗ[ℝ] ℝ), T.Excl s → (∀ x ∈ s, h ∘ₗ T.no x = h) →
    Module.finrank ℝ W ≤ s.card + n → ∃ (t : Finset W) (c : W → ℝ), s ⊆ t ∧ T.Excl t ∧ (∀ x ∈ s, c x = 0) ∧
      h = ∑ y ∈ t, c y • T.hat y := by
  classical
  induction n with
  | zero =>
    intro s h hs hh hn
    rcases eq_or_ne h 0 with rfl | h0
    · exact ⟨s, fun _ => 0, subset_rfl, hs, fun _ _ => rfl, by simp⟩
    · exfalso
      obtain ⟨y, hy, hy0, hmax⟩ := exists_max_abs (M := M) h0
      have hxy : ∀ x ∈ s, T.hat x y = 0 := fun x hx => by
        have h1 := hmax _ (no_mem (T := T) (hs.1 x hx) hy.1.1)
        have h2 := LinearMap.congr_fun (hh x hx) y
        rw [LinearMap.comp_apply] at h2
        rw [h2, T.weight x (hs.1 x hx) y (pure_cone hy), pure_e hy, ← hat_apply] at h1
        have h4 : 0 < |h y| := abs_pos.2 hy0
        have h5 := hat_nonneg (T := T) (hs.1 x hx) hy.1.1
        nlinarith
      have hys : y ∉ s := fun h => by have := hxy y h; rw [hat_self hy] at this; exact one_ne_zero this
      have hs' : T.Excl (insert y s) := ⟨fun x hx => (Finset.mem_insert.1 hx).elim (fun h => h ▸ hy) (hs.1 x), fun a ha b hb hab => by
        rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
        · exact absurd rfl hab
        · exact T.excl hy (hs.1 b hb') (hxy b hb')
        · exact hxy a ha'
        · exact hs.2 a ha' b hb' hab⟩
      have := card_le hs'
      rw [Finset.card_insert_of_notMem hys] at this
      omega
  | succ n ih =>
    intro s h hs hh hn
    rcases eq_or_ne h 0 with rfl | h0
    · exact ⟨s, fun _ => 0, subset_rfl, hs, fun _ _ => rfl, by simp⟩
    · obtain ⟨y, hy, hy0, hmax⟩ := exists_max_abs (M := M) h0
      have hxy : ∀ x ∈ s, T.hat x y = 0 := fun x hx => by
        have h1 := hmax _ (no_mem (T := T) (hs.1 x hx) hy.1.1)
        have h2 := LinearMap.congr_fun (hh x hx) y
        rw [LinearMap.comp_apply] at h2
        rw [h2, T.weight x (hs.1 x hx) y (pure_cone hy), pure_e hy, ← hat_apply] at h1
        have h4 : 0 < |h y| := abs_pos.2 hy0
        have h5 := hat_nonneg (T := T) (hs.1 x hx) hy.1.1
        nlinarith
      have hys : y ∉ s := fun h => by have := hxy y h; rw [hat_self hy] at this; exact one_ne_zero this
      have hs' : T.Excl (insert y s) := ⟨fun x hx => (Finset.mem_insert.1 hx).elim (fun h => h ▸ hy) (hs.1 x), fun a ha b hb hab => by
        rcases Finset.mem_insert.1 ha with rfl | ha' <;> rcases Finset.mem_insert.1 hb with rfl | hb'
        · exact absurd rfl hab
        · exact T.excl hy (hs.1 b hb') (hxy b hb')
        · exact hxy a ha'
        · exact hs.2 a ha' b hb' hab⟩
      -- what remains of the form behind the no to `y`
      have hrest : h - h y • T.hat y = h ∘ₗ T.no y := by
        rcases lt_or_gt_of_ne hy0 with hneg | hpos
        · have h1 := form_no (T := T) hy (b := h - h y • M.e.toLinearMap) (fun v hv => by
            have := hmax v hv
            rw [abs_of_neg hneg] at this
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]
            nlinarith [neg_abs_le (h v)]) (by simp [hy.1.2])
          rw [LinearMap.sub_comp, LinearMap.smul_comp, u_no hy] at h1
          linear_combination (norm := module) (-1 : ℝ) • h1
        · have h1 := form_no (T := T) hy (b := h y • M.e.toLinearMap - h) (fun v hv => by
            have := hmax v hv
            rw [abs_of_pos hpos] at this
            simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.coe_coe]
            nlinarith [le_abs_self (h v)]) (by simp [hy.1.2])
          rw [LinearMap.sub_comp, LinearMap.smul_comp, u_no hy] at h1
          linear_combination (norm := module) h1
      obtain ⟨t, c, hst, ht, hc, e⟩ := ih (insert y s) (h - h y • T.hat y) hs' (fun x hx => by
        rcases Finset.mem_insert.1 hx with rfl | hx'
        · rw [hrest, LinearMap.comp_assoc]
          congr 1
          exact LinearMap.ext fun v => LinearMap.congr_fun (T.no_twice hy) v
        · rw [LinearMap.sub_comp, LinearMap.smul_comp, hh x hx', form_no (hs.1 x hx') (fun v hv => hat_nonneg hy hv)
            (T.excl hy (hs.1 x hx') (hxy x hx'))]) (by rw [Finset.card_insert_of_notMem hys]; omega)
      have hyt : y ∈ t := hst (Finset.mem_insert_self y s)
      refine ⟨t, Function.update c y (h y), (Finset.subset_insert y s).trans hst, ht, fun x hx => ?_, ?_⟩
      · rw [Function.update_of_ne (fun h : x = y => hys (h ▸ hx))]
        exact hc x (Finset.mem_insert_of_mem hx)
      · rw [← Finset.add_sum_erase t _ hyt] at e ⊢
        rw [hc y (Finset.mem_insert_self y s), zero_smul, zero_add] at e
        rw [Function.update_self, Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)], ← e]
        abel

/-- states that exclude one another belong to a frame -/
theorem exists_frame {s : Finset W} (hs : T.Excl s) :
    ∃ t, s ⊆ t ∧ T.Excl t ∧ M.e.toLinearMap = ∑ y ∈ t, T.hat y := by
  classical
  obtain ⟨t, c, hst, ht, hc, e⟩ := greedy (Module.finrank ℝ W) s (M.e.toLinearMap - ∑ x ∈ s, T.hat x) hs (fun x hx => by
    have hx' := hs.1 x hx
    have hsum : (∑ y ∈ s, T.hat y) ∘ₗ T.no x = ∑ y ∈ s, T.hat y ∘ₗ T.no x := LinearMap.ext fun v => by
      simp only [LinearMap.comp_apply, LinearMap.sum_apply]
    rw [LinearMap.sub_comp, u_no hx', hsum, ← Finset.add_sum_erase s _ hx, ← Finset.add_sum_erase s _ hx, hat_no hx', zero_add,
      Finset.sum_congr rfl fun y hy => ?_, sub_sub]
    have hys := Finset.mem_of_mem_erase hy
    exact form_no hx' (fun v hv => hat_nonneg (hs.1 y hys) hv) (hs.2 y hys x hx (Finset.ne_of_mem_erase hy))) (by omega)
  -- the coefficients at the new states are one
  refine ⟨t, hst, ht, ?_⟩
  have hs2 : ∑ x ∈ s, T.hat x = ∑ x ∈ t, (if x ∈ s then (1 : ℝ) else 0) • T.hat x := by
    simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_filter]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hst]
  have hu : M.e.toLinearMap = ∑ x ∈ t, (c x + if x ∈ s then (1 : ℝ) else 0) • T.hat x := by
    simp only [add_smul, Finset.sum_add_distrib]
    rw [← hs2, ← e]; abel
  refine hu.trans (Finset.sum_congr rfl fun y hy => ?_)
  have h1 := sum_hat ht (fun x => c x + if x ∈ s then (1 : ℝ) else 0) hy
  rw [← hu, ContinuousLinearMap.coe_coe, pure_e (ht.1 y hy)] at h1
  rw [← h1, one_smul]

/-- **Every linear form is a combination of the forms of a frame.** -/
theorem spectral (T : M.Tests) (h : W →ₗ[ℝ] ℝ) :
    ∃ (t : Finset W) (c : W → ℝ), T.Excl t ∧ M.e.toLinearMap = ∑ y ∈ t, T.hat y ∧ h = ∑ y ∈ t, c y • T.hat y := by
  classical
  obtain ⟨s, c, -, hs, -, e⟩ := greedy (T := T) (Module.finrank ℝ W) ∅ h ⟨by simp, by simp⟩ (by simp) (by simp)
  obtain ⟨t, hst, ht, hu⟩ := exists_frame hs
  refine ⟨t, fun y => if y ∈ s then c y else 0, ht, hu, ?_⟩
  simp only [ite_smul, zero_smul, ← Finset.sum_filter]
  rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hst, e]

/-! ### The inner product -/

variable (M) in
/-- a basis of pure states -/
def basis := Module.Basis.ofSpan (span_pure (M := M))

theorem basis_mem (i) : basis M i ∈ M.pure := Module.Basis.ofSpan_subset (span_pure (M := M)) ⟨i, rfl⟩

variable (T) in
/-- the inner product, with `form x = hat x` for pure states -/
def form : W →ₗ[ℝ] W →ₗ[ℝ] ℝ := (basis M).constr ℝ fun i => T.hat (basis M i)

theorem form_right (hS : T.Symmetric) {y : W} (hy : y ∈ M.pure) (v : W) : T.form v y = T.hat y v := by
  have : T.form.flip y = T.hat y := (basis M).ext fun i => by
    rw [LinearMap.flip_apply, form, Module.Basis.constr_basis]
    exact hS _ (basis_mem i) _ hy
  exact LinearMap.congr_fun this v

theorem form_left (hS : T.Symmetric) {x : W} (hx : x ∈ M.pure) : T.form x = T.hat x :=
  ext_pure (M := M) fun y hy => by rw [form_right hS hy]; exact hS y hy x hx

theorem form_comm (hS : T.Symmetric) (v w : W) : T.form v w = T.form w v := by
  have : T.form = T.form.flip := ext_pure (M := M) fun x hx => ext_pure (M := M) fun y hy => by
    rw [LinearMap.flip_apply, form_left hS hx, form_left hS hy]; exact hS x hx y hy
  exact LinearMap.congr_fun₂ this v w

theorem eq_zero (hS : T.Symmetric) {v : W} (h : T.form v = 0) : v = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff ℝ v]
  intro b
  obtain ⟨t, c, ht, -, rfl⟩ := T.spectral b
  rw [LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun y hy => by
    rw [LinearMap.smul_apply, ← form_right hS (ht.1 y hy), h, LinearMap.zero_apply, smul_zero]

/-- **Every vector is a combination of the states of a frame.** -/
theorem decompose (hS : T.Symmetric) (v : W) :
    ∃ (t : Finset W) (c : W → ℝ), T.Excl t ∧ M.e.toLinearMap = ∑ y ∈ t, T.hat y ∧ v = ∑ y ∈ t, c y • y := by
  obtain ⟨t, c, ht, hu, e⟩ := T.spectral (T.form v)
  refine ⟨t, c, ht, hu, sub_eq_zero.1 (eq_zero hS ?_)⟩
  rw [map_sub, e, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun y hy => by rw [map_smul, form_left hS (ht.1 y hy)]

theorem form_sum (hS : T.Symmetric) {t : Finset W} (ht : T.Excl t) (c : W → ℝ) (w : W) :
    T.form (∑ y ∈ t, c y • y) w = ∑ y ∈ t, c y * T.hat y w := by
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun y hy => by rw [map_smul, LinearMap.smul_apply, form_left hS (ht.1 y hy), smul_eq_mul]

theorem form_self (hS : T.Symmetric) {t : Finset W} (ht : T.Excl t) (c : W → ℝ) :
    T.form (∑ y ∈ t, c y • y) (∑ y ∈ t, c y • y) = ∑ y ∈ t, c y * c y := by
  rw [form_sum hS ht]
  exact Finset.sum_congr rfl fun y hy => by rw [hat_sum ht c hy]

theorem form_nonneg (hS : T.Symmetric) {v w : W} (hv : v ∈ M.cone) (hw : w ∈ M.cone) : 0 ≤ T.form v w := by
  obtain ⟨t, c, ht, -, rfl⟩ := decompose hS v
  rw [form_sum hS ht]
  exact Finset.sum_nonneg fun y hy => mul_nonneg (by rw [← hat_sum ht c hy]; exact hat_nonneg (ht.1 y hy) hv) (hat_nonneg (ht.1 y hy) hw)

theorem form_pos (hS : T.Symmetric) (v : W) : 0 ≤ T.form v v ∧ (T.form v v = 0 → v = 0) := by
  obtain ⟨t, c, ht, -, rfl⟩ := decompose hS v
  rw [form_self hS ht]
  refine ⟨Finset.sum_nonneg fun y _ => mul_self_nonneg _, fun h => Finset.sum_eq_zero fun y hy => ?_⟩
  rw [mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun y _ => mul_self_nonneg (c y)).1 h y hy), zero_smul]

/-- the no to `x` is an orthogonal projection -/
theorem no_symm (hS : T.Symmetric) {x : W} (hx : x ∈ M.pure) (v w : W) : T.form (T.no x v) w = T.form v (T.no x w) := by
  have key : ∀ v w, T.form (T.no x w) (T.no x v) = T.form (T.no x w) v := by
    intro v w
    have : T.form ∘ₗ T.no x = (LinearMap.lcomp ℝ ℝ (T.no x)) ∘ₗ T.form ∘ₗ T.no x := ext_cone' (M := M) fun w hw => by
      have hn := no_mem (T := T) hx hw
      obtain ⟨t, c, ht, -, e⟩ := decompose hS (T.no x w)
      have hc : ∀ y ∈ t, 0 ≤ c y := fun y hy => by rw [← hat_sum ht c hy, ← e]; exact hat_nonneg (ht.1 y hy) hn
      have h0 : ∑ y ∈ t, c y * T.hat x y = 0 := by
        have h1 := LinearMap.congr_fun (hat_no (T := T) hx) w
        rw [LinearMap.comp_apply, e, map_sum] at h1
        simpa only [map_smul, smul_eq_mul, LinearMap.zero_apply] using h1
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (hc y hy) (hat_nonneg hx (ht.1 y hy).1.1)).1 h0
      refine LinearMap.ext fun v => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.lcomp_apply, LinearMap.comp_apply, e, form_sum hS ht, form_sum hS ht]
      refine Finset.sum_congr rfl fun y hy => ?_
      rcases mul_eq_zero.1 (h2 y hy) with h | h
      · rw [h, zero_mul, zero_mul]
      · rw [← LinearMap.comp_apply, form_no hx (fun v hv => hat_nonneg (ht.1 y hy) hv) ((hS y (ht.1 y hy) x hx).trans h)]
    exact (LinearMap.congr_fun₂ this w v).symm
  rw [← key w v, form_comm hS v, ← key v w, form_comm hS]

theorem no_self (hS : T.Symmetric) {x : W} (hx : x ∈ M.pure) : T.no x x = 0 := by
  refine (form_pos hS _).2 ?_
  rw [no_symm hS hx, ← LinearMap.comp_apply (T.no x) (T.no x), T.no_twice hx, form_left hS hx]
  exact LinearMap.congr_fun (hat_no hx) x


/-- the unit: the inner product with it is the intensity -/
theorem exists_unit (hS : T.Symmetric) : ∃ e, T.form e = M.e.toLinearMap := by
  obtain ⟨t, -, ht, hu⟩ := exists_frame (T := T) (s := ∅) ⟨by simp, by simp⟩
  exact ⟨∑ y ∈ t, y, by rw [map_sum, hu]; exact Finset.sum_congr rfl fun y hy => form_left hS (ht.1 y hy)⟩

/-- a symmetric and positive form is an inner product, up to a change of the name of the space -/
theorem exists_space {W : Type w} [AddCommGroup W] [Module ℝ W] (G : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hc : ∀ v w, G v w = G w v)
    (hp : ∀ v, 0 ≤ G v v ∧ (G v v = 0 → v = 0)) :
    ∃ (V : Type w) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (φ : W ≃ₗ[ℝ] V), ∀ v w, ⟪φ v, φ w⟫_ℝ = G v w := by
  let core : InnerProductSpace.Core ℝ W :=
    { inner := fun v w => G v w
      conj_inner_symm := fun v w => by simpa using hc w v
      re_inner_nonneg := fun v => by simpa using (hp v).1
      add_left := fun v w z => by rw [map_add, LinearMap.add_apply]
      smul_left := fun v w r => by simp
      definite := fun v h => (hp v).2 h }
  exact ⟨W, core.toNormedAddCommGroup, @InnerProductSpace.ofCore ℝ W _ _ _ core.toCore, LinearEquiv.refl ℝ W, fun _ _ => rfl⟩

end ChainLaw.StateSpace.Tests
