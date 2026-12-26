import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Geometry.Proofs.Spaces.ModelStates
import Geometry.Proofs.Spaces.ModelUnique

/-!
# A model on a space of infinite dimension

`Geometry.postulate_infinite`.  Let the propositions of a model of Axioms 2, 4 and 7 form the lattice of
orthoclosed subspaces of an orthomodular space `V` of infinite dimension.  Then `V` is a real, complex or
quaternionic Hilbert space, `p` is its Born weight, and the faces of the planes span subspaces of dimension `3`,
`4` or `6`.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions Quaternion

universe u v w

namespace ChainLaw

namespace Postulate

open StateSpace Herm Herm.Closed Scalars

variable {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Herm D V}
  {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}

/-- the triple of a vector does not depend on its length -/
theorem tri_scale (x y k : K) {N : ℝ} (hk : k ≠ 0) : tri (x * k) (y * k) (‖k‖ ^ 2 * N) = tri x y N := by
  have n : ‖k‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hk)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show ‖x * k‖ ^ 2 / (‖k‖ ^ 2 * N) = ‖x‖ ^ 2 / N
    rw [norm_mul, mul_pow, mul_comm, mul_div_mul_left _ _ n]
  · show ‖y * k‖ ^ 2 / (‖k‖ ^ 2 * N) = ‖y‖ ^ 2 / N
    rw [norm_mul, mul_pow, mul_comm, mul_div_mul_left _ _ n]
  · show (‖k‖ ^ 2 * N)⁻¹ • (x * k * star (y * k)) = N⁻¹ • (x * star y)
    have e : x * k * star (y * k) = ‖k‖ ^ 2 • (x * star y) := by
      rw [StarMul.star_mul, mul_assoc x k, ← mul_assoc k, Scalars.mul_star, ← mul_assoc, ← Algebra.commutes, mul_assoc, ← Algebra.smul_def]
    rw [e, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ n, one_mul]

/-- **the plane in coordinates**: for orthogonal atoms `w`, `w'` there are triples `ρ(y)` for the points `y` of
    the plane `T = w ∨ w'` with `p(x, y) = B(ρ(x), ρ(y))`; they are `(1, 0, 0)` for `w`, `(0, 1, 0)` for `w'`,
    and `(1, |k|², k̄)/(1 + |k|²)`, for every scalar `k`, for a third point -/
theorem plane_tri {H : Herm D V} (A : Postulate M (Herm.Closed.ortho H)) {φ : D →+* K} (F : H.FitsAll A.p φ) (sur : Function.Surjective φ)
    {T : H.Closed} (w w' : Point H.Closed) (e1 : w'.1 = T ⊓ (Closed.ortho H).perp w.1) (e2 : T = w.1 ⊔ w'.1) :
    ∃ ρ : {y : Point H.Closed // y.1 ≤ T} → Tri K, (∀ x y, A.p x.1 y.1.1 = triForm (ρ x) (ρ y)) ∧
      (∀ h : w.1 ≤ T, ρ ⟨w, h⟩ = ((1, 0, 0) : Tri K)) ∧ (∀ h : w'.1 ≤ T, ρ ⟨w', h⟩ = ((0, 1, 0) : Tri K)) ∧ ∀ k : K, ∃ y, ρ y = tri 1 k (1 + ‖k‖ ^ 2) := by
  -- an orthonormal basis of the plane
  obtain ⟨a, ha, ea⟩ := exists_cline w
  obtain ⟨b₀, hb₀, eb⟩ := exists_cline w'
  have pos := F.pos
  have ab₀ : H.form a b₀ = 0 := by
    have : (cline H b₀ hb₀).1 ≤ (Closed.ortho H).perp (cline H a ha).1 := by rw [← eb, ← ea, e1]; exact inf_le_right
    exact (cline_le hb₀).1 this a (Submodule.mem_span_singleton_self a)
  have aa : hh H φ a a a = 1 := by unfold hh; rw [show H.form a a = H.q a from rfl, inv_mul_cancel₀ (H.q_ne ha), map_one]
  have β0 := nn_pos pos ha hb₀
  obtain ⟨c, hc⟩ := sur (algebraMap ℝ K (√(nn H φ a b₀))⁻¹)
  have rt0 : (√(nn H φ a b₀))⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 β0).ne'
  have c0 : c ≠ 0 := fun k => rt0 (Scalars.real_inj (K := K) (by rw [← hc, k, map_zero, map_zero]))
  set b := b₀ <• c with hb
  have b0 : b ≠ 0 := smul_ne hb₀ c0
  have nb : nn H φ a b = 1 := by
    rw [hb, nn_smul_real pos ha _ hc, inv_pow, Real.sq_sqrt β0.le, inv_mul_cancel₀ β0.ne']
  have na : nn H φ a a = 1 := Scalars.real_inj (K := K) (by rw [← nn_eq pos ha, aa, map_one])
  have ab : H.form a b = 0 := by rw [hb, H.smul_right, ab₀, zero_mul]
  have hab : hh H φ a a b = 0 := (hh_zero ha).2 ab
  have hba : hh H φ a b a = 0 := (hh_zero ha).2 (H.symm0 ab)
  have hbb : hh H φ a b b = 1 := by rw [nn_eq pos ha, nb, map_one]
  -- the vectors of the plane
  have Tval : T.1 = Submodule.span Dᵐᵒᵖ {a} ⊔ Submodule.span Dᵐᵒᵖ {b} := by
    have e3 : w'.1 = (cline H b b0).1 := by rw [eb, ← cline_smul hb₀ c0]
    have e4 : T = (cline H a ha).1 ⊔ (cline H b b0).1 := by
      conv_lhs => rw [e2, e3]
      rw [← ea]
    rw [e4]
    exact H.perp_perp ((span_fg a).sup (span_fg b))
  have exp : ∀ {v : V}, v ∈ T.1 → ∃ s t : D, v = a <• s + b <• t ∧ φ s = hh H φ a a v ∧ φ t = hh H φ a b v := by
    intro v hv
    rw [Tval] at hv
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hv
    obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have es : s • a = a <• s.unop := by rw [MulOpposite.op_unop]
    have et : t • b = b <• t.unop := by rw [MulOpposite.op_unop]
    refine ⟨s.unop, t.unop, by rw [es, et], ?_, ?_⟩
    · rw [es, et, hh_add_right, hh_smul_right, hh_smul_right, aa, hab, one_mul, zero_mul, add_zero]
    · rw [es, et, hh_add_right, hh_smul_right, hh_smul_right, hba, hbb, one_mul, zero_mul, zero_add]
  have ip : ∀ {v : V}, v ∈ T.1 → ∀ w : V, hh H φ a w v = star (hh H φ a a w) * hh H φ a a v + star (hh H φ a b w) * hh H φ a b v := by
    intro v hv w
    obtain ⟨s, t, rfl, h1, h2⟩ := exp hv
    rw [hh_add_right, hh_smul_right, hh_smul_right, ← h1, ← h2, hh_symm pos ha a w, hh_symm pos ha b w]
  -- the triple of a point
  let vec : {y : Point H.Closed // y.1 ≤ T} → V := fun y => (exists_cline y.1).choose
  have vec0 : ∀ y, vec y ≠ 0 := fun y => (exists_cline y.1).choose_spec.choose
  have vece : ∀ y, y.1 = cline H (vec y) (vec0 y) := fun y => (exists_cline y.1).choose_spec.choose_spec
  have vecT : ∀ y, vec y ∈ T.1 := fun y => (cline_le (vec0 y)).1 (by rw [← vece]; exact y.2)
  let τ : V → Tri K := fun v => tri (hh H φ a a v) (hh H φ a b v) (nn H φ a v)
  have τs : ∀ (v : V) (d : D), d ≠ 0 → τ (v <• d) = τ v := by
    intro v d d0
    show tri _ _ _ = tri _ _ _
    have n : nn H φ a (v <• d) = ‖φ d‖ ^ 2 * nn H φ a v := by
      refine Scalars.real_inj (K := K) ?_
      rw [← nn_eq pos ha, hh_smul_right, hh_smul_left pos ha, nn_eq pos ha, ← Algebra.commutes, mul_assoc, star_mul_self', ← map_mul, mul_comm]
    rw [n, hh_smul_right, hh_smul_right]
    exact tri_scale _ _ _ fun k => d0 (φ.injective (k.trans (map_zero φ).symm))
  have τp : ∀ (y : {y : Point H.Closed // y.1 ≤ T}) (v : V) (hv : v ≠ 0), y.1 = cline H v hv → τ (vec y) = τ v := by
    intro y v hv e
    obtain ⟨d, d0, ed⟩ := cline_eq (vec0 y) hv ((vece y).symm.trans e)
    rw [ed]; exact τs v d d0
  -- the points of the vectors of the plane
  have pt : ∀ {v : V} (hv : v ≠ 0), v ∈ T.1 → ∃ y : {y : Point H.Closed // y.1 ≤ T}, τ (vec y) = τ v := by
    intro v hv vT
    have le : (cline H v hv).1 ≤ T := by
      exact (cline_le hv).2 vT
    exact ⟨⟨cline H v hv, le⟩, τp _ v hv rfl⟩
  have aT : a ∈ T.1 := by rw [Tval]; exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self a)
  have bT : b ∈ T.1 := by rw [Tval]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self b)
  have τa : τ a = ((1, 0, 0) : Tri K) := by
    show tri (hh H φ a a a) (hh H φ a b a) (nn H φ a a) = _
    rw [aa, hba, na]; unfold tri; rw [norm_one, norm_zero, star_zero, mul_zero, smul_zero]; norm_num
  have τb : τ b = ((0, 1, 0) : Tri K) := by
    show tri (hh H φ a a b) (hh H φ a b b) (nn H φ a b) = _
    rw [hab, hbb, nb]; unfold tri; rw [norm_one, norm_zero, zero_mul, smul_zero]; norm_num
  refine ⟨fun y => τ (vec y), fun x y => ?_, fun h => ?_, fun h => ?_, fun k => ?_⟩
  · rw [triForm_tri, ← ip (vecT x) (vec y), vece x]
    conv_lhs => rw [vece y]
    rw [F.value ha (vec0 x) (vec0 y)]
  · exact (τp ⟨w, h⟩ a ha ea).trans τa
  · exact (τp ⟨w', h⟩ b b0 (eb.trans (cline_smul hb₀ c0).symm)).trans τb
  · obtain ⟨t, rfl⟩ := sur k
    have v1 : hh H φ a a (a + b <• t) = 1 := by rw [hh_add_right, hh_smul_right, aa, hab, zero_mul, add_zero]
    have v2 : hh H φ a b (a + b <• t) = φ t := by rw [hh_add_right, hh_smul_right, hba, hbb, one_mul, zero_add]
    have vT : a + b <• t ∈ T.1 := T.1.add_mem aT (T.1.smul_mem _ bT)
    have vn : nn H φ a (a + b <• t) = 1 + ‖φ t‖ ^ 2 := by
      refine Scalars.real_inj (K := K) ?_
      rw [← nn_eq pos ha, ip vT, v1, v2, star_one, mul_one, star_mul_self', map_add, map_one]
    have v0 : a + b <• t ≠ 0 := fun k => by
      have z : hh H φ a a (0 : V) = 0 := by have := hh_sub_right (H := H) (φ := φ) (e := a) a a a; rwa [sub_self, sub_self] at this
      rw [k, z] at v1; exact zero_ne_one v1
    have : τ (a + b <• t) = tri 1 (φ t) (1 + ‖φ t‖ ^ 2) := by
      show tri (hh H φ a a _) (hh H φ a b _) (nn H φ a _) = _
      rw [v1, v2, vn]
    rw [← this]; exact pt v0 vT

/-- **A filter does not change a state in which its proposition is certain**: (F1) holds for all states, not
    only for the pure ones, if the pure states span a dense subspace -/
theorem filter_id [FiniteDimensional ℝ K] (A : Postulate M (Herm.Closed.ortho H)) (d : Dense (Submodule.span ℝ M.pure : Set W)) {φ : D →+* K} (F : H.FitsAll A.p φ)
    (sur : Function.Surjective φ) (om : H.IsOrthomodular) (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) (T : H.Closed) {α : W} (hα : α ∈ M.cone)
    (h : A.eff ((Closed.ortho H).perp T) α = 0) : A.π T α = α := by
  classical
  have mono : ∀ {a b : H.Closed}, a ≤ b → ∀ w ∈ M.cone, A.eff a w ≤ A.eff b w := fun {a b} hab => (A.le_iff a b).1 hab
  have h' : A.eff ((Closed.ortho H).perp T) (A.π T α) = 0 := by rw [A.perp_val, A.e_π T d, A.T_π T d, sub_self]
  have big : ∀ {c : H.Closed}, FiniteDimensional Dᵐᵒᵖ c.1 → c ≠ ⊤ := by
    rintro c hc rfl
    exact inf (Module.Finite.equiv (Submodule.topEquiv (R := Dᵐᵒᵖ) (M := V)))
  -- the atoms do not see a difference
  have atoms : ∀ y : Point H.Closed, A.eff y.1 (α - A.π T α) = 0 := by
    intro y
    obtain ⟨v, hv, rfl⟩ := exists_cline y
    obtain ⟨u, hu, hu'⟩ := om T v
    rw [map_sub, sub_eq_zero]
    have zero : ∀ {c : H.Closed}, c ≤ (Closed.ortho H).perp T → A.eff c α = 0 ∧ A.eff c (A.π T α) = 0 := fun {c} hc =>
      ⟨le_antisymm ((mono hc α hα).trans h.le) (A.eff_effect c α hα).1, le_antisymm ((mono hc _ (A.π_cone T hα)).trans h'.le) (A.eff_effect c _ (A.π_cone T hα)).1⟩
    by_cases k1 : u = 0
    · have := zero (c := (cline H v hv).1) ((cline_le hv).2 (by rw [k1, sub_zero] at hu'; exact hu'))
      rw [this.1, this.2]
    by_cases k2 : v - u = 0
    · exact (A.undisturbed ((cline_le hv).2 (by rw [sub_eq_zero.1 k2]; exact hu)) (A.after_effect T _) α).symm
    -- the plane of `v`, `u` and `v - u`
    set z := cline H u k1
    set z' := cline H (v - u) k2
    have zT : z.1 ≤ T := (cline_le k1).2 hu
    have zT' : z'.1 ≤ (Closed.ortho H).perp T := (cline_le k2).2 hu'
    have o : z'.1 ≤ (Closed.ortho H).perp z.1 := zT'.trans ((Closed.ortho H).anti zT)
    set R := z.1 ⊔ z'.1 with hR
    have e1 : z'.1 = R ⊓ (Closed.ortho H).perp z.1 := (A.modular z.1 z'.1 o).symm
    have R2 : IsHeightTwo R := ⟨z.1, z.2, A.covering fun k => z'.2.1 (le_bot_iff.1 ((le_inf k o).trans ((Closed.ortho H).disj z.1).le))⟩
    have Rv : R.1 = Submodule.span Dᵐᵒᵖ {u} ⊔ Submodule.span Dᵐᵒᵖ {v - u} := H.perp_perp ((span_fg u).sup (span_fg (v - u)))
    have R1 : R ≠ ⊤ := big (by rw [Rv]; exact Submodule.fg_iff_finiteDimensional _ |>.1 ((span_fg u).sup (span_fg (v - u))))
    have yR : (cline H v hv).1 ≤ R := (cline_le hv).2 (by
      rw [Rv, ← add_sub_cancel u v]
      exact Submodule.add_mem_sup (Submodule.mem_span_singleton_self u) (by rw [add_sub_cancel]; exact Submodule.mem_span_singleton_self _))
    obtain ⟨ρ, val, r1, r2, all⟩ := plane_tri A F sur z z' e1 rfl
    have span : Submodule.span ℝ (Set.range ρ) = ⊤ := tri_span _ (by rw [← r1 le_sup_left]; exact Submodule.subset_span ⟨_, rfl⟩) (by rw [← r2 le_sup_right]; exact Submodule.subset_span ⟨_, rfl⟩)
      fun k => by obtain ⟨y, hy⟩ := all k; rw [← hy]; exact Submodule.subset_span ⟨y, rfl⟩
    have st := fun {β : W} (hβ : β ∈ M.cone) (z0 : A.eff z'.1 β = 0) => plane_state A d ρ val span (fun v hv z => A.separates_plane R2 R1 hv z)
      (r1 le_sup_left) (r2 le_sup_right) all hβ z0 ⟨cline H v hv, yR⟩
    have s1 := st hα (zero zT').1
    have s2 := st (A.π_cone T hα) (zero zT').2
    have s1 : A.eff (cline H v hv).1 α = A.p z (cline H v hv).1 * A.eff z.1 α := s1
    have s2 : A.eff (cline H v hv).1 (A.π T α) = A.p z (cline H v hv).1 * A.eff z.1 (A.π T α) := s2
    rw [s1, s2, A.undisturbed zT (A.after_effect T _) α]
  -- so no filter of a finite join sees one, and there is none
  have := A.eq_zero_of_filters d (v := α - A.π T α) fun s => by
    have fs := sup_finite s
    refine A.filter_eq_zero (big fs) fun c hc => ?_
    have : FiniteDimensional Dᵐᵒᵖ c.1 := Submodule.finiteDimensional_of_le (show c.1 ≤ (s.sup fun x => x.1).1 from hc)
    exact eff_zero_of_atoms A _ c rfl fun y _ => atoms y
  exact (sub_eq_zero.1 this).symm

/-- **the faces of the planes** in a model on the orthoclosed subspaces of a space of infinite dimension with
    scalars `K`: if the pure states span a dense subspace, the face `S_T` spans a subspace of dimension
    `2 + dim K`, and it is compact -/
theorem face_dim [FiniteDimensional ℝ K] (A : Postulate M (Herm.Closed.ortho H)) (d : Dense (Submodule.span ℝ M.pure : Set W)) {φ : D →+* K} (F : H.FitsAll A.p φ)
    (sur : Function.Surjective φ) (om : H.IsOrthomodular) (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) {T : H.Closed} (hT : IsHeightTwo T) :
    Module.finrank ℝ (Submodule.span ℝ (A.face T)) = 2 + Module.finrank ℝ K ∧ IsCompact (A.face T) := by
  have id : ∀ α ∈ A.face T, A.π T α = α := fun α hα => filter_id A d F sur om inf T hα.1.1 (by rw [A.perp_val, hα.1.2, hα.2, sub_self])
  obtain ⟨z, hz, cz⟩ := _root_.id hT
  obtain ⟨z', e1, e2⟩ := A.plane_split hT (w := ⟨z, hz⟩) cz.le
  have T1 : T ≠ ⊤ := by
    intro k
    obtain ⟨u, hu, eu⟩ := exists_cline (⟨z, hz⟩ : Point H.Closed)
    obtain ⟨v, hv, ev⟩ := exists_cline z'
    have fg := (span_fg (D := D) u).sup (span_fg (D := D) v)
    have Tv : T.1 = Submodule.span Dᵐᵒᵖ {u} ⊔ Submodule.span Dᵐᵒᵖ {v} := by
      conv_lhs => rw [e2, eu, ev]
      exact H.perp_perp fg
    have ft : FiniteDimensional Dᵐᵒᵖ T.1 := by rw [Tv]; exact Submodule.fg_iff_finiteDimensional _ |>.1 fg
    rw [k] at ft
    exact inf (Module.Finite.equiv (Submodule.topEquiv (R := Dᵐᵒᵖ) (M := V)))
  obtain ⟨ρ, val, r1, r2, all⟩ := plane_tri A F sur ⟨z, hz⟩ z' e1 e2
  have span : Submodule.span ℝ (Set.range ρ) = ⊤ := tri_span _ (by rw [← r1 cz.le]; exact Submodule.subset_span ⟨_, rfl⟩)
    (by rw [← r2 (by rw [e1]; exact inf_le_left)]; exact Submodule.subset_span ⟨_, rfl⟩) fun k => by obtain ⟨y, hy⟩ := all k; rw [← hy]; exact Submodule.subset_span ⟨y, rfl⟩
  have at' : ∀ v : W, A.π T v = v → (∀ y : Point H.Closed, y.1 ≤ T → A.eff y.1 v = 0) → v = 0 := fun v hv z => A.separates_plane hT T1 hv z
  refine ⟨finrank_span_face A d ρ val span at' id, ?_⟩
  -- the face is a closed and bounded set in the range of the filter
  set R := LinearMap.range (A.π T).toLinearMap with hR
  have fin : FiniteDimensional ℝ R := by
    refine FiniteDimensional.of_finrank_pos ?_
    rw [(finrank_range A d ρ val span at').2]; omega
  have cl : IsClosed (A.face T) := by
    have : A.face T = M.cone ∩ ({α | M.e α = 1} ∩ {α | A.eff T α = 1}) := by ext α; exact and_assoc
    rw [this]
    exact M.closed.inter ((isClosed_eq M.e.continuous continuous_const).inter (isClosed_eq (A.eff T).continuous continuous_const))
  have K' : IsCompact ((↑) ⁻¹' A.face T : Set R) := by
    refine Metric.isCompact_of_isClosed_isBounded (cl.preimage continuous_subtype_val) (Metric.isBounded_closedBall (x := (0 : R)) (r := 1) |>.subset ?_)
    intro α hα
    rw [mem_closedBall_zero_iff]
    exact (norm_le_e hα.1.1).trans hα.1.2.le
  have e : A.face T = (↑) '' ((↑) ⁻¹' A.face T : Set R) := by
    ext α
    exact ⟨fun hα => ⟨⟨α, α, id α hα⟩, hα, rfl⟩, by rintro ⟨r, hr, rfl⟩; exact hr⟩
  rw [e]
  exact K'.image continuous_subtype_val

/-- (H) does not depend on the names of the propositions -/
theorem _root_.ChainLaw.PostulateOn.H.map {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} {L' : Type*} [Lattice L'] [BoundedOrder L'] {O' : Ortho L'} {A : Postulate M O} (h : A.H)
    (E : L ≃o L') (hE : ∀ P, E (O.perp P) = O'.perp (E P)) : (A.map E hE).H where
  dense := h.dense
  compact T' := by
    rintro ⟨u, hu, cu⟩
    have hT : IsHeightTwo (E.symm T') := ⟨E.symm u, (E.symm.isAtom_iff u).2 hu, (apply_covBy_apply_iff E.symm).2 cu⟩
    exact h.compact _ hT

variable {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Herm D V}

/-- the hypotheses of `Geometry.faces_of_pure_states` do not depend on the names of the propositions -/
theorem _root_.ChainLaw.PostulateOn.Good.map {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} {L' : Type*} [Lattice L'] [BoundedOrder L'] {O' : Ortho L'} {A : Postulate M O}
    (E : L ≃o L') (hE : ∀ P, E (O.perp P) = O'.perp (E P)) {T : L'} (G : A.Good (E.symm T)) : (A.map E hE).Good T where
  hull := by
    refine G.hull.trans (closure_mono (convexHull_mono ?_))
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨ptMap E x, (E.le_symm_apply).1 hx, (A.map_st E hE x).symm⟩
  gap R hR := by
    obtain ⟨c, c1, hc⟩ := G.gap (E.symm R) (by rw [← map_inf, hR, map_bot])
    refine ⟨c, c1, fun y hy => ?_⟩
    have e : ptMap E (ptMap E.symm y) = y := Subtype.ext (E.apply_symm_apply y.1)
    have := hc (ptMap E.symm y) (E.symm.monotone hy)
    rw [← A.map_p E hE, e, E.apply_symm_apply] at this
    exact this

variable (H) in
/-- what `Geometry.postulate_infinite` says of the space, for the scalars `K`: a homomorphism `φ` makes `V` a
    Hilbert space over `K`, and the probabilities of the model are its Born weight -/
structure IsHilbertModel (K : Type) [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L}
    (A : Postulate M O) (E : L ≃o H.Closed) (φ : D →+* K) : Prop where
  hilbert : H.IsHilbert φ
  born : ∀ (x : Point L) (v : V), v ≠ 0 → v ∈ (E x.1).1 → ∀ (P : L) (u : V), H.IsProj (E P).1 v u → algebraMap ℝ K (A.p x P) = φ ((H.q v)⁻¹ * H.q u)

/-- the faces of the planes span subspaces of dimension `m` -/
def FacesHave {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O) (m : ℕ) : Prop :=
  ∀ T, IsHeightTwo T → Module.finrank ℝ (Submodule.span ℝ (A.face T)) = m

section cases

variable [FiniteDimensional ℝ K] {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O) (E : L ≃o H.Closed)
  (hE : ∀ P, E (O.perp P) = (Closed.ortho H).perp (E P)) (om : H.IsOrthomodular) (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) {φ : D →+* K}
  (F : H.FitsAll (A.map E hE).p φ)

include om inf F in
theorem hilbert_case : IsHilbertModel H K A E φ where
  hilbert := isHilbert_of_infinite om inf F.pos F.dense
  born x v hv hx P u hu := by
    have e : ptMap E x = cline H v hv := by
      refine Subtype.ext ?_
      have le : (cline H v hv).1 ≤ E x.1 := (cline_le hv).2 hx
      exact ((((ptMap E x).2.le_iff.1 le)).resolve_left (cline H v hv).2.1).symm
    rw [← F.born v hv (E P) u hu, ← e, A.map_p E hE]

include om inf F in
/-- **if the pure states span a dense subspace, (H) holds**, and the faces of the planes have the dimension
    `2 + dim K` -/
theorem faces_case (d : Dense (Submodule.span ℝ M.pure : Set W)) : A.H ∧ A.FacesHave (2 + Module.finrank ℝ K) := by
  have sur := (isHilbert_of_infinite om inf F.pos F.dense).bij.2
  have key : ∀ T, IsHeightTwo T → Module.finrank ℝ (Submodule.span ℝ (A.face T)) = 2 + Module.finrank ℝ K ∧ IsCompact (A.face T) := by
    intro T hT
    obtain ⟨u, hu, cu⟩ := hT
    have := face_dim (A.map E hE) d F sur om inf (T := E T) ⟨E u, (E.isAtom_iff u).2 hu, (apply_covBy_apply_iff E).2 cu⟩
    have e : (A.map E hE).face (E T) = A.face T := by
      show {α | α ∈ M.states ∧ A.eff (E.symm (E T)) α = 1} = _
      rw [E.symm_apply_apply]; rfl
    rwa [e] at this
  exact ⟨⟨d, fun T hT => (key T hT).2.image (toWeakSpaceCLM ℝ W).continuous⟩, fun T hT => (key T hT).1⟩

end cases

theorem three_le_rank (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) : 3 ≤ Module.rank Dᵐᵒᵖ V := by
  by_contra k
  refine inf (Module.rank_lt_aleph0_iff.1 ((not_le.1 k).trans ?_))
  exact_mod_cast Cardinal.natCast_lt_aleph0 (n := 3)

/-- **`Geometry.postulate_infinite`.**  As in `Geometry.postulate` there is a model of Axioms 2, 4 and 7.  Let
    the propositions be isomorphic to the orthoclosed subspaces of an orthomodular space `V` of infinite
    dimension.  Then `V` is a real, complex or quaternionic Hilbert space, the probabilities are its Born
    weight, and for every plane `T` the face `S_T` spans a subspace of dimension `3`, `4` or `6`. -/
theorem infinite_model {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O) (h : A.H) (E : L ≃o H.Closed)
    (hE : ∀ P, E (O.perp P) = (Closed.ortho H).perp (E P)) (om : H.IsOrthomodular) (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) :
    ((∃ φ : D →+* ℝ, IsHilbertModel H ℝ A E φ) ∧ A.FacesHave 3) ∨ ((∃ φ : D →+* ℂ, IsHilbertModel H ℂ A E φ) ∧ A.FacesHave 4) ∨
      ((∃ φ : D →+* ℍ, IsHilbertModel H ℍ A E φ) ∧ A.FacesHave 6) := by
  obtain ⟨-, c⟩ := main_orthomodular (three_le_rank inf) (h.map E hE).transition
  rcases c with ⟨φ, F⟩ | ⟨φ, F⟩ | ⟨φ, F⟩
  · refine .inl ⟨⟨φ, hilbert_case A E hE om inf F⟩, ?_⟩
    have := (faces_case A E hE om inf F h.dense).2
    rwa [Module.finrank_self] at this
  · refine .inr (.inl ⟨⟨φ, hilbert_case A E hE om inf F⟩, ?_⟩)
    have := (faces_case A E hE om inf F h.dense).2
    rwa [Complex.finrank_real_complex] at this
  · refine .inr (.inr ⟨⟨φ, hilbert_case A E hE om inf F⟩, ?_⟩)
    have := (faces_case A E hE om inf F h.dense).2
    rwa [Quaternion.finrank_eq_four] at this

/-- **`Geometry.faces_of_pure_states` for `Geometry.postulate_infinite`**: apart from the dimension of the faces
    it holds if the pure states span a dense subspace, every `S_T` is the closed convex hull of its pure states,
    and a proposition that meets the plane `T` in `0` has probabilities on the atoms of `T` that stay away from
    `1`. -/
theorem infinite_model_of_good {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O) (d : Dense (Submodule.span ℝ M.pure : Set W))
    (G : ∀ T, IsHeightTwo T → A.Good T) (E : L ≃o H.Closed)
    (hE : ∀ P, E (O.perp P) = (Closed.ortho H).perp (E P)) (om : H.IsOrthomodular) (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) :
    (∃ φ : D →+* ℝ, IsHilbertModel H ℝ A E φ) ∨ (∃ φ : D →+* ℂ, IsHilbertModel H ℂ A E φ) ∨ ∃ φ : D →+* ℍ, IsHilbertModel H ℍ A E φ := by
  have G' : ∀ T, IsHeightTwo T → (A.map E hE).Good T := by
    rintro T ⟨u, hu, cu⟩
    exact (G (E.symm T) ⟨E.symm u, (E.symm.isAtom_iff u).2 hu, (apply_covBy_apply_iff E.symm).2 cu⟩).map E hE
  obtain ⟨-, c⟩ := main_orthomodular (three_le_rank inf) ((A.map E hE).transition_of_good d G')
  rcases c with ⟨φ, F⟩ | ⟨φ, F⟩ | ⟨φ, F⟩
  · exact .inl ⟨φ, hilbert_case A E hE om inf F⟩
  · exact .inr (.inl ⟨φ, hilbert_case A E hE om inf F⟩)
  · exact .inr (.inr ⟨φ, hilbert_case A E hE om inf F⟩)

/-- **`Geometry.postulate_infinite` without (H)**: let `W` be complete.  An orthomodular space of infinite
    dimension whose orthoclosed subspaces are the propositions of a model of Axioms 2, 4 and 7 is a real,
    complex or quaternionic Hilbert space, and the probabilities are its Born weight.  **The hypothesis (H)
    holds**: the pure states span a dense subspace, and the faces of the planes are weakly compact.  They span
    subspaces of dimension `3`, `4` or `6`. -/
theorem infinite_model_free [CompleteSpace W] {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O) (E : L ≃o H.Closed)
    (hE : ∀ P, E (O.perp P) = (Closed.ortho H).perp (E P)) (om : H.IsOrthomodular) (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) :
    A.H ∧ (((∃ φ : D →+* ℝ, IsHilbertModel H ℝ A E φ) ∧ A.FacesHave 3) ∨ ((∃ φ : D →+* ℂ, IsHilbertModel H ℂ A E φ) ∧ A.FacesHave 4) ∨
      ((∃ φ : D →+* ℍ, IsHilbertModel H ℍ A E φ) ∧ A.FacesHave 6)) := by
  obtain ⟨e, he⟩ : ∃ e : V, e ≠ 0 := by
    obtain ⟨f, h, -⟩ := exists_orth_seq (H := H) inf
    exact ⟨f 0, h 0⟩
  obtain ⟨-, c⟩ := main_orthomodular (three_le_rank inf) (A.map E hE).transition
  rcases c with ⟨φ, F⟩ | ⟨φ, F⟩ | ⟨φ, F⟩
  · have d := dense_of_infinite (⟨φ, (isHilbert_of_infinite om inf F.pos F.dense).bij, F.pos, e, he⟩ : HilData H ℝ) (A.map E hE) F (three_le_rank inf) inf om
    have := faces_case A E hE om inf F d
    rw [Module.finrank_self] at this
    exact ⟨this.1, .inl ⟨⟨φ, hilbert_case A E hE om inf F⟩, this.2⟩⟩
  · have d := dense_of_infinite (⟨φ, (isHilbert_of_infinite om inf F.pos F.dense).bij, F.pos, e, he⟩ : HilData H ℂ) (A.map E hE) F (three_le_rank inf) inf om
    have := faces_case A E hE om inf F d
    rw [Complex.finrank_real_complex] at this
    exact ⟨this.1, .inr (.inl ⟨⟨φ, hilbert_case A E hE om inf F⟩, this.2⟩)⟩
  · have d := dense_of_infinite (⟨φ, (isHilbert_of_infinite om inf F.pos F.dense).bij, F.pos, e, he⟩ : HilData H ℍ) (A.map E hE) F (three_le_rank inf) inf om
    have := faces_case A E hE om inf F d
    rw [Quaternion.finrank_eq_four] at this
    exact ⟨this.1, .inr (.inr ⟨⟨φ, hilbert_case A E hE om inf F⟩, this.2⟩)⟩

end Postulate

end ChainLaw
