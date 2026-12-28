import Answers.Proofs.Backward

/-!
# Planes of the space

In a world of projections: states with given rays, three states that exclude one another, the
density of the states between two others, and what an excursion does to `a`.  `𝕜` is `ℝ` or `ℂ`.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw.World.Rep

variable {A : Type*} {W : World A} {𝕜 : Type*} [RCLike 𝕜]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
variable {e : H} {Qh : A → H →L[𝕜] H} (R : Rep W e Qh)
include R

theorem vec_ne (x : W.State) : R.vec x ≠ 0 := by
  intro h; have := R.norm_vec x; rw [h, norm_zero] at this; exact zero_ne_one this

/-- A sequence that leaves something of a state leads it to a state. -/
theorem leads_of {x : W.State} {L : List A} (h : apply Qh L (R.vec x) ≠ 0) :
    ∃ s, Leads x L s := by
  have p : 0 < x.prob L := by
    rw [R.prob_vec]; have := norm_pos_iff.2 h; positivity
  exact ⟨_, leads_iff.2 ⟨p, rfl⟩⟩

theorem leads_same {x s : W.State} {L L' : List A}
    (h : apply Qh L (R.vec x) = apply Qh L' (R.vec x)) (hs : Leads x L s) : Leads x L' s := by
  have k : ∀ u, x.prob (L ++ u) = x.prob (L' ++ u) := fun u => by
    rw [R.prob_vec, R.prob_vec, apply_append, apply_append, h]
  have k0 : x.prob L = x.prob L' := by simpa using k []
  exact ⟨k0 ▸ hs.1, fun u => by rw [hs.2, k, k0]⟩

/-- A state with a given ray. -/
theorem state_of {x : W.State} {L : List A} {v : H} (hv : apply Qh L (R.vec x) = v) (h0 : v ≠ 0) :
    ∃ (s : W.State) (z : 𝕜), z ≠ 0 ∧ v = z • R.vec s := by
  obtain ⟨s, hs⟩ := R.leads_of (x := x) (L := L) (by rw [hv]; exact h0)
  obtain ⟨z, z0, hz⟩ := R.leads hs
  exact ⟨s, z, z0, by rw [← hv, hz]⟩

/-- If all states were multiples of vectors in a finite-dimensional space, that would be all. -/
theorem top_of (K : Submodule 𝕜 H) [FiniteDimensional 𝕜 K] (h : ∀ x, R.vec x ∈ K) : K = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro v
  have c : IsClosed (K : Set H) := K.closed_of_finiteDimensional
  have d := R.dense_vec v
  refine closure_minimal ?_ c d
  rintro _ ⟨x, z, rfl⟩
  exact K.smul_mem z (h x)

theorem exists_b (hr : 3 ≤ Module.rank 𝕜 H) (a : W.State) :
    ∃ b : W.State, ⟪R.vec a, R.vec b⟫_𝕜 = 0 := by
  have ⟨x, hx⟩ : ∃ x, R.vec x ∉ Submodule.span 𝕜 {R.vec a} := by
    by_contra k; push Not at k
    have t := R.top_of _ k
    have r1 : Module.rank 𝕜 (Submodule.span 𝕜 {R.vec a}) ≤ 1 := by
      simpa using rank_span_le (R := 𝕜) ({R.vec a} : Set H)
    rw [t, rank_top] at r1
    exact absurd (hr.trans r1) (by norm_num)
  have n : R.vec x - ⟪R.vec a, R.vec x⟫_𝕜 • R.vec a ≠ 0 := by
    intro k
    rw [sub_eq_zero] at k
    exact hx (by rw [k]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  obtain ⟨b, z, z0, hz⟩ := R.state_of (x := x) (L := [W.no (R.ans a)]) (R.op_no a (R.vec x)) n
  refine ⟨b, ?_⟩
  have o : ⟪R.vec a, R.vec x - ⟪R.vec a, R.vec x⟫_𝕜 • R.vec a⟫_𝕜 = 0 := by
    rw [inner_sub_right, inner_smul_right, R.vec_self]; ring
  rw [hz, inner_smul_right] at o
  exact (mul_eq_zero.1 o).resolve_left z0

theorem exists_c (hr : 3 ≤ Module.rank 𝕜 H) {a b : W.State} (hab : ⟪R.vec a, R.vec b⟫_𝕜 = 0) :
    ∃ c : W.State, ⟪R.vec a, R.vec c⟫_𝕜 = 0 ∧ ⟪R.vec b, R.vec c⟫_𝕜 = 0 := by
  have ⟨x, hx⟩ : ∃ x, R.vec x ∉ Submodule.span 𝕜 ({R.vec a, R.vec b} : Set H) := by
    by_contra k; push Not at k
    have fd : FiniteDimensional 𝕜 (Submodule.span 𝕜 ({R.vec a, R.vec b} : Set H)) :=
      FiniteDimensional.span_of_finite 𝕜 (Set.toFinite _)
    have t := R.top_of _ k
    have r1 : Module.rank 𝕜 (Submodule.span 𝕜 ({R.vec a, R.vec b} : Set H)) ≤ 2 := by
      refine (rank_span_le _).trans ?_
      refine (Cardinal.mk_insert_le).trans ?_
      rw [Cardinal.mk_singleton]; norm_num
    rw [t, rank_top] at r1
    exact absurd (hr.trans r1) (by norm_num)
  have n : R.rest a b (R.vec x) ≠ 0 := by
    intro k
    apply hx
    rw [R.in_plane k]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  obtain ⟨c, z, z0, hz⟩ := R.rest_state hab n
  obtain ⟨h1, h2⟩ := R.rest_inner hab (R.vec x)
  rw [hz, inner_smul_right] at h1 h2
  exact ⟨c, (mul_eq_zero.1 h1).resolve_left z0, (mul_eq_zero.1 h2).resolve_left z0⟩

/-- The projection on the plane of `a` and `b`. -/
noncomputable def onto (a b : W.State) : H →L[𝕜] H :=
  (innerSL 𝕜 (R.vec a)).smulRight (R.vec a) + (innerSL 𝕜 (R.vec b)).smulRight (R.vec b)

theorem onto_apply (a b : W.State) (v : H) :
    R.onto a b v = ⟪R.vec a, v⟫_𝕜 • R.vec a + ⟪R.vec b, v⟫_𝕜 • R.vec b := by
  simp [onto]

/-- **The states between two others are dense in the plane of the two.** -/
theorem dense_plane {a b : W.State} (hab : ⟪R.vec a, R.vec b⟫_𝕜 = 0) (α β : 𝕜) :
    α • R.vec a + β • R.vec b ∈
      closure {v : H | ∃ y, Between R.ans a b y ∧ ∃ z : 𝕜, v = z • R.vec y} := by
  have hba : ⟪R.vec b, R.vec a⟫_𝕜 = 0 := by rw [← inner_conj_symm, hab, map_zero]
  have fix : R.onto a b (α • R.vec a + β • R.vec b) = α • R.vec a + β • R.vec b := by
    rw [R.onto_apply]
    simp only [inner_add_right, inner_smul_right, R.vec_self, hab, hba]
    simp
  rw [← fix]
  have inc : R.onto a b '' {v : H | ∃ (x : W.State) (z : 𝕜), v = z • R.vec x} ⊆
      {v : H | ∃ y, Between R.ans a b y ∧ ∃ z : 𝕜, v = z • R.vec y} := by
    rintro _ ⟨_, ⟨x, z, rfl⟩, rfl⟩
    have ba : Between R.ans a b a := fun z hz _ => by
      rw [R.excludes] at hz ⊢; rw [← inner_conj_symm, hz, map_zero]
    by_cases h0 : R.onto a b (R.vec x) = 0
    · exact ⟨a, ba, 0, by rw [map_smul, h0]; simp⟩
    by_cases h1 : R.rest a b (R.vec x) = 0
    · refine ⟨x, (R.between_iff hab).2 h1, z, ?_⟩
      rw [map_smul, R.onto_apply, ← R.in_plane h1]
    obtain ⟨u, k, k0, hu⟩ := R.rest_state hab h1
    obtain ⟨r1, r2⟩ := R.rest_inner hab (R.vec x)
    rw [hu, inner_smul_right] at r1 r2
    have u1 : ⟪R.vec u, R.vec a⟫_𝕜 = 0 := by
      rw [← inner_conj_symm, (mul_eq_zero.1 r1).resolve_left k0, map_zero]
    have u2 : ⟪R.vec u, R.vec b⟫_𝕜 = 0 := by
      rw [← inner_conj_symm, (mul_eq_zero.1 r2).resolve_left k0, map_zero]
    have ex : R.vec x = R.onto a b (R.vec x) + k • R.vec u := by
      rw [← hu, R.onto_apply]; unfold rest; abel
    have e1 : apply Qh [W.no (R.ans u)] (R.vec x) = R.onto a b (R.vec x) := by
      show Qh (W.no (R.ans u)) (R.vec x) = _
      have : ⟪R.vec u, R.vec x⟫_𝕜 = k := by
        rw [ex, inner_add_right, inner_smul_right, R.vec_self, R.onto_apply, inner_add_right,
          inner_smul_right, inner_smul_right, u1, u2]; simp
      rw [R.op_no, this]
      nth_rewrite 1 [ex]; abel
    obtain ⟨s, l, l0, hs⟩ := R.state_of e1 h0
    refine ⟨s, (R.between_iff hab).2 ?_, z * l, by rw [map_smul, hs, smul_smul]⟩
    have : l • R.rest a b (R.vec s) = 0 := by
      have : l • R.rest a b (R.vec s) = R.rest a b (R.onto a b (R.vec x)) := by
        rw [hs]; unfold rest; simp only [inner_smul_right]; module
      rw [this]
      unfold rest
      rw [R.onto_apply]
      simp only [inner_add_right, inner_smul_right, R.vec_self, hab, hba]
      module
    exact (smul_eq_zero.1 this).resolve_left l0
  exact closure_mono inc (image_closure_subset_closure_image (R.onto a b).continuous
    ⟨_, R.dense_vec _, rfl⟩)

/-- What an excursion through one state does to `a`. -/
theorem amp {a b y z : W.State} (hab : ⟪R.vec a, R.vec b⟫_𝕜 = 0) {l : 𝕜}
    (h : apply Qh (noes R.ans [y, z] b) (R.vec a) = l • R.vec a) :
    l = 1 - ⟪R.vec y, R.vec a⟫_𝕜 * ⟪R.vec a, R.vec y⟫_𝕜
        - ⟪R.vec z, R.vec a⟫_𝕜 * ⟪R.vec a, R.vec z⟫_𝕜
        + ⟪R.vec a, R.vec z⟫_𝕜 * ⟪R.vec z, R.vec y⟫_𝕜 * ⟪R.vec y, R.vec a⟫_𝕜 := by
  have h1 := congrArg (fun v => ⟪R.vec a, v⟫_𝕜) h
  simp only [inner_smul_right, R.vec_self, mul_one] at h1
  rw [← h1]
  show ⟪R.vec a, Qh (W.no (R.ans b)) (Qh (W.no (R.ans z)) (Qh (W.no (R.ans y)) (R.vec a)))⟫_𝕜 = _
  rw [R.op_no, R.op_no, R.op_no]
  simp only [inner_sub_right, inner_smul_right, R.vec_self, hab]
  ring

/-- Two sequences that multiply `a` by numbers and leave `c` alone can be exchanged in a state between the two, for real as for
    complex scalars, because numbers commute. -/
theorem exchange_of {a c x : W.State} (hac : ⟪R.vec a, R.vec c⟫_𝕜 = 0) (hx : Between R.ans a c x) {L₁ L₂ : List A} {l m : 𝕜}
    (la : apply Qh L₁ (R.vec a) = l • R.vec a) (lc : apply Qh L₁ (R.vec c) = R.vec c)
    (ma : apply Qh L₂ (R.vec a) = m • R.vec a) (mc : apply Qh L₂ (R.vec c) = R.vec c)
    (h : l * m ≠ 0 ∨ ⟪R.vec c, R.vec x⟫_𝕜 ≠ 0) : Exchange x L₁ L₂ := by
  have hca : ⟪R.vec c, R.vec a⟫_𝕜 = 0 := by rw [← inner_conj_symm, hac, map_zero]
  have ex := R.in_plane ((R.between_iff hac).1 hx)
  have e1 : apply Qh (L₁ ++ L₂) (R.vec x) = apply Qh (L₂ ++ L₁) (R.vec x) := by
    rw [ex, apply_append, apply_append]
    simp only [apply_add, apply_smul, la, lc, ma, mc]
    module
  have e2 : apply Qh (L₁ ++ L₂) (R.vec x) =
      (l * m * ⟪R.vec a, R.vec x⟫_𝕜) • R.vec a + ⟪R.vec c, R.vec x⟫_𝕜 • R.vec c := by
    conv_lhs => rw [ex]
    rw [apply_append]
    simp only [apply_add, apply_smul, la, lc, ma, mc]
    module
  have n : apply Qh (L₁ ++ L₂) (R.vec x) ≠ 0 := by
    intro h0
    rw [e2] at h0
    have h3 := congrArg (fun v => ⟪R.vec a, v⟫_𝕜) h0
    have h4 := congrArg (fun v => ⟪R.vec c, v⟫_𝕜) h0
    simp only [inner_add_right, inner_smul_right, R.vec_self, hac, hca, inner_zero_right, mul_one,
      mul_zero, add_zero, zero_add] at h3 h4
    rcases h with h | h
    · have h5 : ⟪R.vec a, R.vec x⟫_𝕜 = 0 := (mul_eq_zero.1 h3).resolve_left h
      apply R.vec_ne x
      rw [ex, h4, h5]; simp
    · exact h h4
  obtain ⟨s, hs⟩ := R.leads_of n
  exact ⟨s, hs, R.leads_same e1 hs⟩

/-- Any two round trips can be exchanged in every state between `a` and `c`. -/
theorem exchange {a b c : W.State} (hab : ⟪R.vec a, R.vec b⟫_𝕜 = 0)
    (hac : ⟪R.vec a, R.vec c⟫_𝕜 = 0) (hbc : ⟪R.vec b, R.vec c⟫_𝕜 = 0) :
    RoundTripsExchange R.ans a b c := by
  intro L₁ L₂ h1 h2 x hx
  obtain ⟨l, l0, la, lc⟩ := R.amplitude hab hac hbc h1
  obtain ⟨m, m0, ma, mc⟩ := R.amplitude hab hac hbc h2
  exact R.exchange_of hac hx la lc ma mc (Or.inl (mul_ne_zero l0 m0))

/-- In a state that does not exclude `c` the noes need not be possible in `a`. -/
theorem exchange_in {a b c x : W.State} (hab : ⟪R.vec a, R.vec b⟫_𝕜 = 0)
    (hac : ⟪R.vec a, R.vec c⟫_𝕜 = 0) (hbc : ⟪R.vec b, R.vec c⟫_𝕜 = 0) {ys zs : List W.State}
    (hy : ∀ y ∈ ys, Between R.ans a b y) (hz : ∀ z ∈ zs, Between R.ans a b z) (hx : Between R.ans a c x)
    (xc : ⟪R.vec c, R.vec x⟫_𝕜 ≠ 0) : Exchange x (noes R.ans ys b) (noes R.ans zs b) := by
  obtain ⟨l, la, lc⟩ := R.amplitude' hab hac hbc ys hy
  obtain ⟨m, ma, mc⟩ := R.amplitude' hab hac hbc zs hz
  exact R.exchange_of hac hx la lc ma mc (Or.inr xc)

/-- In three dimensions some three states exclude one another. -/
theorem three (hr : 3 ≤ Module.rank 𝕜 H) : ∃ a b c : W.State,
    Excludes R.ans a b ∧ Excludes R.ans a c ∧ Excludes R.ans b c := by
  obtain ⟨b, hab⟩ := R.exists_b hr (own W)
  obtain ⟨c, hac, hbc⟩ := R.exists_c hr hab
  refine ⟨own W, b, c, (R.excludes _ b).2 ?_, (R.excludes _ c).2 ?_, (R.excludes b c).2 ?_⟩
  · rw [← inner_conj_symm, hab, map_zero]
  · rw [← inner_conj_symm, hac, map_zero]
  · rw [← inner_conj_symm, hbc, map_zero]

end ChainLaw.World.Rep
