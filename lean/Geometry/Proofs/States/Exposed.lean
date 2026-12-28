import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Geometry.Proofs.States.Frames

/-!
# Only `x` itself is sure to pass the test for `x`

The test for a pure state `x` is the least test that `x` is sure to pass.  No other state is sure to pass it (`only`).  The
symmetry of the probabilities is not needed for this.

The noes to the other states of a frame of `x`, one after the other, map the cone onto those of its vectors `v` that have
`test x v = e(v)`, and they leave these as they are (`noes`).  Suppose that not all of these are multiples of `x`.  As `x` is an
extreme point, there is a form that is not negative on them and vanishes at `x`, but not at all of them.  The no to `x` makes no
difference to such a form (`forms`).  But it leaves nothing of these vectors, and so the form vanishes at all of them.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.StateSpace.Tests

universe w

variable {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {M : StateSpace W} {T : M.Tests}

/-- the noes to states that exclude one another, one after the other -/
theorem noes {s : Finset W} (hs : T.Excl s) : ∃ Q : W →ₗ[ℝ] W, (∀ v ∈ M.cone, Q v ∈ M.cone) ∧
    (∀ b : W →ₗ[ℝ] ℝ, (∀ v ∈ M.cone, 0 ≤ b v) → (∀ z ∈ s, b z = 0) → b ∘ₗ Q = b) ∧
    (∀ v ∈ M.cone, (∀ z ∈ s, T.test z v = 0) → Q v = v) ∧ ∀ z ∈ s, ∀ v, T.test z (Q v) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨LinearMap.id, fun v hv => hv, fun b _ _ => LinearMap.comp_id b, fun v _ _ => rfl, by simp⟩
  | insert a s ha ih =>
    have ha' := hs.1 a (Finset.mem_insert_self a s)
    obtain ⟨Q, h1, h2, h3, h4⟩ := ih (hs.sub (Finset.subset_insert a s))
    refine ⟨T.no a ∘ₗ Q, fun v hv => T.maps a ha' _ (h1 v hv), fun b hb hz => ?_, fun v hv hz => ?_, fun z hz v => ?_⟩
    · rw [← LinearMap.comp_assoc, T.forms ha' hb (hz a (Finset.mem_insert_self a s))]
      exact h2 b hb fun z hz' => hz z (Finset.mem_insert_of_mem hz')
    · show T.no a (Q v) = v
      rw [h3 v hv fun z hz' => hz z (Finset.mem_insert_of_mem hz')]
      exact T.no_fix ha' hv (hz a (Finset.mem_insert_self a s))
    · show T.test z (T.no a (Q v)) = 0
      rcases Finset.mem_insert.1 hz with rfl | hz'
      · exact LinearMap.congr_fun (T.test_no ha') (Q v)
      · have hzp := hs.1 z hz
        have h5 := LinearMap.congr_fun (T.forms ha' (b := (T.test z).toLinearMap) (fun v hv => T.test_nonneg hzp hv)
          (hs.2 z hz a (Finset.mem_insert_self a s) fun e => ha (e ▸ hz'))) (Q v)
        exact h5.trans (h4 z hz' v)

/-- the cone has an inner point -/
theorem exists_interior (M : StateSpace W) : (interior M.cone).Nonempty := by
  have cv : Convex ℝ M.cone := fun v hv w hw r s hr hs _ => M.add_mem (M.smul_mem hr hv) (M.smul_mem hs hw)
  have zero : (0 : W) ∈ M.cone := by
    obtain ⟨a, ha, -⟩ := M.norm_lt (w := 0) (r := 1) (by simp)
    simpa using M.smul_mem le_rfl ha
  rw [cv.interior_nonempty_iff_affineSpan_eq_top]
  have : (affineSpan ℝ M.cone : Set W) = Submodule.span ℝ M.cone := by
    have := affineSpan_insert_zero (k := ℝ) M.cone
    rwa [Set.insert_eq_of_mem zero] at this
  exact SetLike.coe_injective (by rw [this, span_cone]; rfl)

/-- **Only `x` itself is sure to pass the test for `x`.** -/
theorem only {y w : W} (hy : y ∈ M.pure) (hw : w ∈ M.states) (h : T.test y w = 1) : w = y := by
  classical
  by_contra ne
  have hys := pure_state hy
  -- a frame with `y`, and the noes to its other states
  obtain ⟨t, sub, ht, sum⟩ := exists_frame (T := T) (s := {y}) ⟨by simpa using hy, by simp +contextual⟩
  have yt : y ∈ t := sub (Finset.mem_singleton_self y)
  obtain ⟨Q, q1, q2, q3, q4⟩ := noes (ht.sub (Finset.erase_subset y t))
  have total : ∀ v, M.e v = T.test y v + ∑ z ∈ t.erase y, T.test z v := fun v => by
    have := LinearMap.congr_fun sum v
    rw [LinearMap.sum_apply, ← Finset.add_sum_erase t _ yt] at this
    exact this
  have inF : ∀ v ∈ M.cone, T.test y v = M.e v → Q v = v := fun v hv e => q3 v hv fun z hz => by
    have h1 := total v
    rw [e, left_eq_add] at h1
    exact (Finset.sum_eq_zero_iff_of_nonneg fun z hz => T.test_nonneg (ht.1 z (Finset.mem_of_mem_erase hz)) hv).1 h1 z hz
  have Qy : Q y = y := inF y hys.1 (by rw [T.sure y hy, hys.2])
  have Qw : Q w = w := inF w hw.1 (by rw [h, hw.2])
  have e_Q : ∀ v, M.e (Q v) = T.test y (Q v) := fun v => by
    rw [total (Q v), Finset.sum_eq_zero fun z hz => q4 z hz v, add_zero]
  have QQ : ∀ v ∈ M.cone, Q (Q v) = Q v := fun v hv => q3 _ (q1 v hv) fun z hz => q4 z hz v
  -- the vectors that `Q` takes into the cone
  let C : Set W := Q ⁻¹' M.cone
  have cont : Continuous Q := Q.continuous_of_finiteDimensional
  have sub' : M.cone ⊆ C := q1
  have cv : Convex ℝ C := fun v hv w hw r s hr hs _ => by
    show Q (r • v + s • w) ∈ M.cone
    rw [map_add, map_smul, map_smul]; exact M.add_mem (M.smul_mem hr hv) (M.smul_mem hs hw)
  have Cadd : ∀ {a v}, a ∈ interior C → v ∈ C → a + v ∈ interior C := fun {a v} ha hv => by
    have op : IsOpen ((fun x => x + v) '' interior C) := (Homeomorph.addRight v).isOpenMap _ isOpen_interior
    refine interior_maximal ?_ op ⟨a, ha, rfl⟩
    rintro _ ⟨x, hx, rfl⟩
    show Q (x + v) ∈ M.cone
    rw [map_add]; exact M.add_mem (interior_subset hx : x ∈ C) hv
  obtain ⟨a, ha⟩ := exists_interior M
  have ha' : a ∈ interior C := interior_mono sub' ha
  -- `y` is not an inner point
  have out : y ∉ interior C := fun hin => by
    have cts : Continuous fun ε : ℝ => y + ε • (y - w) := by fun_prop
    have nb : ∀ᶠ ε in nhds (0 : ℝ), y + ε • (y - w) ∈ C :=
      cts.continuousAt.eventually (by simpa using mem_interior_iff_mem_nhds.1 hin)
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 nb
    have h1 : y + (δ / 2) • (y - w) ∈ C := hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    have h2 : y + (δ / 2) • (y - w) ∈ M.states := by
      refine ⟨?_, ?_⟩
      · have : Q (y + (δ / 2) • (y - w)) ∈ M.cone := h1
        rwa [map_add, map_smul, map_sub, Qy, Qw] at this
      · rw [map_add, map_smul, map_sub, hys.2, hw.2, sub_self, smul_zero, add_zero]
    have p : 0 < 1 + δ / 2 := by positivity
    refine ne ((mem_extremePoints_iff_left.1 hy).2 w hw _ h2 ⟨(δ / 2) / (1 + δ / 2), 1 / (1 + δ / 2), by positivity, by positivity,
      by field_simp; ring, ?_⟩)
    rw [smul_add, smul_smul, ← sub_eq_zero]
    have e1 : (1 / (1 + δ / 2) : ℝ) = 1 - (δ / 2) / (1 + δ / 2) := by field_simp; ring
    have e2 : (1 / (1 + δ / 2) * (δ / 2) : ℝ) = (δ / 2) / (1 + δ / 2) := by field_simp
    rw [e2, e1]; module
  -- a form that is greater on the inner points than at `y`
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point cv.interior isOpen_interior out
  have far : ∀ {v}, v ∈ C → 0 ≤ -f v := fun {v} hv => by
    by_contra k
    have k' : 0 < f v := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt ((f y - f a) / f v)
    have h1 := hf _ (Cadd ha' (show ((n : ℝ) • v) ∈ C by
      show Q ((n : ℝ) • v) ∈ M.cone
      rw [map_smul]; exact M.smul_mem (Nat.cast_nonneg n) hv))
    rw [map_add, map_smul, smul_eq_mul] at h1
    rw [div_lt_iff₀ k'] at hn
    linarith
  have fy : f y = 0 := by
    refine le_antisymm (by linarith [far (sub' hys.1)]) ?_
    by_contra k
    have k' : f y < 0 := not_le.1 k
    have fa : f a < 0 := (hf a ha').trans k'
    -- a small multiple of the inner point
    let r : ℝ := f y / (2 * f a)
    have r0 : 0 < r := div_pos_of_neg_of_neg k' (by linarith)
    have hr : r • a ∈ interior C := by
      have op : IsOpen ((fun x => r • x) '' interior C) := (Homeomorph.smulOfNeZero r r0.ne').isOpenMap _ isOpen_interior
      refine interior_maximal ?_ op ⟨a, ha', rfl⟩
      rintro _ ⟨x, hx, rfl⟩
      show Q (r • x) ∈ M.cone
      rw [map_smul]; exact M.smul_mem r0.le (interior_subset hx : x ∈ C)
    have fa0 : f a ≠ 0 := fa.ne
    have h1 := hf _ hr
    rw [map_smul, smul_eq_mul, show r * f a = f y / 2 by simp only [r]; field_simp] at h1
    linarith
  let b : W →ₗ[ℝ] ℝ := -f.toLinearMap
  have b0 : ∀ v ∈ M.cone, 0 ≤ b v := fun v hv => far (sub' hv)
  have by0 : b y = 0 := by show -f y = 0; rw [fy, neg_zero]
  -- it vanishes on the cone
  have bz : b = 0 := ext_cone' (M := M) fun v hv => by
    have h1 : b v = b (Q v) := by
      have k1 := far (v := v - Q v) (by show Q (v - Q v) ∈ M.cone; rw [map_sub, QQ v hv, sub_self]; simpa using M.smul_mem le_rfl hv)
      have k2 := far (v := Q v - v) (by show Q (Q v - v) ∈ M.cone; rw [map_sub, QQ v hv, sub_self]; simpa using M.smul_mem le_rfl hv)
      rw [map_sub] at k1 k2
      show -f v = -f (Q v)
      linarith
    have h2 : T.no y (Q v) = 0 := by
      by_contra k
      have := e_pos (T.maps y hy _ (q1 v hv)) k
      rw [T.weight y hy _ (q1 v hv), e_Q, sub_self] at this
      exact lt_irrefl _ this
    have h3 := LinearMap.congr_fun (T.forms hy b0 by0) (Q v)
    rw [LinearMap.comp_apply, h2, map_zero] at h3
    rw [h1, ← h3]; rfl
  have h1 := hf a ha'
  have h2 : b a = 0 := by rw [bz]; rfl
  have h3 : -f a = 0 := h2
  rw [fy] at h1
  linarith

end ChainLaw.StateSpace.Tests
