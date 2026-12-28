import Answers.Proofs.NumberSystems
import Answers.Proofs.TableWorld
import Shared.Table.OctonionTable

/-!
# The octonion plane is a world with (1)

The whole octonion plane is a world with (1), and it is not a world of projections.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace ComplexConjugate Quaternion

namespace ChainLaw

local notation "N" => Oct.num

/-! ### Neither real nor complex -/

/-- Three unit vectors of the plane cannot be orthogonal to one another. -/
theorem no_three {p1 q1 p2 q2 p3 q3 : ℝ} (h1 : p1 ^ 2 + q1 ^ 2 = 1) (h2 : p2 ^ 2 + q2 ^ 2 = 1)
    (h3 : p3 ^ 2 + q3 ^ 2 = 1) (h12 : p1 * p2 + q1 * q2 = 0) (h13 : p1 * p3 + q1 * q3 = 0)
    (h23 : p2 * p3 + q2 * q3 = 0) : False := by
  have a2 : (p1 * q2 - q1 * p2) ^ 2 = 1 := by
    have : (p1 * q2 - q1 * p2) ^ 2 + (p1 * p2 + q1 * q2) ^ 2 =
      (p1 ^ 2 + q1 ^ 2) * (p2 ^ 2 + q2 ^ 2) := by ring
    rw [h12, h1, h2] at this; linarith
  have a3 : (p1 * q3 - q1 * p3) ^ 2 = 1 := by
    have : (p1 * q3 - q1 * p3) ^ 2 + (p1 * p3 + q1 * q3) ^ 2 =
      (p1 ^ 2 + q1 ^ 2) * (p3 ^ 2 + q3 ^ 2) := by ring
    rw [h13, h1, h3] at this; linarith
  have a23 : (p1 * q2 - q1 * p2) * (p1 * q3 - q1 * p3) = 0 := by
    have : (p1 * q2 - q1 * p2) * (p1 * q3 - q1 * p3) + (p1 * p2 + q1 * q2) * (p1 * p3 + q1 * q3) =
      (p1 ^ 2 + q1 ^ 2) * (p2 * p3 + q2 * q3) := by ring
    rw [h12, h23] at this; linarith
  rcases mul_eq_zero.1 a23 with h | h
  · rw [h] at a2; norm_num at a2
  · rw [h] at a3; norm_num at a3

namespace World

variable {A : Type*} {W : World A} {ans : W.State → A}

/-- On a sphere of dimension at most two no three points of the equator are orthogonal to one
    another. -/
theorem no_equator {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {e : H} {Qh : A → H →L[𝕜] H} (R : Rep W e Qh) (O : W.Premise1 ans)
    {c a x y z : W.State} (ca : c.prob [ans a] = 0)
    (xc : x.prob [ans c] = 1 / 2) (xa : x.prob [ans a] = 1 / 2) (yc : y.prob [ans c] = 1 / 2)
    (ya : y.prob [ans a] = 1 / 2) (zc : z.prob [ans c] = 1 / 2) (za : z.prob [ans a] = 1 / 2)
    (xy : x.prob [ans y] = 1 / 2) (xz : x.prob [ans z] = 1 / 2) (yz : y.prob [ans z] = 1 / 2) :
    False := by
  -- the probabilities do not depend on the choice of the questions
  have born : ∀ s t : W.State, s.prob [ans t] = ‖⟪R.vec t, R.vec s⟫_𝕜‖ ^ 2 := by
    intro s t
    rw [← R.prob_ans]
    have h := O.same_of_certain (Q := ans t) (R := R.ans t) fun s => by
      rw [O.certain, R.one.certain]
    obtain ⟨w, _, hs⟩ := s.2
    show s.1 [ans t] = s.1 [R.ans t]
    rw [hs, hs, show W.P (w ++ [ans t]) = W.P (w ++ [R.ans t]) from h w []]
  rw [born] at ca xc xa yc ya zc za xy xz yz
  set C := R.vec c
  set B := R.vec a
  have nC : ‖C‖ = 1 := R.norm_vec c
  have nB : ‖B‖ = 1 := R.norm_vec a
  have oBC : ⟪B, C⟫_𝕜 = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ca)
  have oCB : ⟪C, B⟫_𝕜 = 0 := by rw [← inner_conj_symm, oBC, map_zero]
  have CC : ⟪C, C⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, nC]; simp
  have BB : ⟪B, B⟫_𝕜 = 1 := by rw [inner_self_eq_norm_sq_to_K, nB]; simp
  -- a unit vector on the line of `C` and `B`
  have dec : ∀ s : W.State, ‖⟪C, R.vec s⟫_𝕜‖ ^ 2 = 1 / 2 → ‖⟪B, R.vec s⟫_𝕜‖ ^ 2 = 1 / 2 →
      R.vec s = ⟪C, R.vec s⟫_𝕜 • C + ⟪B, R.vec s⟫_𝕜 • B := by
    intro s h1 h2
    set v := R.vec s
    rw [← sub_eq_zero, ← norm_eq_zero, ← pow_eq_zero_iff two_ne_zero]
    have k : ‖v‖ ^ 2 = ‖⟪C, v⟫_𝕜 • C + ⟪B, v⟫_𝕜 • B‖ ^ 2 +
        ‖v - (⟪C, v⟫_𝕜 • C + ⟪B, v⟫_𝕜 • B)‖ ^ 2 := by
      have o : ⟪⟪C, v⟫_𝕜 • C + ⟪B, v⟫_𝕜 • B, v - (⟪C, v⟫_𝕜 • C + ⟪B, v⟫_𝕜 • B)⟫_𝕜 = 0 := by
        simp only [inner_sub_right, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          CC, BB, oBC, oCB]
        ring
      conv_lhs => rw [show v = (⟪C, v⟫_𝕜 • C + ⟪B, v⟫_𝕜 • B) + (v - (⟪C, v⟫_𝕜 • C + ⟪B, v⟫_𝕜 • B)) by abel]
      rw [norm_add_sq (𝕜 := 𝕜), o]; simp
    have k2 : ‖⟪C, v⟫_𝕜 • C + ⟪B, v⟫_𝕜 • B‖ ^ 2 = 1 := by
      have o : ⟪⟪C, v⟫_𝕜 • C, ⟪B, v⟫_𝕜 • B⟫_𝕜 = 0 := by
        rw [inner_smul_left, inner_smul_right, oCB]; ring
      rw [norm_add_sq (𝕜 := 𝕜), o, norm_smul, norm_smul, nC, nB, mul_one, mul_one, h1, h2]
      simp; norm_num
    have k3 : ‖v‖ = 1 := R.norm_vec s
    rw [k3, k2] at k; linarith
  -- the angle of a state of the equator
  let u : W.State → 𝕜 := fun s => 2 * ((starRingEnd 𝕜) ⟪C, R.vec s⟫_𝕜 * ⟪B, R.vec s⟫_𝕜)
  have nu : ∀ s : W.State, ‖⟪C, R.vec s⟫_𝕜‖ ^ 2 = 1 / 2 → ‖⟪B, R.vec s⟫_𝕜‖ ^ 2 = 1 / 2 →
      RCLike.re (u s) ^ 2 + RCLike.im (u s) ^ 2 = 1 := by
    intro s h1 h2
    have : ‖u s‖ ^ 2 = 1 := by
      show ‖2 * ((starRingEnd 𝕜) ⟪C, R.vec s⟫_𝕜 * ⟪B, R.vec s⟫_𝕜)‖ ^ 2 = 1
      rw [norm_mul, norm_mul, RCLike.norm_conj, mul_pow, mul_pow, h1, h2]; norm_num
    rw [← this, RCLike.norm_sq_eq_def]; ring
  have orth : ∀ s t : W.State, ‖⟪C, R.vec s⟫_𝕜‖ ^ 2 = 1 / 2 → ‖⟪B, R.vec s⟫_𝕜‖ ^ 2 = 1 / 2 →
      ‖⟪C, R.vec t⟫_𝕜‖ ^ 2 = 1 / 2 → ‖⟪B, R.vec t⟫_𝕜‖ ^ 2 = 1 / 2 →
      ‖⟪R.vec t, R.vec s⟫_𝕜‖ ^ 2 = 1 / 2 →
      RCLike.re (u s) * RCLike.re (u t) + RCLike.im (u s) * RCLike.im (u t) = 0 := by
    intro s t h1 h2 h3 h4 h5
    have e1 : ⟪R.vec t, R.vec s⟫_𝕜 = (starRingEnd 𝕜) ⟪C, R.vec t⟫_𝕜 * ⟪C, R.vec s⟫_𝕜 +
        (starRingEnd 𝕜) ⟪B, R.vec t⟫_𝕜 * ⟪B, R.vec s⟫_𝕜 := by
      conv_lhs => rw [dec t h3 h4]
      rw [inner_add_left, inner_smul_left, inner_smul_left]
    rw [e1] at h5
    set α := ⟪C, R.vec s⟫_𝕜
    set β := ⟪B, R.vec s⟫_𝕜
    set γ := ⟪C, R.vec t⟫_𝕜
    set δ := ⟪B, R.vec t⟫_𝕜
    show RCLike.re (2 * ((starRingEnd 𝕜) α * β)) * RCLike.re (2 * ((starRingEnd 𝕜) γ * δ)) +
      RCLike.im (2 * ((starRingEnd 𝕜) α * β)) * RCLike.im (2 * ((starRingEnd 𝕜) γ * δ)) = 0
    have two_re : RCLike.re (2 : 𝕜) = 2 := by simp
    have two_im : RCLike.im (2 : 𝕜) = 0 := by simp
    rw [RCLike.norm_sq_eq_def] at h1 h2 h3 h4 h5
    simp only [RCLike.mul_re, RCLike.mul_im, RCLike.conj_re, RCLike.conj_im, map_add, two_re, two_im]
      at h5 ⊢
    nlinarith
  exact no_three (nu x xc xa) (nu y yc ya) (nu z zc za) (orth x y xc xa yc ya xy)
    (orth x z xc xa zc za xz) (orth y z yc ya zc za yz)

end World

open World

/-- Two quaternions that are orthogonal to one another and to the unit. -/
theorem quat_units : ∃ i j : ℍ, ‖i‖ = 1 ∧ ‖j‖ = 1 ∧ ⟪(1 : ℍ), i⟫_ℝ = 0 ∧ ⟪(1 : ℍ), j⟫_ℝ = 0 ∧
    ⟪i, j⟫_ℝ = 0 := by
  let i : ℍ := ⟨0, 1, 0, 0⟩
  let j : ℍ := ⟨0, 0, 1, 0⟩
  have n : ∀ q : ℍ, ‖q‖ ^ 2 = 1 → ‖q‖ = 1 := fun q h =>
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [h, one_pow])
  refine ⟨i, j, n _ ?_, n _ ?_, ?_, ?_, ?_⟩
  · rw [quat_sq]; norm_num [i]
  · rw [quat_sq]; norm_num [j]
  all_goals
    rw [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star]
    norm_num [i, j]

/-- A world whose states are the points of the octonion plane. -/
theorem octonion_states {W : World (Pt × Bool)} {st : Pt ≃ W.State}
    (pr : ∀ x y, (st x).prob [(y, true)] = x.p y) (no : ∀ y, W.no (y, true) = (y, false))
    (O : W.Premise1 fun s => (st.symm s, true)) :
    W.ThreeStates (fun s => (st.symm s, true)) ∧
    (∃ Φ, W.OctonionRep (fun s => (st.symm s, true)) Φ ∧ Function.Surjective Φ) ∧
    ∀ a b c, Excludes (fun s => (st.symm s, true)) a b → Excludes (fun s => (st.symm s, true)) a c →
      Excludes (fun s => (st.symm s, true)) b c → OrderCanMatter (fun s => (st.symm s, true)) a b c ∧
        ¬ RoundTripsExchange (fun s => (st.symm s, true)) a b c := by
  have pr' : ∀ x y : Pt, (st x).prob [(st.symm (st y), true)] = x.p y := fun x y => by
    rw [st.symm_apply_apply, pr]
  let o2 : Pt := Pt.swap Pt.o1
  have p1 : Pt.o1.p Pt.o = 0 := Pt.p_o _
  have p2 : o2.p Pt.o = 0 := Pt.p_o _
  have p3 : o2.p Pt.o1 = 0 := by
    show (0 : ℝ) * 0 + 0 * 1 + 1 * 0 + 2 * (⟪(0 : Oct), 0⟫_ℝ + ⟪(N).conj 0, 0⟫_ℝ + ⟪(0 : Oct), 0⟫_ℝ) = 0
    simp only [inner_zero_right]; norm_num
  have h3 : W.ThreeStates (fun s => (st.symm s, true)) :=
    ⟨st o2, st Pt.o1, st Pt.o, (pr' _ _).trans p3, (pr' _ _).trans p2, (pr' _ _).trans p1⟩
  have h3' : O.table.Three := h3
  -- the states are the points
  have rep : W.OctonionRep (fun s => (st.symm s, true)) fun s => (st.symm s).toOP2 := by
    refine ⟨fun x y => ?_, ?_, fun x y hxy => ?_, ?_⟩
    · obtain ⟨x, rfl⟩ := st.surjective x
      obtain ⟨y, rfl⟩ := st.surjective y
      rw [pr', st.symm_apply_apply, st.symm_apply_apply, Pt.toOP2_p]
    · exact (Pt.toOP2_surj.comp st.symm.surjective).denseRange
    · obtain ⟨z, z1, z2⟩ := h3'.apart hxy
      exact ⟨z, z1, z2⟩
    · rintro ⟨y, b⟩
      right
      cases b
      · refine Or.inr ⟨st y, fun x => ?_⟩
        rw [no, st.symm_apply_apply]
      · exact Or.inl ⟨st y, fun x => by rw [st.symm_apply_apply]⟩
  refine ⟨h3, ⟨_, rep, Pt.toOP2_surj.comp st.symm.surjective⟩, ?_⟩
  -- three states of one line show that the numbers are neither real nor complex
  obtain ⟨i, j, hi, hj, i1, j1, ij⟩ := quat_units
  have nm : ∀ q : ℍ, ‖q‖ = 1 → ‖Oct.mk q 0‖ = 1 := fun q hq => by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [Oct.sq]; show ‖q‖ ^ 2 + ‖(0 : ℍ)‖ ^ 2 = _; rw [hq, norm_zero]; norm_num
  have ip : ∀ p q : ℍ, ⟪Oct.mk p 0, Oct.mk q 0⟫_ℝ = ⟪p, q⟫_ℝ := fun p q => by
    rw [WithLp.prod_inner_apply]
    show ⟪p, q⟫_ℝ + ⟪(0 : ℍ), (0 : ℍ)⟫_ℝ = _
    rw [inner_zero_left, add_zero]
  have not : ∀ {𝕜 : Type} [RCLike 𝕜] {H : Type} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
      [CompleteSpace H] {e : H} {Qh : Pt × Bool → H →L[𝕜] H}, ¬ Rep W e Qh := by
    intro 𝕜 _ H _ _ _ e Qh R
    refine no_equator R O (c := st Pt.o) (a := st Pt.o1) (x := st (Pt.half _ (nm 1 norm_one)))
      (y := st (Pt.half _ (nm i hi))) (z := st (Pt.half _ (nm j hj))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [pr', Pt.p_comm]; exact p1
    · rw [pr', Pt.half_o]
    · rw [pr', Pt.half_o1]
    · rw [pr', Pt.half_o]
    · rw [pr', Pt.half_o1]
    · rw [pr', Pt.half_o]
    · rw [pr', Pt.half_o1]
    · rw [pr', Pt.half_p, ip, i1, add_zero]
    · rw [pr', Pt.half_p, ip, j1, add_zero]
    · rw [pr', Pt.half_p, ip, ij, add_zero]
  rcases O.space h3 with ⟨⟨_, _, _, _, _, _, R, -⟩, -⟩ | ⟨⟨_, _, _, _, _, _, R, -⟩, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · exact absurd R not
  · exact absurd R not
  · exact h
  · exact h

/-- **The case of the octonions occurs.**  Some world with (1) has three states that exclude one
    another, its states are all points of the octonion plane, with the standard transition
    probabilities, the order of two noes can matter, and round trips cannot always be exchanged. -/
theorem octonion_world : ∃ (A : Type) (W : World A) (ans : W.State → A), W.Premise1 ans ∧
    W.ThreeStates ans ∧ (∃ Φ, W.OctonionRep ans Φ ∧ Function.Surjective Φ) ∧
    ∀ a b c, Excludes ans a b → Excludes ans a c → Excludes ans b c →
      OrderCanMatter ans a b c ∧ ¬ RoundTripsExchange ans a b c := by
  obtain ⟨st, st1, O⟩ := Pt.table.world_one
  exact ⟨_, _, _, O, octonion_states (fun x y => (st1 x _).trans (Table.run_yes _ _ _)) (fun _ => rfl) O⟩

end ChainLaw
