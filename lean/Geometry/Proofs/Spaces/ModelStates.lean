import Geometry.Proofs.Spaces.FormOfLaw
import Geometry.Proofs.Spaces.InfiniteFaces
import Shared.Space.Dimension

/-!
# The states of a model on a Hilbert space

Let the propositions of a model be the orthoclosed subspaces of a space `V` of dimension at least three with
scalars `K = ℝ`, `ℂ` or `ℍ`, and let the pure states have the Born weight.  Nothing is assumed about the other
states.  For a vector `β` of the state space let `N_β(v) = |v|² β(⟨v⟩)`.  This function has the parallelogram
law: if `v`, `w` lie in the subspace `Q`, there are `v'`, `w'`, orthogonal and of the same length, with the
projections `v`, `w` on `Q`.  After the filter of `Q` the law for `v`, `w` is that for `v'`, `w'`, and this is
the additivity of the propositions.  So the restriction of a state to a subspace of finite dimension is a sum of
pure states.  If `V` has infinite dimension, the states after the filters of the subspaces of finite dimension
converge, and their limit is a filter.  It is the identity on the pure states.  By Axiom 7 there is only one
such filter, the identity.  Hence the pure states span a dense subspace.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

universe u v w

namespace ChainLaw

namespace Postulate

open StateSpace Herm Herm.Closed Scalars

variable {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Herm D V}
  {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  {W : Type w} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W}

/-- a finite join of atoms has finite dimension -/
theorem sup_finite [DecidableEq (Point H.Closed)] (s : Finset (Point H.Closed)) : FiniteDimensional Dᵐᵒᵖ (s.sup fun x => x.1).1 := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; exact inferInstanceAs (FiniteDimensional Dᵐᵒᵖ (⊥ : Submodule Dᵐᵒᵖ V))
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    obtain ⟨v, hv, e⟩ := exists_cline a
    have f1 : a.1.1.FG := by rw [e]; exact span_fg v
    have f2 : (s.sup fun x => x.1).1.FG := Submodule.fg_iff_finiteDimensional _ |>.2 ih
    have : (a.1 ⊔ s.sup fun x => x.1).1 = a.1.1 ⊔ (s.sup fun x => x.1).1 := H.perp_perp (f1.sup f2)
    show FiniteDimensional Dᵐᵒᵖ (a.1 ⊔ s.sup fun x => x.1).1
    rw [this]; exact Submodule.fg_iff_finiteDimensional _ |>.1 (f1.sup f2)

/-- a proposition of finite dimension vanishes at a vector, if all atoms do -/
theorem eff_zero_of_atoms (A : Postulate M (Herm.Closed.ortho H)) {κ : W} :
    ∀ (n : ℕ) (c : H.Closed) [FiniteDimensional Dᵐᵒᵖ c.1], Module.finrank Dᵐᵒᵖ c.1 = n → (∀ y : Point H.Closed, y.1 ≤ c → A.eff y.1 κ = 0) → A.eff c κ = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c _ hn z
    by_cases c0 : c = ⊥
    · rw [c0, A.eff_bot]; rfl
    obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff c.1).1 fun k => c0 (Subtype.ext k)
    set y := cline H v v0
    have yc : y.1 ≤ c := (cline_le v0).2 hv
    obtain ⟨h1, h2⟩ : c = y.1 ⊔ (c ⊓ (Closed.ortho H).perp y.1) ∧ y.1 ≤ (Closed.ortho H).perp (c ⊓ (Closed.ortho H).perp y.1) := by
      refine ⟨(A.modular.split yc).symm, ?_⟩
      have := (Closed.ortho H).anti (show c ⊓ (Closed.ortho H).perp y.1 ≤ (Closed.ortho H).perp y.1 from inf_le_right)
      rwa [(Closed.ortho H).invol] at this
    have lt : (c ⊓ (Closed.ortho H).perp y.1).1 < c.1 := lt_of_le_of_ne inf_le_left fun k => by
      have : v ∈ (c ⊓ (Closed.ortho H).perp y.1).1 := by rw [k]; exact hv
      exact H.q_ne v0 (this.2 v (Submodule.mem_span_singleton_self v))
    have fin : FiniteDimensional Dᵐᵒᵖ (c ⊓ (Closed.ortho H).perp y.1).1 := Submodule.finiteDimensional_of_le lt.le
    have := ih _ (by rw [← hn]; exact Submodule.finrank_lt_finrank_of_lt lt) (c ⊓ (Closed.ortho H).perp y.1) rfl fun x hx => z x (hx.trans inf_le_left)
    conv_lhs => rw [h1, A.eff_sup h2]
    show A.eff y.1 κ + A.eff _ κ = 0
    rw [z y yc, this, add_zero]

section weights

variable (S : HilData H K) (A : Postulate M (Herm.Closed.ortho H)) (F : H.FitsAll A.p S.φ)

/-- the weight of a vector, `β ↦ |v|² β(⟨v⟩)` -/
def wt (v : Hil S) : W →L[ℝ] ℝ := open Classical in if h : S.out v ≠ 0 then ‖v‖ ^ 2 • A.eff (cline H (S.out v) h).1 else 0

/-- the pure state of a vector, times the square of its length -/
def pst (v : Hil S) : W := open Classical in if h : S.out v ≠ 0 then ‖v‖ ^ 2 • A.st (cline H (S.out v) h) else 0

theorem wt_ne {v : Hil S} (h : S.out v ≠ 0) (β : W) : wt S A v β = ‖v‖ ^ 2 * A.eff (cline H (S.out v) h).1 β := by unfold wt; rw [dif_pos h]; rfl
theorem wt_zero (β : W) : wt S A 0 β = 0 := by unfold wt; rw [dif_neg (fun k => k rfl)]; rfl
theorem pst_ne {v : Hil S} (h : S.out v ≠ 0) : pst S A v = ‖v‖ ^ 2 • A.st (cline H (S.out v) h) := by unfold pst; rw [dif_pos h]
theorem pst_zero : pst S A 0 = 0 := by unfold pst; rw [dif_neg (fun k => k rfl)]

theorem out_ne {v : Hil S} : S.out v ≠ 0 ↔ v ≠ 0 := Iff.rfl

include F in
/-- `p(⟨v⟩, ⟨u⟩) = |h(u, v)|² / (|u|² |v|²)` -/
theorem p_lines {u v : Hil S} (hu : S.out u ≠ 0) (hv : S.out v ≠ 0) : A.p (cline H (S.out v) hv) (cline H (S.out u) hu).1 = ‖S.ip u v‖ ^ 2 / (‖u‖ ^ 2 * ‖v‖ ^ 2) := by
  rw [S.norm_sq, S.norm_sq]; exact F.value S.he hv hu

include F in
/-- **the weight of `u` in the state of `v`** is `|h(u, v)|²` -/
theorem wt_pst (u v : Hil S) : wt S A u (pst S A v) = ‖S.ip u v‖ ^ 2 := by
  by_cases hu : u = 0
  · have : S.ip (0 : Hil S) v = 0 := (S.ip_zero).2 (H.zero_left _)
    rw [hu, wt_zero, this, norm_zero]; ring
  by_cases hv : v = 0
  · have : S.ip u (0 : Hil S) = 0 := (S.ip_zero).2 (H.zero_right _)
    rw [hv, pst_zero, map_zero, this, norm_zero]; ring
  have nu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu
  have nv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  rw [pst_ne S A hv, map_smul, wt_ne S A hu, show A.eff (cline H (S.out u) hu).1 (A.st (cline H (S.out v) hv)) = _ from p_lines S A F hu hv, smul_eq_mul]
  field_simp

theorem pst_cone (v : Hil S) : pst S A v ∈ M.cone := by
  by_cases h : v = 0
  · rw [h, pst_zero]; exact M.zero_mem
  · rw [pst_ne S A h]; exact M.smul_mem (by positivity) (pure_cone (A.st_pure _))

theorem e_pst (v : Hil S) : M.e (pst S A v) = ‖v‖ ^ 2 := by
  by_cases h : v = 0
  · rw [h, pst_zero, map_zero, norm_zero]; ring
  · rw [pst_ne S A h, map_smul, pure_e (A.st_pure _), smul_eq_mul, mul_one]

theorem pst_span (v : Hil S) : pst S A v ∈ Submodule.span ℝ M.pure := by
  by_cases h : v = 0
  · rw [h, pst_zero]; exact Submodule.zero_mem _
  · rw [pst_ne S A h]; exact Submodule.smul_mem _ _ (Submodule.subset_span (A.st_pure _))

/-- the weight scales with the square -/
theorem wt_scale (v : Hil S) (k : K) (β : W) : wt S A (S.rm.rt k v) β = ‖k‖ ^ 2 * wt S A v β := by
  by_cases h : v = 0
  · rw [h, map_zero, wt_zero]; ring
  by_cases k0 : k = 0
  · rw [k0, map_zero, LinearMap.zero_apply, wt_zero, norm_zero]; ring
  have ψ0 : S.ψ k ≠ 0 := fun e => k0 (by rw [← S.φψ k, e, map_zero])
  have h1 : S.out v ≠ 0 := h
  have h' : S.out (S.rm.rt k v) ≠ 0 := smul_ne h1 ψ0
  have e : cline H (S.out (S.rm.rt k v)) h' = cline H (S.out v) h1 := cline_smul h1 ψ0
  rw [wt_ne S A h', wt_ne S A h, e, S.rm.norm]; ring

theorem wt_bound (v : Hil S) {β : W} (hβ : β ∈ M.cone) : 0 ≤ wt S A v β ∧ |wt S A v β| ≤ M.e β * ‖v‖ ^ 2 := by
  by_cases h : v = 0
  · rw [h, wt_zero, norm_zero, abs_zero]; simp
  have b := A.eff_effect (cline H (S.out v) h).1 β hβ
  rw [wt_ne S A h]
  refine ⟨mul_nonneg (by positivity) b.1, ?_⟩
  rw [abs_of_nonneg (mul_nonneg (by positivity) b.1), mul_comm]
  exact mul_le_mul_of_nonneg_right b.2 (by positivity)

/-- **the weight after a filter** is the weight of the projection -/
theorem wt_after (F : H.FitsAll A.p S.φ) (one : ∀ z : Point H.Closed, z.1 ≠ ⊤) {Q : H.Closed} {v u : Hil S} (hu : S.out u ∈ Q.1) (o : S.out (v - u) ∈ H.perp Q.1) (β : W) :
    wt S A v (A.π Q β) = wt S A u β := by
  by_cases u0 : u = 0
  · rw [u0, wt_zero]
    by_cases v0 : v = 0
    · rw [v0, wt_zero]
    have v1 : S.out v ≠ 0 := v0
    rw [u0, sub_zero] at o
    have o' : (cline H (S.out v) v1).1 ≤ (Closed.ortho H).perp Q := (cline_le v1).2 o
    rw [wt_ne S A v1, A.zero_after o', mul_zero]
  have uv : S.ip u v = algebraMap ℝ K (‖u‖ ^ 2) := by
    have : S.ip u (v - u) = 0 := S.ip_zero.2 (o _ hu)
    rw [S.ip_sub_right, sub_eq_zero] at this
    rw [this, S.ip_self']
  have v0 : v ≠ 0 := fun k => by
    have z : S.ip u (0 : Hil S) = 0 := (S.ip_zero).2 (H.zero_right _)
    rw [k, z, ← map_zero (algebraMap ℝ K)] at uv
    have := Scalars.real_inj (K := K) uv
    exact u0 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this.symm))
  have nu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 u0
  have nv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 v0
  have u1 : S.out u ≠ 0 := u0
  have v1 : S.out v ≠ 0 := v0
  have hz : (cline H (S.out u) u1).1 ≤ Q := (cline_le u1).2 hu
  have hy : (cline H (S.out v) v1).1 ≤ (cline H (S.out u) u1).1 ⊔ (Closed.ortho H).perp Q := by
    refine (cline_le v1).2 ?_
    have h1 : S.out u ∈ ((cline H (S.out u) u1).1 ⊔ (Closed.ortho H).perp Q).1 := (cline_le u1).1 le_sup_left
    have h2 : S.out (v - u) ∈ ((cline H (S.out u) u1).1 ⊔ (Closed.ortho H).perp Q).1 :=
      (show (Closed.ortho H).perp Q ≤ (cline H (S.out u) u1).1 ⊔ (Closed.ortho H).perp Q from le_sup_right) o
    have := Submodule.add_mem _ h1 h2
    have e : S.out u + S.out (v - u) = S.out v := add_sub_cancel (S.out u) (S.out v)
    rwa [e] at this
  rw [wt_ne S A v1, wt_ne S A u1, A.atom_after hz hy (one _), p_lines S A F v1 u1, S.ip_symm u v, Scalars.norm_star, uv, norm_algebraMap', Real.norm_eq_abs, sq_abs]
  field_simp

/-- the parallelogram law for orthogonal vectors of the same length is the additivity of the propositions -/
theorem wt_orth {u v : Hil S} (o : S.ip u v = 0) (n : ‖u‖ = ‖v‖) (β : W) : wt S A (u + v) β + wt S A (u - v) β = 2 * wt S A u β + 2 * wt S A v β := by
  by_cases u0 : u = 0
  · have v0 : v = 0 := norm_eq_zero.1 (by rw [← n, u0, norm_zero])
    rw [u0, v0, add_zero, sub_zero, wt_zero]; ring
  have nu : 0 < ‖u‖ := norm_pos_iff.2 u0
  have v0 : v ≠ 0 := norm_pos_iff.1 (by rw [← n]; exact nu)
  have re0 : re (0 : K) = 0 := by have := re_smul (0 : ℝ) (0 : K); rwa [zero_smul, zero_mul] at this
  have i : inner ℝ u v = 0 := by rw [S.inner_def, o, re0]
  have ns : ‖u + v‖ ^ 2 = 2 * ‖u‖ ^ 2 := by rw [norm_add_sq_real, i, ← n]; ring
  have nd : ‖u - v‖ ^ 2 = 2 * ‖u‖ ^ 2 := by rw [norm_sub_sq_real, i, ← n]; ring
  have o' : S.ip v u = 0 := by rw [S.ip_symm u v, o, star_zero]
  have sd : S.ip (u + v) (u - v) = 0 := by
    rw [S.ip_add_left, S.ip_sub_right, S.ip_sub_right, o, o', S.ip_self', S.ip_self', n]; abel
  have u1 : S.out u ≠ 0 := u0
  have v1 : S.out v ≠ 0 := v0
  have s1 : S.out (u + v) ≠ 0 := fun k => by
    have k : u + v = 0 := k
    rw [k, norm_zero] at ns; nlinarith
  have d1 : S.out (u - v) ≠ 0 := fun k => by
    have k : u - v = 0 := k
    rw [k, norm_zero] at nd; nlinarith
  set a := cline H (S.out u) u1
  set b := cline H (S.out v) v1
  set s := cline H (S.out (u + v)) s1
  set d := cline H (S.out (u - v)) d1
  -- orthogonal lines
  have orth : ∀ {x y : Hil S} (hx : S.out x ≠ 0) (hy : S.out y ≠ 0), S.ip x y = 0 → (cline H (S.out y) hy).1 ≤ (Closed.ortho H).perp (cline H (S.out x) hx).1 := by
    intro x y hx hy h
    refine (cline_le hy).2 fun z hz => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
    refine H.symm0 ?_
    have : c • S.out x = S.out x <• c.unop := by rw [MulOpposite.op_unop]
    rw [this, H.smul_right, H.symm0 (S.ip_zero.1 h), zero_mul]
  have ba : b.1 ≤ (Closed.ortho H).perp a.1 := orth u1 v1 o
  have ab : a.1 ≤ (Closed.ortho H).perp b.1 := orth v1 u1 o'
  have ds : d.1 ≤ (Closed.ortho H).perp s.1 := orth s1 d1 sd
  have T2 : IsHeightTwo (a.1 ⊔ b.1) := ⟨a.1, a.2, A.covering fun k => b.2.1 (le_bot_iff.1 ((le_inf k ba).trans ((Closed.ortho H).disj a.1).le))⟩
  have ha : S.out u ∈ (a.1 ⊔ b.1).1 := (cline_le u1).1 le_sup_left
  have hb : S.out v ∈ (a.1 ⊔ b.1).1 := (cline_le v1).1 le_sup_right
  have sT : s.1 ≤ a.1 ⊔ b.1 := (cline_le s1).2 (Submodule.add_mem _ ha hb)
  have dT : d.1 ≤ a.1 ⊔ b.1 := (cline_le d1).2 (Submodule.sub_mem _ ha hb)
  obtain ⟨w', e1, e2⟩ := A.plane_split T2 sT
  have dw : d.1 = w'.1 := (w'.2.le_iff.1 (by rw [e1]; exact le_inf dT ds)).resolve_left d.2.1
  have sd' : s.1 ≤ (Closed.ortho H).perp d.1 := by have := (Closed.ortho H).anti ds; rwa [(Closed.ortho H).invol] at this
  have key : A.eff a.1 β + A.eff b.1 β = A.eff s.1 β + A.eff d.1 β := by
    have h1 : A.eff (a.1 ⊔ b.1) β = A.eff a.1 β + A.eff b.1 β := by rw [A.eff_sup ab]; rfl
    have h2 : A.eff (a.1 ⊔ b.1) β = A.eff s.1 β + A.eff d.1 β := by rw [e2, ← dw, A.eff_sup sd']; rfl
    rw [← h1, h2]
  rw [wt_ne S A u1, wt_ne S A v1, wt_ne S A s1, wt_ne S A d1, ns, nd, ← n]
  show 2 * ‖u‖ ^ 2 * A.eff s.1 β + 2 * ‖u‖ ^ 2 * A.eff d.1 β = 2 * (‖u‖ ^ 2 * A.eff a.1 β) + 2 * (‖u‖ ^ 2 * A.eff b.1 β)
  linear_combination (-(2 * ‖u‖ ^ 2)) * key

/-- a vector orthogonal to `u` and `v` is orthogonal to their span -/
theorem pair_perp {u v x : Hil S} (h1 : S.ip u x = 0) (h2 : S.ip v x = 0) : S.out x ∈ H.perp (Submodule.span Dᵐᵒᵖ {S.out u} ⊔ Submodule.span Dᵐᵒᵖ {S.out v}) := by
  intro y hy
  have le : Submodule.span Dᵐᵒᵖ {S.out u} ⊔ Submodule.span Dᵐᵒᵖ {S.out v} ≤ H.perp (Submodule.span Dᵐᵒᵖ {S.out x}) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    all_goals
      intro z hz t ht
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ht
      refine H.symm0 ?_
      have : c • S.out x = S.out x <• c.unop := by rw [MulOpposite.op_unop]
      rw [this, H.smul_right, Set.mem_singleton_iff.1 hz]
    · rw [S.ip_zero.1 h1, zero_mul]
    · rw [S.ip_zero.1 h2, zero_mul]
  exact H.symm0 (le hy _ (Submodule.mem_span_singleton_self _))

/-- a finite subspace of a space of infinite dimension is not everything -/
theorem finite_ne_top (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) {c : H.Closed} (hc : FiniteDimensional Dᵐᵒᵖ c.1) : c ≠ ⊤ := by
  rintro rfl
  exact inf (Module.Finite.equiv (Submodule.topEquiv (R := Dᵐᵒᵖ) (M := V)))

variable (dim : 3 ≤ Module.rank Dᵐᵒᵖ V)

include dim in
/-- in dimension three two vectors have a unit vector orthogonal to them -/
theorem exists_unit_perp (u v : Hil S) : ∃ k : Hil S, ‖k‖ = 1 ∧ S.ip u k = 0 ∧ S.ip v k = 0 := by
  classical
  obtain ⟨t, t0, ht⟩ := H.exists_orth_of_rank (n := 2) {S.out u, S.out v} Finset.card_le_two (by exact_mod_cast dim)
  have n0 : ‖S.inj t‖ ≠ 0 := norm_ne_zero_iff.2 t0
  have z1 : S.ip u (S.inj t) = 0 := S.ip_zero.2 (ht _ (by simp))
  have z2 : S.ip v (S.inj t) = 0 := S.ip_zero.2 (ht _ (by simp))
  exact ⟨‖S.inj t‖⁻¹ • S.inj t, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0], by rw [S.ip_real, z1, zero_mul], by rw [S.ip_real, z2, zero_mul]⟩

include S dim in
theorem pair_ne_top (u v : V) : (ofFG _ ((span_fg (D := D) u).sup (span_fg (D := D) v)) : H.Closed) ≠ ⊤ := by
  intro k
  obtain ⟨t, n, h1, h2⟩ := exists_unit_perp S dim (S.inj u) (S.inj v)
  have h := pair_perp S h1 h2
  have m : S.out t ∈ (ofFG _ ((span_fg (D := D) u).sup (span_fg (D := D) v)) : H.Closed).1 := by rw [k]; exact Submodule.mem_top
  have : S.ip t t = 0 := S.ip_zero.2 (h _ m)
  rw [S.ip_self', n, one_pow, map_one] at this
  exact one_ne_zero this

include S dim in
theorem point_ne_top (z : Point H.Closed) : z.1 ≠ ⊤ := by
  obtain ⟨v, hv, rfl⟩ := exists_cline z
  intro k
  refine pair_ne_top S dim v v (Subtype.ext ?_)
  have k : Submodule.span Dᵐᵒᵖ {v} = ⊤ := congrArg Subtype.val k
  show Submodule.span Dᵐᵒᵖ {v} ⊔ Submodule.span Dᵐᵒᵖ {v} = ⊤
  rw [sup_idem, k]

include dim in
/-- **two vectors are the projections of orthogonal vectors of the same length** -/
theorem exists_lift (u v : Hil S) : ∃ u' v' : Hil S, S.ip u' v' = 0 ∧ ‖u'‖ = ‖v'‖ ∧ (S.ip u (u' - u) = 0 ∧ S.ip v (u' - u) = 0) ∧ S.ip u (v' - v) = 0 ∧ S.ip v (v' - v) = 0 := by
  obtain ⟨k, n, uk, vk⟩ := exists_unit_perp S dim u v
  have re0 : re (0 : K) = 0 := by have := re_smul (0 : ℝ) (0 : K); rwa [zero_smul, zero_mul] at this
  have len : ∀ {x : Hil S} (c : K), S.ip x k = 0 → ‖x + S.rm.rt c k‖ ^ 2 = ‖x‖ ^ 2 + ‖c‖ ^ 2 := by
    intro x c h
    have i : inner ℝ x (S.rm.rt c k) = 0 := by rw [S.inner_def, S.ip_rt, h, zero_mul, re0]
    rw [norm_add_sq_real, i, S.rm.norm, n]; ring
  have sq := fun {x y : Hil S} (h : ‖x‖ ^ 2 = ‖y‖ ^ 2) => (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).1 h
  have z : ∀ x : Hil S, S.ip x (x - x) = 0 := fun x => by rw [S.ip_sub_right, sub_self]
  have z' : ∀ x y : Hil S, S.ip x (y - y) = 0 := fun x y => by rw [S.ip_sub_right, sub_self]
  have d : ∀ {x : Hil S} (y : Hil S) (c : K), S.ip x k = 0 → S.ip x (y + S.rm.rt c k - y) = 0 := fun y c h => by rw [add_sub_cancel_left, S.ip_rt, h, zero_mul]
  by_cases g0 : S.ip u v = 0
  · rcases le_total (‖v‖ ^ 2) (‖u‖ ^ 2) with h | h
    · set c := √(‖u‖ ^ 2 - ‖v‖ ^ 2) with hc
      have c2 : c ^ 2 = ‖u‖ ^ 2 - ‖v‖ ^ 2 := Real.sq_sqrt (by linarith)
      refine ⟨u, v + S.rm.rt (algebraMap ℝ K c) k, by rw [S.ip_add_right, g0, S.ip_rt, uk, zero_mul, add_zero], sq ?_, ⟨z u, z' v u⟩, d v _ uk, d v _ vk⟩
      rw [len _ vk, norm_algebraMap', Real.norm_eq_abs, sq_abs, c2]; ring
    · set c := √(‖v‖ ^ 2 - ‖u‖ ^ 2) with hc
      have c2 : c ^ 2 = ‖v‖ ^ 2 - ‖u‖ ^ 2 := Real.sq_sqrt (by linarith)
      have kv : S.ip k v = 0 := by rw [S.ip_symm v k, vk, star_zero]
      refine ⟨u + S.rm.rt (algebraMap ℝ K c) k, v, by rw [S.ip_add_left, g0, S.rt_ip, kv, mul_zero, add_zero], sq ?_, ⟨d u _ uk, d u _ vk⟩, z' u v, z v⟩
      rw [len _ uk, norm_algebraMap', Real.norm_eq_abs, sq_abs, c2]; ring
  · set g := S.ip u v with hg
    have ng : 0 < ‖g‖ ^ 2 := by positivity
    set Δ := ‖v‖ ^ 2 - ‖u‖ ^ 2 with hΔ
    set r := √(Δ ^ 2 + 4 * ‖g‖ ^ 2) with hr
    have r2 : r ^ 2 = Δ ^ 2 + 4 * ‖g‖ ^ 2 := Real.sq_sqrt (by positivity)
    have r0 : 0 ≤ r := Real.sqrt_nonneg _
    have rΔ : |Δ| < r := by
      refine lt_of_pow_lt_pow_left₀ 2 r0 ?_
      rw [sq_abs, r2]; linarith
    set t := (Δ + r) / 2 with ht
    have t0 : 0 < t := by have := (abs_lt.1 rΔ).1; rw [ht]; linarith
    have te : t * (t - Δ) = ‖g‖ ^ 2 := by rw [ht]; nlinarith
    set a := √t with ha
    have a0 : a ≠ 0 := (Real.sqrt_pos.2 t0).ne'
    have a2 : a ^ 2 = t := Real.sq_sqrt t0.le
    have kk : S.ip k k = 1 := by rw [S.ip_self', n, one_pow, map_one]
    have kv : S.ip k v = 0 := by rw [S.ip_symm v k, vk, star_zero]
    refine ⟨u + S.rm.rt (algebraMap ℝ K a) k, v + S.rm.rt (-(algebraMap ℝ K a⁻¹ * g)) k, ?_, sq ?_, ⟨d u _ uk, d u _ vk⟩, d v _ uk, d v _ vk⟩
    · rw [S.ip_add_left, S.ip_add_right, S.ip_add_right, S.ip_rt, S.rt_ip, S.rt_ip, S.ip_rt, uk, kv, kk, Scalars.star_real, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_neg, ← mul_assoc,
        ← map_mul, mul_inv_cancel₀ a0, map_one, one_mul, ← hg, add_neg_cancel]
    · rw [len _ uk, len _ vk, norm_neg, norm_mul, norm_algebraMap', norm_algebraMap', Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, mul_pow, sq_abs, inv_pow, a2, ← te]
      field_simp; rw [hΔ]; ring

include F dim in
/-- **the parallelogram law for the weights**, for every vector `β` of the state space -/
theorem wt_par (u v : Hil S) (β : W) : wt S A (u + v) β + wt S A (u - v) β = 2 * wt S A u β + 2 * wt S A v β := by
  have fg := (span_fg (D := D) (S.out u)).sup (span_fg (D := D) (S.out v))
  set Q : H.Closed := ofFG _ fg with hQ
  have uQ : S.out u ∈ Q.1 := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have vQ : S.out v ∈ Q.1 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  obtain ⟨u', v', o, n, ⟨h1, h2⟩, h3, h4⟩ := exists_lift S dim u v
  have pu : S.out (u' - u) ∈ H.perp Q.1 := pair_perp S h1 h2
  have pv : S.out (v' - v) ∈ H.perp Q.1 := pair_perp S h3 h4
  have ps : S.out (u' + v' - (u + v)) ∈ H.perp Q.1 := by
    have : u' + v' - (u + v) = (u' - u) + (v' - v) := by abel
    rw [this]; exact Submodule.add_mem _ pu pv
  have pd : S.out (u' - v' - (u - v)) ∈ H.perp Q.1 := by
    have : u' - v' - (u - v) = (u' - u) - (v' - v) := by abel
    rw [this]; exact Submodule.sub_mem _ pu pv
  have one := point_ne_top (H := H) S dim
  have law := wt_orth S A o n (A.π Q β)
  rwa [wt_after S A F one (Q.1.add_mem uQ vQ) ps, wt_after S A F one (Q.1.sub_mem uQ vQ) pd, wt_after S A F one uQ pu, wt_after S A F one vQ pv] at law

/-- a vector at which the weights of a subspace of finite dimension vanish goes to zero under its filter -/
theorem filter_of_wt {Q : H.Closed} [FiniteDimensional Dᵐᵒᵖ Q.1] (Q1 : Q ≠ ⊤) {κ : W} (h : ∀ u : Hil S, S.out u ∈ Q.1 → wt S A u κ = 0) : A.π Q κ = 0 := by
  refine A.filter_eq_zero Q1 fun c hc => ?_
  have : FiniteDimensional Dᵐᵒᵖ c.1 := Submodule.finiteDimensional_of_le (show c.1 ≤ Q.1 from hc)
  refine eff_zero_of_atoms A _ c rfl fun y hy => ?_
  obtain ⟨u, hu, rfl⟩ := exists_cline y
  have := h (S.inj u) ((cline_le hu).1 (hy.trans hc))
  rw [wt_ne S A (v := S.inj u) hu] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 (norm_ne_zero_iff.2 hu))

theorem π_pst_of_mem {Q : H.Closed} {v : Hil S} (h : S.out v ∈ Q.1) : A.π Q (pst S A v) = pst S A v := by
  by_cases v0 : v = 0
  · rw [v0, pst_zero, map_zero]
  · have v1 : S.out v ≠ 0 := v0
    rw [pst_ne S A v1, map_smul, A.π_of_le Q ((cline_le v1).2 h)]

include F in
/-- the filter projects the pure states -/
theorem π_pst {Q : H.Closed} [FiniteDimensional Dᵐᵒᵖ Q.1] (Q1 : Q ≠ ⊤) {v q : Hil S} (hq : S.out q ∈ Q.1) (o : S.out (v - q) ∈ H.perp Q.1) : A.π Q (pst S A v) = pst S A q := by
  rw [← π_pst_of_mem S A hq, ← sub_eq_zero, ← map_sub]
  refine filter_of_wt S A Q1 fun u hu => ?_
  have : S.ip u (v - q) = 0 := S.ip_zero.2 (o _ hu)
  rw [S.ip_sub_right, sub_eq_zero] at this
  rw [map_sub, wt_pst S A F, wt_pst S A F, this, sub_self]

include F dim in
/-- **the restriction of a state to a subspace of finite dimension is a sum of pure states** -/
theorem restrict_sum [FiniteDimensional ℝ K] {α : W} (hα : α ∈ M.cone) {Q : H.Closed} [FiniteDimensional Dᵐᵒᵖ Q.1] (Q1 : Q ≠ ⊤) :
    ∃ l : List (Hil S), (∀ v ∈ l, S.out v ∈ Q.1) ∧ A.π Q α = (l.map (pst S A)).sum := by
  obtain ⟨l, h1, h2⟩ := S.sum_of_squares (N := fun v => wt S A v α) (fun u v => wt_par S A F dim u v α) (B := M.e α) (fun v => (wt_bound S A v hα).2) (fun v k => wt_scale S A v k α)
    _ Q.1 rfl fun v _ => (wt_bound S A v hα).1
  refine ⟨l, h1, ?_⟩
  have fix : A.π Q (l.map (pst S A)).sum = (l.map (pst S A)).sum := by
    rw [map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun v hv => π_pst_of_mem S A (h1 v hv))
  rw [← fix, ← sub_eq_zero, ← map_sub]
  refine filter_of_wt S A Q1 fun u hu => ?_
  rw [map_sub, map_list_sum, List.map_map, sub_eq_zero]
  refine (h2 u hu).trans (congrArg List.sum (List.map_congr_left fun v _ => ?_))
  exact (wt_pst S A F u v).symm

omit [StarRing K] in
theorem _root_.ChainLaw.norm_mix [StarRing K] [Scalars K] (a b : K) {t : ℝ} (ht : t ≠ 0) : ‖t • a + t⁻¹ • b‖ ^ 2 = t ^ 2 * ‖a‖ ^ 2 + (t⁻¹) ^ 2 * ‖b‖ ^ 2 + (‖a + b‖ ^ 2 - ‖a‖ ^ 2 - ‖b‖ ^ 2) := by
  refine Scalars.real_inj (K := K) ?_
  have st : ∀ (r : ℝ) (x : K), star (r • x) = r • star x := fun r x => by
    rw [Algebra.smul_def, StarMul.star_mul, Scalars.star_real, ← Algebra.commutes, ← Algebra.smul_def]
  rw [map_add, map_add, map_sub, map_sub, map_mul, map_mul, ← star_mul_self', ← star_mul_self', ← star_mul_self', ← star_mul_self', star_add, star_add, st, st,
    add_mul, mul_add, mul_add, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, mul_inv_cancel₀ ht, inv_mul_cancel₀ ht, one_smul, one_smul,
    add_mul, mul_add, mul_add, ← Algebra.smul_def, ← Algebra.smul_def, pow_two, pow_two]
  abel

include F dim in
/-- **a pure state and its projection are close** if the rest is short -/
theorem pst_close {v q : Hil S} {s : ℝ} (hs : 0 < s) : ‖pst S A v - pst S A q‖ ≤ 2 * s * ‖q‖ ^ 2 + (2 * s⁻¹ + 1) * ‖v - q‖ ^ 2 + 2 * inner ℝ q (v - q) := by
  classical
  set r := v - q with hr
  set t := √s with ht
  have t0 : t ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have t2 : t ^ 2 = s := Real.sq_sqrt hs.le
  have t2' : (t⁻¹) ^ 2 = s⁻¹ := by rw [inv_pow, t2]
  set m := t • q + t⁻¹ • r with hm
  have fg := (span_fg (D := D) (S.out q)).sup (span_fg (D := D) (S.out r))
  set Q : H.Closed := ofFG _ fg with hQ
  have fin : FiniteDimensional Dᵐᵒᵖ Q.1 := Submodule.fg_iff_finiteDimensional _ |>.1 fg
  have qQ : S.out q ∈ Q.1 := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  have rQ : S.out r ∈ Q.1 := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have ev : v = q + r := by rw [hr]; abel
  have vQ : S.out v ∈ Q.1 := by rw [ev]; exact Q.1.add_mem qQ rQ
  have mQ : S.out m ∈ Q.1 := Q.1.add_mem (S.rt_mem qQ (algebraMap ℝ K t)) (S.rt_mem rQ (algebraMap ℝ K t⁻¹))
  have id : pst S A v - pst S A q = (pst S A r + pst S A m) - (s • pst S A q + s⁻¹ • pst S A r) := by
    rw [← sub_eq_zero]
    set κ := pst S A v - pst S A q - (pst S A r + pst S A m - (s • pst S A q + s⁻¹ • pst S A r)) with hκ
    have fix : A.π Q κ = κ := by
      rw [hκ, map_sub, map_sub, map_sub, map_add, map_add, map_smul, map_smul, π_pst_of_mem S A vQ, π_pst_of_mem S A qQ, π_pst_of_mem S A rQ, π_pst_of_mem S A mQ]
    rw [← fix]
    refine filter_of_wt S A (pair_ne_top S dim _ _) fun u _ => ?_
    have h1 : S.ip u v = S.ip u q + S.ip u r := by rw [ev, S.ip_add_right]
    have h2 : S.ip u m = t • S.ip u q + t⁻¹ • S.ip u r := by
      rw [hm, S.ip_add_right, S.ip_real, S.ip_real, ← Algebra.commutes, ← Algebra.commutes, ← Algebra.smul_def, ← Algebra.smul_def]
    rw [hκ, map_sub, map_sub, map_sub, map_add, map_add, map_smul, map_smul, wt_pst S A F, wt_pst S A F, wt_pst S A F, wt_pst S A F, h1, h2, norm_mix _ _ t0, t2, t2']
    simp only [smul_eq_mul]; ring
  rw [id]
  refine (M.norm_le (M.add_mem (pst_cone S A r) (pst_cone S A m)) (M.add_mem (M.smul_mem hs.le (pst_cone S A q)) (M.smul_mem (inv_pos.2 hs).le (pst_cone S A r)))).trans (le_of_eq ?_)
  have nm : ‖m‖ ^ 2 = s * ‖q‖ ^ 2 + s⁻¹ * ‖r‖ ^ 2 + 2 * inner ℝ q r := by
    rw [hm, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, t2, t2', ← mul_assoc t,
      mul_inv_cancel₀ t0, one_mul]; ring
  rw [map_add, map_add, map_smul, map_smul, e_pst, e_pst, e_pst, nm, smul_eq_mul, smul_eq_mul]; ring

variable (inf : ¬ FiniteDimensional Dᵐᵒᵖ V)

include F inf dim in
/-- the states after the filters of two subspaces `Q ≤ Q'` of finite dimension are close if `Q` and `Q'` have
    nearly the same probability -/
theorem filter_close [FiniteDimensional ℝ K] (om : H.IsOrthomodular) {α : W} (hα : α ∈ M.cone) {Q Q' : H.Closed} [FiniteDimensional Dᵐᵒᵖ Q.1] [FiniteDimensional Dᵐᵒᵖ Q'.1] (h : Q ≤ Q') {s : ℝ}
    (hs : 0 < s) : ‖A.π Q' α - A.π Q α‖ ≤ 2 * s * M.e α + (2 * s⁻¹ + 1) * (A.eff Q' α - A.eff Q α) := by
  have f' : FiniteDimensional Dᵐᵒᵖ Q'.1 := inferInstance
  obtain ⟨l, -, hl⟩ := restrict_sum S A F dim hα (Q := Q') (finite_ne_top inf f')
  -- the projections
  choose q hq ho using fun v : Hil S => om Q (S.out v)
  have hq : ∀ v : Hil S, S.out (S.inj (q v)) ∈ Q.1 := hq
  have ho : ∀ v : Hil S, S.out (v - S.inj (q v)) ∈ H.perp Q.1 := ho
  have re0 : re (0 : K) = 0 := by have := re_smul (0 : ℝ) (0 : K); rwa [zero_smul, zero_mul] at this
  have i : ∀ v : Hil S, inner ℝ (S.inj (q v)) (v - S.inj (q v)) = 0 := fun v => by rw [S.inner_def, S.ip_zero.2 (ho v _ (hq v)), re0]
  have hl' : A.π Q α = (l.map fun v => pst S A (S.inj (q v))).sum := by
    rw [← A.after_after h (finite_ne_top inf inferInstance), hl, map_list_sum, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun v _ => π_pst S A F (finite_ne_top inf inferInstance) (hq v) (ho v))
  have key : ∀ l : List (Hil S), ‖(l.map (pst S A)).sum - (l.map fun v => pst S A (S.inj (q v))).sum‖ ≤
      2 * s * M.e (l.map fun v => pst S A (S.inj (q v))).sum + (2 * s⁻¹ + 1) * (M.e (l.map (pst S A)).sum - M.e (l.map fun v => pst S A (S.inj (q v))).sum) := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      have h1 := pst_close S A F dim (v := v) (q := S.inj (q v)) hs
      rw [i v, mul_zero, add_zero] at h1
      have h2 : ‖v‖ ^ 2 = ‖S.inj (q v)‖ ^ 2 + ‖v - S.inj (q v)‖ ^ 2 := by
        have := norm_add_sq_real (S.inj (q v)) (v - S.inj (q v))
        rw [add_sub_cancel, i v] at this; linarith
      have e : ∀ a b c d : W, a + b - (c + d) = (a - c) + (b - d) := fun a b c d => by abel
      rw [e, map_add, map_add, e_pst, e_pst]
      refine (norm_add_le _ _).trans ?_
      have : ‖v - S.inj (q v)‖ ^ 2 = ‖v‖ ^ 2 - ‖S.inj (q v)‖ ^ 2 := by linarith
      rw [this] at h1
      linarith
  have k := key l
  rw [← hl, ← hl', A.e_after, A.e_after] at k
  have b := (A.eff_effect Q α hα).2
  have : 2 * s * A.eff Q α ≤ 2 * s * M.e α := mul_le_mul_of_nonneg_left b (by positivity)
  linarith

end weights

/-! ### The limit is a filter -/

section limit

variable {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} (A : Postulate M O)

/-- **an operation that is the identity on the pure states is `Φ(1)`**: it is a filter, and by Axiom 7 there is
    only one filter with the proposition `1` -/
theorem eq_filter_top {φ : W →ₗ[ℝ] W} (h : M.IsOperation φ) (id : ∀ α ∈ M.pure, φ α = α) : φ = A.Φ ⊤ := by
  have fil : M.IsFilter A.fil φ :=
    { toIsOperation := h
      P1 := fun α hα => ⟨1, zero_le_one, α, hα, by rw [id α hα, one_smul]⟩
      F1 := fun α hα _ => id α hα
      F2 := fun α hα => by rw [id α hα, id α hα]
      I1 := fun α hα _ => by rw [id α hα, pure_e hα, inv_one, one_smul]; exact (((A.S1 α hα).2 α hα).2 rfl).symm }
  have mem : φ ∈ Set.range A.Φ := by rw [A.Φ_range]; exact fil
  obtain ⟨a, ha⟩ := mem
  have : (⊤ : L) ≤ a := A.atomistic _ _ fun x _ => (A.p_one x a).1 (by
    show A.eff a (A.st x) = 1
    rw [A.Φ_eff a _ (A.st_pure x), ha, id _ (A.st_pure x), pure_e (A.st_pure x)])
  rw [← ha, top_le_iff.1 this]

end limit

section dense

variable [CompleteSpace W] [FiniteDimensional ℝ K] (S : HilData H K) (A : Postulate M (Herm.Closed.ortho H)) (F : H.FitsAll A.p S.φ) (dim : 3 ≤ Module.rank Dᵐᵒᵖ V) (inf : ¬ FiniteDimensional Dᵐᵒᵖ V) (om : H.IsOrthomodular)

include S F dim inf om

/-- the states after the filters of the subspaces of finite dimension converge -/
theorem filters_converge {α : W} (hα : α ∈ M.cone) : ∃ β, Filter.Tendsto (fun s : Finset (Point H.Closed) => A.π (s.sup fun x => x.1) α) Filter.atTop (nhds β) := by
  classical
  have mono : Monotone fun s : Finset (Point H.Closed) => A.eff (s.sup fun x => x.1) α := fun s t h => (A.le_iff _ _).1 (Finset.sup_mono h) α hα
  have bdd : BddAbove (Set.range fun s : Finset (Point H.Closed) => A.eff (s.sup fun x => x.1) α) := ⟨M.e α, by rintro _ ⟨s, rfl⟩; exact (A.eff_effect _ α hα).2⟩
  have cau := (tendsto_atTop_ciSup mono bdd).cauchySeq
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  have e0 := e_nonneg hα
  -- a small number `r`, and then a large set
  set r := ε / (4 * (M.e α + 1)) with hr
  have r0 : 0 < r := by positivity
  have r1 : 2 * r * M.e α < ε / 2 := by
    rw [hr]
    have : 2 * (ε / (4 * (M.e α + 1))) * M.e α = ε / 2 * (M.e α / (M.e α + 1)) := by field_simp; ring
    rw [this]
    have : M.e α / (M.e α + 1) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    nlinarith
  set C := 2 * r⁻¹ + 1 with hC
  have C0 : 0 < C := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 cau (ε / (2 * C)) (by positivity)
  refine ⟨N, fun s hs => ?_⟩
  have f1 := sup_finite s
  have f2 := sup_finite N
  have h1 := hN s hs
  rw [Real.dist_eq] at h1
  have h2 := (le_abs_self _).trans h1.le
  have h3 := filter_close S A F dim inf om hα (Q := N.sup fun x => x.1) (Q' := s.sup fun x => x.1) (Finset.sup_mono hs) r0
  rw [dist_eq_norm]
  refine h3.trans_lt ?_
  have : C * (A.eff (s.sup fun x => x.1) α - A.eff (N.sup fun x => x.1) α) ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_left h2 C0.le
    have e : C * (ε / (2 * C)) = ε / 2 := by field_simp
    rwa [e] at this
  linarith

/-- **In infinite dimension the pure states span a dense subspace.** -/
theorem dense_of_infinite : Dense (Submodule.span ℝ M.pure : Set W) := by
  classical
  -- the limit exists on the whole space
  have ex : ∀ w : W, ∃ β, Filter.Tendsto (fun s : Finset (Point H.Closed) => A.π (s.sup fun x => x.1) w) Filter.atTop (nhds β) := by
    intro w
    obtain ⟨a, ha, b, hb, rfl, -⟩ := M.norm_lt (w := w) (r := ‖w‖ + 1) (by linarith)
    obtain ⟨a', ha'⟩ := filters_converge S A F dim inf om ha
    obtain ⟨b', hb'⟩ := filters_converge S A F dim inf om hb
    exact ⟨a' - b', by simpa only [map_sub] using ha'.sub hb'⟩
  choose g hg using ex
  let φ : W →ₗ[ℝ] W :=
    { toFun := g
      map_add' := fun a b => tendsto_nhds_unique (hg (a + b)) (by simpa only [map_add] using (hg a).add (hg b))
      map_smul' := fun r a => tendsto_nhds_unique (hg (r • a)) (by simpa only [map_smul, RingHom.id_apply] using (hg a).const_smul r) }
  have op : M.IsOperation φ :=
    { pos := fun w hw => M.closed.mem_of_tendsto (hg w) (Filter.Eventually.of_forall fun s => A.π_cone _ hw)
      le := fun w hw => le_of_tendsto ((M.e.continuous.tendsto _).comp (hg w)) (Filter.Eventually.of_forall fun s => (A.filter _).le w hw) }
  have idp : ∀ α ∈ M.pure, φ α = α := by
    intro α hα
    obtain ⟨x, rfl⟩ := A.exists_st hα
    refine tendsto_nhds_unique (hg (A.st x)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Filter.eventually_ge_atTop ({x} : Finset (Point H.Closed))] with s hs
    exact (A.π_of_le _ (Finset.le_sup (f := fun x : Point H.Closed => x.1) (hs (Finset.mem_singleton_self x)))).symm
  -- so it is the identity
  have one : M.IsOperation (LinearMap.id : W →ₗ[ℝ] W) := ⟨fun _ h => h, fun _ _ => le_rfl⟩
  have eq : φ = LinearMap.id := (A.eq_filter_top op idp).trans (A.eq_filter_top one fun _ _ => rfl).symm
  intro w
  have lim : Filter.Tendsto (fun s : Finset (Point H.Closed) => A.π (s.sup fun x => x.1) w) Filter.atTop (nhds w) := by
    have := hg w
    rwa [show g w = w from congrArg (fun f : W →ₗ[ℝ] W => f w) eq] at this
  refine mem_closure_of_tendsto lim (Filter.Eventually.of_forall fun s => ?_)
  -- after such a filter one is in the span
  have fs := sup_finite s
  have cone : ∀ α ∈ M.cone, A.π (s.sup fun x => x.1) α ∈ Submodule.span ℝ M.pure := by
    intro α hα
    obtain ⟨l, -, hl⟩ := restrict_sum S A F dim hα (finite_ne_top inf fs)
    rw [hl]
    refine list_sum_mem fun u hu => ?_
    obtain ⟨v, -, rfl⟩ := List.mem_map.1 hu
    exact pst_span S A v
  obtain ⟨a, ha, b, hb, rfl, -⟩ := M.norm_lt (w := w) (r := ‖w‖ + 1) (by linarith)
  rw [map_sub]
  exact Submodule.sub_mem _ (cone a ha) (cone b hb)

end dense

end Postulate

end ChainLaw
