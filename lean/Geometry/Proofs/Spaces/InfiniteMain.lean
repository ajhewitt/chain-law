import Geometry.Proofs.Spaces.ClosedLattice
import Geometry.Proofs.Spaces.HermMatrix

/-!
# Real, complex and quaternionic spaces of any dimension

`Geometry.infinite_dimension`: let `V` be an orthomodular space of any dimension `≥ 3` and let `p` be defined on the
lines and the orthoclosed subspaces and satisfy (T1) to (T3).  Then `D` has characteristic zero and there is a
homomorphism `φ` with (i), (ii) and (iii).  It comes from the subspaces of finite dimension: the homomorphisms
of two of them have the same absolute values on `D`, and a value that is real for one of them is the same real
number for the other.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions Quaternion

universe u v

namespace ChainLaw

open Scalars

/-- a number with `|z + t| = |r + t|` for `t = 0, 1`, `r` real, is `r` -/
theorem Scalars.eq_real_of_norm {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] {z : K} {r : ℝ} (h0 : ‖z‖ = |r|) (h1 : ‖1 + z‖ = |1 + r|) :
    z = algebraMap ℝ K r := by
  have e : re z = r := by
    unfold Scalars.re
    rw [h0, h1, sq_abs, sq_abs]; ring
  have k : star (z - algebraMap ℝ K r) * (z - algebraMap ℝ K r) = 0 := by
    have s : star (z - algebraMap ℝ K r) = star z - algebraMap ℝ K r := by rw [star_sub, Scalars.star_real]
    have c : star z * algebraMap ℝ K r = algebraMap ℝ K r * star z := (Algebra.commutes r (star z)).symm
    have sp := re_spec z
    rw [e] at sp
    have zz : star z * z = algebraMap ℝ K (r ^ 2) := by rw [Scalars.star_mul_self', h0, sq_abs]
    have : star (z - algebraMap ℝ K r) * (z - algebraMap ℝ K r) = star z * z - algebraMap ℝ K r * (z + star z) + algebraMap ℝ K r * algebraMap ℝ K r := by
      rw [s, sub_mul, mul_sub, mul_sub, c, mul_add]; abel
    rw [this, zz, sp, ← map_mul, ← map_mul, ← map_sub, ← map_add]
    have : r ^ 2 - r * (2 * r) + r * r = 0 := by ring
    rw [this, map_zero]
  rw [Scalars.star_mul_self'] at k
  have : ‖z - algebraMap ℝ K r‖ ^ 2 = 0 := Scalars.real_inj (K := K) (k.trans (map_zero _).symm)
  exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

namespace Herm

variable {D : Type u} {V : Type v} [DivisionRing D] [StarRing D] [AddCommGroup V] [Module Dᵐᵒᵖ V] {H : Herm D V}

open Closed

/-! ### Subspaces of finite dimension -/

section sub

variable (U : Submodule Dᵐᵒᵖ V) [FiniteDimensional Dᵐᵒᵖ U]

/-- a subspace of `U` as an orthoclosed subspace of `V` -/
def lift (H : Herm D V) (P : Submodule Dᵐᵒᵖ U) : H.Closed := ofFG (P.map U.subtype) ((IsNoetherian.noetherian P).map _)

variable {U}

theorem mem_lift {P : Submodule Dᵐᵒᵖ U} {v : U} : (v : V) ∈ (lift U H P).1 ↔ v ∈ P := by
  show (v : V) ∈ P.map U.subtype ↔ _
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, e⟩; rwa [← Subtype.ext (e : (w : V) = v)]
  · intro h; exact ⟨v, h, rfl⟩

/-- projections in `U` are projections in `V` -/
theorem lift_proj {P : Submodule Dᵐᵒᵖ U} {v u : U} (h : (H.sub U).IsProj P v u) : H.IsProj (lift U H P).1 v u := by
  refine ⟨mem_lift.2 h.1, fun w hw => ?_⟩
  obtain ⟨w, hw', rfl⟩ := Submodule.mem_map.1 hw
  exact h.2 w hw'

theorem ne_coe {v : U} (h : v ≠ 0) : (v : V) ≠ 0 := fun k => h (Subtype.ext k)

variable {p : Point H.Closed → H.Closed → ℝ} (hp : (Closed.ortho H).IsTransition p)

/-- the point of a line of `U` -/
def liftPt (H : Herm D V) (x : Point (Submodule Dᵐᵒᵖ U)) : Point H.Closed := cline H ((exists_line x).choose : V) (ne_coe (exists_line x).choose_spec.choose)

theorem liftPt_line (v : U) (hv : v ≠ 0) : liftPt H (line D v hv) = cline H (v : V) (ne_coe hv) := by
  have h := (exists_line (line D v hv)).choose_spec.choose_spec
  obtain ⟨a, ha, e⟩ := line_eq hv _ h
  unfold liftPt
  have e' : (v : V) = ((exists_line (line D v hv)).choose : V) <• a := congrArg Subtype.val e
  have := cline_smul (H := H) (ne_coe (exists_line (line D v hv)).choose_spec.choose) ha
  rw [← this]
  congr 1; exact e'.symm

include hp in
/-- the restriction to `U` is a transition probability -/
theorem lift_transition : (H.sub U).ortho.IsTransition fun x P => p (liftPt H x) (lift U H P) := by
  have one : ∀ x P, p (liftPt H x) (lift U H P) = 1 ↔ x.1 ≤ P := by
    intro x P
    obtain ⟨v, hv, rfl⟩ := exists_line x
    rw [liftPt_line, hp.one_iff, cline_le, mem_lift, line_le]
  have zero : ∀ x P, p (liftPt H x) (lift U H P) = 0 ↔ x.1 ≤ (H.sub U).ortho.perp P := by
    intro x P
    obtain ⟨v, hv, rfl⟩ := exists_line x
    rw [liftPt_line, hp.zero_iff, cline_le, line_le]
    constructor
    · intro k u hu; exact k u (mem_lift.2 hu)
    · intro k w hw
      obtain ⟨w, hw', rfl⟩ := Submodule.mem_map.1 hw
      exact k w hw'
  refine ⟨fun x P => hp.nonneg _ _, fun x P => hp.le_one _ _, one, zero, fun x P => ?_, fun x P Q hQ hx y hy => ?_⟩
  · obtain ⟨v, hv, rfl⟩ := exists_line x
    obtain ⟨u, hu⟩ := Herm.exists_isProj (H := H.sub U) P v
    have hu' := lift_proj hu
    by_cases k : v - u = 0
    · have e1 := (one (line D v hv) P).2 ((line_le hv).2 (by rw [sub_eq_zero.1 k]; exact hu.1))
      have e2 := (zero (line D v hv) ((H.sub U).ortho.perp P)).2 ((line_le hv).2 (by
        rw [(H.sub U).ortho.invol, sub_eq_zero.1 k]; exact hu.1))
      rw [e1, e2, add_zero]
    · -- the foot on the complement in `V` lies in `U`
      have w0 := ne_coe k
      have pr : H.IsProj ((Closed.ortho H).perp (lift U H P)).1 (v : V) ((v - u : U) : V) := hu'.perp
      have foot := foot_cline (P := (Closed.ortho H).perp (lift U H P)) (ne_coe hv) w0 pr
      have nx : ¬ (cline H (v : V) (ne_coe hv)).1 ≤ (Closed.ortho H).perp ((Closed.ortho H).perp (lift U H P)) := fun j => w0 ((cline_perp (ne_coe hv) pr).1 j)
      have sub : lift U H ((H.sub U).ortho.perp P) ≤ (Closed.ortho H).perp (lift U H P) := by
        rintro _ hz
        obtain ⟨z, hz', rfl⟩ := Submodule.mem_map.1 hz
        intro w hw
        obtain ⟨w, hw', rfl⟩ := Submodule.mem_map.1 hw
        exact hz' w hw'
      have c := hp.chain _ _ _ sub nx _ foot.symm
      have o : p (cline H ((v - u : U) : V) w0) (lift U H ((H.sub U).ortho.perp P)) = 1 := (hp.one_iff _ _).2 ((cline_le w0).2 (mem_lift.2 hu.2))
      rw [liftPt_line, c, o, mul_one]; exact hp.add _ _
  · obtain ⟨v, hv, rfl⟩ := exists_line x
    obtain ⟨u, hu⟩ := Herm.exists_isProj (H := H.sub U) P v
    have u0 : u ≠ 0 := fun k => hx (((H.sub U).line_perp hv hu).2 k)
    have hu' := lift_proj hu
    have ey : y = line D u u0 := Subtype.ext (hy.trans ((H.sub U).foot_line hv u0 hu))
    have foot := foot_cline (ne_coe hv) (ne_coe u0) hu'
    have nx : ¬ (cline H (v : V) (ne_coe hv)).1 ≤ (Closed.ortho H).perp (lift U H P) := fun j => ne_coe u0 ((cline_perp (ne_coe hv) hu').1 j)
    have sub : lift U H Q ≤ lift U H P := Submodule.map_mono hQ
    rw [ey, liftPt_line, liftPt_line]
    exact hp.chain _ _ _ sub nx _ foot.symm

end sub

/-! ### The homomorphism on the whole space -/

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]

variable (H) in
/-- **what the theorem says of `φ`**, for an orthomodular space of any dimension -/
structure FitsAll (p : Point H.Closed → H.Closed → ℝ) (φ : D →+* K) : Prop where
  inj : Function.Injective φ
  dense : DenseRange φ
  pos : H.Positive φ
  star : ∀ v (a : D), v ≠ 0 → φ ((H.q v)⁻¹ * star a * H.q v) = star (φ a)
  born : ∀ (v : V) (hv : v ≠ 0) (P : H.Closed) (u : V), H.IsProj P.1 v u → algebraMap ℝ K (p (cline H v hv) P) = φ ((H.q v)⁻¹ * H.q u)

section compare

variable {p : Point H.Closed → H.Closed → ℝ} (hp : (Closed.ortho H).IsTransition p)
  {U₀ : Submodule Dᵐᵒᵖ V} [FiniteDimensional Dᵐᵒᵖ U₀] (d₀ : 3 ≤ Module.finrank Dᵐᵒᵖ U₀)

/-- the Born rule in a larger subspace gives it in a smaller one -/
theorem born_mono {U : Submodule Dᵐᵒᵖ V} [FiniteDimensional Dᵐᵒᵖ U] (le : U₀ ≤ U) {ψ : D →+* K}
    (h : (H.sub U).Born ψ fun x P => p (liftPt H x) (lift U H P)) : (H.sub U₀).Born ψ fun x P => p (liftPt H x) (lift U₀ H P) := by
  intro v hv P u hu
  let i : U₀ →ₗ[Dᵐᵒᵖ] U := Submodule.inclusion le
  have iv : ∀ w : U₀, ((i w : U) : V) = w := fun w => rfl
  have hv' : i v ≠ 0 := fun k => hv (Subtype.ext (show (v : V) = 0 from congrArg (fun x : U => (x : V)) k))
  have pr : (H.sub U).IsProj (P.map i) (i v) (i u) := by
    refine ⟨Submodule.mem_map_of_mem hu.1, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hu.2 w hw
  have := h (i v) hv' (P.map i) (i u) pr
  beta_reduce at this ⊢
  rw [liftPt_line] at this ⊢
  have e : lift U H (P.map i) = lift U₀ H P := by
    refine Subtype.ext ?_
    show (P.map i).map U.subtype = P.map U₀.subtype
    rw [← Submodule.map_comp]; rfl
  rw [e] at this
  exact this

include hp d₀ in
/-- a homomorphism that fits on one subspace is positive and gives the numbers on the whole space -/
theorem Fits.all {φ : D →+* K} (h : (H.sub U₀).Fits (fun x P => p (liftPt H x) (lift U₀ H P)) φ) : H.FitsAll p φ := by
  have cz : CharZero D := (Herm.main (H := H.sub U₀) d₀ (lift_transition hp)).1
  -- values that are real for a larger subspace
  have key : ∀ (v w : V) (hv : v ≠ 0) (hw : w ≠ 0), (∃ r : ℝ, 0 < r ∧ φ ((H.q w)⁻¹ * H.q v) = algebraMap ℝ K r) ∧
      (H.form w (v - w) = 0 → algebraMap ℝ K (p (cline H v hv) (cline H w hw).1) = φ ((H.q v)⁻¹ * H.q w)) := by
    intro v w hv hw
    let U : Submodule Dᵐᵒᵖ V := U₀ ⊔ Submodule.span Dᵐᵒᵖ {v, w}
    have fU : FiniteDimensional Dᵐᵒᵖ U := by
      have : FiniteDimensional Dᵐᵒᵖ (Submodule.span Dᵐᵒᵖ {v, w}) := FiniteDimensional.span_of_finite _ (by simp)
      exact Submodule.finiteDimensional_sup _ _
    have le : U₀ ≤ U := le_sup_left
    have dU : 3 ≤ Module.finrank Dᵐᵒᵖ U := d₀.trans (Submodule.finrank_mono le)
    have mv : v ∈ U := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert _ _))
    have mw : w ∈ U := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    have nw : (⟨w, mw⟩ : U) ≠ 0 := fun k => hw (congrArg (fun x : U => (x : V)) k)
    have nv : (⟨v, mv⟩ : U) ≠ 0 := fun k => hv (congrArg (fun x : U => (x : V)) k)
    have inc : ∀ a : U₀, a ≠ 0 → Submodule.inclusion le a ≠ 0 := fun a ha k => ha (Subtype.ext (show (a : V) = 0 from congrArg (fun x : U => (x : V)) k))
    -- the comparison with a homomorphism that fits there
    have cmp : ∀ {K' : Type} [NormedDivisionRing K'] [NormedAlgebra ℝ K'] [StarRing K'] [Scalars K'] (ψ : D →+* K'),
        (H.sub U).Fits (fun x P => p (liftPt H x) (lift U H P)) ψ → (∃ r : ℝ, 0 < r ∧ φ ((H.q w)⁻¹ * H.q v) = algebraMap ℝ K r) ∧
          (H.form w (v - w) = 0 → algebraMap ℝ K (p (cline H v hv) (cline H w hw).1) = φ ((H.q v)⁻¹ * H.q w)) := by
      intro K' _ _ _ _ ψ F
      have pos₀ : (H.sub U₀).Positive ψ := fun a b ha hb => F.pos (Submodule.inclusion le a) (Submodule.inclusion le b) (inc a ha) (inc b hb)
      have same := (Herm.Positive.same_iff d₀ h.pos pos₀ h.born (born_mono le F.born)).1 rfl
      have real : ∀ {a : D} {r : ℝ}, ψ a = algebraMap ℝ K' r → φ a = algebraMap ℝ K r := by
        intro a r e
        refine Scalars.eq_real_of_norm ?_ ?_
        · rw [same, e, norm_algebraMap', Real.norm_eq_abs]
        · have : φ (1 + a) = 1 + φ a := by rw [map_add, map_one]
          rw [← this, same, map_add, map_one, e]
          have : (1 : K') + algebraMap ℝ K' r = algebraMap ℝ K' (1 + r) := by rw [map_add, map_one]
          rw [this, norm_algebraMap', Real.norm_eq_abs]
      obtain ⟨r, r0, hr⟩ := F.pos (⟨v, mv⟩ : U) (⟨w, mw⟩ : U) nv nw
      refine ⟨⟨r, r0, real hr⟩, fun hu => ?_⟩
      have pr : (H.sub U).IsProj (line D (⟨w, mw⟩ : U) nw).1 ⟨v, mv⟩ ⟨w, mw⟩ :=
        ⟨Submodule.mem_span_singleton_self _, ((H.sub U).mem_perp_span).2 hu⟩
      have b := F.born _ nv _ _ pr
      beta_reduce at b
      rw [liftPt_line] at b
      have e : lift U H (line D (⟨w, mw⟩ : U) nw).1 = (cline H w hw).1 := by
        refine Subtype.ext ?_
        show (Submodule.span Dᵐᵒᵖ {(⟨w, mw⟩ : U)}).map U.subtype = Submodule.span Dᵐᵒᵖ {w}
        rw [Submodule.map_span, Set.image_singleton]; rfl
      rw [e] at b
      exact (real b.symm).symm
    rcases (Herm.main (H := H.sub U) dU (lift_transition hp)).2 with ⟨ψ, F⟩ | ⟨ψ, F⟩ | ⟨ψ, F⟩
    · exact cmp ψ F
    · exact cmp ψ F
    · exact cmp ψ F
  have pos : H.Positive φ := fun v w hv hw => (key v w hv hw).1
  refine ⟨h.inj, h.dense, pos, fun v a hv => pos.star_eq hv a, fun v hv P u hu => ?_⟩
  by_cases u0 : u = 0
  · -- the line is orthogonal to `P`
    have z : p (cline H v hv) P = 0 := (hp.zero_iff _ _).2 ((cline_perp hv hu).2 u0)
    have q0 : H.q u = 0 := by rw [u0]; exact H.zero_left _
    rw [z, q0, mul_zero, map_zero, map_zero]
  · -- the foot carries the probability
    have foot := foot_cline hv u0 hu
    have nx : ¬ (cline H v hv).1 ≤ (Closed.ortho H).perp P := fun j => u0 ((cline_perp hv hu).1 j)
    have c := hp.chain _ P (cline H u u0).1 ((cline_le u0).2 hu.1) nx _ foot.symm
    rw [(hp.one_iff _ _).2 le_rfl, mul_one] at c
    rw [← c]
    exact (key v u hv u0).2 (hu.2 u hu.1)

end compare

/-- **`Geometry.infinite_dimension`**, for any dimension `≥ 3`: there is a homomorphism of the
    scalars into `ℝ`, `ℂ` or `ℍ` with dense image and (i), (ii) and (iii).  That the space is orthomodular is
    not used: it is enough that `p` is defined on all orthoclosed subspaces. -/
theorem main_orthomodular (dim : 3 ≤ Module.rank Dᵐᵒᵖ V) {p : Point H.Closed → H.Closed → ℝ} (hp : (Closed.ortho H).IsTransition p) :
    CharZero D ∧ ((∃ φ : D →+* ℝ, H.FitsAll p φ) ∨ (∃ φ : D →+* ℂ, H.FitsAll p φ) ∨ ∃ φ : D →+* ℍ, H.FitsAll p φ) := by
  obtain ⟨s, hs, ind⟩ := (le_rank_iff_exists_linearIndependent_finset (n := 3)).1 (by exact_mod_cast dim)
  let U₀ : Submodule Dᵐᵒᵖ V := Submodule.span Dᵐᵒᵖ (s : Set V)
  have f₀ : FiniteDimensional Dᵐᵒᵖ U₀ := FiniteDimensional.span_finset _ s
  have d₀ : 3 ≤ Module.finrank Dᵐᵒᵖ U₀ := by
    have : Module.finrank Dᵐᵒᵖ U₀ = s.card := finrank_span_finset_eq_card ind
    rw [this, hs]
  obtain ⟨cz, h⟩ := Herm.main (H := H.sub U₀) d₀ (lift_transition hp)
  refine ⟨cz, ?_⟩
  rcases h with ⟨φ, F⟩ | ⟨φ, F⟩ | ⟨φ, F⟩
  · exact .inl ⟨φ, F.all hp d₀⟩
  · exact .inr (.inl ⟨φ, F.all hp d₀⟩)
  · exact .inr (.inr ⟨φ, F.all hp d₀⟩)

end Herm

end ChainLaw
