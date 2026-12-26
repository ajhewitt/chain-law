import Shared.Table.RightSpaces

/-!
# Infinite tests occur

`Geometry.infinite_tests`: the rays of a real, complex or quaternionic Hilbert space, of any dimension, with the
maximal orthogonal sets of rays as tests, form an algebraic test space, and `δ_x(y) = |⟨v, w⟩|²`, for unit
vectors `v ∈ x` and `w ∈ y`, is a family of weights with (S) and (C).  In infinite dimension the tests are
infinite.

A space over `K` is a real Hilbert space whose vectors can be multiplied by the numbers of `K` from the right,
so that lengths multiply (`RightMul`).
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped InnerProductSpace Topology
open Filter

namespace ChainLaw

/-! ### Test spaces whose tests may be infinite -/

/-- **A test space** on the set `X` of its outcomes: a set of nonempty subsets, the tests, that cover `X` -/
structure BigTestSpace (X : Type u) where
  tests : Set (Set X)
  ne : ∀ E ∈ tests, E.Nonempty
  cover : ∀ x, ∃ E ∈ tests, x ∈ E

namespace BigTestSpace

variable {X : Type u} (S : BigTestSpace X)

/-- **an event** is a subset of a test -/
def IsEvent (A : Set X) : Prop := ∃ E ∈ S.tests, A ⊆ E

/-- **complementary events**: they are disjoint and their union is a test -/
def Compl (A B : Set X) : Prop := Disjoint A B ∧ A ∪ B ∈ S.tests

/-- **perspective events** have a common complement -/
def Persp (A B : Set X) : Prop := ∃ C, S.Compl A C ∧ S.Compl B C

/-- **algebraic**: perspective events have the same complements -/
def Algebraic : Prop := ∀ A B, S.Persp A B → ∀ C, S.Compl A C → S.Compl B C

/-- **`y ≤ [A]`**: the outcome `y` belongs to an event that is perspective to `A` -/
def Below (y : X) (A : Set X) : Prop := ∃ B, y ∈ B ∧ S.Persp B A

/-- **A family of weights with (S) and (C)**: the values of every `δ x` lie in `[0, 1]` and add up to one over
    every test; `δ x y = 1` exactly for `y = x`; and if the weight `δ x A` of an event is positive, there is an
    outcome `z ≤ [A]` with `δ x y = δ x A · δ z y` for all outcomes `y ≤ [A]`. -/
structure IsFamily (δ : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ δ x y
  le_one : ∀ x y, δ x y ≤ 1
  sum : ∀ x, ∀ E ∈ S.tests, HasSum (fun y : E => δ x y) 1
  sharp : ∀ x y, δ x y = 1 ↔ y = x
  cond : ∀ x A, S.IsEvent A → Summable (fun y : A => δ x y) ∧ (0 < ∑' y : A, δ x y → ∃ z, S.Below z A ∧ ∀ y, S.Below y A → δ x y = (∑' y : A, δ x y) * δ z y)

end BigTestSpace

/-! ### The rays of a Hilbert space over `K` -/

namespace RightMul

variable {K : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (R : RightMul K H)

/-- **the ray** of a vector: its multiples by the numbers of `K` -/
def ray (u : H) : Submodule ℝ H := LinearMap.range (R.rt.flip u)

theorem mem_ray {u v : H} : v ∈ R.ray u ↔ ∃ q, R.rt q u = v := Iff.rfl

theorem self_mem (u : H) : u ∈ R.ray u := ⟨1, R.one u⟩

/-- **the rays** -/
def Rays : Type u := {x : Submodule ℝ H // ∃ u, u ≠ 0 ∧ x = R.ray u}

/-- two rays are orthogonal -/
def Orth (x y : R.Rays) : Prop := x.1 ⟂ y.1

variable {R}

/-- closed under the multiplication -/
def Inv (R : RightMul K H) (M : Submodule ℝ H) : Prop := ∀ q, ∀ v ∈ M, R.rt q v ∈ M

theorem ray_inv (u : H) : R.Inv (R.ray u) := by
  rintro q _ ⟨p, rfl⟩
  exact ⟨p * q, R.mul p q u⟩

theorem Rays.inv (x : R.Rays) : R.Inv x.1 := by obtain ⟨_, u, _, rfl⟩ := x; exact ray_inv u

theorem ray_le {M : Submodule ℝ H} (h : R.Inv M) {u : H} (hu : u ∈ M) : R.ray u ≤ M := by
  rintro _ ⟨q, rfl⟩; exact h q u hu

theorem Inv.orth {M : Submodule ℝ H} (h : R.Inv M) : R.Inv Mᗮ := by
  intro q v hv
  rw [Submodule.mem_orthogonal]
  intro m hm
  by_cases q0 : q = 0
  · rw [q0, map_zero, LinearMap.zero_apply, inner_zero_right]
  · rw [← R.rt_inv q0 m, R.inner_rt, (Submodule.mem_orthogonal M v).1 hv _ (h _ m hm), mul_zero]

theorem Rays.ne_bot (x : R.Rays) : x.1 ≠ ⊥ := by
  obtain ⟨_, u, u0, rfl⟩ := x
  intro k
  exact u0 ((Submodule.mem_bot ℝ).1 (k ▸ R.self_mem u))

theorem Rays.exists_unit (x : R.Rays) : ∃ u, ‖u‖ = 1 ∧ x.1 = R.ray u := by
  obtain ⟨_, u, u0, rfl⟩ := x
  have n0 := norm_ne_zero_iff.2 u0
  refine ⟨(‖u‖)⁻¹ • u, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ n0], ?_⟩
  refine le_antisymm (ray_le (ray_inv _) ?_) (ray_le (ray_inv _) (Submodule.smul_mem _ _ (R.self_mem u)))
  have h := Submodule.smul_mem (R.ray (‖u‖⁻¹ • u)) ‖u‖ (R.self_mem (‖u‖⁻¹ • u))
  rwa [smul_smul, mul_inv_cancel₀ n0, one_smul] at h

/-- a vector `≠ 0` of a ray spans it -/
theorem Rays.eq_ray (x : R.Rays) {v : H} (hv : v ∈ x.1) (v0 : v ≠ 0) : x.1 = R.ray v := by
  obtain ⟨_, u, u0, rfl⟩ := x
  obtain ⟨q, rfl⟩ := hv
  have q0 : q ≠ 0 := fun k => v0 (by rw [k]; simp)
  refine le_antisymm (ray_le (ray_inv _) ?_) (ray_le (ray_inv _) ⟨q, rfl⟩)
  exact ⟨q⁻¹, R.inv_rt q0 u⟩

variable [FiniteDimensional ℝ K]

instance (u : H) : FiniteDimensional ℝ (R.ray u) := by unfold ray; infer_instance

instance (x : R.Rays) : FiniteDimensional ℝ x.1 := by obtain ⟨_, u, _, rfl⟩ := x; infer_instance

/-- the projection on a closed subspace that is closed under the multiplication commutes with the multiplication -/
theorem proj_rt {M : Submodule ℝ H} [M.HasOrthogonalProjection] (h : R.Inv M) (q : K) (v : H) : M.starProjection (R.rt q v) = R.rt q (M.starProjection v) := by
  refine (Submodule.eq_starProjection_of_mem_orthogonal (h q _ (M.starProjection_apply_mem v)) ?_)
  rw [← map_sub]
  exact h.orth q _ (M.sub_starProjection_mem_orthogonal v)

variable (R) in
/-- **`δ_x(y) = |⟨v, w⟩|²`**: the square of the length of the projection on `y` of a unit vector of `x` -/
def weight (x y : R.Rays) : ℝ := ‖y.1.starProjection x.exists_unit.choose‖ ^ 2

/-- it can be read from any vector of `x` -/
theorem weight_eq {x : R.Rays} (y : R.Rays) {v : H} (hv : v ∈ x.1) (v0 : v ≠ 0) : R.weight x y = ‖y.1.starProjection v‖ ^ 2 / ‖v‖ ^ 2 := by
  obtain ⟨n, e⟩ := x.exists_unit.choose_spec
  unfold weight
  set u := x.exists_unit.choose
  rw [e] at hv
  obtain ⟨q, rfl⟩ := hv
  have e' : R.rt.flip u q = R.rt q u := rfl
  have q0 : ‖q‖ ≠ 0 := fun k => v0 (by rw [e', norm_eq_zero.1 k]; simp)
  rw [e', proj_rt y.inv, R.norm, R.norm, n, one_mul, mul_pow, mul_div_assoc, div_self (pow_ne_zero 2 q0), mul_one]

/-- **the weight is `|⟨w, v⟩|²`**, where `w ⟨w, v⟩` is the part of `v` along `w` -/
theorem weight_part {x y : R.Rays} {v w : H} (hv : v ∈ x.1) (hw : w ∈ y.1) (nv : ‖v‖ = 1) (nw : ‖w‖ = 1) {m : K} (h : R.Part w v m) : R.weight x y = ‖m‖ ^ 2 := by
  have v0 : v ≠ 0 := fun k => by rw [k, norm_zero] at nv; exact zero_ne_one nv
  have w0 : w ≠ 0 := fun k => by rw [k, norm_zero] at nw; exact zero_ne_one nw
  rw [weight_eq y hv v0, nv]
  have : y.1.starProjection v = R.rt m w := by
    symm
    refine (Submodule.eq_starProjection_of_mem_orthogonal (y.inv m w hw) ?_).symm
    rw [Submodule.mem_orthogonal]
    intro z hz
    rw [y.eq_ray hw w0] at hz
    obtain ⟨q, rfl⟩ := hz
    exact h q
  rw [this, R.norm, nw, one_mul, one_pow, div_one]

/-! ### The closed span of a set of rays -/

variable (R) in
/-- the closed span of a set of rays -/
def cl (A : Set R.Rays) : Submodule ℝ H := (⨆ x : A, x.1.1).topologicalClosure

theorem le_cl {A : Set R.Rays} {x : R.Rays} (h : x ∈ A) : x.1 ≤ R.cl A := (le_iSup (fun x : A => x.1.1) ⟨x, h⟩).trans (Submodule.le_topologicalClosure _)

theorem cl_le {A : Set R.Rays} {M : Submodule ℝ H} (hM : IsClosed (M : Set H)) (h : ∀ x ∈ A, x.1 ≤ M) : R.cl A ≤ M :=
  Submodule.topologicalClosure_minimal _ (iSup_le fun x => h x.1 x.2) hM

omit [FiniteDimensional ℝ K] in
theorem rt_continuous (q : K) : Continuous (R.rt q) := ((R.rt q).mkContinuous ‖q‖ fun v => by rw [R.norm, mul_comm]).continuous

theorem cl_inv (A : Set R.Rays) : R.Inv (R.cl A) := by
  intro q v hv
  have h : (⨆ x : A, x.1.1) ≤ ((⨆ x : A, x.1.1).topologicalClosure).comap (R.rt q) := iSup_le fun x w hw => by
    show R.rt q w ∈ (⨆ x : A, x.1.1).topologicalClosure
    exact Submodule.le_topologicalClosure _ (Submodule.mem_iSup_of_mem x (x.1.inv q w hw))
  have c : IsClosed ((((⨆ x : A, x.1.1).topologicalClosure).comap (R.rt q) : Submodule ℝ H) : Set H) :=
    (Submodule.isClosed_topologicalClosure _).preimage (rt_continuous q)
  exact Submodule.topologicalClosure_minimal _ h c hv

theorem cl_mono {A B : Set R.Rays} (h : A ⊆ B) : R.cl A ≤ R.cl B := cl_le (Submodule.isClosed_topologicalClosure _) fun _ hx => le_cl (h hx)

variable [CompleteSpace H]

instance (A : Set R.Rays) : (R.cl A).HasOrthogonalProjection := by
  have : CompleteSpace (R.cl A) := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  infer_instance

/-- rays that are orthogonal to one another -/
def Orthogonal (E : Set R.Rays) : Prop := ∀ x ∈ E, ∀ y ∈ E, x ≠ y → R.Orth x y

/-- a ray in a closed subspace that is not `0` -/
theorem exists_ray {M : Submodule ℝ H} {v : H} (_ : v ∈ M) (v0 : v ≠ 0) (h : R.Inv M) : ∃ z : R.Rays, z.1 ≤ M ∧ v ∈ z.1 :=
  ⟨⟨R.ray v, v, v0, rfl⟩, ray_le h ‹_›, R.self_mem v⟩

/-- **maximal**: no ray is orthogonal to all of them -/
theorem maximal_iff {E : Set R.Rays} (o : Orthogonal E) : Maximal Orthogonal E ↔ R.cl E = ⊤ := by
  constructor
  · intro m
    by_contra k
    have : (R.cl E)ᗮ ≠ ⊥ := fun h => k (by rw [← Submodule.orthogonal_orthogonal (R.cl E), h, Submodule.bot_orthogonal_eq_top])
    obtain ⟨v, hv, v0⟩ := (Submodule.ne_bot_iff _).1 this
    obtain ⟨z, hz, -⟩ := exists_ray hv v0 (cl_inv E).orth
    have oz : ∀ x ∈ E, R.Orth x z := fun x hx => Submodule.isOrtho_iff_le.2 ((le_cl hx).trans ((Submodule.le_orthogonal_orthogonal _).trans (Submodule.orthogonal_le hz)))
    have nz : z ∉ E := fun h => z.ne_bot (Submodule.isOrtho_self.1 (oz z h))
    refine nz (m.2 (y := insert z E) ?_ (Set.subset_insert _ _) (Set.mem_insert _ _))
    rintro x (rfl | hx) y (rfl | hy) xy
    · exact absurd rfl xy
    · exact (oz y hy).symm
    · exact oz x hx
    · exact o x hx y hy xy
  · intro k
    refine ⟨o, fun F oF sub z hz => ?_⟩
    by_contra nz
    have : R.cl E ≤ z.1ᗮ := cl_le (Submodule.isClosed_orthogonal _) fun x hx => Submodule.isOrtho_iff_le.1 (oF x (sub hx) z hz fun e => nz (e ▸ hx))
    rw [k, top_le_iff] at this
    refine z.ne_bot (eq_bot_iff.2 fun v hv => ?_)
    have hv' : v ∈ z.1ᗮ := by rw [this]; trivial
    exact (Submodule.mem_bot ℝ).2 (inner_self_eq_zero.1 ((Submodule.mem_orthogonal _ _).1 hv' v hv))

/-- **the sum of the squares of the projections** on orthogonal rays -/
theorem hasSum_proj {A : Set R.Rays} (o : Orthogonal A) (v : H) : HasSum (fun y : A => ‖y.1.1.starProjection v‖ ^ 2) (‖(R.cl A).starProjection v‖ ^ 2) := by
  classical
  let U : Finset A → Submodule ℝ H := fun F => ⨆ y ∈ F, y.1.1
  have fin : ∀ F, FiniteDimensional ℝ (U F) := fun F => by
    show FiniteDimensional ℝ (⨆ y ∈ F, y.1.1 : Submodule ℝ H)
    rw [← Finset.sup_eq_iSup]
    exact Submodule.finiteDimensional_finset_sup F fun y : A => y.1.1
  have mono : Monotone U := fun F G h => biSup_mono fun _ hy => h hy
  have sup : (⨆ F, U F) = ⨆ x : A, x.1.1 := by
    refine le_antisymm (iSup_le fun F => iSup₂_le fun y _ => le_iSup (fun x : A => x.1.1) y) (iSup_le fun y => ?_)
    refine le_trans ?_ (le_iSup U {y})
    exact le_iSup₂_of_le y (Finset.mem_singleton_self y) le_rfl
  -- the projection on a finite sum
  have pr : ∀ F, (U F).starProjection v = ∑ y ∈ F, y.1.1.starProjection v := fun F => by
    symm
    refine (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_).symm
    · exact Submodule.sum_mem _ fun y hy => Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem hy (Submodule.starProjection_apply_mem _ _))
    · have le : U F ≤ (Submodule.span ℝ {v - ∑ y ∈ F, y.1.1.starProjection v})ᗮ := iSup₂_le fun y hy w hw => by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_left, sum_inner, Finset.sum_eq_single y (fun z _ zy => ?_) (fun k => absurd hy k), sub_eq_zero]
        · have := y.1.1.starProjection_inner_eq_zero v w hw
          rw [inner_sub_left, sub_eq_zero] at this; exact this
        · exact (o z.1 z.2 y.1 y.2 fun e => zy (Subtype.ext e)).inner_eq (Submodule.starProjection_apply_mem _ _) hw
      rw [Submodule.mem_orthogonal]
      intro w hw
      have := (Submodule.mem_orthogonal_singleton_iff_inner_right).1 (le hw)
      rw [real_inner_comm]; exact this
  have nor : ∀ F, ‖(U F).starProjection v‖ ^ 2 = ∑ y ∈ F, ‖y.1.1.starProjection v‖ ^ 2 := fun F => by
    rw [pr, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [inner_sum, Finset.sum_eq_single y (fun z _ zy => ?_) (fun k => absurd hy k), real_inner_self_eq_norm_sq]
    exact (o y.1 y.2 z.1 z.2 fun e => zy (Subtype.ext e).symm).inner_eq (Submodule.starProjection_apply_mem _ _) (Submodule.starProjection_apply_mem _ _)
  have inst : (⨆ F, U F).topologicalClosure.HasOrthogonalProjection := by rw [sup]; exact inferInstanceAs (R.cl A).HasOrthogonalProjection
  have lim := Submodule.starProjection_tendsto_closure_iSup U mono v
  have same : ∀ (M N : Submodule ℝ H) [M.HasOrthogonalProjection] [N.HasOrthogonalProjection], M = N → M.starProjection v = N.starProjection v := by
    rintro M N _ _ rfl; rfl
  have e : (⨆ F, U F).topologicalClosure.starProjection v = (R.cl A).starProjection v := same _ _ (by rw [sup]; rfl)
  rw [e] at lim
  have := (lim.norm).pow 2
  simp only [nor] at this
  exact this

/-! ### The test space -/

/-- every set of orthogonal rays belongs to a maximal one -/
theorem exists_maximal {A : Set R.Rays} (o : Orthogonal A) : ∃ E, A ⊆ E ∧ Maximal Orthogonal E := by
  obtain ⟨E, h1, h2⟩ := zorn_subset_nonempty {E : Set R.Rays | Orthogonal E} (fun c hc ch ne => by
    refine ⟨⋃₀ c, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
    rintro x ⟨s, hs, xs⟩ y ⟨t, ht, yt⟩ xy
    rcases ch.total hs ht with k | k
    · exact hc ht x (k xs) y yt xy
    · exact hc hs x xs y (k yt) xy) A o
  exact ⟨E, h1, h2⟩

variable (R) in
/-- **The rays with the maximal orthogonal sets as tests** -/
def testSpace [Nontrivial H] : BigTestSpace R.Rays where
  tests := {E | Maximal Orthogonal E}
  ne E hE := by
    rw [Set.nonempty_iff_ne_empty]
    rintro rfl
    have h := (maximal_iff hE.1).1 hE
    have : R.cl ∅ ≤ ⊥ := cl_le (by exact isClosed_singleton) fun x hx => absurd hx (Set.notMem_empty x)
    rw [h, top_le_iff] at this
    exact bot_ne_top this
  cover x := by
    obtain ⟨E, h1, h2⟩ := exists_maximal (A := {x}) (by rintro y rfl z rfl k; exact absurd rfl k)
    exact ⟨E, h2, h1 rfl⟩

/-- a ray is not orthogonal to itself -/
theorem not_orth_self (x : R.Rays) : ¬ R.Orth x x := fun h => x.ne_bot (Submodule.isOrtho_self.1 h)

/-- **complementary events** have orthogonal complements as closed spans -/
theorem cl_compl {A C : Set R.Rays} (o : Orthogonal (A ∪ C)) (d : Disjoint A C) : Maximal Orthogonal (A ∪ C) ↔ R.cl C = (R.cl A)ᗮ := by
  have oAC : ∀ x ∈ A, ∀ y ∈ C, R.Orth x y := fun x hx y hy => o x (Or.inl hx) y (Or.inr hy) fun e => Set.disjoint_left.1 d hx (e ▸ hy)
  have le : R.cl C ≤ (R.cl A)ᗮ := cl_le (Submodule.isClosed_orthogonal _) fun y hy => by
    refine Submodule.isOrtho_iff_le.1 (Submodule.isOrtho_iff_le.2 ?_).symm
    exact cl_le (Submodule.isClosed_orthogonal _) fun x hx => Submodule.isOrtho_iff_le.1 (oAC x hx y hy)
  rw [maximal_iff o]
  constructor
  · intro top
    refine le_antisymm le fun v hv => ?_
    -- the rest of `v` is orthogonal to everything
    set w := v - (R.cl C).starProjection v with hw
    have w1 : w ∈ (R.cl C)ᗮ := Submodule.sub_starProjection_mem_orthogonal v
    have w2 : w ∈ (R.cl A)ᗮ := Submodule.sub_mem _ hv (le (Submodule.starProjection_apply_mem _ _))
    have all : R.cl (A ∪ C) ≤ (Submodule.span ℝ {w})ᗮ := cl_le (Submodule.isClosed_orthogonal _) fun x hx y hy => by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      rcases hx with hx | hx
      · exact (Submodule.mem_orthogonal _ _).1 w2 y (le_cl hx hy)
      · exact (Submodule.mem_orthogonal _ _).1 w1 y (le_cl hx hy)
    rw [top, top_le_iff] at all
    have : w = 0 := by
      have := (Submodule.mem_orthogonal_singleton_iff_inner_right (u := w) (v := w)).1 (by rw [all]; trivial)
      exact inner_self_eq_zero.1 this
    rw [hw, sub_eq_zero] at this
    rw [this]; exact Submodule.starProjection_apply_mem _ _
  · intro e
    rw [eq_top_iff]
    intro v _
    have h1 := Submodule.starProjection_apply_mem (R.cl A) v
    have h2 := Submodule.sub_starProjection_mem_orthogonal (K := R.cl A) v
    rw [← e] at h2
    have := Submodule.add_mem _ (cl_mono (Set.subset_union_left (t := C)) h1) (cl_mono (Set.subset_union_right (s := A)) h2)
    rwa [add_sub_cancel] at this

variable [Nontrivial H]

theorem compl_iff {A C : Set R.Rays} : R.testSpace.Compl A C ↔ Orthogonal (A ∪ C) ∧ Disjoint A C ∧ R.cl C = (R.cl A)ᗮ := by
  constructor
  · rintro ⟨d, m⟩; exact ⟨m.1, d, (cl_compl m.1 d).1 m⟩
  · rintro ⟨o, d, e⟩; exact ⟨d, (cl_compl o d).2 e⟩

theorem cl_perp_perp (A : Set R.Rays) : (R.cl A)ᗮᗮ = R.cl A := Submodule.orthogonal_orthogonal _

/-- **perspective events have the same closed span** -/
theorem cl_persp {A B : Set R.Rays} (h : R.testSpace.Persp A B) : R.cl A = R.cl B := by
  obtain ⟨C, h1, h2⟩ := h
  rw [← cl_perp_perp A, ← cl_perp_perp B, ← (compl_iff.1 h1).2.2, ← (compl_iff.1 h2).2.2]

/-- **The test space is algebraic.** -/
theorem testSpace_algebraic : R.testSpace.Algebraic := by
  intro A B p D hD
  obtain ⟨oD, dD, eD⟩ := compl_iff.1 hD
  have e := cl_persp p
  obtain ⟨C, -, hB⟩ := p
  have oB := (compl_iff.1 hB).1
  have oo : ∀ x ∈ B, ∀ y ∈ D, R.Orth x y := fun x hx y hy => by
    refine Submodule.isOrtho_iff_le.2 ((le_cl hx).trans ?_)
    have : y.1 ≤ (R.cl B)ᗮ := by rw [← e, ← eD]; exact le_cl hy
    exact (Submodule.le_orthogonal_orthogonal _).trans (Submodule.orthogonal_le this)
  refine compl_iff.2 ⟨?_, ?_, by rw [eD, e]⟩
  · rintro x (hx | hx) y (hy | hy) xy
    · exact oB x (Or.inl hx) y (Or.inl hy) xy
    · exact oo x hx y hy
    · exact (oo y hy x hx).symm
    · exact oD x (Or.inr hx) y (Or.inr hy) xy
  · exact Set.disjoint_left.2 fun x h1 h2 => not_orth_self x (oo x h1 x h2)

/-- an outcome below an event lies in its closed span -/
theorem below_le {y : R.Rays} {A : Set R.Rays} (h : R.testSpace.Below y A) : y.1 ≤ R.cl A := by
  obtain ⟨B, hy, p⟩ := h
  rw [← cl_persp p]; exact le_cl hy

/-- **The weights form a family with (S) and (C).** -/
theorem weight_family : R.testSpace.IsFamily R.weight := by
  have vec : ∀ x : R.Rays, ∃ v ∈ x.1, v ≠ 0 ∧ ‖v‖ = 1 := fun x => by
    obtain ⟨u, n, e⟩ := x.exists_unit
    exact ⟨u, by rw [e]; exact R.self_mem u, fun k => by rw [k, norm_zero] at n; exact zero_ne_one n, n⟩
  have sums : ∀ (x : R.Rays) (A : Set R.Rays), Orthogonal A → ∀ v ∈ x.1, ‖v‖ = 1 → HasSum (fun y : A => R.weight x y) (‖(R.cl A).starProjection v‖ ^ 2) := fun x A o v hv n => by
    have v0 : v ≠ 0 := fun k => by rw [k, norm_zero] at n; exact zero_ne_one n
    have := hasSum_proj o v
    convert this using 2 with y
    rw [weight_eq y.1 hv v0, n, one_pow, div_one]
  refine ⟨fun x y => sq_nonneg _, fun x y => ?_, fun x E hE => ?_, fun x y => ?_, fun x A hA => ?_⟩
  · obtain ⟨v, hv, v0, n⟩ := vec x
    rw [weight_eq y hv v0, n, one_pow, div_one]
    have := y.1.norm_starProjection_apply_le v
    rw [n] at this
    exact pow_le_one₀ (norm_nonneg _) this
  · obtain ⟨v, hv, v0, n⟩ := vec x
    have := sums x E hE.1 v hv n
    have top := (maximal_iff hE.1).1 hE
    have e : (R.cl E).starProjection v = v := Submodule.starProjection_eq_self_iff.2 (by rw [top]; trivial)
    rwa [e, n, one_pow] at this
  · obtain ⟨v, hv, v0, n⟩ := vec x
    rw [weight_eq y hv v0, n, one_pow, div_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    constructor
    · intro k
      have : v ∈ y.1 := (Submodule.mem_iff_norm_starProjection y.1 v).2 (by rw [k, n])
      exact Subtype.ext ((y.eq_ray this v0).trans (x.eq_ray hv v0).symm)
    · rintro rfl
      rw [Submodule.starProjection_eq_self_iff.2 hv, n]
  · obtain ⟨v, hv, v0, n⟩ := vec x
    obtain ⟨E, hE, sub⟩ := hA
    have o : Orthogonal A := fun a ha b hb => hE.1 a (sub ha) b (sub hb)
    have s := sums x A o v hv n
    refine ⟨s.summable, fun pos => ?_⟩
    rw [s.tsum_eq] at pos ⊢
    set w := (R.cl A).starProjection v with hw
    have w0 : w ≠ 0 := fun k => by rw [k, norm_zero] at pos; norm_num at pos
    have wA : w ∈ R.cl A := Submodule.starProjection_apply_mem _ _
    obtain ⟨z, hz, wz⟩ := exists_ray wA w0 (cl_inv A)
    refine ⟨z, ?_, fun y hy => ?_⟩
    · -- a complement of `A`, and a test through `z`
      have c : R.testSpace.Compl A (E \ A) := ⟨Set.disjoint_sdiff_right, by rw [Set.union_sdiff_cancel sub]; exact hE⟩
      have eC := (compl_iff.1 c).2.2
      have zC : ∀ y ∈ E \ A, R.Orth z y := fun y hy => by
        have : y.1 ≤ (R.cl A)ᗮ := by rw [← eC]; exact le_cl hy
        exact Submodule.isOrtho_iff_le.2 (hz.trans ((Submodule.le_orthogonal_orthogonal _).trans (Submodule.orthogonal_le this)))
      obtain ⟨E', h1, h2⟩ := exists_maximal (A := insert z (E \ A)) (by
        rintro a (rfl | ha) b (rfl | hb) ab
        · exact absurd rfl ab
        · exact zC b hb
        · exact (zC a ha).symm
        · exact hE.1 a ha.1 b hb.1 ab)
      refine ⟨E' \ (E \ A), ⟨h1 (Set.mem_insert _ _), fun k => not_orth_self z (zC z k)⟩, E \ A, ⟨Set.disjoint_sdiff_left, ?_⟩, c⟩
      rw [Set.sdiff_union_of_subset ((Set.subset_insert _ _).trans h1)]; exact h2
    · have le := below_le hy
      rw [weight_eq y hv v0, n, one_pow, div_one, weight_eq y wz w0]
      have : y.1.starProjection v = y.1.starProjection w := by
        have := congrArg (fun f => f v) (Submodule.starProjection_comp_starProjection_of_le le)
        exact this.symm
      rw [this, mul_div_cancel₀]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 w0)

/-- **the tests are infinite** if the dimension is -/
theorem tests_infinite (inf : ¬ FiniteDimensional ℝ H) {E : Set R.Rays} (hE : E ∈ R.testSpace.tests) : E.Infinite := by
  intro fin
  apply inf
  have top := (maximal_iff hE.1).1 hE
  have : Finite E := fin
  have fd : FiniteDimensional ℝ (⨆ x : E, x.1.1 : Submodule ℝ H) := Submodule.finiteDimensional_iSup _
  have : (⨆ x : E, x.1.1 : Submodule ℝ H) = ⊤ := by
    rw [← top]; exact ((Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq).symm
  rw [this] at fd
  exact Module.finite_def.2 (Module.finite_def.1 (Module.Finite.equiv (Submodule.topEquiv (R := ℝ) (M := H))))

end RightMul

end ChainLaw
