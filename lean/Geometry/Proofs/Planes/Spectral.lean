import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Geometry.Premises

/-!
# Models from a spectral theorem

An orthocomplemented lattice whose elements are vectors `E P` of a Euclidean space `V`, with `⟨E x, E P⟩` a
transition probability, the spectral theorem, and linear maps that send `E x` to a multiple of `E x_P`, gives a
model of Axioms 2, 4 and 7 of Cassinelli and Lahti: the cone is the set of the vectors with `⟨v, E x⟩ ≥ 0` for all
points `x`, the intensity is `⟨v, E 1⟩`, and the norm is the base norm.  This is used for `H₃(𝕆)`.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

universe u v

namespace ChainLaw

/-- a lattice of vectors with a spectral theorem -/
structure Spectral {L : Type u} [Lattice L] [BoundedOrder L] (O : Ortho L) (V : Type v) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  E : L → V
  bot : E ⊥ = 0
  perp : ∀ P, E (O.perp P) = E ⊤ - E P
  join : ∀ P Q, P ≤ O.perp Q → E (P ⊔ Q) = E P + E Q
  trans : O.IsTransition fun x P => ⟪E x.1, E P⟫_ℝ
  modular : O.Modular
  atomistic : ∀ P Q : L, (∀ x : Point L, x.1 ≤ P → x.1 ≤ Q) → P ≤ Q
  /-- the spectral theorem: every vector is a combination of points that exclude one another and add up to one -/
  spec : ∀ v : V, ∃ (n : ℕ) (x : Fin n → Point L) (c : Fin n → ℝ), (∀ i j, i ≠ j → (x i).1 ≤ O.perp (x j).1) ∧ ∑ i, E (x i).1 = E ⊤ ∧
    v = ∑ i, c i • E (x i).1
  /-- the filters -/
  U : L → V →ₗ[ℝ] V
  U_zero : ∀ (x : Point L) (P : L), x.1 ≤ O.perp P → U P (E x.1) = 0
  foot : ∀ (x : Point L) (P : L), ¬ x.1 ≤ O.perp P → ∃ y : Point L, y.1 = O.foot x.1 P ∧ U P (E x.1) = ⟪E x.1, E P⟫_ℝ • E y.1

namespace Spectral

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (S : Spectral O V)

/-! ### Positive vectors -/

/-- **positive**: nonnegative at every point -/
def Pos (v : V) : Prop := ∀ x : Point L, 0 ≤ ⟪v, S.E x.1⟫_ℝ

/-- the intensity -/
def tr (v : V) : ℝ := ⟪v, S.E ⊤⟫_ℝ

theorem self (x : Point L) : ⟪S.E x.1, S.E x.1⟫_ℝ = 1 := (S.trans.one_iff x x.1).2 le_rfl

theorem tr_pt (x : Point L) : S.tr (S.E x.1) = 1 := (S.trans.one_iff x ⊤).2 le_top

theorem pt_pos (x : Point L) : S.Pos (S.E x.1) := fun y => by rw [real_inner_comm]; exact S.trans.nonneg y x.1

theorem orthogonal {x y : Point L} (h : x.1 ≤ O.perp y.1) : ⟪S.E x.1, S.E y.1⟫_ℝ = 0 := (S.trans.zero_iff x y.1).2 h

theorem orthogonal' {x : Point L} {P : L} (h : x.1 ≤ O.perp P) : ⟪S.E x.1, S.E P⟫_ℝ = 0 := (S.trans.zero_iff x P).2 h

theorem Pos.add {v w : V} (hv : S.Pos v) (hw : S.Pos w) : S.Pos (v + w) := fun x => by rw [inner_add_left]; exact add_nonneg (hv x) (hw x)
theorem Pos.smul {r : ℝ} (hr : 0 ≤ r) {v : V} (hv : S.Pos v) : S.Pos (r • v) := fun x => by rw [real_inner_smul_left]; exact mul_nonneg hr (hv x)
theorem pos_zero : S.Pos 0 := fun x => by rw [inner_zero_left]
theorem Pos.sum {ι : Type*} (s : Finset ι) {f : ι → V} (h : ∀ i ∈ s, S.Pos (f i)) : S.Pos (∑ i ∈ s, f i) := fun x => by
  rw [sum_inner]; exact Finset.sum_nonneg fun i hi => h i hi x

theorem pos_E (P : L) : S.Pos (S.E P) := fun x => by rw [real_inner_comm]; exact S.trans.nonneg x P

/-- the coefficients of a spectral decomposition are the values at its points -/
theorem coeff {n : ℕ} {x : Fin n → Point L} (o : ∀ i j, i ≠ j → (x i).1 ≤ O.perp (x j).1) (c : Fin n → ℝ) (j : Fin n) :
    ⟪∑ i, c i • S.E (x i).1, S.E (x j).1⟫_ℝ = c j := by
  rw [sum_inner, Finset.sum_eq_single j]
  · rw [real_inner_smul_left, S.self, mul_one]
  · intro i _ ij; rw [real_inner_smul_left, S.orthogonal (o i j ij), mul_zero]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- the spectral decomposition of a positive vector -/
theorem Pos.spec {v : V} (hv : S.Pos v) : ∃ (n : ℕ) (x : Fin n → Point L) (c : Fin n → ℝ), (∀ i, 0 ≤ c i) ∧ (∀ i j, i ≠ j → (x i).1 ≤ O.perp (x j).1) ∧
    ∑ i, S.E (x i).1 = S.E ⊤ ∧ v = ∑ i, c i • S.E (x i).1 := by
  obtain ⟨n, x, c, o, s, e⟩ := S.spec v
  exact ⟨n, x, c, fun i => by have := hv (x i); rwa [e, S.coeff o] at this, o, s, e⟩

/-- the form is nonnegative on positive vectors -/
theorem Pos.inner {v w : V} (hv : S.Pos v) (hw : S.Pos w) : 0 ≤ ⟪v, w⟫_ℝ := by
  obtain ⟨n, x, c, hc, -, -, rfl⟩ := hv.spec
  rw [sum_inner]
  exact Finset.sum_nonneg fun i _ => by rw [real_inner_smul_left, real_inner_comm]; exact mul_nonneg (hc i) (hw _)

theorem tr_nonneg {v : V} (hv : S.Pos v) : 0 ≤ S.tr v := hv.inner S (S.pos_E ⊤)

theorem tr_add (v w : V) : S.tr (v + w) = S.tr v + S.tr w := inner_add_left _ _ _
theorem tr_smul (r : ℝ) (v : V) : S.tr (r • v) = r * S.tr v := real_inner_smul_left _ _ _

/-- a vector is determined by its values at the points -/
theorem ext {v w : V} (h : ∀ x : Point L, ⟪v, S.E x.1⟫_ℝ = ⟪w, S.E x.1⟫_ℝ) : v = w := by
  obtain ⟨n, x, c, o, -, e⟩ := S.spec (v - w)
  refine sub_eq_zero.1 ?_
  rw [e]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : c i = 0 := by rw [← S.coeff o c i, ← e, inner_sub_left, h, sub_self]
  rw [this, zero_smul]

theorem Pos.eq_zero {v : V} (hv : S.Pos v) (h : S.tr v = 0) : v = 0 := by
  obtain ⟨n, x, c, hc, -, -, rfl⟩ := hv.spec
  refine Finset.sum_eq_zero fun i _ => ?_
  have e : S.tr (∑ i, c i • S.E (x i).1) = ∑ i, c i := by
    unfold tr; rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, show ⟪S.E (x i).1, S.E ⊤⟫_ℝ = 1 from S.tr_pt _, mul_one]
  rw [e] at h
  rw [(Finset.sum_eq_zero_iff_of_nonneg fun i _ => hc i).1 h i (Finset.mem_univ i), zero_smul]

/-- the values at an element are between zero and the intensity -/
theorem Pos.le_tr {v : V} (hv : S.Pos v) (P : L) : 0 ≤ ⟪v, S.E P⟫_ℝ ∧ ⟪v, S.E P⟫_ℝ ≤ S.tr v := by
  refine ⟨hv.inner S (S.pos_E P), ?_⟩
  have := hv.inner S (S.pos_E (O.perp P))
  rw [S.perp, inner_sub_right] at this
  unfold tr; linarith

/-! ### The base norm -/

/-- the values of the intensity over the decompositions into positive vectors -/
def parts (v : V) : Set ℝ := {r | ∃ b c : V, S.Pos b ∧ S.Pos c ∧ v = b - c ∧ r = S.tr b + S.tr c}

theorem parts_ne (v : V) : (S.parts v).Nonempty := by
  obtain ⟨n, x, c, o, s, e⟩ := S.spec v
  refine ⟨_, ∑ i, max (c i) 0 • S.E (x i).1, ∑ i, max (-c i) 0 • S.E (x i).1, Pos.sum S _ fun i _ => (S.pt_pos _).smul S (le_max_right _ _),
    Pos.sum S _ fun i _ => (S.pt_pos _).smul S (le_max_right _ _), ?_, rfl⟩
  rw [e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]
  congr 1
  rcases le_total 0 (c i) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

theorem parts_nonneg {v : V} {r : ℝ} (h : r ∈ S.parts v) : 0 ≤ r := by
  obtain ⟨b, c, hb, hc, -, rfl⟩ := h; exact add_nonneg (S.tr_nonneg hb) (S.tr_nonneg hc)

theorem parts_bdd (v : V) : BddBelow (S.parts v) := ⟨0, fun _ h => S.parts_nonneg h⟩

/-- **the base norm** -/
def base (v : V) : ℝ := sInf (S.parts v)

theorem base_nonneg (v : V) : 0 ≤ S.base v := le_csInf (S.parts_ne v) fun _ h => S.parts_nonneg h

theorem base_le {b c : V} (hb : S.Pos b) (hc : S.Pos c) : S.base (b - c) ≤ S.tr b + S.tr c := csInf_le (S.parts_bdd _) ⟨b, c, hb, hc, rfl, rfl⟩

theorem base_lt {v : V} {r : ℝ} (h : S.base v < r) : ∃ b c : V, S.Pos b ∧ S.Pos c ∧ v = b - c ∧ S.tr b + S.tr c < r := by
  obtain ⟨s, ⟨b, c, hb, hc, e, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (S.parts_ne v) h
  exact ⟨b, c, hb, hc, e, lt⟩

theorem le_base (v : V) (P : L) : |⟪v, S.E P⟫_ℝ| ≤ S.base v := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, c, hb, hc, e, lt⟩ := S.base_lt (v := v) (r := S.base v + ε) (by linarith)
  have h1 := hb.le_tr S P; have h2 := hc.le_tr S P
  have : ⟪v, S.E P⟫_ℝ = ⟪b, S.E P⟫_ℝ - ⟪c, S.E P⟫_ℝ := by rw [e, inner_sub_left]
  rw [this, abs_le]; constructor <;> linarith

theorem base_zero_iff {v : V} (h : S.base v = 0) : v = 0 := S.ext fun x => by
  have := S.le_base v x.1
  rw [h] at this
  rw [abs_nonpos_iff.1 this, inner_zero_left]

theorem base_neg (v : V) : S.base (-v) = S.base v := by
  have : ∀ v : V, S.parts v ⊆ S.parts (-v) := by
    rintro v r ⟨b, c, hb, hc, rfl, rfl⟩
    exact ⟨c, b, hc, hb, by abel, add_comm _ _⟩
  have e : S.parts (-v) = S.parts v := le_antisymm (by have := this (-v); rwa [neg_neg] at this) (this v)
  unfold base; rw [e]

theorem base_add (v w : V) : S.base (v + w) ≤ S.base v + S.base w := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨b, c, h1, h2, e, lt⟩ := S.base_lt (v := v) (r := S.base v + ε / 2) (by linarith)
  obtain ⟨b', c', k1, k2, e', lt'⟩ := S.base_lt (v := w) (r := S.base w + ε / 2) (by linarith)
  have := S.base_le (h1.add S k1) (h2.add S k2)
  rw [show b + b' - (c + c') = v + w by rw [e, e']; abel, S.tr_add, S.tr_add] at this
  linarith

theorem base_zero : S.base 0 = 0 := by
  refine le_antisymm ?_ (S.base_nonneg _)
  have := S.base_le S.pos_zero S.pos_zero
  have z : S.tr 0 = 0 := inner_zero_left _
  rwa [sub_zero, z, add_zero] at this

theorem base_smul (r : ℝ) (v : V) : S.base (r • v) ≤ |r| * S.base v := by
  have key : ∀ {r : ℝ}, 0 ≤ r → ∀ v : V, S.base (r • v) ≤ r * S.base v := by
    intro r r0 v
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨b, c, hb, hc, e, lt⟩ := S.base_lt (v := v) (r := S.base v + ε / (r + 1)) (lt_add_of_pos_right _ (by positivity))
    have := S.base_le (hb.smul S r0) (hc.smul S r0)
    rw [← smul_sub, ← e, S.tr_smul, S.tr_smul] at this
    have h1 : r * (ε / (r + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left lt.le r0]
  rcases le_total 0 r with h | h
  · rw [abs_of_nonneg h]; exact key h v
  · rw [abs_of_nonpos h]
    have := key (neg_nonneg.2 h) v
    rwa [neg_smul, S.base_neg] at this

/-- **the vectors with the base norm**, as a type of its own -/
@[nolint unusedArguments]
def W (_ : Spectral O V) : Type v := V

instance : AddCommGroup S.W := inferInstanceAs (AddCommGroup V)
instance : Module ℝ S.W := inferInstanceAs (Module ℝ V)

/-- an element of this type as a vector of `V` -/
def vec : S.W ≃ₗ[ℝ] V := LinearEquiv.refl ℝ V

instance : NormedAddCommGroup S.W :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun v : S.W => S.base (S.vec v)
      map_zero' := by rw [map_zero]; exact S.base_zero
      add_le' := fun v w => by rw [map_add]; exact S.base_add _ _
      neg' := fun v => by rw [map_neg]; exact S.base_neg _
      eq_zero_of_map_eq_zero' := fun v h => (LinearEquiv.map_eq_zero_iff S.vec).1 (S.base_zero_iff h) }

theorem norm_eq_base (v : S.W) : ‖v‖ = S.base (S.vec v) := rfl

instance : NormedSpace ℝ S.W where
  norm_smul_le r v := by rw [norm_eq_base, norm_eq_base, map_smul, Real.norm_eq_abs]; exact S.base_smul r _

/-- **the proposition `P`** as a continuous linear functional -/
def effC (P : L) : S.W →L[ℝ] ℝ :=
  ((innerₛₗ ℝ (S.E P)).comp S.vec.toLinearMap).mkContinuous 1 fun v => by
    rw [Real.norm_eq_abs, one_mul, norm_eq_base]
    show |⟪S.E P, S.vec v⟫_ℝ| ≤ _
    rw [real_inner_comm]; exact S.le_base _ P

theorem effC_apply (P : L) (v : S.W) : S.effC P v = ⟪S.vec v, S.E P⟫_ℝ := real_inner_comm _ _

/-- **Axiom 2** -/
def states : StateSpace S.W where
  cone := {v | S.Pos (S.vec v)}
  e := S.effC ⊤
  add_mem {v w} h h' := by show S.Pos (S.vec (v + w)); rw [map_add]; exact Pos.add S h h'
  smul_mem {r v} h h' := by show S.Pos (S.vec (r • v)); rw [map_smul]; exact Pos.smul S h h'
  closed := by
    have : {v : S.W | S.Pos (S.vec v)} = ⋂ x : Point L, {v | 0 ≤ S.effC x.1 v} := by
      ext v
      rw [Set.mem_iInter]
      exact ⟨fun h x => by show 0 ≤ S.effC x.1 v; rw [effC_apply]; exact h x, fun h x => by
        have : 0 ≤ S.effC x.1 v := h x
        rwa [effC_apply] at this⟩
    rw [this]
    exact isClosed_iInter fun x => isClosed_le continuous_const (S.effC _).continuous
  norm_le {v w} hv hw := by rw [norm_eq_base, effC_apply, effC_apply, map_sub]; exact S.base_le hv hw
  norm_lt {v r} h := by
    obtain ⟨b, c, hb, hc, e, lt⟩ := S.base_lt h
    refine ⟨S.vec.symm b, by show S.Pos (S.vec _); rw [LinearEquiv.apply_symm_apply]; exact hb, S.vec.symm c,
      by show S.Pos (S.vec _); rw [LinearEquiv.apply_symm_apply]; exact hc, ?_, ?_⟩
    · rw [← map_sub, ← e, LinearEquiv.symm_apply_apply]
    · rw [effC_apply, effC_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; exact lt

theorem mem_cone {v : S.W} : v ∈ S.states.cone ↔ S.Pos (S.vec v) := Iff.rfl
theorem e_apply (v : S.W) : S.states.e v = S.tr (S.vec v) := S.effC_apply ⊤ v
theorem mem_states {v : S.W} : v ∈ S.states.states ↔ S.Pos (S.vec v) ∧ S.tr (S.vec v) = 1 := and_congr_right fun _ => by rw [← e_apply]

/-! ### Pure states -/

/-- the state of a point -/
def rho (x : Point L) : S.W := S.vec.symm (S.E x.1)

theorem rho_vec (x : Point L) : S.vec (S.rho x) = S.E x.1 := LinearEquiv.apply_symm_apply _ _

theorem rho_state (x : Point L) : S.rho x ∈ S.states.states := by rw [mem_states, rho_vec]; exact ⟨S.pt_pos x, S.tr_pt x⟩

/-- a point below the elements where the decomposition of a positive vector vanishes -/
theorem below {P : L} {n : ℕ} {x : Fin n → Point L} {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (h : ⟪∑ i, c i • S.E (x i).1, S.E (O.perp P)⟫_ℝ = 0) (i : Fin n)
    (hi : c i ≠ 0) : (x i).1 ≤ P := by
  rw [sum_inner] at h
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by rw [real_inner_smul_left]; exact mul_nonneg (hc i) (S.trans.nonneg _ _)).1 h i (Finset.mem_univ i)
  rw [real_inner_smul_left] at this
  have := (S.trans.zero_iff _ _).1 ((mul_eq_zero.1 this).resolve_left hi)
  rwa [O.invol] at this

/-- **the pure states are the points** -/
theorem pure_iff {α : S.W} : α ∈ S.states.pure ↔ ∃ x, α = S.rho x := by
  constructor
  · intro hα
    obtain ⟨p, t⟩ := S.mem_states.1 hα.1
    obtain ⟨n, x, c, hc, o, s, e⟩ := p.spec
    have t1 : ∑ i, c i = 1 := by
      rw [← t, e]
      unfold tr; rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, show ⟪S.E (x i).1, S.E ⊤⟫_ℝ = 1 from S.tr_pt _, mul_one]
    -- one coefficient is positive
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra k
      push Not at k
      rw [Finset.sum_eq_zero fun i _ => k i] at t1; exact zero_ne_one t1
    refine ⟨x i, ?_⟩
    have cp : 0 < c i := lt_of_le_of_ne (hc i) (Ne.symm hi)
    by_cases ci : c i = 1
    · -- the others vanish
      have z : ∀ j, j ≠ i → c j = 0 := by
        intro j ji
        have h1 : ∑ j ∈ Finset.univ.erase i, c j = 0 := by
          have := Finset.add_sum_erase Finset.univ c (Finset.mem_univ i)
          rw [t1, ci] at this; linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hc j).1 h1 j (Finset.mem_erase.2 ⟨ji, Finset.mem_univ j⟩)
      refine LinearEquiv.injective S.vec ?_
      rw [rho_vec, e, Finset.sum_eq_single i, ci, one_smul]
      · intro j _ ji; rw [z j ji, zero_smul]
      · intro h; exact absurd (Finset.mem_univ i) h
    · have lt : c i < 1 := lt_of_le_of_ne (by rw [← t1]; exact Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ i)) ci
      set r := ∑ j ∈ Finset.univ.erase i, c j • S.E (x j).1 with hr
      have e2 : S.vec α = c i • S.E (x i).1 + r := by rw [e]; exact (Finset.add_sum_erase Finset.univ (fun j => c j • S.E (x j).1) (Finset.mem_univ i)).symm
      have rp : S.Pos r := Pos.sum S _ fun j _ => (S.pt_pos _).smul S (hc j)
      have rt : S.tr r = 1 - c i := by
        have := congrArg S.tr e2
        rw [t, S.tr_add, S.tr_smul, S.tr_pt, mul_one] at this; linarith
      have b0 : 0 < 1 - c i := by linarith
      have sr : S.vec.symm ((1 - c i)⁻¹ • r) ∈ S.states.states := by
        rw [mem_states, LinearEquiv.apply_symm_apply]
        exact ⟨rp.smul S (inv_nonneg.2 b0.le), by rw [S.tr_smul, rt, inv_mul_cancel₀ b0.ne']⟩
      refine (hα.2 (S.rho_state (x i)) sr ⟨c i, 1 - c i, cp, b0, by ring, ?_⟩).symm
      refine LinearEquiv.injective S.vec ?_
      rw [map_add, map_smul, map_smul, rho_vec, LinearEquiv.apply_symm_apply, smul_inv_smul₀ b0.ne', e2]
  · rintro ⟨x, rfl⟩
    refine ⟨S.rho_state x, fun β hβ γ hγ hs => ?_⟩
    obtain ⟨a, b, a0, b0, ab, e⟩ := hs
    obtain ⟨pβ, tβ⟩ := S.mem_states.1 hβ
    obtain ⟨pγ, tγ⟩ := S.mem_states.1 hγ
    have ev := congrArg (fun v => ⟪S.vec v, S.E (O.perp x.1)⟫_ℝ) e
    have ev : a * ⟪S.vec β, S.E (O.perp x.1)⟫_ℝ + b * ⟪S.vec γ, S.E (O.perp x.1)⟫_ℝ = 0 := by
      have := ev
      simp only [map_add, map_smul] at this
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, rho_vec, (S.trans.zero_iff x (O.perp x.1)).2 (by rw [O.invol])] at this
      exact this
    have h1 := (pβ.le_tr S (O.perp x.1)).1
    have h2 := (pγ.le_tr S (O.perp x.1)).1
    have z : ⟪S.vec β, S.E (O.perp x.1)⟫_ℝ = 0 := by nlinarith
    obtain ⟨n, y, c, hc, -, -, e'⟩ := pβ.spec
    refine LinearEquiv.injective S.vec ?_
    rw [rho_vec, e']
    rw [e'] at z tβ
    have eq : ∀ i, c i • S.E (y i).1 = c i • S.E x.1 := fun i => by
      by_cases ci : c i = 0
      · rw [ci, zero_smul, zero_smul]
      · have := S.below hc z i ci
        rw [(x.2.le_iff.1 this).resolve_left (y i).2.1]
    rw [Finset.sum_congr rfl fun i _ => eq i, ← Finset.sum_smul] at tβ ⊢
    rw [S.tr_smul, S.tr_pt, mul_one] at tβ
    rw [tβ, one_smul]

/-- the value of a proposition at the state of a point -/
theorem effC_rho (P : L) (x : Point L) : S.effC P (S.rho x) = ⟪S.E x.1, S.E P⟫_ℝ := by rw [effC_apply, rho_vec]

theorem effC_one (P : L) (x : Point L) : S.effC P (S.rho x) = 1 ↔ x.1 ≤ P := by rw [effC_rho]; exact S.trans.one_iff x P

end Spectral

end ChainLaw
