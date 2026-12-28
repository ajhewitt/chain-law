import Mathlib.Analysis.Normed.Module.FiniteDimension
import Geometry.Words.Algebras

/-!
# Every convex body is a state space

A closed cone in a space of finite dimension, with a weight that is positive on it, has a base norm.  With this norm the space
is a state space.  So the norm of a state space is no restriction in finite dimension.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

universe w

namespace WeightedCone

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] (B : WeightedCone V)

theorem u_nonneg {v : V} (hv : v ∈ B.cone) : 0 ≤ B.u v := by
  rcases eq_or_ne v 0 with rfl | h
  · simp
  · exact (B.pos v hv h).le

theorem exists_parts (v : V) : ∃ a ∈ B.cone, ∃ b ∈ B.cone, v = a - b := by
  have h : v ∈ Submodule.span ℝ B.cone := by rw [B.span]; trivial
  refine Submodule.span_induction (p := fun v _ => ∃ a ∈ B.cone, ∃ b ∈ B.cone, v = a - b) (fun x hx => ⟨x, hx, 0, B.zero_mem, by simp⟩)
    ⟨0, B.zero_mem, 0, B.zero_mem, by simp⟩ (fun x y _ _ ⟨a, ha, b, hb, e⟩ ⟨c, hc, d, hd, f⟩ =>
      ⟨a + c, B.add_mem _ ha _ hc, b + d, B.add_mem _ hb _ hd, by rw [e, f]; abel⟩) (fun r x _ ⟨a, ha, b, hb, e⟩ => ?_) h
  rcases le_total 0 r with hr | hr
  · exact ⟨r • a, B.smul_mem r hr a ha, r • b, B.smul_mem r hr b hb, by rw [e, smul_sub]⟩
  · exact ⟨(-r) • b, B.smul_mem _ (neg_nonneg.2 hr) b hb, (-r) • a, B.smul_mem _ (neg_nonneg.2 hr) a ha, by rw [e]; module⟩

/-- the weights of the ways to write `v` as a difference -/
def parts (v : V) : Set ℝ := {r | ∃ a ∈ B.cone, ∃ b ∈ B.cone, v = a - b ∧ r = B.u a + B.u b}

theorem parts_ne (v : V) : (B.parts v).Nonempty := by
  obtain ⟨a, ha, b, hb, e⟩ := B.exists_parts v
  exact ⟨_, a, ha, b, hb, e, rfl⟩

theorem parts_nonneg {v : V} {r : ℝ} (h : r ∈ B.parts v) : 0 ≤ r := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := h
  exact add_nonneg (B.u_nonneg ha) (B.u_nonneg hb)

theorem parts_bdd (v : V) : BddBelow (B.parts v) := ⟨0, fun _ h => B.parts_nonneg h⟩

/-- **the base norm** -/
def base (v : V) : ℝ := sInf (B.parts v)

theorem base_nonneg (v : V) : 0 ≤ B.base v := le_csInf (B.parts_ne v) fun _ h => B.parts_nonneg h

theorem base_le {a b : V} (ha : a ∈ B.cone) (hb : b ∈ B.cone) : B.base (a - b) ≤ B.u a + B.u b :=
  csInf_le (B.parts_bdd _) ⟨a, ha, b, hb, rfl, rfl⟩

theorem base_lt {v : V} {r : ℝ} (h : B.base v < r) : ∃ a ∈ B.cone, ∃ b ∈ B.cone, v = a - b ∧ B.u a + B.u b < r := by
  obtain ⟨s, ⟨a, ha, b, hb, e, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (B.parts_ne v) h
  exact ⟨a, ha, b, hb, e, lt⟩

theorem base_zero : B.base 0 = 0 := by
  refine le_antisymm ?_ (B.base_nonneg 0)
  have := B.base_le B.zero_mem B.zero_mem
  simpa using this

theorem base_neg (v : V) : B.base (-v) = B.base v := by
  have key : ∀ v, B.base (-v) ≤ B.base v := fun v => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨a, ha, b, hb, e, lt⟩ := B.base_lt (v := v) (r := B.base v + ε) (by linarith)
    have := B.base_le hb ha
    rw [show b - a = -v by rw [e]; abel] at this
    linarith
  exact le_antisymm (key v) (by have := key (-v); rwa [neg_neg] at this)

theorem base_add (v w : V) : B.base (v + w) ≤ B.base v + B.base w := le_of_forall_pos_le_add fun ε hε => by
  obtain ⟨a, ha, b, hb, e, lt⟩ := B.base_lt (v := v) (r := B.base v + ε / 2) (by linarith)
  obtain ⟨c, hc, d, hd, f, lt'⟩ := B.base_lt (v := w) (r := B.base w + ε / 2) (by linarith)
  have := B.base_le (B.add_mem _ ha _ hc) (B.add_mem _ hb _ hd)
  rw [show a + c - (b + d) = v + w by rw [e, f]; abel, map_add, map_add] at this
  linarith

theorem base_smul (r : ℝ) (v : V) : B.base (r • v) ≤ |r| * B.base v := by
  have key : ∀ r : ℝ, 0 ≤ r → ∀ v, B.base (r • v) ≤ r * B.base v := fun r hr v => by
    rcases hr.eq_or_lt with rfl | hr
    · rw [zero_smul, base_zero, zero_mul]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨a, ha, b, hb, e, lt⟩ := B.base_lt (v := v) (r := B.base v + ε / r) (by have := div_pos hε hr; linarith)
    have := B.base_le (B.smul_mem r hr.le a ha) (B.smul_mem r hr.le b hb)
    rw [← smul_sub, ← e, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
    have h2 := mul_lt_mul_of_pos_left lt hr
    rw [mul_add, mul_add, mul_div_cancel₀ _ hr.ne'] at h2
    linarith
  rcases le_total 0 r with hr | hr
  · rw [abs_of_nonneg hr]; exact key r hr v
  · rw [abs_of_nonpos hr, ← B.base_neg, ← neg_smul]; exact key _ (neg_nonneg.2 hr) v

variable [FiniteDimensional ℝ V]

/-- the weight dominates the norm on the cone -/
theorem exists_bound : ∃ m > 0, ∀ v ∈ B.cone, m * ‖v‖ ≤ B.u v := by
  have : ProperSpace V := FiniteDimensional.proper_real V
  have hu : Continuous B.u := B.u.continuous_of_finiteDimensional
  have hK : IsCompact (Metric.sphere (0 : V) 1 ∩ B.cone) := (isCompact_sphere _ _).inter_right B.closed
  obtain ⟨m, hm, h⟩ : ∃ m > 0, ∀ v ∈ B.cone, ‖v‖ = 1 → m ≤ B.u v := by
    rcases (Metric.sphere (0 : V) 1 ∩ B.cone).eq_empty_or_nonempty with he | he
    · exact ⟨1, one_pos, fun v hv hn => absurd ⟨by simpa using hn, hv⟩ (Set.eq_empty_iff_forall_notMem.1 he v)⟩
    · obtain ⟨v₀, ⟨hn₀, hv₀⟩, hmin⟩ := hK.exists_isMinOn he hu.continuousOn
      refine ⟨B.u v₀, B.pos v₀ hv₀ fun h => ?_, fun v hv hn => hmin ⟨by simpa using hn, hv⟩⟩
      rw [h] at hn₀
      simp at hn₀
  refine ⟨m, hm, fun v hv => ?_⟩
  rcases eq_or_ne v 0 with rfl | h0
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 h0
  have := h (‖v‖⁻¹ • v) (B.smul_mem _ (inv_nonneg.2 hn.le) v hv) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
  rw [map_smul, smul_eq_mul, le_inv_mul_iff₀ hn] at this
  linarith

theorem base_zero_iff {v : V} (h : B.base v = 0) : v = 0 := by
  obtain ⟨m, hm, hb⟩ := B.exists_bound
  refine norm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg v))
  obtain ⟨a, ha, b, hb', e, lt⟩ := B.base_lt (v := v) (r := m * ε) (by rw [h]; positivity)
  have h1 := hb a ha
  have h2 := hb b hb'
  have h3 := norm_sub_le a b
  rw [← e] at h3
  have : m * ‖v‖ ≤ m * ε := by nlinarith
  rw [zero_add]
  exact le_of_mul_le_mul_left this hm

/-- the space, to be given the base norm -/
def Space (_ : WeightedCone V) : Type w := V

instance : AddCommGroup B.Space := inferInstanceAs (AddCommGroup V)
instance : Module ℝ B.Space := inferInstanceAs (Module ℝ V)

/-- an element of this type as a vector -/
def vec : B.Space ≃ₗ[ℝ] V := LinearEquiv.refl ℝ V

instance : NormedAddCommGroup B.Space :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun v : B.Space => B.base (B.vec v)
      map_zero' := by rw [map_zero]; exact B.base_zero
      add_le' := fun v w => by rw [map_add]; exact B.base_add _ _
      neg' := fun v => by rw [map_neg]; exact B.base_neg _
      eq_zero_of_map_eq_zero' := fun v h => (LinearEquiv.map_eq_zero_iff B.vec).1 (B.base_zero_iff h) }

theorem norm_eq_base (v : B.Space) : ‖v‖ = B.base (B.vec v) := rfl

instance : NormedSpace ℝ B.Space where
  norm_smul_le r v := by rw [norm_eq_base, norm_eq_base, map_smul, Real.norm_eq_abs]; exact B.base_smul r _

instance : FiniteDimensional ℝ B.Space := inferInstanceAs (FiniteDimensional ℝ V)

/-- **the state space of the cone** -/
def states : StateSpace B.Space where
  cone := {v | B.vec v ∈ B.cone}
  e := LinearMap.toContinuousLinearMap (B.u ∘ₗ B.vec.toLinearMap)
  add_mem {v w} h h' := by show B.vec (v + w) ∈ B.cone; rw [map_add]; exact B.add_mem _ h _ h'
  smul_mem {r v} hr h := by show B.vec (r • v) ∈ B.cone; rw [map_smul]; exact B.smul_mem r hr _ h
  closed := B.closed.preimage B.vec.toLinearMap.continuous_of_finiteDimensional
  norm_le {a b} ha hb := by rw [norm_eq_base, map_sub]; exact B.base_le ha hb
  norm_lt {w r} h := by
    obtain ⟨a, ha, b, hb, e, lt⟩ := B.base_lt h
    exact ⟨B.vec.symm a, by show B.vec (B.vec.symm a) ∈ B.cone; rwa [LinearEquiv.apply_symm_apply],
      B.vec.symm b, by show B.vec (B.vec.symm b) ∈ B.cone; rwa [LinearEquiv.apply_symm_apply],
      B.vec.injective (by rw [e, map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]),
      by show B.u (B.vec (B.vec.symm a)) + B.u (B.vec (B.vec.symm b)) < r; rwa [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]⟩

theorem mem_cone {v : B.Space} : v ∈ B.states.cone ↔ B.vec v ∈ B.cone := Iff.rfl
theorem e_apply (v : B.Space) : B.states.e v = B.u (B.vec v) := rfl

theorem mem_pure {v : B.Space} : v ∈ B.states.pure ↔ B.vec v ∈ ({x | x ∈ B.cone ∧ B.u x = 1} : Set V).extremePoints ℝ := by
  have im : B.vec '' B.states.states = {x | x ∈ B.cone ∧ B.u x = 1} := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩; exact hv
    · intro hx
      refine ⟨B.vec.symm x, ?_, LinearEquiv.apply_symm_apply _ _⟩
      show B.vec (B.vec.symm x) ∈ B.cone ∧ B.u (B.vec (B.vec.symm x)) = 1
      rwa [LinearEquiv.apply_symm_apply]
  rw [← im, ← image_extremePoints]
  exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨w, h, e⟩ => B.vec.injective e ▸ h⟩

end WeightedCone

end ChainLaw
