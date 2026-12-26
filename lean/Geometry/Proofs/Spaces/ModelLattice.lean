import Geometry.Proofs.Spaces.ModelFaces
import Shared.Grade.Split

/-!
# The projection postulate: additivity, projections, and the composition of filters

`Geometry.states_add`, `Geometry.filters_of_points` and `Geometry.chain_law_of_filters`.
-/

set_option autoImplicit false

namespace ChainLaw

namespace PostulateRest

open StateSpace

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : StateSpace W} {L : Type*} [Lattice L] [BoundedOrder L]
variable {O : Ortho L} {E : Set (W →L[ℝ] ℝ)} (A : PostulateRest M O E)

theorem eff_effect (a : L) : A.eff a ∈ M.effects := by
  have : A.eff a ∈ M.propsOf E := by rw [← A.range]; exact ⟨a, rfl⟩
  rcases this with h | h
  · rw [h]; exact zero_effect
  · exact A.sub (extremePoints_subset h.1)

include A in
/-- `E` is closed in the weak* topology -/
theorem wclosed : WClosed E := A.weak_compact.isClosed

theorem eff_inj : Function.Injective A.eff := fun a b h =>
  le_antisymm ((A.le_iff a b).2 fun w _ => by rw [h]) ((A.le_iff b a).2 fun w _ => by rw [h])

theorem eff_bot : A.eff ⊥ = 0 := by
  obtain ⟨a, ha⟩ : ∃ a, A.eff a = 0 := by
    have : (0 : W →L[ℝ] ℝ) ∈ Set.range A.eff := by rw [A.range]; exact Set.mem_insert _ _
    exact this
  have : a = ⊥ := le_bot_iff.1 ((A.le_iff a ⊥).2 fun w hw => by rw [ha]; exact (A.eff_effect ⊥ w hw).1)
  rw [← this, ha]

theorem perp_top : O.perp (⊤ : L) = ⊥ := by have := O.disj ⊤; rwa [top_inf_eq] at this

theorem eff_top : A.eff ⊤ = M.e := by
  have h := A.perp ⊤
  rw [perp_top, A.eff_bot] at h
  exact (sub_eq_zero.1 h.symm).symm

/-- a proposition other than `0` is one at some pure state -/
theorem exists_one {a : L} (h : a ≠ ⊥) : ∃ α ∈ M.pure, A.eff a α = 1 := by
  have : A.eff a ∈ M.propsOf E := by rw [← A.range]; exact ⟨a, rfl⟩
  rcases this with k | k
  · exact absurd (A.eff_inj (k.trans A.eff_bot.symm)) h
  · exact k.2

/-- an extreme effect that is one at some pure state is a proposition -/
theorem exists_prop {h : W →L[ℝ] ℝ} (h1 : h ∈ E.extremePoints ℝ) (h2 : ∃ α ∈ M.pure, h α = 1) : ∃ a, A.eff a = h := by
  have : h ∈ Set.range A.eff := by rw [A.range]; exact Set.mem_insert_of_mem _ ⟨h1, h2⟩
  exact this

theorem mono {a b : L} (h : a ≤ b) {w : W} (hw : w ∈ M.cone) : A.eff a w ≤ A.eff b w := (A.le_iff a b).1 h w hw

theorem perp_val (a : L) (w : W) : A.eff (O.perp a) w = M.e w - A.eff a w := by rw [A.perp]; rfl

/-! ### Pure states and atoms -/

/-- a pure state has a support, an atom -/
theorem exists_support {α : W} (hα : α ∈ M.pure) : ∃ x : Point L, ∀ β ∈ M.pure, A.eff x.1 β = 1 ↔ β = α := by
  obtain ⟨f, h⟩ := A.S1 α hα
  obtain ⟨a, ha⟩ : ∃ a, A.Φ a = A.fil α := by
    have : A.fil α ∈ Set.range A.Φ := by rw [A.Φ_range]; exact f
    exact this
  have key : ∀ β ∈ M.pure, A.eff a β = 1 ↔ β = α := fun β hβ => by rw [A.Φ_eff a β hβ, ha]; exact h β hβ
  refine ⟨⟨a, ?_, fun b hb => ?_⟩, key⟩
  · rintro rfl
    have := (key α hα).2 rfl
    rw [A.eff_bot] at this; exact zero_ne_one this
  · by_contra b0
    obtain ⟨β, hβ, h1⟩ := A.exists_one b0
    have e : β = α := (key β hβ).1 (le_antisymm (effect_state (A.eff_effect a) (pure_state hβ)).2 (by rw [← h1]; exact A.mono hb.le (pure_cone hβ)))
    refine hb.not_ge (A.strong a b ⟨α, hα, (key α hα).2 rfl⟩ fun γ hγ hg => ?_)
    rw [(key γ hγ).1 hg, ← e]; exact h1

/-- an atom is the support of exactly one pure state -/
theorem exists_state (x : Point L) : ∃ α ∈ M.pure, ∀ β ∈ M.pure, A.eff x.1 β = 1 ↔ β = α := by
  obtain ⟨α, hα, h1⟩ := A.exists_one x.2.1
  obtain ⟨y, hy⟩ := A.exists_support hα
  have : y.1 ≤ x.1 := A.strong y.1 x.1 ⟨α, hα, (hy α hα).2 rfl⟩ fun γ hγ hg => by rw [(hy γ hγ).1 hg]; exact h1
  have e : y.1 = x.1 := (x.2.le_iff.1 this).resolve_left y.2.1
  exact ⟨α, hα, fun β hβ => by rw [← e]; exact hy β hβ⟩

/-- **the pure state `α_x`** of an atom `x` -/
noncomputable def st (x : Point L) : W := (A.exists_state x).choose

theorem st_pure (x : Point L) : A.st x ∈ M.pure := (A.exists_state x).choose_spec.1
theorem st_iff (x : Point L) {β : W} (hβ : β ∈ M.pure) : A.eff x.1 β = 1 ↔ β = A.st x := (A.exists_state x).choose_spec.2 β hβ
theorem st_one (x : Point L) : A.eff x.1 (A.st x) = 1 := (A.st_iff x (A.st_pure x)).2 rfl

/-- every pure state is `α_x` for some atom `x` -/
theorem exists_st {α : W} (hα : α ∈ M.pure) : ∃ x, α = A.st x := by
  obtain ⟨x, hx⟩ := A.exists_support hα
  exact ⟨x, (A.st_iff x hα).1 ((hx α hα).2 rfl)⟩

/-- **`p(x, a) = a(α_x)`** -/
noncomputable def p (x : Point L) (a : L) : ℝ := A.eff a (A.st x)

theorem p_bounds (x : Point L) (a : L) : 0 ≤ A.p x a ∧ A.p x a ≤ 1 := effect_state (A.eff_effect a) (pure_state (A.st_pure x))

/-- **(a)**: `p(x, a) = 1` exactly for `x ≤ a` -/
theorem p_one (x : Point L) (a : L) : A.p x a = 1 ↔ x.1 ≤ a := by
  constructor
  · intro h
    exact A.strong x.1 a ⟨_, A.st_pure x, A.st_one x⟩ fun β hβ hb => by rw [(A.st_iff x hβ).1 hb]; exact h
  · intro h
    refine le_antisymm (A.p_bounds x a).2 ?_
    rw [← A.st_one x]; exact A.mono h (pure_cone (A.st_pure x))

theorem p_perp (x : Point L) (a : L) : A.p x (O.perp a) = 1 - A.p x a := by
  unfold p; rw [A.perp_val, pure_e (A.st_pure x)]

/-- **(a)**: `p(x, a) = 0` exactly for `x ≤ a^⊥` -/
theorem p_zero (x : Point L) (a : L) : A.p x a = 0 ↔ x.1 ≤ O.perp a := by
  rw [← A.p_one, A.p_perp]; constructor <;> intro h <;> linarith

/-! ### Additivity -/

/-- **Additivity** (a lemma on the postulate): `a ∨ b = a + b` for orthogonal propositions -/
theorem eff_sup {a b : L} (h : a ≤ O.perp b) : A.eff (a ⊔ b) = A.eff a + A.eff b := by
  set c := a ⊔ b with hc
  by_cases c1 : O.perp c = ⊥
  · -- then `b = a^⊥`
    have ct : c = ⊤ := by rw [← O.invol c, c1, ← perp_top, O.invol]
    have : b = O.perp a := by
      have k := A.modular a b (by have := O.anti h; rwa [O.invol] at this)
      rw [← hc, ct, top_inf_eq] at k; exact k.symm
    rw [ct, A.eff_top, this, A.perp]; abel
  -- the face of the effects that are `0` on `a` and `b` and `1` on `c^⊥`
  let U : Set W := {α | α ∈ M.pure ∧ (A.eff a α = 1 ∨ A.eff b α = 1)}
  let V : Set W := {α | α ∈ M.pure ∧ A.eff (O.perp c) α = 1}
  have Us : U ⊆ M.states := fun α hα => pure_state hα.1
  have Vs : V ⊆ M.states := fun α hα => pure_state hα.1
  have ext : (cut E U V).extremePoints ℝ ⊆ {A.eff (O.perp c)} := by
    intro f hf
    obtain ⟨β, hβ, h1⟩ := A.exists_one c1
    obtain ⟨d, rfl⟩ := A.exists_prop (cut_extreme A.sub Us Vs hf) ⟨β, hβ, hf.1.2.2 β ⟨hβ, h1⟩⟩
    have below : ∀ x : Point L, (A.eff a (A.st x) = 1 ∨ A.eff b (A.st x) = 1) → x.1 ≤ O.perp d := fun x hx =>
      (A.p_zero x d).1 (hf.1.2.1 _ ⟨A.st_pure x, hx⟩)
    have k1 : a ≤ O.perp d := A.atomistic _ _ fun x hx => below x (Or.inl ((A.p_one x a).2 hx))
    have k2 : b ≤ O.perp d := A.atomistic _ _ fun x hx => below x (Or.inr ((A.p_one x b).2 hx))
    have k3 : d ≤ O.perp c := by have := O.anti (sup_le k1 k2); rwa [O.invol] at this
    have k4 : O.perp c ≤ d := A.strong _ _ (A.exists_one c1) fun α hα h1 => hf.1.2.2 α ⟨hα, h1⟩
    rw [le_antisymm k3 k4]; exact Set.mem_singleton _
  have clS : WClosed ({A.eff (O.perp c)} : Set (W →L[ℝ] ℝ)) := by
    have := wclosed_eq (W := W) Set.univ (fun w => A.eff (O.perp c) w)
    have e : ({A.eff (O.perp c)} : Set (W →L[ℝ] ℝ)) = {f | ∀ w ∈ Set.univ, f w = A.eff (O.perp c) w} := by
      ext f
      constructor
      · rintro rfl w _; rfl
      · intro k; exact ContinuousLinearMap.ext fun w => k w (Set.mem_univ w)
    rw [e]; exact this
  have all := subset_of_extreme ((cut_sub U V).trans A.sub) (cut_closed A.wclosed U V) (cut_convex A.convex U V) clS (convex_singleton _) ext
  -- `e - a - b` lies in the face
  have mem : M.e - A.eff a - A.eff b ∈ cut E U V := by
    have ab : ∀ w ∈ M.cone, A.eff a w ≤ M.e w - A.eff b w := fun w hw => by rw [← A.perp_val]; exact A.mono h hw
    refine ⟨A.rest a b h fun w hw => ?_, fun α hα => ?_, fun α hα => ?_⟩
    · have h1 := (A.eff_effect a w hw).1; have h2 := (A.eff_effect b w hw).1; have h3 := ab w hw
      show 0 ≤ M.e w - A.eff a w - A.eff b w ∧ M.e w - A.eff a w - A.eff b w ≤ M.e w
      constructor <;> linarith
    · have hc := pure_cone hα.1
      have h1 := (A.eff_effect a α hc).1; have h2 := (A.eff_effect b α hc).1; have h3 := ab α hc
      have e := pure_e hα.1
      show M.e α - A.eff a α - A.eff b α = 0
      rcases hα.2 with k | k <;> linarith
    · have hc := pure_cone hα.1
      have e := pure_e hα.1
      have v := hα.2
      rw [A.perp_val, e] at v
      have h1 := (A.eff_effect a α hc).1; have h2 := (A.eff_effect b α hc).1
      have h3 := A.mono (show a ≤ c from le_sup_left) hc; have h4 := A.mono (show b ≤ c from le_sup_right) hc
      show M.e α - A.eff a α - A.eff b α = 1
      linarith
  have e : M.e - A.eff a - A.eff b = A.eff (O.perp c) := all mem
  rw [A.perp] at e
  have : A.eff c = M.e - (M.e - A.eff a - A.eff b) := by rw [e]; abel
  rw [this]; abel

theorem p_sup (x : Point L) {a b : L} (h : a ≤ O.perp b) : A.p x (a ⊔ b) = A.p x a + A.p x b := by
  unfold p; rw [A.eff_sup h]; rfl

/-! ### Projections -/

theorem filter (a : L) : M.IsFilter A.fil (A.Φ a) := by
  have : A.Φ a ∈ Set.range A.Φ := ⟨a, rfl⟩
  rw [A.Φ_range] at this; exact this

theorem fil_eq {y : Point L} : ∀ β ∈ M.pure, M.e (A.fil (A.st y) β) = A.eff y.1 β := by
  -- the filter of the support of `α_y` is `Φ(y)`
  obtain ⟨f, h⟩ := A.S1 _ (A.st_pure y)
  obtain ⟨b, hb⟩ : ∃ b, A.Φ b = A.fil (A.st y) := by
    have : A.fil (A.st y) ∈ Set.range A.Φ := by rw [A.Φ_range]; exact f
    exact this
  have key : ∀ β ∈ M.pure, A.eff b β = 1 ↔ β = A.st y := fun β hβ => by rw [A.Φ_eff b β hβ, hb]; exact h β hβ
  have e : b = y.1 := le_antisymm
    (A.strong _ _ ⟨_, A.st_pure y, (key _ (A.st_pure y)).2 rfl⟩ fun γ hγ hg => (A.st_iff y hγ).2 ((key γ hγ).1 hg))
    (A.strong _ _ ⟨_, A.st_pure y, A.st_one y⟩ fun γ hγ hg => (key γ hγ).2 ((A.st_iff y hγ).1 hg))
  intro β hβ
  rw [← hb, ← A.Φ_eff b β hβ, e]

/-- **(b)**: for `x ≤ a^⊥` the filter `Φ(a)` takes `α_x` to `0`. -/
theorem Φ_zero {x : Point L} {a : L} (h : x.1 ≤ O.perp a) : A.Φ a (A.st x) = 0 := by
  refine eq_zero ((A.filter a).pos _ (pure_cone (A.st_pure x))) ?_
  rw [← A.Φ_eff a _ (A.st_pure x)]; exact (A.p_zero x a).2 h

/-- **(b)**: for an atom `x` that is not orthogonal to `a`, `x_a` is an atom `y`, `p(x, y) = p(x, a)` and
    `Φ(a) α_x = p(x, a) α_y`. -/
theorem proj {x : Point L} {a : L} (h : ¬ x.1 ≤ O.perp a) :
    ∃ y : Point L, y.1 = O.foot x.1 a ∧ A.p x y.1 = A.p x a ∧ A.Φ a (A.st x) = A.p x a • A.st y := by
  have F := A.filter a
  have pa : A.p x a = M.e (A.Φ a (A.st x)) := A.Φ_eff a _ (A.st_pure x)
  have p0 : A.p x a ≠ 0 := fun k => h ((A.p_zero x a).1 k)
  obtain ⟨r, r0, β, hβ, e⟩ := F.P1 _ (A.st_pure x)
  obtain ⟨y, rfl⟩ := A.exists_st hβ
  have r1 : r = A.p x a := by rw [pa, e, map_smul, pure_e hβ, smul_eq_mul, mul_one]
  rw [r1] at e
  have n0 : A.Φ a (A.st x) ≠ 0 := fun k => p0 (by rw [pa, k, map_zero])
  -- `y ≤ a` by (F2)
  have ya : y.1 ≤ a := by
    rw [← A.p_one]
    have f2 := F.F2 _ (A.st_pure x)
    rw [← pa, e, map_smul, map_smul, smul_eq_mul, ← A.Φ_eff a _ hβ] at f2
    exact mul_left_cancel₀ p0 (by rw [mul_one]; exact f2)
  -- `p(x, a) = p(x, y)` by (I1)
  have py : A.p x y.1 = A.p x a := by
    have i1 := F.I1 _ (A.st_pure x) n0
    rw [← pa, e, inv_smul_smul₀ p0, A.fil_eq _ (A.st_pure x)] at i1
    exact i1.symm
  refine ⟨y, ?_, py, e⟩
  -- `x ≤ (a ∧ y^⊥)^⊥ = a^⊥ ∨ y`
  have o : y.1 ≤ O.perp (a ⊓ O.perp y.1) := by have := O.anti (inf_le_right : a ⊓ O.perp y.1 ≤ O.perp y.1); rwa [O.invol] at this
  have s := A.p_sup x o
  rw [A.modular.split ya, py] at s
  have x1 : x.1 ≤ O.perp (a ⊓ O.perp y.1) := (A.p_zero x _).1 (left_eq_add.1 s)
  have e1 : O.perp (a ⊓ O.perp y.1) = O.perp a ⊔ y.1 := by rw [O.perp_inf, O.invol]
  rw [e1] at x1
  have le : O.foot x.1 a ≤ y.1 := by
    have : O.foot x.1 a ≤ (O.perp a ⊔ y.1) ⊓ a := inf_le_inf_right _ (sup_le x1 le_sup_left)
    rwa [A.modular.cancel ya] at this
  have ne : O.foot x.1 a ≠ ⊥ := by
    intro k
    -- then `x ∨ a^⊥ = a^⊥`
    have := A.modular.split (a := O.perp a) (b := x.1 ⊔ O.perp a) le_sup_right
    rw [O.invol] at this
    unfold Ortho.foot at k
    rw [k, sup_bot_eq] at this
    exact h (by rw [this]; exact le_sup_left)
  exact ((y.2.le_iff.1 le).resolve_left ne).symm

include A in
/-- the lattice is one on which the projection of a point is a point -/
theorem feet : O.Feet where
  mod := A.modular
  atom x a h := by obtain ⟨y, hy, -⟩ := A.proj h; rw [← hy]; exact y.2

include A in
/-- **(b)**: the covering property -/
theorem covering {x : Point L} {a : L} (h : ¬ x.1 ≤ a) : a ⋖ a ⊔ x.1 := by
  refine ⟨lt_of_le_of_ne le_sup_left fun k => h (by rw [k]; exact le_sup_right), fun z az zx => ?_⟩
  -- `z ∧ a^⊥` lies below the atom `x_{a^⊥}`
  have at' : IsAtom (O.foot x.1 (O.perp a)) := A.feet.atom x (O.perp a) (by rw [O.invol]; exact h)
  have e : O.foot x.1 (O.perp a) = (a ⊔ x.1) ⊓ O.perp a := by unfold Ortho.foot; rw [O.invol, sup_comm]
  have le : z ⊓ O.perp a ≤ O.foot x.1 (O.perp a) := by rw [e]; exact inf_le_inf_right _ zx.le
  have sz := A.modular.split az.le
  have sx := A.modular.split (a := a) (b := a ⊔ x.1) le_sup_left
  rcases at'.le_iff.1 le with k | k
  · rw [k, sup_bot_eq] at sz; exact az.ne sz
  · rw [k, e, sx] at sz; exact zx.ne sz.symm

/-! ### The composition of filters -/

/-- the chain law for one pair `b ≤ a` -/
def ChainAt (a b : L) : Prop := ∀ x : Point L, ¬ x.1 ≤ O.perp a → ∀ y : Point L, y.1 = O.foot x.1 a → A.p x b = A.p x a * A.p y b

/-- continuous linear functionals that agree at the pure states are equal, if these span a dense subspace -/
theorem ext_pure (d : Dense (Submodule.span ℝ M.pure : Set W)) {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [T2Space E] [Module ℝ E]
    {f g : W →L[ℝ] E} (h : ∀ x : Point L, f (A.st x) = g (A.st x)) : f = g :=
  ContinuousLinearMap.ext_on d fun α hα => by obtain ⟨x, rfl⟩ := A.exists_st hα; exact h x

include A in
/-- the projections of `x` and of `x_a` on `b ≤ a` agree -/
theorem foot_foot {x y : Point L} {a b : L} (hb : b ≤ a) (hy : y.1 = O.foot x.1 a) : O.foot x.1 b = O.foot y.1 b ∧ (x.1 ≤ O.perp b ↔ y.1 ≤ O.perp b) := by
  have s := A.modular.split (a := O.perp a) (b := x.1 ⊔ O.perp a) le_sup_right
  rw [O.invol] at s
  have s1 : y.1 ⊔ O.perp a = x.1 ⊔ O.perp a := by rw [hy, sup_comm]; exact s
  have ab := O.anti hb
  have s2 : x.1 ⊔ O.perp b = y.1 ⊔ O.perp b := by
    have e : ∀ z : L, z ⊔ O.perp b = z ⊔ O.perp a ⊔ O.perp b := fun z => by rw [sup_assoc, sup_eq_right.2 ab]
    rw [e x.1, e y.1, s1]
  refine ⟨by unfold Ortho.foot; rw [s2], ?_⟩
  rw [← sup_eq_right, ← sup_eq_right (a := y.1), s2]

/-- **(c)**: for `b ≤ a` the chain law says that `b ∘ Φ(a) = b`. -/
theorem chain_iff_eff (d : Dense (Submodule.span ℝ M.pure : Set W)) {a b : L} (hb : b ≤ a) :
    A.ChainAt a b ↔ ∀ w, A.eff b (A.Φ a w) = A.eff b w := by
  constructor
  · intro h
    have e : (A.eff b).comp (A.filter a).toIsOperation.cont = A.eff b := A.ext_pure d fun x => by
      show A.eff b (A.Φ a (A.st x)) = A.eff b (A.st x)
      by_cases k : x.1 ≤ O.perp a
      · rw [A.Φ_zero k, map_zero]
        exact ((A.p_zero x b).2 (k.trans (O.anti hb))).symm
      · obtain ⟨y, hy, -, e⟩ := A.proj k
        rw [e, map_smul, smul_eq_mul]
        exact (h x k y hy).symm
    intro w
    exact congrArg (fun f : W →L[ℝ] ℝ => f w) e
  · intro h x k y hy
    obtain ⟨y', hy', -, e⟩ := A.proj k
    have : y' = y := Subtype.ext (by rw [hy, hy'])
    subst this
    have := h (A.st x)
    rw [e, map_smul, smul_eq_mul] at this
    exact this.symm

/-- **(c)**: and then the filters compose, `Φ(b) Φ(a) = Φ(b)`. -/
theorem chain_comp (d : Dense (Submodule.span ℝ M.pure : Set W)) {a b : L} (hb : b ≤ a) (h : A.ChainAt a b) : A.Φ b ∘ₗ A.Φ a = A.Φ b := by
  have e : (A.filter b).toIsOperation.cont.comp (A.filter a).toIsOperation.cont = (A.filter b).toIsOperation.cont := A.ext_pure d fun x => by
    show A.Φ b (A.Φ a (A.st x)) = A.Φ b (A.st x)
    by_cases k : x.1 ≤ O.perp a
    · rw [A.Φ_zero k, map_zero, A.Φ_zero (k.trans (O.anti hb))]
    · obtain ⟨y, hy, -, e⟩ := A.proj k
      obtain ⟨f1, f2⟩ := A.foot_foot hb hy
      rw [e, map_smul]
      by_cases kb : x.1 ≤ O.perp b
      · rw [A.Φ_zero kb, A.Φ_zero (f2.1 kb), smul_zero]
      · obtain ⟨z, hz, -, ez⟩ := A.proj kb
        obtain ⟨z', hz', -, ez'⟩ := A.proj (fun m => kb (f2.2 m))
        have : z' = z := Subtype.ext (by rw [hz, hz', f1])
        subst this
        rw [ez, ez', smul_smul, h x k y hy]
  ext w
  exact congrArg (fun f : W →L[ℝ] W => f w) e

/-- **(c)**: for `b ≤ a` the chain law says that `Φ(b) Φ(a)` is a filter. -/
theorem chain_iff_filter (d : Dense (Submodule.span ℝ M.pure : Set W)) {a b : L} (hb : b ≤ a) :
    A.ChainAt a b ↔ M.IsFilter A.fil (A.Φ b ∘ₗ A.Φ a) := by
  constructor
  · intro h; rw [A.chain_comp d hb h]; exact A.filter b
  · intro h
    obtain ⟨c, hc⟩ : ∃ c, A.Φ c = A.Φ b ∘ₗ A.Φ a := by
      have : A.Φ b ∘ₗ A.Φ a ∈ Set.range A.Φ := by rw [A.Φ_range]; exact h
      exact this
    -- the value of `c` at a pure state
    have val : ∀ x : Point L, A.p x c = A.eff b (A.Φ a (A.st x)) := by
      intro x
      have h1 : A.p x c = M.e (A.Φ b (A.Φ a (A.st x))) := by
        show A.eff c (A.st x) = _
        rw [A.Φ_eff c _ (A.st_pure x), hc]; rfl
      rw [h1]
      by_cases k : x.1 ≤ O.perp a
      · rw [A.Φ_zero k, map_zero, map_zero, map_zero]
      · obtain ⟨y, hy, -, e⟩ := A.proj k
        rw [e, map_smul, map_smul, map_smul, A.Φ_eff b _ (A.st_pure y)]
    have one : ∀ x : Point L, A.p x c = 1 ↔ x.1 ≤ b := by
      intro x
      rw [val]
      by_cases k : x.1 ≤ O.perp a
      · rw [A.Φ_zero k, map_zero]
        refine iff_of_false zero_ne_one fun m => x.2.1 (le_bot_iff.1 ((le_inf (m.trans hb) k).trans (O.disj a).le))
      · obtain ⟨y, hy, -, e⟩ := A.proj k
        rw [e, map_smul, smul_eq_mul]
        show A.p x a * A.p y b = 1 ↔ _
        have b1 := A.p_bounds x a; have b2 := A.p_bounds y b
        constructor
        · intro m
          have m1 : A.p x a = 1 := by nlinarith
          have m2 : A.p y b = 1 := by rw [m1, one_mul] at m; exact m
          have xa := (A.p_one x a).1 m1
          have : y = x := Subtype.ext (by rw [hy, A.modular.foot_of_le xa])
          rw [← this]; exact (A.p_one y b).1 m2
        · intro m
          have : y = x := Subtype.ext (by rw [hy, A.modular.foot_of_le (m.trans hb)])
          rw [this, (A.p_one x a).2 (m.trans hb), (A.p_one x b).2 m, one_mul]
    have cb : c = b := by
      refine le_antisymm (A.atomistic _ _ fun x hx => (one x).1 ((A.p_one x c).2 hx)) (A.atomistic _ _ fun x hx => (A.p_one x c).1 ((one x).2 hx))
    intro x k y hy
    obtain ⟨y', hy', -, e⟩ := A.proj k
    have : y' = y := Subtype.ext (by rw [hy, hy'])
    subst this
    have v := val x
    rw [cb, e, map_smul, smul_eq_mul] at v
    exact v

end PostulateRest

end ChainLaw
