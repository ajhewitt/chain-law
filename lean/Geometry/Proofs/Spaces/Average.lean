import Mathlib.Analysis.Convex.Extreme
import Geometry.Proofs.Spaces.Independent
import Geometry.Proofs.Spaces.Several

/-!
# An average of two transition probabilities

`Geometry.average`: on `ℚ(√2)³` the map `p = (p₊ + p₋)/2` has everything but the chain law, the states
that it gives are the pure states of their countable mixtures, and no linear filter belongs to them.
-/

set_option autoImplicit false

open scoped RightActions

namespace ChainLaw

/-! ### States of a map with (T1) -/

section mixtures

variable {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L} {p : Point L → L → ℝ}

/-- **The countable mixtures** `∑ λᵢ p(xᵢ, ·)` -/
def Mixtures (p : Point L → L → ℝ) : Set (L → ℝ) :=
  {s | ∃ (w : ℕ → ℝ) (x : ℕ → Point L), (∀ i, 0 ≤ w i) ∧ HasSum w 1 ∧ ∀ P, HasSum (fun i => w i * p (x i) P) (s P)}

namespace Ortho.IsT1

variable (T : O.IsT1 p)
include T

/-- a mixture is one exactly where all its parts are -/
theorem mix_one {w : ℕ → ℝ} {x : ℕ → Point L} (w0 : ∀ i, 0 ≤ w i) (w1 : HasSum w 1) {s : L → ℝ}
    (h : ∀ P, HasSum (fun i => w i * p (x i) P) (s P)) (P : L) : s P = 1 ↔ ∀ i, 0 < w i → (x i).1 ≤ P := by
  constructor
  · intro e i hi
    rw [← T.one_iff]
    by_contra k
    have lt : p (x i) P < 1 := lt_of_le_of_ne (T.bounds _ _).2 k
    have h1 := w1.sub (h P)
    rw [e, sub_self] at h1
    have n : ∀ j, 0 ≤ w j - w j * p (x j) P := fun j => by
      have := (T.bounds (x j) P).2; nlinarith [w0 j]
    have := (hasSum_zero_iff_of_nonneg n).1 h1
    have := congrFun this i
    simp only [Pi.zero_apply] at this
    nlinarith
  · intro k
    refine (h P).unique ?_
    have : (fun i => w i * p (x i) P) = w := by
      funext i
      rcases (w0 i).lt_or_eq with hi | hi
      · rw [(T.one_iff _ _).2 (k i hi), mul_one]
      · rw [← hi, zero_mul]
    rw [this]; exact w1

omit T in
theorem pure_mem (x : Point L) : p x ∈ Mixtures p := by
  refine ⟨fun i => if i = 0 then 1 else 0, fun _ => x, fun i => by dsimp only; split_ifs <;> norm_num, hasSum_ite_eq 0 1, fun P => ?_⟩
  have : (fun i : ℕ => (if i = 0 then (1 : ℝ) else 0) * p x P) = fun i => if i = 0 then p x P else 0 := by
    funext i; split_ifs <;> ring
  rw [this]; exact hasSum_ite_eq 0 _

/-- **`p(x, ·)` is the only mixture that is one at the atom `x`.** -/
theorem pure_of_one {s : L → ℝ} (hs : s ∈ Mixtures p) {x : Point L} (h1 : s x.1 = 1) : s = p x := by
  obtain ⟨w, y, w0, w1, h⟩ := hs
  have k := (T.mix_one w0 w1 h x.1).1 h1
  funext P
  refine (h P).unique ?_
  have : (fun i => w i * p (y i) P) = fun i => w i * p x P := by
    funext i
    rcases (w0 i).lt_or_eq with hi | hi
    · rw [show y i = x from Subtype.ext ((x.2.le_iff.1 (k i hi)).resolve_left (y i).2.1)]
    · rw [← hi, zero_mul, zero_mul]
  rw [this]
  have := w1.mul_right (p x P)
  rwa [one_mul] at this

/-- a mixture is at most one -/
theorem mix_le {s : L → ℝ} (hs : s ∈ Mixtures p) (P : L) : s P ≤ 1 := by
  obtain ⟨w, y, w0, w1, h⟩ := hs
  exact hasSum_le (fun i => by have := (T.bounds (y i) P).2; nlinarith [w0 i]) (h P) w1

/-- **The pure states are the states `p(x, ·)`.** -/
theorem extreme : (Mixtures p).extremePoints ℝ = Set.range p := by
  ext s
  constructor
  · rintro ⟨hs, ext⟩
    obtain ⟨w, y, w0, w1, h⟩ := hs
    -- a part with a positive weight
    obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
      by_contra k
      push Not at k
      have : w = 0 := funext fun i => le_antisymm (k i) (w0 i)
      rw [this] at w1
      exact zero_ne_one (hasSum_zero.unique w1)
    refine ⟨y i, ?_⟩
    have le1 : w i ≤ 1 := le_hasSum w1 i fun j _ => w0 j
    rcases le1.lt_or_eq with lt | eq
    · -- the rest of the mixture
      let w' : ℕ → ℝ := fun j => if j = i then 0 else w j / (1 - w i)
      have d : 0 < 1 - w i := by linarith
      have r1 : HasSum w' 1 := by
        have h1 : HasSum (fun j => w j - if j = i then w i else 0) (1 - w i) := w1.sub (hasSum_ite_eq i (w i))
        have h2 := h1.div_const (1 - w i)
        rw [div_self d.ne'] at h2
        have e : w' = fun j => (w j - if j = i then w i else 0) / (1 - w i) := by
          funext j; show (if j = i then 0 else _) = _
          split_ifs with k
          · rw [k, sub_self, zero_div]
          · rw [sub_zero]
        rw [e]; exact h2
      have r2 : ∀ P, HasSum (fun j => w' j * p (y j) P) ((s P - w i * p (y i) P) / (1 - w i)) := by
        intro P
        have h1 := ((h P).sub (hasSum_ite_eq i (w i * p (y i) P))).div_const (1 - w i)
        have e : (fun j => w' j * p (y j) P) = fun j => (w j * p (y j) P - if j = i then w i * p (y i) P else 0) / (1 - w i) := by
          funext j
          show (if j = i then 0 else _) * _ = _
          split_ifs with k
          · rw [k, sub_self, zero_div, zero_mul]
          · rw [sub_zero]; ring
        rw [e]; exact h1
      have mem : (fun P => (s P - w i * p (y i) P) / (1 - w i)) ∈ Mixtures p :=
        ⟨w', y, fun j => by show 0 ≤ if j = i then 0 else _; split_ifs; exacts [le_rfl, div_nonneg (w0 j) d.le], r1, r2⟩
      refine ext (pure_mem (y i)) mem ⟨w i, 1 - w i, hi, d, by ring, ?_⟩
      funext P
      show w i * p (y i) P + (1 - w i) * ((s P - w i * p (y i) P) / (1 - w i)) = s P
      rw [mul_div_cancel₀ _ d.ne']; ring
    · -- a single part
      have z : ∀ j, j ≠ i → w j = 0 := by
        intro j hj
        have h1 : HasSum (fun k => w k - if k = i then w i else 0) (1 - w i) := w1.sub (hasSum_ite_eq i (w i))
        rw [eq, sub_self] at h1
        have n : ∀ k, 0 ≤ w k - if k = i then 1 else 0 := fun k => by
          split_ifs with e
          · rw [e, eq]; norm_num
          · rw [sub_zero]; exact w0 k
        have := congrFun ((hasSum_zero_iff_of_nonneg n).1 h1) j
        simpa [hj] using this
      funext P
      refine HasSum.unique ?_ (h P)
      have : (fun j => w j * p (y j) P) = fun j => if j = i then p (y i) P else 0 := by
        funext j; split_ifs with k
        · rw [k, eq, one_mul]
        · rw [z j k, zero_mul]
      rw [this]; exact hasSum_ite_eq i _
  · rintro ⟨x, rfl⟩
    refine ⟨pure_mem x, fun s hs t ht => ?_⟩
    rintro ⟨a, b, a0, b0, ab, e⟩
    have ex := congrFun e x.1
    have ex : a * s x.1 + b * t x.1 = p x x.1 := ex
    rw [(T.one_iff x x.1).2 le_rfl] at ex
    refine T.pure_of_one hs ?_
    have h1 := T.mix_le hs x.1; have h2 := T.mix_le ht x.1
    nlinarith

/-- **The pure states correspond to the atoms.** -/
theorem pure_inj : Function.Injective p := fun x y h => by
  have : x.1 ≤ y.1 := (T.one_iff x y.1).1 (by rw [h]; exact (T.one_iff y y.1).2 le_rfl)
  exact Subtype.ext ((y.2.le_iff.1 this).resolve_left x.2.1)

/-- **The mixtures determine the order**, where every element is a join of atoms. -/
theorem order_of (at' : ∀ P Q : L, (∀ x : Point L, x.1 ≤ P → x.1 ≤ Q) → P ≤ Q) (P Q : L) :
    P ≤ Q ↔ ∀ s ∈ Mixtures p, s P = 1 → s Q = 1 := by
  constructor
  · rintro h s ⟨w, y, w0, w1, e⟩ h1
    exact (T.mix_one w0 w1 e Q).2 fun i hi => ((T.mix_one w0 w1 e P).1 h1 i hi).trans h
  · intro h
    exact at' P Q fun x hx => (T.one_iff x Q).1 (h _ (pure_mem x) ((T.one_iff x P).2 hx))

/-- **Minimal disturbance**: `p(x, x_P) = p(x, P)`, from (T1) and additivity alone -/
theorem minimal (m : O.Modular) (add : ∀ x P Q, P ≤ O.perp Q → p x (P ⊔ Q) = p x P + p x Q) {x y : Point L} {P : L}
    (hy : y.1 = O.foot x.1 P) : p x y.1 = p x P := by
  -- `P = (P ∧ x^⊥) ∨ x_P`
  have yP : y.1 ≤ P := by rw [hy]; exact inf_le_right
  have z : x.1 ≤ O.perp (P ⊓ O.perp y.1) := by
    -- `x ≤ x ∨ P^⊥ = x_P ∨ P^⊥ = (P ∧ x_P^⊥)^⊥`
    have h := m.sup_foot x.1 P
    have e : O.perp (P ⊓ O.perp y.1) = y.1 ⊔ O.perp P := by
      have a1 : y.1 ⊔ O.perp P ≤ O.perp (P ⊓ O.perp y.1) := by
        refine sup_le ?_ (O.anti inf_le_left)
        have := O.anti (inf_le_right : P ⊓ O.perp y.1 ≤ O.perp y.1); rwa [O.invol] at this
      refine le_antisymm ?_ a1
      have a2 : O.perp (y.1 ⊔ O.perp P) ≤ P ⊓ O.perp y.1 := by
        refine le_inf ?_ (O.anti le_sup_left)
        have := O.anti (le_sup_right : O.perp P ≤ y.1 ⊔ O.perp P); rwa [O.invol] at this
      have := O.anti a2; rwa [O.invol] at this
    rw [e, hy, h]; exact le_sup_left
  have split := m.split yP
  have h1 := add x y.1 (P ⊓ O.perp y.1) (by
    have := O.anti (inf_le_right : P ⊓ O.perp y.1 ≤ O.perp y.1); rwa [O.invol] at this)
  rw [split, (T.zero_iff x _).2 z, add_zero] at h1
  exact h1.symm

end Ortho.IsT1

end mixtures

/-! ### The average on `ℚ(√2)³` -/

namespace Herm

/-- **`p = (p₊ + p₋)/2`** -/
noncomputable def pAvg (x : Point M3) (P : M3) : ℝ := (pPlus x P + pMinus x P) / 2

/-- the rational part of a number of `ℚ(√2)` -/
def _root_.ChainLaw.Q2.rat (z : Q2) : ℚ := z.re
/-- the coefficient of `√2` -/
def _root_.ChainLaw.Q2.irr (z : Q2) : ℚ := z.im

theorem _root_.ChainLaw.Q2.eq_mk (z : Q2) : z = Q2.mk z.rat z.irr := rfl

/-- `p(x, P)` is the rational part of `q(v)⁻¹ q(v_P)` -/
theorem pAvg_eq (x : Point M3) (P : M3) : pAvg x P = (R2.ratio x P).rat := by
  unfold pAvg pPlus pMinus
  rw [Q2.eq_mk (R2.ratio x P), Q2.sp_mk, Q2.sm_mk]
  show _ = ((R2.ratio x P).rat : ℝ)
  ring

/-- (T1) and (T2) -/
theorem pAvg_T1 : R2.ortho.IsT1 pAvg where
  bounds x P := by
    have h1 := pPlus_transition.nonneg x P; have h2 := pMinus_transition.nonneg x P
    have h3 := pPlus_transition.le_one x P; have h4 := pMinus_transition.le_one x P
    unfold pAvg; constructor <;> linarith
  one_iff x P := by
    have h3 := pPlus_transition.le_one x P; have h4 := pMinus_transition.le_one x P
    unfold pAvg
    constructor
    · intro h; exact (pPlus_transition.one_iff x P).1 (by linarith)
    · intro h; rw [(pPlus_transition.one_iff x P).2 h, (pMinus_transition.one_iff x P).2 h]; norm_num
  zero_iff x P := by
    have h1 := pPlus_transition.nonneg x P; have h2 := pMinus_transition.nonneg x P
    unfold pAvg
    constructor
    · intro h; exact (pPlus_transition.zero_iff x P).1 (by linarith)
    · intro h; rw [(pPlus_transition.zero_iff x P).2 h, (pMinus_transition.zero_iff x P).2 h]; norm_num

theorem pAvg_add (x : Point M3) (P : M3) : pAvg x P + pAvg x (R2.ortho.perp P) = 1 := by
  have h1 := pPlus_transition.add x P; have h2 := pMinus_transition.add x P
  unfold pAvg; linarith

/-- it is additive on orthogonal subspaces -/
theorem pAvg_sup (x : Point M3) (P Q : M3) (h : P ≤ R2.ortho.perp Q) : pAvg x (P ⊔ Q) = pAvg x P + pAvg x Q := by
  unfold pAvg pPlus pMinus; rw [ratio_sup x h, map_add, map_add]; ring

/-- and symmetric on atoms -/
theorem pAvg_symm (x y : Point M3) : pAvg x y.1 = pAvg y x.1 := by
  unfold pAvg pPlus pMinus; rw [ratio_symm]

/-- **The defect of the chain law is `2bb'`.** -/
theorem pAvg_defect {x : Point M3} {P Q : M3} (hQ : Q ≤ P) (hx : ¬ x.1 ≤ R2.ortho.perp P) {y : Point M3}
    (hy : y.1 = R2.ortho.foot x.1 P) : pAvg x Q - pAvg x P * pAvg y Q = 2 * (R2.ratio x P).irr * (R2.ratio y Q).irr := by
  rw [pAvg_eq, pAvg_eq, pAvg_eq, ratio_chain hQ hx hy]
  have h : R2.ratio x P * R2.ratio y Q = Q2.mk ((R2.ratio x P).rat * (R2.ratio y Q).rat + 2 * (R2.ratio x P).irr * (R2.ratio y Q).irr) _ :=
    Q2.mk_mul _ _ _ _
  have h' : (R2.ratio x P * R2.ratio y Q).rat = (R2.ratio x P).rat * (R2.ratio y Q).rat + 2 * (R2.ratio x P).irr * (R2.ratio y Q).irr :=
    congrArg Q2.rat h
  rw [h']; push_cast; ring

end Herm

end ChainLaw
