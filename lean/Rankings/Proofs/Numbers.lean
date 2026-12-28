import Mathlib.Analysis.Subadditive
import Rankings.Proofs.Rule

/-!
# Numbers from an order

`Rankings.numbers_of_returns`.  The returns at `a` are compared with the powers of one
detour.  The number of times that it fits, divided by the exponent, tends to a limit, and the limit is
additive and gives back the order.  Alimov's and Hölder's theorems are not needed.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw.Excl.Ranking

open Filter Topology

variable {X : Type*} {E : Excl X} {a : X} {R : E.Ranking a}

theorem _root_.ChainLaw.Excl.Seq.pow_add (L : E.Seq a a) (m n : ℕ) : L.pow (m + n) = (L.pow m).app (L.pow n) := by
  induction m with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    show L.app (L.pow (m + n)) = (L.app (L.pow m)).app (L.pow n)
    rw [ih, Seq.app_assoc]

theorem _root_.ChainLaw.Excl.Seq.pow_comm (L : E.Seq a a) (n : ℕ) : L.app (L.pow n) = (L.pow n).app L := by
  have h1 : L.pow 1 = L := Seq.app_nil L
  have := L.pow_add n 1
  rw [h1] at this
  exact this

theorem _root_.ChainLaw.Excl.Seq.pow_app (U V : E.Seq a a) (n : ℕ) :
    U.app ((V.app U).pow n) = ((U.app V).pow n).app U := by
  induction n with
  | zero => exact Seq.app_nil U
  | succ n ih =>
    show U.app ((V.app U).app ((V.app U).pow n)) = ((U.app V).app ((U.app V).pow n)).app U
    have := congrArg (fun S => (U.app V).app S) ih
    simp only [Seq.app_assoc] at this ⊢
    exact this

variable (t : R.Total) (h2 : R.R2) (h3 : R.R3) (h4 : R.R4) (h5 : R.R5)

theorem not_ge_iff {U V : E.From a} (t : R.Total) : ¬ R.ge U V → R.ge V U := fun h => (t U V).resolve_left h

include h2 in
theorem nil_ge {x : X} (U : E.Seq a x) : R.ge (Seq.nil a).fr U.fr := by
  by_cases h : U.length = 0
  · cases U with
    | nil => exact R.refl _
    | cons _ _ _ S => exact absurd h (Nat.succ_ne_zero _)
  · exact (h2.many (.nil a) U h).1

include h4 in
theorem ge_app {U V U' V' : E.Seq a a} (h : R.ge U.fr V.fr) (h' : R.ge U'.fr V'.fr) :
    R.ge (U.app U').fr (V.app V').fr :=
  R.trans ((h4.1 U V U').1 h) ((h4.2 V U'.fr V'.fr).1 h')

include h4 in
theorem ge_pow {U V : E.Seq a a} (h : R.ge U.fr V.fr) (n : ℕ) : R.ge (U.pow n).fr (V.pow n).fr := by
  induction n with
  | zero => exact R.refl _
  | succ n ih => exact ge_app h4 h ih

section fits

variable {L₀ : E.Seq a a} (d : L₀.length ≠ 0)

include h2 d in
/-- the powers of a detour decrease -/
theorem pow_gt {m n : ℕ} (h : m < n) : R.gt (L₀.pow m).fr (L₀.pow n).fr := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [add_assoc, Seq.pow_add]
  refine h2.many _ _ ?_
  show (L₀.app (L₀.pow k)).length ≠ 0
  rw [Seq.length_app]; omega

include t h2 h5 d in
/-- how often `L₀` fits into a return -/
theorem exists_fit (V : E.From a) : ∃ m : ℕ, R.ge (L₀.pow m).fr V ∧ ¬ R.ge (L₀.pow (m + 1)).fr V := by
  classical
  have ex : ∃ k, ¬ R.ge (L₀.pow k).fr V := by
    obtain ⟨n, hn⟩ := h5 L₀ d V
    have := pow_gt h2 d (Nat.lt_succ_self n)
    exact ⟨n + 1, fun k => this.2 (R.trans k hn)⟩
  have h0 : Nat.find ex ≠ 0 := fun k => by
    have := Nat.find_spec ex
    rw [k] at this
    exact this (nil_ge h2 V.2)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨m, ?_, by have := Nat.find_spec ex; rwa [hm] at this⟩
  have := Nat.find_min ex (m := m) (by omega)
  exact not_not.1 this

/-- the number of times that `L₀` fits -/
def fit (R : E.Ranking a) (L₀ : E.Seq a a) (V : E.From a) : ℕ :=
  by classical exact if h : ∃ m : ℕ, R.ge (L₀.pow m).fr V ∧ ¬ R.ge (L₀.pow (m + 1)).fr V then h.choose else 0

include t h2 h5 d in
theorem fit_spec (V : E.From a) : R.ge (L₀.pow (R.fit L₀ V)).fr V ∧ ¬ R.ge (L₀.pow (R.fit L₀ V + 1)).fr V := by
  have h := exists_fit t h2 h5 d V
  unfold fit; rw [dif_pos h]; exact h.choose_spec

include t h2 h5 d in
theorem le_fit {V : E.From a} {j : ℕ} (h : R.ge (L₀.pow j).fr V) : j ≤ R.fit L₀ V := by
  by_contra k
  push Not at k
  obtain ⟨-, h'⟩ := fit_spec t h2 h5 d V
  rcases (Nat.succ_le_of_lt k).eq_or_lt with e | lt
  · exact h' (by rw [Nat.succ_eq_add_one] at e; rw [e]; exact h)
  · exact h' (R.trans (pow_gt h2 d lt).1 h)

include t h2 h5 d in
theorem fit_le {V : E.From a} {j : ℕ} (h : R.ge V (L₀.pow j).fr) : R.fit L₀ V ≤ j := by
  by_contra k
  push Not at k
  exact (pow_gt h2 d k).2 (R.trans (fit_spec t h2 h5 d V).1 h)

include t h2 h5 d in
theorem fit_mono {U V : E.From a} (h : R.ge U V) : R.fit L₀ U ≤ R.fit L₀ V :=
  le_fit t h2 h5 d (R.trans (fit_spec t h2 h5 d U).1 h)

include t h2 h4 h5 d in
/-- returns one after the other -/
theorem fit_app (U V : E.Seq a a) : R.fit L₀ U.fr + R.fit L₀ V.fr ≤ R.fit L₀ (U.app V).fr ∧
    R.fit L₀ (U.app V).fr ≤ R.fit L₀ U.fr + R.fit L₀ V.fr + 2 := by
  obtain ⟨u1, u2⟩ := fit_spec t h2 h5 d U.fr
  obtain ⟨v1, v2⟩ := fit_spec t h2 h5 d V.fr
  constructor
  · apply le_fit t h2 h5 d
    rw [Seq.pow_add]; exact ge_app h4 u1 v1
  · apply fit_le t h2 h5 d
    have := ge_app h4 (not_ge_iff t u2) (not_ge_iff t v2)
    rw [← Seq.pow_add] at this
    have e : R.fit L₀ U.fr + 1 + (R.fit L₀ V.fr + 1) = R.fit L₀ U.fr + R.fit L₀ V.fr + 2 := by ring
    rwa [e] at this

include h4 in
/-- powers of a product, and products of powers -/
theorem pow_between {U V : E.Seq a a} (h : R.ge (U.app V).fr (V.app U).fr) (n : ℕ) :
    R.ge ((U.pow n).app (V.pow n)).fr ((U.app V).pow n).fr ∧
      R.ge ((V.app U).pow n).fr ((V.pow n).app (U.pow n)).fr := by
  induction n with
  | zero => exact ⟨R.refl _, R.refl _⟩
  | succ n ih =>
    have p := ge_pow h4 h n
    constructor
    · -- `U Uⁿ Vⁿ V`
      have e1 : (U.pow (n + 1)).app (V.pow (n + 1)) = U.app (((U.pow n).app (V.pow n)).app V) := by
        show (U.app (U.pow n)).app (V.app (V.pow n)) = _
        rw [Seq.pow_comm V n]; simp only [Seq.app_assoc]
      have e2 : (U.app V).pow (n + 1) = U.app (((V.app U).pow n).app V) := by
        show (U.app V).app ((U.app V).pow n) = _
        rw [← Seq.pow_app V U n, Seq.app_assoc]
      rw [e1, e2]
      exact ge_app h4 (R.refl _) (ge_app h4 (R.trans ih.1 p) (R.refl _))
    · have e1 : (V.pow (n + 1)).app (U.pow (n + 1)) = V.app (((V.pow n).app (U.pow n)).app U) := by
        show (V.app (V.pow n)).app (U.app (U.pow n)) = _
        rw [Seq.pow_comm U n]; simp only [Seq.app_assoc]
      have e2 : (V.app U).pow (n + 1) = V.app (((U.app V).pow n).app U) := by
        show (V.app U).app ((V.app U).pow n) = _
        rw [← Seq.pow_app U V n, Seq.app_assoc]
      rw [e1, e2]
      exact ge_app h4 (R.refl _) (ge_app h4 (R.trans p ih.2) (R.refl _))

include t h2 h4 h5 d in
/-- **the powers of a product** -/
theorem fit_pow (U V : E.Seq a a) (n : ℕ) :
    R.fit L₀ (U.pow n).fr + R.fit L₀ (V.pow n).fr ≤ R.fit L₀ ((U.app V).pow n).fr ∧
      R.fit L₀ ((U.app V).pow n).fr ≤ R.fit L₀ (U.pow n).fr + R.fit L₀ (V.pow n).fr + 2 := by
  have f1 := fit_app t h2 h4 h5 d (U.pow n) (V.pow n)
  have f2 := fit_app t h2 h4 h5 d (V.pow n) (U.pow n)
  rcases t (U.app V).fr (V.app U).fr with h | h
  · obtain ⟨p1, p2⟩ := pow_between h4 h n
    have q1 := fit_mono t h2 h5 d p1
    have q2 := fit_mono t h2 h5 d (R.trans (ge_pow h4 h n) p2)
    omega
  · obtain ⟨p1, p2⟩ := pow_between h4 h n
    have q1 := fit_mono t h2 h5 d (R.trans p1 (ge_pow h4 h n))
    have q2 := fit_mono t h2 h5 d p2
    omega

include t h2 h4 h5 d in
/-- the limit exists -/
theorem exists_lim (U : E.Seq a a) :
    ∃ l : ℝ, 0 ≤ l ∧ Tendsto (fun n : ℕ => (R.fit L₀ (U.pow n).fr : ℝ) / n) atTop (𝓝 l) := by
  have sub : Subadditive fun n : ℕ => (R.fit L₀ (U.pow n).fr : ℝ) + 2 := by
    intro m n
    have := (fit_app t h2 h4 h5 d (U.pow m) (U.pow n)).2
    rw [← Seq.pow_add] at this
    have : (R.fit L₀ (U.pow (m + n)).fr : ℝ) ≤ R.fit L₀ (U.pow m).fr + R.fit L₀ (U.pow n).fr + 2 := by
      exact_mod_cast this
    linarith
  have bdd : BddBelow (Set.range fun n : ℕ => ((R.fit L₀ (U.pow n).fr : ℝ) + 2) / n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have h1 := sub.tendsto_lim bdd
  have h6 : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 2
  have h7 := h1.sub h6
  rw [sub_zero] at h7
  have h8 : (fun n : ℕ => ((R.fit L₀ (U.pow n).fr : ℝ) + 2) / n - 2 / n) =
      fun n : ℕ => (R.fit L₀ (U.pow n).fr : ℝ) / n := by
    funext n; rw [← sub_div, add_sub_cancel_right]
  rw [h8] at h7
  exact ⟨_, ge_of_tendsto' h7 fun n => by positivity, h7⟩

end fits

include t h2 h4 h5 in
/-- The returns have numbers that are added when one return follows another, and a more plausible return has no
    greater one.  Rule (R3) is not used. -/
theorem exists_monotone (d : ∃ L : E.Seq a a, L.length ≠ 0) : ∃ ν : E.Seq a a → ℝ,
    (∀ U V, ν (U.app V) = ν U + ν V) ∧ (∀ U V : E.Seq a a, R.ge U.fr V.fr → ν U ≤ ν V) ∧ (∀ U, 0 ≤ ν U) ∧
      ∀ U, U.length ≠ 0 → 0 < ν U := by
  obtain ⟨L₀, d⟩ := d
  choose ν ν0 hν using exists_lim t h2 h4 h5 d
  have add : ∀ U V, ν (U.app V) = ν U + ν V := by
    intro U V
    have h6 : Tendsto (fun n : ℕ => (2 : ℝ) / n) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat 2
    have s := (hν U).add (hν V)
    have s' := s.add h6
    rw [add_zero] at s'
    refine tendsto_nhds_unique (hν (U.app V)) (tendsto_of_tendsto_of_tendsto_of_le_of_le s s' ?_ ?_)
    · intro n
      have := (fit_pow t h2 h4 h5 d U V n).1
      show (R.fit L₀ (U.pow n).fr : ℝ) / n + (R.fit L₀ (V.pow n).fr : ℝ) / n ≤
        (R.fit L₀ ((U.app V).pow n).fr : ℝ) / n
      rw [← add_div]
      gcongr
      exact_mod_cast this
    · intro n
      have := (fit_pow t h2 h4 h5 d U V n).2
      show (R.fit L₀ ((U.app V).pow n).fr : ℝ) / n ≤
        (R.fit L₀ (U.pow n).fr : ℝ) / n + (R.fit L₀ (V.pow n).fr : ℝ) / n + 2 / n
      rw [← add_div, ← add_div]
      gcongr
      exact_mod_cast this
  have mono : ∀ {U V : E.Seq a a}, R.ge U.fr V.fr → ν U ≤ ν V := by
    intro U V h
    refine le_of_tendsto_of_tendsto' (hν U) (hν V) fun n => ?_
    have := fit_mono t h2 h5 d (ge_pow h4 h n)
    gcongr
  have nil0 : ν (.nil a) = 0 := by
    have := add (.nil a) (.nil a)
    rw [Seq.nil_app] at this; linarith
  have pow : ∀ (L : E.Seq a a) (n : ℕ), ν (L.pow n) = n * ν L := by
    intro L n
    induction n with
    | zero => show ν (.nil a) = _; rw [nil0]; simp
    | succ n ih => show ν (L.app (L.pow n)) = _; rw [add, ih]; push_cast; ring
  have unit : 1 ≤ ν L₀ := by
    refine ge_of_tendsto (hν L₀) (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [le_div_iff₀ n0, one_mul]
    exact_mod_cast le_fit t h2 h5 d (R.refl _)
  have pos : ∀ U : E.Seq a a, U.length ≠ 0 → 0 < ν U := by
    intro L hL
    obtain ⟨n, hn⟩ := h5 L hL L₀.fr
    have := unit.trans (mono hn)
    rw [pow] at this
    by_contra k
    push Not at k
    have : (n : ℝ) * ν L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) k
    linarith
  exact ⟨ν, add, fun _ _ => mono, ν0, pos⟩

include t h2 h3 h4 h5 in
/-- **`Rankings.numbers_of_returns`**: the returns have numbers that are added when one return follows another,
    and the more plausible return has the smaller one. -/
theorem exists_numbers (d : ∃ L : E.Seq a a, L.length ≠ 0) : ∃ ν : E.Seq a a → ℝ,
    (∀ U V, ν (U.app V) = ν U + ν V) ∧ (∀ U V : E.Seq a a, R.ge U.fr V.fr ↔ ν U ≤ ν V) ∧ (∀ U, 0 ≤ ν U) ∧
      ∀ U, U.length ≠ 0 → 0 < ν U := by
  obtain ⟨ν, add, mono, ν0, pos⟩ := exists_monotone t h2 h4 h5 d
  refine ⟨ν, add, fun U V => ⟨mono U V, fun h => ?_⟩, ν0, pos⟩
  by_contra k
  obtain ⟨L, hL, h6⟩ := h3 V U.fr ⟨not_ge_iff t k, k⟩
  have := mono _ _ h6
  rw [add] at this
  have := pos L hL
  linarith

/-- **An advantage adds up**: often enough repeated, the more plausible of two returns makes up for any return. -/
def Adds (R : E.Ranking a) : Prop :=
  ∀ U V : E.Seq a a, R.gt U.fr V.fr → ∀ T : E.Seq a a, ∃ n, R.ge ((U.pow n).app T).fr (V.pow n).fr

include t h2 h4 in
/-- `exists_numbers`, with the rule that an advantage adds up in the place of (R3) and (R5) -/
theorem exists_numbers_of_adds (ad : R.Adds) (conn : ∀ x y, Nonempty (E.Seq x y)) (d : ∃ L : E.Seq a a, L.length ≠ 0) :
    ∃ ν : E.Seq a a → ℝ, (∀ U V, ν (U.app V) = ν U + ν V) ∧ (∀ U V : E.Seq a a, R.ge U.fr V.fr ↔ ν U ≤ ν V) ∧
      (∀ U, 0 ≤ ν U) := by
  have h5 : R.R5 := fun L hL V => by
    obtain ⟨y, V⟩ := V
    obtain ⟨G⟩ := conn y a
    obtain ⟨n, hn⟩ := ad (.nil a) L (h2.many (.nil a) L hL) (V.app G)
    have e : ∀ n, (Seq.nil a : E.Seq a a).pow n = .nil a := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => exact ih
    rw [e, Seq.nil_app] at hn
    refine ⟨n, R.trans (V := (V.app G).fr) ?_ hn⟩
    by_cases l : G.length = 0
    · cases G with
      | nil => rw [Seq.app_nil]; exact R.refl _
      | cons _ _ _ S => exact absurd l (Nat.succ_ne_zero _)
    · exact (h2.many V G l).1
  obtain ⟨ν, add, mono, ν0, pos⟩ := exists_monotone t h2 h4 h5 d
  have nil0 : ν (.nil a) = 0 := by
    have := add (.nil a) (.nil a)
    rw [Seq.nil_app] at this; linarith
  have pow : ∀ (L : E.Seq a a) (n : ℕ), ν (L.pow n) = n * ν L := by
    intro L n
    induction n with
    | zero => show ν (.nil a) = _; rw [nil0]; simp
    | succ n ih => show ν (L.app (L.pow n)) = _; rw [add, ih]; push_cast; ring
  refine ⟨ν, add, fun U V => ⟨mono U V, fun h => ?_⟩, ν0⟩
  by_contra k
  obtain ⟨L, hL⟩ := d
  obtain ⟨n, hn⟩ := ad V U ⟨not_ge_iff t k, k⟩ L
  have h6 := mono _ _ hn
  rw [add, pow, pow] at h6
  have := pos L hL
  have : (n : ℝ) * ν U ≤ n * ν V := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)
  linarith

end ChainLaw.Excl.Ranking
