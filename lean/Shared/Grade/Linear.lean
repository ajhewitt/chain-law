import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.IntervalCases
import Shared.Grade.Flat

/-!
# From midpoints to a real normed space

`Geometry.ptolemy`: a midpoint map as in `Flat` makes the space an abelian group with an invariant metric, and with
completeness a real normed space.
-/

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace ChainLaw

namespace Flat

variable {Z : Type*} [MetricSpace Z] (F : Flat Z)

theorem comm (u v : Z) : F.M u v = F.M v u := by
  refine F.uniq ?_ ?_
  · have := F.left u v v
    rw [F.same] at this
    rw [dist_comm v, this, dist_comm]
  · have := F.right u v u
    rw [F.same] at this
    exact this

/-- an isometry keeps midpoints -/
theorem map {A : Z → Z} (hA : ∀ x y, dist (A x) (A y) = dist x y) (x y : Z) :
    A (F.M x y) = F.M (A x) (A y) := by
  refine F.uniq ?_ ?_
  · rw [hA, hA, dist_comm]
    have := F.right x y x
    rw [F.same] at this
    rw [this, dist_comm]
  · rw [hA, hA]
    have := F.left x y y
    rwa [F.same] at this

/-- twice the way from `p` -/
def dbl (p z : Z) : Z := (F.sur p z).choose

theorem M_dbl (p z : Z) : F.M p (F.dbl p z) = z := (F.sur p z).choose_spec

theorem dist_dbl (p z z' : Z) : dist (F.dbl p z) (F.dbl p z') = 2 * dist z z' := by
  have := F.right p (F.dbl p z) (F.dbl p z')
  rw [F.M_dbl, F.M_dbl] at this; linarith

theorem dbl_M (p z : Z) : F.dbl p (F.M p z) = z := by
  have := F.right p (F.dbl p (F.M p z)) z
  rw [F.M_dbl, dist_self] at this
  exact dist_eq_zero.1 (by linarith)

theorem dbl_self (p : Z) : F.dbl p p = p := by
  have := F.dbl_M p p
  rwa [F.same] at this

include F in
/-- Two isometries that move all points by a bounded amount and agree at one point are
    equal. -/
theorem bounded {A B : Z → Z} (hA : ∀ x y, dist (A x) (A y) = dist x y)
    (hB : ∀ x y, dist (B x) (B y) = dist x y) {K K' : ℝ} (kA : ∀ x, dist x (A x) ≤ K)
    (kB : ∀ x, dist x (B x) ≤ K') {o : Z} (h : A o = B o) (x : Z) : A x = B x := by
  have step : ∀ {A : Z → Z}, (∀ x y, dist (A x) (A y) = dist x y) → ∀ x,
      A (F.dbl o x) = F.dbl (A o) (A x) := by
    intro A hA x
    have := F.map hA o (F.dbl o x)
    rw [F.M_dbl] at this
    rw [this, F.dbl_M]
  let s : ℕ → Z := fun n => (F.dbl o)^[n] x
  have grow : ∀ n, dist (A (s n)) (B (s n)) = 2 ^ n * dist (A x) (B x) := by
    intro n
    induction n with
    | zero => rw [pow_zero, one_mul]; rfl
    | succ n ih =>
      have e : s (n + 1) = F.dbl o (s n) := Function.iterate_succ_apply' _ _ _
      rw [e, step hA, step hB, h, F.dist_dbl, ih, pow_succ]; ring
  by_contra ne
  have p : 0 < dist (A x) (B x) := dist_pos.2 ne
  obtain ⟨n, hn⟩ := exists_nat_gt ((K + K') / dist (A x) (B x))
  rw [div_lt_iff₀ p] at hn
  have h1 : dist (A (s n)) (B (s n)) ≤ K + K' := by
    have := dist_triangle_left (A (s n)) (B (s n)) (s n)
    linarith [kA (s n), kB (s n)]
  rw [grow] at h1
  have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have := mul_le_mul_of_nonneg_right h2 p.le
  linarith

variable (o : Z)

/-- the sum, with `o` as the origin -/
def add (x y : Z) : Z := F.dbl o (F.M x y)

theorem add_dist (x x' y : Z) : dist (F.add o x y) (F.add o x' y) = dist x x' := by
  unfold add; rw [F.dist_dbl, F.left]; ring

theorem add_o (x : Z) : F.add o x o = x := by unfold add; rw [F.comm, F.dbl_M]
theorem o_add (x : Z) : F.add o o x = x := F.dbl_M o x

theorem add_move (x y : Z) : dist x (F.add o x y) = dist o y := by
  have h : dist (F.add o x o) (F.add o x y) = dist o y := by
    unfold add; rw [F.dist_dbl, F.right]; ring
  rwa [F.add_o] at h

theorem add_comm' (x y : Z) : F.add o x y = F.add o y x := by unfold add; rw [F.comm]

theorem add_assoc' (x y z : Z) : F.add o (F.add o x y) z = F.add o x (F.add o y z) := by
  refine F.bounded (A := fun x => F.add o (F.add o x y) z) (B := fun x => F.add o x (F.add o y z))
    (K := dist o y + dist o z) (K' := dist o (F.add o y z)) (o := o) (fun a b => ?_) (fun a b => ?_)
    (fun a => ?_) (fun a => ?_) ?_ x
  · show dist (F.add o _ z) (F.add o _ z) = _
    rw [F.add_dist, F.add_dist]
  · exact F.add_dist o _ _ _
  · have h1 := dist_triangle a (F.add o a y) (F.add o (F.add o a y) z)
    rw [F.add_move, F.add_move] at h1
    exact h1
  · exact (F.add_move o _ _).le
  · show F.add o (F.add o o y) z = F.add o o (F.add o y z)
    rw [F.o_add, F.o_add]

theorem exists_neg (x : Z) : ∃ y, F.add o y x = o := by
  obtain ⟨y, hy⟩ := F.sur x o
  refine ⟨y, ?_⟩
  unfold add; rw [F.comm, hy, F.dbl_self]

/-- **The abelian group** -/
@[reducible] def group : AddCommGroup Z :=
  { add := F.add o
    zero := o
    neg := fun x => (F.exists_neg o x).choose
    add_assoc := F.add_assoc' o
    zero_add := F.o_add o
    add_zero := F.add_o o
    add_comm := F.add_comm' o
    neg_add_cancel := fun x => (F.exists_neg o x).choose_spec
    nsmul := @nsmulRec _ ⟨o⟩ ⟨F.add o⟩
    zsmul := @zsmulRec _ ⟨o⟩ ⟨F.add o⟩ ⟨fun x => (F.exists_neg o x).choose⟩
      (@nsmulRec _ ⟨o⟩ ⟨F.add o⟩) }

/-- with the metric as its norm -/
@[reducible] def normed : NormedAddCommGroup Z :=
  letI := F.group o
  letI : Norm Z := ⟨fun x => dist o x⟩
  NormedAddCommGroup.ofAddDist (fun _ => rfl) fun x y z => by
    show dist x y ≤ dist (F.add o z x) (F.add o z y)
    rw [F.add_comm' o z x, F.add_comm' o z y, F.add_dist]

end Flat

/-! ### Real multiples -/

section halves

variable {V : Type*} [NormedAddCommGroup V] [CompleteSpace V]

/-- **A complete normed group in which `|x + x| = 2|x|` and every element has a half is a real normed
    space.** -/
theorem exists_normedSpace (half : V → V) (h : ∀ x, half x + half x = x)
    (dbl : ∀ x : V, ‖x + x‖ = 2 * ‖x‖) : Nonempty (NormedSpace ℝ V) := by
  have dbl0 : ∀ {x : V}, x + x = 0 → x = 0 := fun {x} e => by
    have := dbl x
    rw [e, norm_zero] at this
    exact norm_eq_zero.1 (by linarith)
  let H : ℕ → V → V := fun n => half^[n]
  have Hs : ∀ n y, H (n + 1) y + H (n + 1) y = H n y := fun n y => by
    show half^[n + 1] y + half^[n + 1] y = half^[n] y
    rw [Function.iterate_succ_apply', h]
  have Hn : ∀ n y, ‖H n y‖ = ‖y‖ / 2 ^ n := by
    intro n y
    induction n with
    | zero => rw [pow_zero, div_one]; rfl
    | succ n ih =>
      have := dbl (H (n + 1) y)
      rw [Hs, ih] at this
      rw [pow_succ]; field_simp at this ⊢; linarith
  have Hadd : ∀ n x y, H n (x + y) = H n x + H n y := by
    intro n x y
    induction n with
    | zero => rfl
    | succ n ih =>
      refine sub_eq_zero.1 (dbl0 ?_)
      have e : H (n + 1) (x + y) - (H (n + 1) x + H (n + 1) y) +
          (H (n + 1) (x + y) - (H (n + 1) x + H (n + 1) y)) =
          (H (n + 1) (x + y) + H (n + 1) (x + y)) - ((H (n + 1) x + H (n + 1) x) +
            (H (n + 1) y + H (n + 1) y)) := by abel
      rw [e, Hs, Hs, Hs, ih, sub_self]
  let a : ℝ → V → ℕ → V := fun r y n => ⌊2 ^ n * r⌋ • H n y
  -- the approximations converge
  have cau : ∀ r y, CauchySeq (a r y) := by
    intro r y
    refine cauchySeq_of_le_geometric (1 / 2) (‖y‖ / 2) (by norm_num) fun n => ?_
    set δ := ⌊2 ^ (n + 1) * r⌋ - 2 * ⌊2 ^ n * r⌋ with hδ
    have e : a r y n - a r y (n + 1) = (-δ) • H (n + 1) y := by
      show ⌊2 ^ n * r⌋ • H n y - ⌊2 ^ (n + 1) * r⌋ • H (n + 1) y = _
      rw [← Hs n y, hδ, neg_sub, sub_smul, mul_smul, two_smul, smul_add]
    have d0 : 0 ≤ δ := by
      rw [hδ, sub_nonneg, Int.le_floor]; push_cast
      have := Int.floor_le (2 ^ n * r); rw [pow_succ]; linarith
    have d1 : δ ≤ 1 := by
      have h1 : ⌊2 ^ (n + 1) * r⌋ < 2 * ⌊2 ^ n * r⌋ + 2 := by
        rw [Int.floor_lt]; push_cast
        have := Int.lt_floor_add_one (2 ^ n * r); rw [pow_succ]; linarith
      omega
    rw [dist_eq_norm, e]
    have : ‖(-δ) • H (n + 1) y‖ ≤ ‖H (n + 1) y‖ := by
      interval_cases δ <;> simp
    refine this.trans (le_of_eq ?_)
    rw [Hn, pow_succ, one_div, inv_pow]; field_simp
  choose φ hφ using fun r y => cauchySeq_tendsto_of_complete (cau r y)
  have two0 : ∀ y : V, Tendsto (fun n : ℕ => ‖y‖ / 2 ^ n) atTop (𝓝 0) := fun y => by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul ‖y‖
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [one_div, inv_pow]; rfl
  have fl : ∀ r : ℝ, Tendsto (fun n : ℕ => (⌊2 ^ n * r⌋ : ℝ) / 2 ^ n) atTop (𝓝 r) := by
    intro r
    have h1 : Tendsto (fun n : ℕ => r - 1 / 2 ^ n) atTop (𝓝 r) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_sub r
      rw [sub_zero] at this
      refine this.congr fun n => ?_
      rw [one_div, inv_pow, one_div]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun n => ?_) fun n => ?_
    · have p : (0 : ℝ) < 2 ^ n := by positivity
      show r - 1 / 2 ^ n ≤ _ / 2 ^ n
      rw [le_div_iff₀ p, sub_mul, one_div, inv_mul_cancel₀ p.ne']
      have := Int.lt_floor_add_one (2 ^ n * r); linarith
    · have p : (0 : ℝ) < 2 ^ n := by positivity
      show _ / 2 ^ n ≤ r
      rw [div_le_iff₀ p]
      have := Int.floor_le (2 ^ n * r); linarith
  have norm_le : ∀ r y, ‖φ r y‖ ≤ |r| * ‖y‖ := by
    intro r y
    have h1 := ((fl r).abs).mul_const ‖y‖
    refine le_of_tendsto_of_tendsto' (hφ r y).norm h1 fun n => ?_
    show ‖⌊2 ^ n * r⌋ • H n y‖ ≤ _
    refine (norm_zsmul_le _ _).trans (le_of_eq ?_)
    rw [Hn, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n), Int.norm_eq_abs]
    ring
  have add_r : ∀ r s y, φ (r + s) y = φ r y + φ s y := by
    intro r s y
    refine tendsto_nhds_unique (hφ (r + s) y) ?_
    have h1 := (hφ r y).add (hφ s y)
    have h2 : Tendsto (fun n => a (r + s) y n - (a r y n + a s y n)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (two0 y)
      set δ := ⌊2 ^ n * (r + s)⌋ - ⌊2 ^ n * r⌋ - ⌊2 ^ n * s⌋ with hδ
      have e : a (r + s) y n - (a r y n + a s y n) = δ • H n y := by
        show ⌊2 ^ n * (r + s)⌋ • H n y - (⌊2 ^ n * r⌋ • H n y + ⌊2 ^ n * s⌋ • H n y) = _
        rw [hδ, sub_smul, sub_smul]; abel
      have d0 : 0 ≤ δ := by
        have : ⌊2 ^ n * r⌋ + ⌊2 ^ n * s⌋ ≤ ⌊2 ^ n * (r + s)⌋ := by
          rw [Int.le_floor]; push_cast
          have := Int.floor_le (2 ^ n * r); have := Int.floor_le (2 ^ n * s); linarith
        omega
      have d1 : δ ≤ 1 := by
        have : ⌊2 ^ n * (r + s)⌋ < ⌊2 ^ n * r⌋ + ⌊2 ^ n * s⌋ + 2 := by
          rw [Int.floor_lt]; push_cast
          have := Int.lt_floor_add_one (2 ^ n * r); have := Int.lt_floor_add_one (2 ^ n * s); linarith
        omega
      rw [e, ← Hn n y]
      interval_cases δ <;> simp
    have h3 := h2.add h1
    rw [zero_add] at h3
    exact h3.congr fun n => by abel
  have add_y : ∀ r x y, φ r (x + y) = φ r x + φ r y := by
    intro r x y
    refine tendsto_nhds_unique (hφ r (x + y)) (((hφ r x).add (hφ r y)).congr fun n => ?_)
    show _ • H n x + _ • H n y = _ • H n (x + y)
    rw [Hadd, smul_add]
  have one : ∀ y, φ 1 y = y := by
    intro y
    refine tendsto_nhds_unique (hφ 1 y) (tendsto_const_nhds.congr fun n => ?_)
    have e : ⌊(2 : ℝ) ^ n * 1⌋ = 2 ^ n := by
      rw [mul_one]
      exact_mod_cast Int.floor_intCast (R := ℝ) ((2 : ℤ) ^ n)
    show y = ⌊(2 : ℝ) ^ n * 1⌋ • H n y
    rw [e]
    induction n with
    | zero => rw [pow_zero, one_smul]; rfl
    | succ n ih =>
      have e' : ⌊(2 : ℝ) ^ n * 1⌋ = 2 ^ n := by
        rw [mul_one]
        exact_mod_cast Int.floor_intCast (R := ℝ) ((2 : ℤ) ^ n)
      rw [pow_succ, mul_smul, two_smul, Hs]
      exact ih e'
  -- an additive map that is bounded and vanishes at `1` vanishes
  have zero : ∀ (f : ℝ → V) (C : ℝ), (∀ r s, f (r + s) = f r + f s) → (∀ r, ‖f r‖ ≤ C * |r|) →
      f 1 = 0 → ∀ r, f r = 0 := by
    intro f C fa fb f1 r
    let g : ℝ →+ V := AddMonoidHom.mk' f fa
    have dy : ∀ (k : ℤ) (n : ℕ), f (k / 2 ^ n) = 0 := by
      intro k n
      induction n with
      | zero =>
        rw [pow_zero, div_one]
        have := map_zsmul g k 1
        have e1 : g (k • 1) = f k := by show f (k • 1) = f k; rw [zsmul_eq_mul, mul_one]
        rw [e1] at this
        rw [this]; show k • f 1 = 0; rw [f1, smul_zero]
      | succ n ih =>
        refine dbl0 ?_
        rw [← fa, ← ih]; congr 1; rw [pow_succ]; field_simp; ring
    have C0 : 0 ≤ C := by
      have := (norm_nonneg _).trans (fb 1); rwa [abs_one, mul_one] at this
    have : ∀ n : ℕ, ‖f r‖ ≤ C * |r - (⌊2 ^ n * r⌋ : ℝ) / 2 ^ n| := by
      intro n
      have e : f r = f (r - (⌊2 ^ n * r⌋ : ℝ) / 2 ^ n) := by
        have := fa (r - (⌊2 ^ n * r⌋ : ℝ) / 2 ^ n) ((⌊2 ^ n * r⌋ : ℝ) / 2 ^ n)
        rwa [sub_add_cancel, dy, add_zero] at this
      rw [e]; exact fb _
    have lim : Tendsto (fun n : ℕ => C * |r - (⌊2 ^ n * r⌋ : ℝ) / 2 ^ n|) atTop (𝓝 0) := by
      have := (((fl r).const_sub r).abs).const_mul C
      rwa [sub_self, abs_zero, mul_zero] at this
    exact norm_eq_zero.1 (le_antisymm (ge_of_tendsto' lim this) (norm_nonneg _))
  have mul : ∀ r s y, φ (r * s) y = φ r (φ s y) := by
    intro r s y
    have := zero (fun r => φ (r * s) y - φ r (φ s y)) (|s| * ‖y‖ + ‖φ s y‖) (fun r r' => by
      rw [add_mul, add_r, add_r]; abel) (fun r => by
      refine (norm_sub_le _ _).trans ?_
      have h1 := norm_le (r * s) y
      have h2 := norm_le r (φ s y)
      rw [abs_mul] at h1
      nlinarith [abs_nonneg r]) (by rw [one_mul, one, sub_self]) r
    exact sub_eq_zero.1 this
  have r0 : ∀ y, φ 0 y = 0 := fun y => by
    have := norm_le 0 y
    rw [abs_zero, zero_mul] at this
    exact norm_eq_zero.1 (le_antisymm this (norm_nonneg _))
  have y0 : ∀ r, φ r 0 = 0 := fun r => by
    have := norm_le r 0
    rw [norm_zero, mul_zero] at this
    exact norm_eq_zero.1 (le_antisymm this (norm_nonneg _))
  let md : Module ℝ V :=
    { smul := φ
      one_smul := one
      mul_smul := mul
      smul_zero := y0
      smul_add := add_y
      add_smul := add_r
      zero_smul := r0 }
  exact ⟨{ md with norm_smul_le := norm_le }⟩

end halves

end ChainLaw
