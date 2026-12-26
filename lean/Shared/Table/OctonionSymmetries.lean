import Shared.Table.Moufang
import Shared.Table.OctonionPlane

/-!
# Symmetries of the octonion plane

A point of the octonion plane is given by three real numbers and three octonions.  Three kinds of
maps keep all transition probabilities: the turn by a unit octonion, for which the identities of
Moufang are needed, the real rotation of the coordinates `0` and `1`, and the exchange of `1` and `2`.
They carry every point to the point `(1, 0, 0)`.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw

local notation "N" => Oct.num

/-- A point of the octonion plane by its entries: the numbers `d₀, d₁, d₂` on the diagonal, and
    `a = x₀₁`, `b = x₁₂`, `c = x₀₂` above it. -/
structure Pt where
  d0 : ℝ
  d1 : ℝ
  d2 : ℝ
  a : Oct
  b : Oct
  c : Oct
  h0 : d0 ^ 2 + ‖a‖ ^ 2 + ‖c‖ ^ 2 = d0
  h1 : d1 ^ 2 + ‖a‖ ^ 2 + ‖b‖ ^ 2 = d1
  h2 : d2 ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 = d2
  ha : (N).mul c ((N).conj b) = d2 • a
  hb : (N).mul ((N).conj a) c = d0 • b
  hc : (N).mul a b = d1 • c
  tr : d0 + d1 + d2 = 1

namespace Pt

/-- The transition probability. -/
def p (x y : Pt) : ℝ := x.d0 * y.d0 + x.d1 * y.d1 + x.d2 * y.d2 +
  2 * (⟪x.a, y.a⟫_ℝ + ⟪x.b, y.b⟫_ℝ + ⟪x.c, y.c⟫_ℝ)

theorem ext' {x y : Pt} (h0 : x.d0 = y.d0) (h1 : x.d1 = y.d1) (h2 : x.d2 = y.d2) (ha : x.a = y.a)
    (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp only at h0 h1 h2 ha hb hc; subst h0 h1 h2 ha hb hc; rfl

variable (x : Pt)

/-- Rank one: the squares of the entries. -/
theorem sq : ‖x.a‖ ^ 2 = x.d0 * x.d1 ∧ ‖x.b‖ ^ 2 = x.d1 * x.d2 ∧ ‖x.c‖ ^ 2 = x.d0 * x.d2 := by
  have h0 := x.h0; have h1 := x.h1; have h2 := x.h2; have t := x.tr
  have e2 : x.d2 = 1 - x.d0 - x.d1 := by linarith
  have e1 : x.d1 = 1 - x.d0 - x.d2 := by linarith
  have e0 : x.d0 = 1 - x.d1 - x.d2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [e2] at h2; nlinarith
  · rw [e0] at h0; nlinarith
  · rw [e1] at h1; nlinarith

theorem pos : 0 ≤ x.d0 ∧ 0 ≤ x.d1 ∧ 0 ≤ x.d2 :=
  ⟨by rw [← x.h0]; positivity, by rw [← x.h1]; positivity, by rw [← x.h2]; positivity⟩

theorem p_self : x.p x = 1 := by
  have h0 := x.h0; have h1 := x.h1; have h2 := x.h2; have t := x.tr
  unfold p
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  linarith

variable {x}

theorem p_comm (x y : Pt) : x.p y = y.p x := by
  unfold p
  rw [real_inner_comm x.a, real_inner_comm x.b, real_inner_comm x.c]; ring

/-- The distance of two points. -/
theorem dist_p (x y : Pt) : (x.d0 - y.d0) ^ 2 + (x.d1 - y.d1) ^ 2 + (x.d2 - y.d2) ^ 2 +
    2 * (‖x.a - y.a‖ ^ 2 + ‖x.b - y.b‖ ^ 2 + ‖x.c - y.c‖ ^ 2) = 2 * (1 - x.p y) := by
  have k1 := x.p_self; have k2 := y.p_self
  unfold p at k1 k2 ⊢
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at k1 k2
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  linarith

theorem p_le_one (x y : Pt) : x.p y ≤ 1 := by
  have := dist_p x y
  have : 0 ≤ (x.d0 - y.d0) ^ 2 + (x.d1 - y.d1) ^ 2 + (x.d2 - y.d2) ^ 2 +
    2 * (‖x.a - y.a‖ ^ 2 + ‖x.b - y.b‖ ^ 2 + ‖x.c - y.c‖ ^ 2) := by positivity
  linarith

theorem eq_of_one {x y : Pt} (h : x.p y = 1) : x = y := by
  have := dist_p x y
  rw [h] at this
  have a0 := sq_nonneg (x.d0 - y.d0); have a1 := sq_nonneg (x.d1 - y.d1)
  have a2 := sq_nonneg (x.d2 - y.d2); have b0 := sq_nonneg ‖x.a - y.a‖
  have b1 := sq_nonneg ‖x.b - y.b‖; have b2 := sq_nonneg ‖x.c - y.c‖
  have r : ∀ {t : ℝ}, t ^ 2 = 0 → t = 0 := fun h => pow_eq_zero_iff two_ne_zero |>.1 h
  refine ext' (sub_eq_zero.1 (r (by linarith))) (sub_eq_zero.1 (r (by linarith)))
    (sub_eq_zero.1 (r (by linarith))) (sub_eq_zero.1 (norm_eq_zero.1 (r (by linarith))))
    (sub_eq_zero.1 (norm_eq_zero.1 (r (by linarith)))) (sub_eq_zero.1 (norm_eq_zero.1 (r (by linarith))))

/-! ### Symmetries -/

/-- A map with a right inverse, both of which keep all transition probabilities. -/
def Sym (φ ψ : Pt → Pt) : Prop :=
  (∀ x y, (φ x).p (φ y) = x.p y) ∧ (∀ x y, (ψ x).p (ψ y) = x.p y) ∧ ∀ x, φ (ψ x) = x

theorem Sym.comp {φ ψ φ' ψ' : Pt → Pt} (h : Sym φ ψ) (h' : Sym φ' ψ') :
    Sym (fun x => φ' (φ x)) (fun x => ψ (ψ' x)) :=
  ⟨fun x y => by rw [h'.1, h.1], fun x y => by rw [h.2.1, h'.2.1], fun x => by
    show φ' (φ (ψ (ψ' x))) = x
    rw [h.2.2, h'.2.2]⟩

/-- The exchange of the coordinates `1` and `2`. -/
def swap (x : Pt) : Pt where
  d0 := x.d0
  d1 := x.d2
  d2 := x.d1
  a := x.c
  b := (N).conj x.b
  c := x.a
  h0 := by linarith [x.h0]
  h1 := by rw [(N).conj_norm]; linarith [x.h2]
  h2 := by rw [(N).conj_norm]; linarith [x.h1]
  ha := by rw [(N).conj_conj]; exact x.hc
  hb := by
    have := congrArg (N).conj x.hb
    rwa [(N).conj_mul, (N).conj_conj, (N).conj_smul] at this
  hc := x.ha
  tr := by linarith [x.tr]

theorem swap_sym : Sym swap swap := by
  have h : ∀ x y : Pt, x.swap.p y.swap = x.p y := by
    intro x y
    show x.d0 * y.d0 + x.d2 * y.d2 + x.d1 * y.d1 +
      2 * (⟪x.c, y.c⟫_ℝ + ⟪(N).conj x.b, (N).conj y.b⟫_ℝ + ⟪x.a, y.a⟫_ℝ) = _
    rw [(N).conj_inner, (N).conj_conj]; unfold p; ring
  exact ⟨h, h, fun x => ext' rfl rfl rfl rfl ((N).conj_conj _) rfl⟩

/-- The turn by a unit octonion. -/
def turn (u : Oct) (hu : ‖u‖ = 1) (x : Pt) : Pt where
  d0 := x.d0
  d1 := x.d1
  d2 := x.d2
  a := (N).mul u x.a
  b := (N).mul x.b u
  c := (N).sand u x.c
  h0 := by
    rw [(N).norm_mul, hu, one_mul, ← real_inner_self_eq_norm_sq ((N).sand u x.c), (N).sand_inner hu,
      real_inner_self_eq_norm_sq]; exact x.h0
  h1 := by rw [(N).norm_mul, (N).norm_mul, hu, one_mul, mul_one]; exact x.h1
  h2 := by
    rw [(N).norm_mul, hu, mul_one, ← real_inner_self_eq_norm_sq ((N).sand u x.c), (N).sand_inner hu,
      real_inner_self_eq_norm_sq]; exact x.h2
  ha := by
    rw [(N).conj_mul, (N).moufang_left, (N).cancel_left', hu, one_pow, one_smul, x.ha, map_smul]
  hb := by
    rw [(N).conj_mul, (N).moufang_right, (N).cancel_right', hu, one_pow, one_smul, x.hb, map_smul,
      LinearMap.smul_apply]
  hc := by
    rw [(N).moufang, x.hc, ← (N).sand_eq, ← (N).sand_eq, map_smul, map_smul, LinearMap.smul_apply]
  tr := x.tr

theorem turn_sym (u : Oct) (hu : ‖u‖ = 1) :
    Sym (turn u hu) (turn ((N).conj u) (by rw [(N).conj_norm, hu])) := by
  have h : ∀ (u : Oct) (hu : ‖u‖ = 1) (x y : Pt), (turn u hu x).p (turn u hu y) = x.p y := by
    intro u hu x y
    show x.d0 * y.d0 + x.d1 * y.d1 + x.d2 * y.d2 + 2 * (⟪(N).mul u x.a, (N).mul u y.a⟫_ℝ +
      ⟪(N).mul x.b u, (N).mul y.b u⟫_ℝ + ⟪(N).sand u x.c, (N).sand u y.c⟫_ℝ) = _
    rw [(N).inner_left, (N).inner_right, (N).sand_inner hu, hu]; unfold p; ring
  refine ⟨h _ _, h _ _, fun x => ext' rfl rfl rfl ?_ ?_ ((N).sand_sand hu _)⟩
  · show (N).mul u ((N).mul ((N).conj u) x.a) = x.a
    rw [(N).cancel_left', hu, one_pow, one_smul]
  · show (N).mul ((N).mul x.b ((N).conj u)) u = x.b
    rw [(N).cancel_right', hu, one_pow, one_smul]

/-- `x + x̄ = 2 Re x` -/
theorem add_conj (x : Oct) : x + (N).conj x = (2 * ⟪x, (N).one⟫_ℝ) • (N).one := by
  unfold LengthMul.conj; module

/-- The real part, `Re x`. -/
def re (x : Oct) : ℝ := ⟪x, (N).one⟫_ℝ

theorem conj_eq (x : Oct) : (N).conj x = (2 * re x) • (N).one - x := rfl

theorem inner_conj (x y : Oct) : ⟪x, (N).conj y⟫_ℝ = 2 * re x * re y - ⟪x, y⟫_ℝ := by
  rw [conj_eq, inner_sub_right, real_inner_smul_right]; unfold re; ring

theorem re_conj (x : Oct) : re ((N).conj x) = re x := by
  unfold re; rw [(N).conj_inner, (N).conj_one]

theorem re_one : re (N).one = 1 := (N).one_one

theorem re_add (x y : Oct) : re (x + y) = re x + re y := inner_add_left _ _ _
theorem re_sub (x y : Oct) : re (x - y) = re x - re y := inner_sub_left _ _ _
theorem re_smul (r : ℝ) (x : Oct) : re (r • x) = r * re x := real_inner_smul_left _ _ _

/-- What the entries of a point satisfy. -/
theorem ac (x : Pt) : (N).mul x.a x.c = (2 * re x.a) • x.c - x.d0 • x.b := by
  have := x.hb
  rw [conj_eq, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, (N).one_mul] at this
  rw [← this]; abel

theorem ab (x : Pt) : (N).mul ((N).conj x.a) x.b = (2 * re x.a) • x.b - x.d1 • x.c := by
  rw [conj_eq, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, (N).one_mul, x.hc]

theorem cb (x : Pt) : ⟪x.c, x.b⟫_ℝ = x.d2 * re x.a := by
  have h : ⟪(N).mul x.c ((N).conj x.b), (N).one⟫_ℝ = ⟪x.c, x.b⟫_ℝ := by
    rw [(N).adj_right, (N).conj_conj, (N).one_mul]
  rw [← h, x.ha, real_inner_smul_left]; rfl

/-- The entry `x₀₁` after the rotation. -/
def rotA (k l : ℝ) (x : Pt) : Oct :=
  (k * l * (x.d1 - x.d0)) • (N).one + k ^ 2 • x.a - l ^ 2 • (N).conj x.a

theorem rotA_eq (k l : ℝ) (x : Pt) : rotA k l x =
    (k * l * (x.d1 - x.d0) - 2 * l ^ 2 * re x.a) • (N).one + (k ^ 2 + l ^ 2) • x.a := by
  unfold rotA; rw [conj_eq]; module

theorem rotA_inner (k l : ℝ) (x y : Pt) : ⟪rotA k l x, rotA k l y⟫_ℝ =
    k * l * (x.d1 - x.d0) * (k * l * (y.d1 - y.d0)) +
      k * l * (x.d1 - x.d0) * ((k ^ 2 - l ^ 2) * re y.a) +
      k * l * (y.d1 - y.d0) * ((k ^ 2 - l ^ 2) * re x.a) +
      (k ^ 2 + l ^ 2) ^ 2 * ⟪x.a, y.a⟫_ℝ - 4 * k ^ 2 * l ^ 2 * re x.a * re y.a := by
  have o : ∀ z : Oct, ⟪(N).one, z⟫_ℝ = re z := fun z => real_inner_comm _ _
  rw [rotA_eq, rotA_eq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    (N).one_one, o]
  rw [show ⟪x.a, (N).one⟫_ℝ = re x.a from rfl]
  ring

/-- The rotation of the coordinates `0` and `1` by real numbers `k`, `l` with `k² + l² = 1`. -/
def rot (k l : ℝ) (h : k ^ 2 + l ^ 2 = 1) (x : Pt) : Pt := by
  have nn := x.sq
  have t : (k ^ 2 * x.d0 + 2 * k * l * re x.a + l ^ 2 * x.d1) +
      (l ^ 2 * x.d0 - 2 * k * l * re x.a + k ^ 2 * x.d1) + x.d2 = 1 := by
    linear_combination x.tr + (x.d0 + x.d1) * h
  have na : ‖rotA k l x‖ ^ 2 = (k ^ 2 * x.d0 + 2 * k * l * re x.a + l ^ 2 * x.d1) *
      (l ^ 2 * x.d0 - 2 * k * l * re x.a + k ^ 2 * x.d1) := by
    rw [← real_inner_self_eq_norm_sq, rotA_inner, real_inner_self_eq_norm_sq, nn.1]; ring
  have nc : ‖k • x.c + l • x.b‖ ^ 2 = (k ^ 2 * x.d0 + 2 * k * l * re x.a + l ^ 2 * x.d1) * x.d2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, nn.2.1, nn.2.2,
      real_inner_smul_left, real_inner_smul_right, x.cb, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
      sq_abs]; ring
  have nb : ‖k • x.b - l • x.c‖ ^ 2 = (l ^ 2 * x.d0 - 2 * k * l * re x.a + k ^ 2 * x.d1) * x.d2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, nn.2.1, nn.2.2,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm, x.cb, Real.norm_eq_abs,
      Real.norm_eq_abs, sq_abs, sq_abs]; ring
  have sqc : ∀ z : Oct, (N).mul z ((N).conj z) = ‖z‖ ^ 2 • (N).one := fun z => by
    have := (N).cancel_right z (N).one
    rwa [(N).one_mul] at this
  exact
  { d0 := k ^ 2 * x.d0 + 2 * k * l * re x.a + l ^ 2 * x.d1
    d1 := l ^ 2 * x.d0 - 2 * k * l * re x.a + k ^ 2 * x.d1
    d2 := x.d2
    a := rotA k l x
    b := k • x.b - l • x.c
    c := k • x.c + l • x.b
    h0 := by rw [na, nc]; linear_combination (k ^ 2 * x.d0 + 2 * k * l * re x.a + l ^ 2 * x.d1) * t
    h1 := by rw [na, nb]; linear_combination (l ^ 2 * x.d0 - 2 * k * l * re x.a + k ^ 2 * x.d1) * t
    h2 := by rw [nb, nc]; linear_combination x.d2 * t
    ha := by
      have bc : (N).mul x.b ((N).conj x.c) = x.d2 • (N).conj x.a := by
        have := congrArg (N).conj x.ha
        rwa [(N).conj_mul, (N).conj_conj, (N).conj_smul] at this
      have cs : (N).conj (k • x.b - l • x.c) = k • (N).conj x.b - l • (N).conj x.c := by
        rw [sub_eq_add_neg, (N).conj_add, ← neg_smul, (N).conj_smul, (N).conj_smul]; module
      rw [cs]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, x.ha, bc, sqc,
        nn.2.1, nn.2.2]
      unfold rotA; module
    hb := by
      have e : (N).conj (rotA k l x) = (k * l * (x.d1 - x.d0)) • (N).one +
          k ^ 2 • (N).conj x.a - l ^ 2 • x.a := by
        unfold rotA
        rw [sub_eq_add_neg, (N).conj_add, (N).conj_add, ← neg_smul, (N).conj_smul, (N).conj_smul,
          (N).conj_smul, (N).conj_conj, (N).conj_one]; module
      rw [e]
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, (N).one_mul, x.hb, x.hc, x.ab, x.ac]
      module
    hc := by
      unfold rotA
      simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
        LinearMap.smul_apply, (N).one_mul, x.hb, x.hc, x.ab, x.ac]
      module
    tr := t }

theorem rot_sym (k l : ℝ) (h : k ^ 2 + l ^ 2 = 1) :
    Sym (rot k l h) (rot k (-l) (by rw [neg_sq, h])) := by
  have hh : (k ^ 2 + l ^ 2) ^ 2 = 1 := by rw [h, one_pow]
  have pres : ∀ (k l : ℝ) (h : k ^ 2 + l ^ 2 = 1) (x y : Pt),
      (rot k l h x).p (rot k l h y) = x.p y := by
    intro k l h x y
    show (k ^ 2 * x.d0 + 2 * k * l * re x.a + l ^ 2 * x.d1) *
        (k ^ 2 * y.d0 + 2 * k * l * re y.a + l ^ 2 * y.d1) +
      (l ^ 2 * x.d0 - 2 * k * l * re x.a + k ^ 2 * x.d1) *
        (l ^ 2 * y.d0 - 2 * k * l * re y.a + k ^ 2 * y.d1) + x.d2 * y.d2 +
      2 * (⟪rotA k l x, rotA k l y⟫_ℝ + ⟪k • x.b - l • x.c, k • y.b - l • y.c⟫_ℝ +
        ⟪k • x.c + l • x.b, k • y.c + l • y.b⟫_ℝ) = _
    rw [rotA_inner]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right]
    unfold p
    linear_combination (x.d0 * y.d0 + x.d1 * y.d1 + 2 * ⟪x.a, y.a⟫_ℝ) * (k ^ 2 + l ^ 2 + 1) * h +
      2 * (⟪x.b, y.b⟫_ℝ + ⟪x.c, y.c⟫_ℝ) * h
  refine ⟨pres _ _ _, pres _ _ _, fun x => ?_⟩
  have ra : re (rotA k (-l) x) = -(k * l * (x.d1 - x.d0)) + (k ^ 2 - l ^ 2) * re x.a := by
    rw [rotA_eq, re_add, re_smul, re_smul, re_one]; ring
  refine ext' ?_ ?_ rfl ?_ ?_ ?_
  · show k ^ 2 * (k ^ 2 * x.d0 + 2 * k * -l * re x.a + (-l) ^ 2 * x.d1) +
      2 * k * l * re (rotA k (-l) x) + l ^ 2 * ((-l) ^ 2 * x.d0 - 2 * k * -l * re x.a + k ^ 2 * x.d1) = _
    rw [ra]; linear_combination x.d0 * hh
  · show l ^ 2 * (k ^ 2 * x.d0 + 2 * k * -l * re x.a + (-l) ^ 2 * x.d1) -
      2 * k * l * re (rotA k (-l) x) + k ^ 2 * ((-l) ^ 2 * x.d0 - 2 * k * -l * re x.a + k ^ 2 * x.d1) = _
    rw [ra]; linear_combination x.d1 * hh
  · show rotA k l (rot k (-l) _ x) = x.a
    rw [rotA_eq]
    show (k * l * (((-l) ^ 2 * x.d0 - 2 * k * -l * re x.a + k ^ 2 * x.d1) -
      (k ^ 2 * x.d0 + 2 * k * -l * re x.a + (-l) ^ 2 * x.d1)) - 2 * l ^ 2 * re (rotA k (-l) x)) •
        (N).one + (k ^ 2 + l ^ 2) • rotA k (-l) x = x.a
    rw [ra, rotA_eq, neg_sq, h]
    have z : (k * l * ((l ^ 2 * x.d0 - 2 * k * -l * re x.a + k ^ 2 * x.d1) -
        (k ^ 2 * x.d0 + 2 * k * -l * re x.a + l ^ 2 * x.d1)) -
        2 * l ^ 2 * (-(k * l * (x.d1 - x.d0)) + (k ^ 2 - l ^ 2) * re x.a)) +
        (k * -l * (x.d1 - x.d0) - 2 * l ^ 2 * re x.a) = 0 := by
      linear_combination (k * l * (x.d1 - x.d0) + 2 * l ^ 2 * re x.a) * h
    rw [one_smul, one_smul, ← add_assoc, ← add_smul, z, zero_smul, zero_add]
  · show k • (k • x.b - (-l) • x.c) - l • (k • x.c + (-l) • x.b) = x.b
    calc _ = (k ^ 2 + l ^ 2) • x.b := by module
      _ = _ := by rw [h, one_smul]
  · show k • (k • x.c + (-l) • x.b) + l • (k • x.b - (-l) • x.c) = x.c
    calc _ = (k ^ 2 + l ^ 2) • x.c := by module
      _ = _ := by rw [h, one_smul]

/-! ### Every point is carried to `(1, 0, 0)` -/

/-- The point `(1, 0, 0)`. -/
def o : Pt where
  d0 := 1
  d1 := 0
  d2 := 0
  a := 0
  b := 0
  c := 0
  h0 := by rw [norm_zero]; norm_num
  h1 := by rw [norm_zero]; norm_num
  h2 := by rw [norm_zero]; norm_num
  ha := by simp
  hb := by simp
  hc := by simp
  tr := by norm_num

theorem p_o (x : Pt) : x.p o = x.d0 := by
  show x.d0 * 1 + x.d1 * 0 + x.d2 * 0 + 2 * (⟪x.a, 0⟫_ℝ + ⟪x.b, 0⟫_ℝ + ⟪x.c, 0⟫_ℝ) = _
  simp only [inner_zero_right]; ring

theorem id_sym : Sym (fun x => x) fun x => x := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

/-- One turn and one rotation take the second coordinate away. -/
theorem step (z : Pt) : ∃ φ ψ, Sym φ ψ ∧ (φ z).d1 = 0 ∧ (φ z).d2 = z.d2 := by
  by_cases h1 : z.d1 = 0
  · exact ⟨_, _, id_sym, h1, rfl⟩
  have pd := z.pos
  have n0 : 0 < z.d0 + z.d1 := by
    have := lt_of_le_of_ne pd.2.1 (Ne.symm h1); linarith [pd.1]
  -- begin with `x₀₁`: it becomes a real number
  obtain ⟨φ, ψ, S, e0, e1, e2, ra⟩ : ∃ φ ψ, Sym φ ψ ∧ (φ z).d0 = z.d0 ∧ (φ z).d1 = z.d1 ∧
      (φ z).d2 = z.d2 ∧ re (φ z).a = Real.sqrt (z.d0 * z.d1) := by
    have na : ‖z.a‖ = Real.sqrt (z.d0 * z.d1) := by rw [← z.sq.1, Real.sqrt_sq (norm_nonneg _)]
    by_cases ha : z.a = 0
    · refine ⟨_, _, id_sym, rfl, rfl, rfl, ?_⟩
      show re z.a = _
      rw [← na, ha, norm_zero]; exact inner_zero_left _
    · have n : ‖z.a‖ ≠ 0 := norm_ne_zero_iff.2 ha
      let u : Oct := ‖z.a‖⁻¹ • (N).conj z.a
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, (N).conj_norm, inv_mul_cancel₀ n]
      refine ⟨_, _, turn_sym u hu, rfl, rfl, rfl, ?_⟩
      show re ((N).mul (‖z.a‖⁻¹ • (N).conj z.a) z.a) = _
      have : (N).mul ((N).conj z.a) z.a = ‖z.a‖ ^ 2 • (N).one := by
        have := (N).cancel_left z.a (N).one
        rwa [(N).mul_one] at this
      rw [map_smul, LinearMap.smul_apply, this, re_smul, re_smul, re_one, ← na]
      field_simp
  -- then a rotation
  set s := Real.sqrt (z.d0 + z.d1) with hs
  have s0 : s ≠ 0 := (Real.sqrt_pos.2 n0).ne'
  have ss : s ^ 2 = z.d0 + z.d1 := Real.sq_sqrt n0.le
  set k := Real.sqrt z.d0 / s with hk
  set l := Real.sqrt z.d1 / s with hl
  have kk : k ^ 2 = z.d0 / (z.d0 + z.d1) := by rw [hk, div_pow, Real.sq_sqrt pd.1, ss]
  have ll : l ^ 2 = z.d1 / (z.d0 + z.d1) := by rw [hl, div_pow, Real.sq_sqrt pd.2.1, ss]
  have kl : k * l * Real.sqrt (z.d0 * z.d1) = z.d0 * z.d1 / (z.d0 + z.d1) := by
    rw [Real.sqrt_mul pd.1, hk, hl]
    have : Real.sqrt z.d0 / s * (Real.sqrt z.d1 / s) * (Real.sqrt z.d0 * Real.sqrt z.d1) =
        (Real.sqrt z.d0 ^ 2 * Real.sqrt z.d1 ^ 2) / s ^ 2 := by field_simp
    rw [this, Real.sq_sqrt pd.1, Real.sq_sqrt pd.2.1, ss]
  have h : k ^ 2 + l ^ 2 = 1 := by rw [kk, ll]; field_simp
  refine ⟨_, _, S.comp (rot_sym k l h), ?_, e2⟩
  show l ^ 2 * (φ z).d0 - 2 * k * l * re (φ z).a + k ^ 2 * (φ z).d1 = 0
  rw [e0, e1, ra]
  have : 2 * k * l * Real.sqrt (z.d0 * z.d1) = 2 * (k * l * Real.sqrt (z.d0 * z.d1)) := by ring
  rw [this, kl, kk, ll]; ring

/-- **The octonion plane is homogeneous**: some symmetry carries `z` to `(1, 0, 0)`. -/
theorem homogeneous (z : Pt) : ∃ φ ψ, Sym φ ψ ∧ φ z = o := by
  obtain ⟨φ₁, ψ₁, S₁, a1, a2⟩ := step z
  obtain ⟨φ₂, ψ₂, S₂, b1, b2⟩ := step (swap (φ₁ z))
  refine ⟨_, _, (S₁.comp swap_sym).comp S₂, eq_of_one ?_⟩
  rw [p_o]
  have t := (φ₂ (swap (φ₁ z))).tr
  have : (swap (φ₁ z)).d2 = 0 := a1
  rw [b1, b2, this] at t
  linarith

end Pt

end ChainLaw
