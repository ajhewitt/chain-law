import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Geometry.Proofs.Planes.CompAlg
import Shared.Words.Planes

/-!
# The plane of a composition algebra and three scalars, in coordinates

For a composition algebra `C` over `F` and `Γ = diag(γ₁, γ₂, γ₃)` such that `∑ γᵢ n(vᵢ)` vanishes only at
zero, the points `(1, a, b)`, `(0, 1, b)` and `(0, 0, 1)` with `v ⊥ w` when
`∑ᵢⱼ γᵢ γⱼ B(vᵢ v̄ⱼ, wᵢ w̄ⱼ) = 0` are the points of an orthocomplemented projective plane.  The points
orthogonal to a given one form a line, and in coordinates the lines have linear equations
`c = k + m d`, `d = d₀`, or are the line of the points `(0, ·, ·)`.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace ChainLaw

attribute [local instance] _root_.Classical.propDecidable

/-- a composition algebra with three scalars for which the form `∑ γᵢ n(vᵢ)` is anisotropic -/
structure JData (F : Type u) (C : Type v) [Field F] [AddCommGroup C] [Module F C] extends CompAlg F C where
  g : Fin 3 → F
  form : ∀ v : Fin 3 → C, ∑ i, g i * B (v i) (v i) = 0 → v = 0

/-- the points `(1, a, b)`, `(0, 1, b)`, `(0, 0, 1)` -/
inductive JPt (C : Type v) : Type v
  | aff (a b : C) : JPt C
  | mid (b : C) : JPt C
  | tip : JPt C

/-- the lines `c = k + m d`, `d = d₀`, and the line of the points `(0, ·, ·)` -/
inductive JLn (C : Type v) : Type v
  | slope (m k : C) : JLn C
  | horiz (d : C) : JLn C
  | inf : JLn C

namespace JData

variable {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C] (J : JData F C)

theorem g_ne (i : Fin 3) : J.g i ≠ 0 := by
  intro h
  have := J.form (fun j => if j = i then J.one else 0) (by
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases k : j = i
    · rw [k, h, zero_mul]
    · rw [if_neg k, map_zero, mul_zero])
  have h2 := congrFun this i
  rw [if_pos rfl] at h2
  exact J.one_ne h2

/-- `q(v) = γ₁ r² + γ₂ n(a) + γ₃ n(b)` for `v = (r, a, b)` -/
def q0 (r : F) (a b : C) : F := J.g 0 * r ^ 2 + J.g 1 * J.n a + J.g 2 * J.n b

/-- `∑ᵢⱼ γᵢ γⱼ B(vᵢ v̄ⱼ, wᵢ w̄ⱼ)` for `v = (r, a, b)` and `w = (s, c, d)`, with `r` and `s` scalars -/
def E0 (r : F) (a b : C) (s : F) (c d : C) : F :=
  (J.g 0 * r * s) ^ 2 + J.g 1 ^ 2 * (J.n a * J.n c) + J.g 2 ^ 2 * (J.n b * J.n d) + 2 * (J.g 0 * J.g 1 * (r * s) * J.B a c) +
    2 * (J.g 0 * J.g 2 * (r * s) * J.B b d) + 2 * (J.g 1 * J.g 2 * J.B (J.mul a (J.conj b)) (J.mul c (J.conj d)))

theorem E0_symm (r : F) (a b : C) (s : F) (c d : C) : J.E0 r a b s c d = J.E0 s c d r a b := by
  unfold E0
  rw [J.symm a c, J.symm b d, J.symm (J.mul a (J.conj b))]; ring

theorem E0_self (r : F) (a b : C) : J.E0 r a b r a b = J.q0 r a b ^ 2 := by
  unfold E0 q0
  have : J.B (J.mul a (J.conj b)) (J.mul a (J.conj b)) = J.n a * J.n b := by
    rw [← J.n_conj b]; exact J.n_mul a (J.conj b)
  rw [this]
  unfold CompAlg.n; ring

/-- multiplied by `n(a)`, the number is a norm -/
theorem E0_a (r : F) (a b : C) (s : F) (c d : C) : J.E0 r a b s c d * J.n a =
    J.n ((J.g 0 * (r * s)) • a + (J.g 1 * J.n a) • c + J.g 2 • J.mul (J.mul a (J.conj b)) d) := by
  have h1 : J.B a (J.mul (J.mul a (J.conj b)) d) = J.n a * J.B b d := by
    rw [J.symm, J.adj_right, J.B_left, J.conj_BB]
  have h2 : J.B c (J.mul (J.mul a (J.conj b)) d) = J.B (J.mul a (J.conj b)) (J.mul c (J.conj d)) := by
    rw [J.symm, J.adj_right]
  rw [J.n_add, J.n_add, J.n_smul, J.n_smul, J.n_smul, J.n_mul, J.n_mul, J.n_conj, J.B_add, J.B_smul, J.B_smul, J.B_smul,
    J.B_smul', J.B_smul', J.B_smul', h1, h2]
  unfold E0
  ring

/-- multiplied by `n(b)`, the number is a norm -/
theorem E0_b (r : F) (a b : C) (s : F) (c d : C) : J.E0 r a b s c d * J.n b =
    J.n ((J.g 0 * (r * s)) • b + J.g 1 • J.mul (J.mul b (J.conj a)) c + (J.g 2 * J.n b) • d) := by
  have h1 : J.B b (J.mul (J.mul b (J.conj a)) c) = J.n b * J.B a c := by
    rw [J.symm, J.adj_right, J.B_left, J.conj_BB]
  have h2 : J.B (J.mul (J.mul b (J.conj a)) c) d = J.B (J.mul a (J.conj b)) (J.mul c (J.conj d)) := by
    rw [J.adj_right, ← J.conj_BB (J.mul a (J.conj b)), J.conj_mul, J.conj_conj, J.conj_mul, J.conj_conj]
  rw [J.n_add, J.n_add, J.n_smul, J.n_smul, J.n_smul, J.n_mul, J.n_mul, J.n_conj, J.B_add, J.B_smul, J.B_smul, J.B_smul,
    J.B_smul', J.B_smul', J.B_smul', h1, h2]
  unfold E0
  ring

/-! ### Points -/

/-- the coordinate with number `0`, a scalar -/
def r : JPt C → F
  | .aff _ _ => 1
  | .mid _ => 0
  | .tip => 0

/-- the second coordinate -/
def a : JPt C → C
  | .aff a _ => a
  | .mid _ => J.one
  | .tip => 0

/-- the third coordinate -/
def b : JPt C → C
  | .aff _ b => b
  | .mid b => b
  | .tip => J.one

/-- `q(v)` -/
def q (x : JPt C) : F := J.q0 (r x) (J.a x) (J.b x)

/-- `∑ᵢⱼ γᵢ γⱼ B(vᵢ v̄ⱼ, wᵢ w̄ⱼ)` -/
def E (x y : JPt C) : F := J.E0 (r x) (J.a x) (J.b x) (r y) (J.a y) (J.b y)

theorem E_symm (x y : JPt C) : J.E x y = J.E y x := J.E0_symm _ _ _ _ _ _

theorem q0_ne {r : F} {a b : C} (h : r ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0) : J.q0 r a b ≠ 0 := by
  intro k
  have := J.form ![r • J.one, a, b] (by
    rw [Fin.sum_univ_three]
    show J.g 0 * J.n (r • J.one) + J.g 1 * J.n a + J.g 2 * J.n b = 0
    rw [J.n_smul, J.n_one, mul_one]; exact k)
  have h0 : r • J.one = 0 := congrFun this 0
  have h1 : a = 0 := congrFun this 1
  have h2 : b = 0 := congrFun this 2
  rcases h with h | h | h
  · exact smul_ne_zero h J.one_ne h0
  · exact h h1
  · exact h h2

theorem q_ne (x : JPt C) : J.q x ≠ 0 := by
  refine J.q0_ne ?_
  cases x with
  | aff a b => exact Or.inl one_ne_zero
  | mid b => exact Or.inr (Or.inl J.one_ne)
  | tip => exact Or.inr (Or.inr J.one_ne)

theorem E_self (x : JPt C) : J.E x x = J.q x ^ 2 := J.E0_self _ _ _

theorem E_self_ne (x : JPt C) : J.E x x ≠ 0 := by rw [E_self]; exact pow_ne_zero 2 (J.q_ne x)

/-! ### Lines -/

/-- a point lies on a line -/
def on : JPt C → JLn C → Prop
  | .aff c d, .slope m k => c = k + J.mul m d
  | .mid d, .slope m _ => J.one = J.mul m d
  | .tip, .slope m _ => m = 0
  | .aff _ d, .horiz e => d = e
  | .mid d, .horiz _ => d = 0
  | .tip, .horiz _ => False
  | .aff _ _, .inf => False
  | .mid _, .inf => True
  | .tip, .inf => True

/-- the line of the points orthogonal to a point -/
def ln : JPt C → JLn C
  | .aff a b => if a = 0 then (if b = 0 then .inf else .horiz ((-(J.g 0 / J.g 2) * (J.n b)⁻¹) • b))
      else .slope ((-(J.g 2 / J.g 1) * (J.n a)⁻¹) • J.mul a (J.conj b)) ((-(J.g 0 / J.g 1) * (J.n a)⁻¹) • a)
  | .mid b => .slope ((-(J.g 2 / J.g 1)) • J.conj b) 0
  | .tip => .horiz 0

theorem solve {g0 g1 g2 s : F} (h1 : g1 ≠ 0) (x y z : C) :
    (g0 * s) • x + g1 • y + g2 • z = 0 ↔ y = s • ((-(g0 / g1)) • x) + (-(g2 / g1)) • z := by
  constructor
  · intro h
    have : g1 • y = g1 • (s • ((-(g0 / g1)) • x) + (-(g2 / g1)) • z) := by
      rw [smul_add, smul_smul, smul_smul, smul_smul, show g1 * s * -(g0 / g1) = -(g0 * s) by field_simp,
        show g1 * -(g2 / g1) = -g2 by field_simp, ← sub_eq_zero, ← h]
      module
    exact smul_right_injective C h1 this
  · intro h
    rw [h, smul_add, smul_smul, smul_smul, smul_smul, show g1 * s * -(g0 / g1) = -(g0 * s) by field_simp,
      show g1 * -(g2 / g1) = -g2 by field_simp]
    module

theorem orth_a {r : F} {a b : C} (ha : a ≠ 0) (s : F) (c d : C) : J.E0 r a b s c d = 0 ↔
    c = (r * s) • ((-(J.g 0 / J.g 1) * (J.n a)⁻¹) • a) + J.mul ((-(J.g 2 / J.g 1) * (J.n a)⁻¹) • J.mul a (J.conj b)) d := by
  have na := J.n_ne ha
  have e : J.E0 r a b s c d = 0 ↔ (J.g 0 * (r * s)) • a + (J.g 1 * J.n a) • c + J.g 2 • J.mul (J.mul a (J.conj b)) d = 0 := by
    rw [← J.n_iff, ← E0_a, mul_eq_zero, or_iff_left na]
  rw [e, solve (mul_ne_zero (J.g_ne 1) na), J.smul_mul]
  have c1 : ∀ g : F, -(g / (J.g 1 * J.n a)) = -(g / J.g 1) * (J.n a)⁻¹ := fun g => by
    have := J.g_ne 1; field_simp
  rw [c1, c1]

theorem orth_b {r : F} {b : C} (hb : b ≠ 0) (s : F) (c d : C) : J.E0 r 0 b s c d = 0 ↔
    d = (r * s) • ((-(J.g 0 / J.g 2) * (J.n b)⁻¹) • b) := by
  have nb := J.n_ne hb
  have e : J.E0 r 0 b s c d = 0 ↔ (J.g 0 * (r * s)) • b + (J.g 2 * J.n b) • d + J.g 1 • (0 : C) = 0 := by
    rw [← mul_eq_zero_iff_right nb, E0_b, J.n_iff, J.conj_zero, J.mul_zero, J.zero_mul, smul_zero, add_zero, add_zero]
  rw [e, solve (mul_ne_zero (J.g_ne 2) nb), smul_zero, add_zero]
  have c1 : -(J.g 0 / (J.g 2 * J.n b)) = -(J.g 0 / J.g 2) * (J.n b)⁻¹ := by
    have := J.g_ne 2; field_simp
  rw [c1]

/-- **The points orthogonal to a point are the points of its line.** -/
theorem orth_iff (z x : JPt C) : J.E z x = 0 ↔ J.on x (J.ln z) := by
  have g1 := J.g_ne 1
  have g2 := J.g_ne 2
  cases z with
  | aff a b =>
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · have : J.ln (.aff a b) = .inf := by show (if a = 0 then _ else _) = _; rw [if_pos ha, if_pos hb]
        rw [this]
        have e : J.E (.aff a b) x = (J.g 0 * r x) ^ 2 := by
          show J.E0 1 a b _ _ _ = _
          unfold E0
          rw [ha, hb, J.n_zero, J.zero_B, J.zero_B, J.zero_mul, J.zero_B]; ring
        rw [e]
        cases x with
        | aff c d => exact iff_of_false (pow_ne_zero 2 (mul_ne_zero (J.g_ne 0) one_ne_zero)) id
        | mid d => exact iff_of_true (by show (J.g 0 * 0) ^ 2 = 0; ring) trivial
        | tip => exact iff_of_true (by show (J.g 0 * 0) ^ 2 = 0; ring) trivial
      · have : J.ln (.aff a b) = .horiz ((-(J.g 0 / J.g 2) * (J.n b)⁻¹) • b) := by
          show (if a = 0 then _ else _) = _; rw [if_pos ha, if_neg hb]
        rw [this]
        show J.E0 1 a b _ _ _ = 0 ↔ _
        rw [ha, J.orth_b hb]
        cases x with
        | aff c d => show d = (1 * 1 : F) • _ ↔ d = _; rw [mul_one, one_smul]
        | mid d => show d = (1 * 0 : F) • _ ↔ d = _; rw [mul_zero, zero_smul]
        | tip => show J.one = (1 * 0 : F) • _ ↔ False; rw [mul_zero, zero_smul]; exact iff_of_false J.one_ne id
    · have : J.ln (.aff a b) = .slope ((-(J.g 2 / J.g 1) * (J.n a)⁻¹) • J.mul a (J.conj b)) ((-(J.g 0 / J.g 1) * (J.n a)⁻¹) • a) := by
        show (if a = 0 then _ else _) = _; rw [if_neg ha]
      rw [this]
      show J.E0 1 a b _ _ _ = 0 ↔ _
      rw [J.orth_a ha]
      cases x with
      | aff c d => show c = (1 * 1 : F) • _ + _ ↔ c = _ + _; rw [mul_one, one_smul]; exact Iff.rfl
      | mid d => show J.one = (1 * 0 : F) • _ + _ ↔ J.one = _; rw [mul_zero, zero_smul, zero_add]; exact Iff.rfl
      | tip =>
        show 0 = (1 * 0 : F) • _ + J.mul _ J.one ↔ _ = 0
        rw [mul_zero, zero_smul, zero_add, J.mul_one]; exact eq_comm
  | mid b =>
    show J.E0 0 J.one b _ _ _ = 0 ↔ J.on x (.slope _ 0)
    rw [J.orth_a J.one_ne, J.n_one, inv_one, mul_one, mul_one, J.one_mul, zero_mul, zero_smul, zero_add]
    cases x with
    | aff c d => show c = _ ↔ c = 0 + _; rw [zero_add]; exact Iff.rfl
    | mid d => exact Iff.rfl
    | tip => show 0 = J.mul _ J.one ↔ _ = 0; rw [J.mul_one]; exact eq_comm
  | tip =>
    show J.E0 0 0 J.one _ _ _ = 0 ↔ J.on x (.horiz 0)
    rw [J.orth_b J.one_ne, zero_mul, zero_smul]
    cases x with
    | aff c d => exact Iff.rfl
    | mid d => exact Iff.rfl
    | tip => exact iff_of_false J.one_ne id

/-- the point with a given line -/
def pl : JLn C → JPt C
  | .slope m k => if k = 0 then .mid ((-(J.g 1 / J.g 2)) • J.conj m)
      else .aff ((-(J.g 0 / J.g 1) * (J.n k)⁻¹) • k) ((J.g 0 / J.g 2 * (J.n k)⁻¹) • J.mul (J.conj m) k)
  | .horiz d => if d = 0 then .tip else .aff 0 ((-(J.g 0 / J.g 2) * (J.n d)⁻¹) • d)
  | .inf => .aff 0 0

theorem ln_pl (l : JLn C) : J.ln (J.pl l) = l := by
  have g0 := J.g_ne 0
  have g1 := J.g_ne 1
  have g2 := J.g_ne 2
  -- `x ↦ r x / n(x)` is an involution
  have inv : ∀ {x : C} {s : F}, s ≠ 0 → x ≠ 0 → (s * (J.n ((s * (J.n x)⁻¹) • x))⁻¹) • ((s * (J.n x)⁻¹) • x) = x := by
    intro x s hs hx
    have nx := J.n_ne hx
    rw [J.n_smul, smul_smul]
    have : s * ((s * (J.n x)⁻¹) ^ 2 * J.n x)⁻¹ * (s * (J.n x)⁻¹) = 1 := by field_simp
    rw [this, one_smul]
  cases l with
  | slope m k =>
    by_cases hk : k = 0
    · have : J.pl (.slope m k) = .mid ((-(J.g 1 / J.g 2)) • J.conj m) := by show (if k = 0 then _ else _) = _; rw [if_pos hk]
      rw [this, hk]
      show JLn.slope _ 0 = _
      rw [J.conj_smul, J.conj_conj, smul_smul, show -(J.g 2 / J.g 1) * -(J.g 1 / J.g 2) = 1 by field_simp, one_smul]
    · have nk := J.n_ne hk
      have : J.pl (.slope m k) = .aff ((-(J.g 0 / J.g 1) * (J.n k)⁻¹) • k) ((J.g 0 / J.g 2 * (J.n k)⁻¹) • J.mul (J.conj m) k) := by
        show (if k = 0 then _ else _) = _; rw [if_neg hk]
      rw [this]
      have ne : (-(J.g 0 / J.g 1) * (J.n k)⁻¹) • k ≠ 0 :=
        smul_ne_zero (mul_ne_zero (neg_ne_zero.2 (div_ne_zero g0 g1)) (inv_ne_zero nk)) hk
      show (if _ then _ else _) = _
      rw [if_neg ne, inv (neg_ne_zero.2 (div_ne_zero g0 g1)) hk]
      congr 1
      rw [J.n_smul, J.conj_smul, J.conj_mul, J.conj_conj, J.smul_mul, J.mul_smul, J.inv_left', smul_smul, smul_smul, smul_smul]
      have : -(J.g 2 / J.g 1) * ((-(J.g 0 / J.g 1) * (J.n k)⁻¹) ^ 2 * J.n k)⁻¹ * (-(J.g 0 / J.g 1) * (J.n k)⁻¹) *
          (J.g 0 / J.g 2 * (J.n k)⁻¹) * J.n k = 1 := by field_simp
      rw [this, one_smul]
  | horiz d =>
    by_cases hd : d = 0
    · have : J.pl (.horiz d) = .tip := by show (if d = 0 then _ else _) = _; rw [if_pos hd]
      rw [this, hd]; rfl
    · have nd := J.n_ne hd
      have : J.pl (.horiz d) = .aff 0 ((-(J.g 0 / J.g 2) * (J.n d)⁻¹) • d) := by show (if d = 0 then _ else _) = _; rw [if_neg hd]
      rw [this]
      have ne : (-(J.g 0 / J.g 2) * (J.n d)⁻¹) • d ≠ 0 :=
        smul_ne_zero (mul_ne_zero (neg_ne_zero.2 (div_ne_zero g0 g2)) (inv_ne_zero nd)) hd
      show (if (0 : C) = 0 then (if _ then _ else _) else _) = _
      rw [if_pos rfl, if_neg ne, inv (neg_ne_zero.2 (div_ne_zero g0 g2)) hd]
  | inf => show (if (0 : C) = 0 then (if (0 : C) = 0 then _ else _) else _) = _; rw [if_pos rfl, if_pos rfl]

/-- the line through two points -/
def join : JPt C → JPt C → JLn C
  | .aff c d, .aff c' d' => if d = d' then .horiz d else .slope (J.mul (c - c') (J.inv (d - d'))) (c - J.mul (J.mul (c - c') (J.inv (d - d'))) d)
  | .aff c d, .mid e => if e = 0 then .horiz d else .slope (J.inv e) (c - J.mul (J.inv e) d)
  | .mid e, .aff c d => if e = 0 then .horiz d else .slope (J.inv e) (c - J.mul (J.inv e) d)
  | .aff c _, .tip => .slope 0 c
  | .tip, .aff c _ => .slope 0 c
  | _, _ => .inf

theorem on_affmid (c d e : C) : J.on (.aff c d) (J.join (.aff c d) (.mid e)) ∧ J.on (.mid e) (J.join (.aff c d) (.mid e)) ∧
    ∀ l, J.on (.aff c d) l → J.on (.mid e) l → l = J.join (.aff c d) (.mid e) := by
  by_cases he : e = 0
  · have : J.join (.aff c d) (.mid e) = .horiz d := by show (if e = 0 then _ else _) = _; rw [if_pos he]
    rw [this]
    refine ⟨rfl, he, fun l h1 h2 => ?_⟩
    cases l with
    | slope m k => exact absurd (by have h2 : J.one = J.mul m e := h2; rwa [he, J.mul_zero] at h2) J.one_ne
    | horiz f => exact congrArg _ (h1 : d = f).symm
    | inf => exact h1.elim
  · have : J.join (.aff c d) (.mid e) = .slope (J.inv e) (c - J.mul (J.inv e) d) := by show (if e = 0 then _ else _) = _; rw [if_neg he]
    rw [this]
    refine ⟨(sub_add_cancel c _).symm, (J.inv_mul he).symm, fun l h1 h2 => ?_⟩
    cases l with
    | slope m k =>
      have h2 : J.one = J.mul m e := h2
      have h1 : c = k + J.mul m d := h1
      have : m = J.inv e := J.mul_right_cancel he (by rw [← h2, J.inv_mul he])
      rw [← this, h1, add_sub_cancel_right]
    | horiz f => exact absurd h2 he
    | inf => exact h1.elim

theorem on_afftip (c d : C) : J.on (.aff c d) (J.join (.aff c d) .tip) ∧ J.on .tip (J.join (.aff c d) .tip) ∧
    ∀ l, J.on (.aff c d) l → J.on .tip l → l = J.join (.aff c d) .tip := by
  refine ⟨by show c = c + J.mul 0 d; rw [J.zero_mul, add_zero], rfl, fun l h1 h2 => ?_⟩
  cases l with
  | slope m k =>
    have h1 : c = k + J.mul m d := h1
    have h2 : m = 0 := h2
    rw [h2, J.zero_mul, add_zero] at h1
    rw [h1, h2]; rfl
  | horiz f => exact h2.elim
  | inf => exact h1.elim

/-- **Two points lie on exactly one line.** -/
theorem on_join {x y : JPt C} (h : x ≠ y) : J.on x (J.join x y) ∧ J.on y (J.join x y) ∧
    ∀ l, J.on x l → J.on y l → l = J.join x y := by
  cases x with
  | aff c d =>
    cases y with
    | aff c' d' =>
      by_cases hd : d = d'
      · have : J.join (.aff c d) (.aff c' d') = .horiz d := by show (if d = d' then _ else _) = _; rw [if_pos hd]
        rw [this]
        refine ⟨rfl, hd.symm, fun l h1 h2 => ?_⟩
        cases l with
        | slope m k =>
          have h1 : c = k + J.mul m d := h1
          have h2 : c' = k + J.mul m d' := h2
          rw [← hd] at h2 h
          exact absurd (by rw [h1, h2]) h
        | horiz f => exact congrArg _ (h1 : d = f).symm
        | inf => exact h1.elim
      · have hd' : d - d' ≠ 0 := sub_ne_zero.2 hd
        have : J.join (.aff c d) (.aff c' d') = .slope (J.mul (c - c') (J.inv (d - d'))) (c - J.mul (J.mul (c - c') (J.inv (d - d'))) d) := by
          show (if d = d' then _ else _) = _; rw [if_neg hd]
        rw [this]
        refine ⟨(sub_add_cancel c _).symm, ?_, fun l h1 h2 => ?_⟩
        · show c' = c - _ + _
          have := J.mul_inv_mul hd' (c - c')
          rw [J.mul_sub] at this
          rw [sub_add, this]; abel
        · cases l with
          | slope m k =>
            have h1 : c = k + J.mul m d := h1
            have h2 : c' = k + J.mul m d' := h2
            have e : J.mul m (d - d') = c - c' := by rw [J.mul_sub, h1, h2]; abel
            have : m = J.mul (c - c') (J.inv (d - d')) := by rw [← e, J.mul_mul_inv hd']
            rw [← this]
            congr 1
            rw [h1, add_sub_cancel_right]
          | horiz f => exact absurd ((h1 : d = f).trans (h2 : d' = f).symm) hd
          | inf => exact h1.elim
    | mid e => exact J.on_affmid c d e
    | tip => exact J.on_afftip c d
  | mid e =>
    cases y with
    | aff c d => obtain ⟨h1, h2, h3⟩ := J.on_affmid c d e; exact ⟨h2, h1, fun l k1 k2 => h3 l k2 k1⟩
    | mid e' =>
      refine ⟨trivial, trivial, fun l h1 h2 => ?_⟩
      cases l with
      | slope m k =>
        have h1 : J.one = J.mul m e := h1
        have h2 : J.one = J.mul m e' := h2
        have m0 : m ≠ 0 := fun k => J.one_ne (by rw [h1, k, J.zero_mul])
        exact absurd (congrArg _ (J.mul_left_cancel m0 (h1.symm.trans h2))) h
      | horiz f => exact absurd (congrArg _ ((h1 : e = 0).trans (h2 : e' = 0).symm)) h
      | inf => rfl
    | tip =>
      refine ⟨trivial, trivial, fun l h1 h2 => ?_⟩
      cases l with
      | slope m k => exact absurd (by have h1 : J.one = J.mul m e := h1; rwa [(h2 : m = 0), J.zero_mul] at h1) J.one_ne
      | horiz f => exact h2.elim
      | inf => rfl
  | tip =>
    cases y with
    | aff c d => obtain ⟨h1, h2, h3⟩ := J.on_afftip c d; exact ⟨h2, h1, fun l k1 k2 => h3 l k2 k1⟩
    | mid e =>
      refine ⟨trivial, trivial, fun l h1 h2 => ?_⟩
      cases l with
      | slope m k => exact absurd (by have h2 : J.one = J.mul m e := h2; rwa [(h1 : m = 0), J.zero_mul] at h2) J.one_ne
      | horiz f => exact h1.elim
      | inf => rfl
    | tip => exact absurd rfl h

theorem ln_inj {x y : JPt C} (h : J.ln x = J.ln y) : x = y := by
  by_contra k
  obtain ⟨h1, h2, h3⟩ := J.on_join k
  -- the lines of `x` and `y` are the same, so each point orthogonal to `x` is orthogonal to `y`
  have key : ∀ z, J.on x (J.ln z) ↔ J.on y (J.ln z) := fun z => by
    rw [← J.orth_iff, ← J.orth_iff, J.E_symm, J.orth_iff x z, J.E_symm, J.orth_iff y z, h]
  have all : ∀ l, J.on x l ↔ J.on y l := fun l => by rw [← J.ln_pl l]; exact key _
  -- two different lines through `x`
  obtain ⟨l, l', ll, hl, hl'⟩ : ∃ l l', l ≠ l' ∧ J.on x l ∧ J.on x l' := by
    cases x with
    | aff c d => exact ⟨.horiz d, .slope 0 c, by simp, rfl, by show c = c + J.mul 0 d; rw [J.zero_mul, add_zero]⟩
    | mid e =>
      by_cases he : e = 0
      · exact ⟨.inf, .horiz 0, by simp, trivial, he⟩
      · exact ⟨.inf, .slope (J.inv e) 0, by simp, trivial, (J.inv_mul he).symm⟩
    | tip => exact ⟨.inf, .slope 0 0, by simp, trivial, rfl⟩
  exact ll ((h3 l hl ((all l).1 hl)).trans (h3 l' hl' ((all l').1 hl')).symm)

/-- **The plane.** -/
def plane : PointPlane (JPt C) where
  orth x y := J.E x y = 0
  symm {x y} h := by rw [J.E_symm]; exact h
  irrefl x := J.E_self_ne x
  pole x y := J.pl (J.join x y)
  left {x y} h := by rw [J.orth_iff, J.ln_pl]; exact (J.on_join h).1
  right {x y} h := by rw [J.orth_iff, J.ln_pl]; exact (J.on_join h).2.1
  unique {x y z} h h1 h2 := by
    rw [J.orth_iff] at h1 h2
    exact J.ln_inj (((J.on_join h).2.2 _ h1 h2).trans (J.ln_pl _).symm)
  quad := by
    refine ⟨.aff 0 0, .mid 0, .tip, .aff J.one J.one, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
    · rw [J.E_symm, J.orth_iff, J.ln_pl]
      show ¬ J.on .tip (if (0 : C) = 0 then _ else _)
      rw [if_pos rfl]; exact id
    · rw [J.E_symm, J.orth_iff, J.ln_pl]
      show ¬ J.on _ (if (0 : C) = 0 then _ else _)
      rw [if_pos rfl]; exact J.one_ne
    · rw [J.E_symm, J.orth_iff, J.ln_pl]
      show ¬ J.one = 0 + J.mul 0 J.one
      rw [J.zero_mul, add_zero]; exact J.one_ne
    · rw [J.E_symm, J.orth_iff, J.ln_pl]
      exact id

end JData

end ChainLaw
