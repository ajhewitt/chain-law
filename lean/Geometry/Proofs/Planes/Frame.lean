import Geometry.Proofs.Planes.JAssoc
import Geometry.Proofs.Planes.JLattice
import Geometry.Proofs.Planes.JScalars

/-!
# Every plane with a transition probability has octonion coordinates in which a given frame is the
standard one

By `Geometry.planes` the points of an orthocomplemented projective plane with a transition probability are points of
`ℝP²`, `ℂP²`, `ℍP²` or `𝕆P²`.  The plane `𝕆P²` contains the other three, so in all cases the points have
coordinates `(1, a, b)`, `(0, 1, b)`, `(0, 0, 1)` over the octonions, and three given points that exclude one
another can be taken to `(1, 0, 0)`, `(0, 1, 0)`, `(0, 0, 1)`.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace Quaternion RightActions

universe u v

namespace ChainLaw

/-! ### The octonions as a composition algebra -/

/-- a real algebra in which lengths multiply, as a composition algebra -/
def LengthMul.toCompAlg {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : LengthMul E) : CompAlg ℝ E where
  mul := D.mul
  one := D.one
  B := LinearMap.mk₂ ℝ (fun x y => ⟪x, y⟫_ℝ) inner_add_left (fun r x y => real_inner_smul_left x y r) inner_add_right
    (fun r x y => real_inner_smul_right x y r)
  symm x y := real_inner_comm y x
  one_mul := D.one_mul
  mul_one := D.mul_one
  norm_mul x y := by
    show ⟪D.mul x y, D.mul x y⟫_ℝ = ⟪x, x⟫_ℝ * ⟪y, y⟫_ℝ
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, D.norm_mul, mul_pow]
  aniso x h := inner_self_eq_zero.1 (h : ⟪x, x⟫_ℝ = 0)
  one_ne h := by have := D.norm_one; rw [h, norm_zero] at this; exact zero_ne_one this
  two := two_ne_zero

theorem LengthMul.toCompAlg_n {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : LengthMul E) (x : E) :
    D.toCompAlg.n x = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x

/-- positive coefficients -/
def CompAlg.toData {E : Type v} [AddCommGroup E] [Module ℝ E] (A : CompAlg ℝ E) (pos : ∀ x, 0 ≤ A.n x) (g : Fin 3 → ℝ) (hg : ∀ i, 0 < g i) :
    JData ℝ E where
  toCompAlg := A
  g := g
  form v h := by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hg i).le (pos (v i))).1 h
    funext i
    exact A.aniso _ ((mul_eq_zero.1 (this i (Finset.mem_univ i))).resolve_left (hg i).ne')

/-- **The octonion plane in coordinates**: `C = 𝕆` and `Γ = 1` -/
def octData : JData ℝ Oct := Oct.num.toCompAlg.toData (fun x => by rw [LengthMul.toCompAlg_n]; positivity) (fun _ => 1) (fun _ => one_pos)

theorem octData_n (x : Oct) : octData.n x = ‖x‖ ^ 2 := LengthMul.toCompAlg_n _ x

namespace JData

variable {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C] (J : JData F C)

/-- the trace form at two points, from their coordinates -/
def T (x y : JPt C) : F := J.E x y / (J.q x * J.q y)

theorem T_eq (x y : JPt C) : J.T x y = J.tr (J.jordan (J.mat x) (J.mat y)) := (J.tr_mat x y).symm

theorem T_zero (x y : JPt C) : J.T x y = 0 ↔ J.E x y = 0 := by rw [T_eq, tr_zero_iff]

/-- **A triple `(r, a, b)` with a scalar `r` belongs to a point.** -/
theorem exists_norm (r₀ : F) (a b : C) (h : r₀ ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0) : ∃ (x : JPt C) (l : F), l ≠ 0 ∧
    (∀ s c d, J.E0 r₀ a b s c d = l * J.E0 (r x) (J.a x) (J.b x) s c d) ∧ J.q0 r₀ a b = l * J.q x ∧
    ((a = 0 ∧ b = 0) → x = .aff 0 0) ∧ ((r₀ = 0 ∧ b = 0) → x = .mid 0) ∧ ((r₀ = 0 ∧ a = 0) → x = .tip) ∧ (r₀ = 1 → x = .aff a b) := by
  by_cases hr : r₀ = 0
  · by_cases ha : a = 0
    · have hb : b ≠ 0 := by rcases h with h | h | h; exacts [absurd hr h, absurd ha h, h]
      refine ⟨.tip, J.n b, J.n_ne hb, fun s c d => ?_, ?_, fun k => absurd k.2 hb, fun k => absurd k.2 hb, fun _ => rfl,
        fun k => absurd (k.symm.trans hr) one_ne_zero⟩
      · show _ = _ * J.E0 0 0 J.one s c d
        unfold E0
        rw [hr, ha, J.n_zero, J.zero_mul, J.zero_mul, J.zero_B, J.zero_B, J.n_one]; ring
      · show _ = _ * J.q0 0 0 J.one
        unfold q0; rw [hr, ha, J.n_zero, J.n_one]; ring
    · have na := J.n_ne ha
      refine ⟨.mid (J.mul b (J.inv a)), J.n a, na, fun s c d => ?_, ?_, fun k => absurd k.1 ha, fun k => ?_, fun k => absurd k.2 ha,
        fun k => absurd (k.symm.trans hr) one_ne_zero⟩
      · show _ = _ * J.E0 0 J.one (J.mul b (J.inv a)) s c d
        have e : J.conj (J.mul b (J.inv a)) = (J.n a)⁻¹ • J.mul a (J.conj b) := by
          unfold CompAlg.inv; rw [J.mul_smul, J.conj_smul, J.conj_mul, J.conj_conj]
        have n1 : J.n (J.mul b (J.inv a)) = J.n b * (J.n a)⁻¹ := by
          unfold CompAlg.inv; rw [J.mul_smul, J.n_smul, J.n_mul, J.n_conj]; field_simp
        unfold E0
        rw [hr, e, J.one_mul, J.B_smul, n1, J.n_one]
        field_simp; ring
      · show _ = _ * J.q0 0 J.one (J.mul b (J.inv a))
        have n1 : J.n (J.mul b (J.inv a)) = J.n b * (J.n a)⁻¹ := by
          unfold CompAlg.inv; rw [J.mul_smul, J.n_smul, J.n_mul, J.n_conj]; field_simp
        unfold q0; rw [hr, n1, J.n_one]; field_simp; ring
      · rw [k.2, J.zero_mul]
  · refine ⟨.aff (r₀⁻¹ • a) (r₀⁻¹ • b), r₀ ^ 2, pow_ne_zero 2 hr, fun s c d => ?_, ?_, fun k => ?_, fun k => absurd k.1 hr, fun k => absurd k.1 hr,
      fun k => by rw [k, inv_one, one_smul, one_smul]⟩
    · show _ = _ * J.E0 1 (r₀⁻¹ • a) (r₀⁻¹ • b) s c d
      unfold E0
      rw [J.conj_smul, J.smul_mul, J.mul_smul, J.n_smul, J.n_smul, J.B_smul, J.B_smul, J.B_smul, J.B_smul]
      field_simp
    · show _ = _ * J.q0 1 (r₀⁻¹ • a) (r₀⁻¹ • b)
      unfold q0; rw [J.n_smul, J.n_smul]; field_simp
    · rw [k.1, k.2, smul_zero]

/-- the trace form from any triples of the two points -/
theorem T_of_norm {r₀ : F} {a b : C} {x : JPt C} {l : F} (hl : l ≠ 0) (h1 : ∀ s c d, J.E0 r₀ a b s c d = l * J.E0 (r x) (J.a x) (J.b x) s c d)
    (h2 : J.q0 r₀ a b = l * J.q x) {s₀ : F} {c d : C} {y : JPt C} {m : F} (hm : m ≠ 0)
    (k1 : ∀ s c' d', J.E0 s₀ c d s c' d' = m * J.E0 (r y) (J.a y) (J.b y) s c' d') (k2 : J.q0 s₀ c d = m * J.q y) :
    J.T x y = J.E0 r₀ a b s₀ c d / (J.q0 r₀ a b * J.q0 s₀ c d) := by
  have e : J.E0 r₀ a b s₀ c d = l * m * J.E x y := by
    rw [h1, J.E0_symm, k1, J.E0_symm]
    show l * (m * J.E x y) = _
    ring
  have q1 := J.q_ne x
  have q2 := J.q_ne y
  unfold T
  rw [e, h2, k2]; field_simp

end JData

/-! ### The associative algebras in the octonions -/

section Into

variable {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] (G : LengthMul.Into (A := K) (· * ·) star 1 Oct.num)

/-- a subalgebra of the octonions as a composition algebra -/
def intoAlg (G : LengthMul.Into (A := K) (· * ·) star 1 Oct.num) : CompAlg ℝ K where
  mul := LinearMap.mul ℝ K
  one := 1
  B := LinearMap.mk₂ ℝ (fun x y => ⟪G.f x, G.f y⟫_ℝ) (fun x y z => by rw [map_add, inner_add_left]) (fun r x y => by rw [map_smul, real_inner_smul_left]; rfl)
    (fun x y z => by rw [map_add, inner_add_right]) (fun r x y => by rw [map_smul, real_inner_smul_right]; rfl)
  symm x y := real_inner_comm (G.f y) (G.f x)
  one_mul := one_mul
  mul_one := mul_one
  norm_mul x y := by
    show ⟪G.f (x * y), G.f (x * y)⟫_ℝ = ⟪G.f x, G.f x⟫_ℝ * ⟪G.f y, G.f y⟫_ℝ
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, G.f.norm_map, G.f.norm_map, G.f.norm_map, norm_mul, mul_pow]
  aniso x h := G.f.injective (((inner_self_eq_zero (𝕜 := ℝ)).1 h).trans (map_zero _).symm)
  one_ne := one_ne_zero
  two := two_ne_zero

omit [Scalars K] in
theorem intoAlg_n (x : K) : (intoAlg G).n x = ‖x‖ ^ 2 := by
  show ⟪G.f x, G.f x⟫_ℝ = _
  rw [real_inner_self_eq_norm_sq, G.f.norm_map]

/-- its plane, with `Γ = 1` -/
def intoData (G : LengthMul.Into (A := K) (· * ·) star 1 Oct.num) : JData ℝ K := (intoAlg G).toData (fun x => by rw [intoAlg_n]; positivity) (fun _ => 1) (fun _ => one_pos)

omit [Scalars K] in
theorem intoData_ring : (intoData G).IsRing where
  mul _ _ := rfl
  one := rfl
  conj x := by
    refine G.f.injective ?_
    show G.f ((2 * ⟪G.f x, G.f 1⟫_ℝ) • (1 : K) - x) = G.f (star x)
    rw [G.map_conj, map_sub, map_smul, G.map_one]; rfl

/-- the points of the smaller plane in the octonion plane -/
def intoPt (G : LengthMul.Into (A := K) (· * ·) star 1 Oct.num) : JPt K → JPt Oct
  | .aff a b => .aff (G.f a) (G.f b)
  | .mid b => .mid (G.f b)
  | .tip => .tip

omit [Scalars K] in
theorem intoPt_T (x y : JPt K) : octData.T (intoPt G x) (intoPt G y) = (intoData G).T x y := by
  have n1 : ∀ a, octData.n (G.f a) = (intoData G).n a := fun a => rfl
  have B1 : ∀ a b, octData.B (G.f a) (G.f b) = (intoData G).B a b := fun a b => rfl
  have m1 : ∀ a b, octData.mul (G.f a) (octData.conj (G.f b)) = G.f ((intoData G).mul a ((intoData G).conj b)) := fun a b => by
    rw [(intoData_ring G).mul, (intoData_ring G).conj, G.map_mul, G.map_conj]; rfl
  have one : octData.one = G.f (intoData G).one := G.map_one.symm
  have ra : ∀ x, octData.a (intoPt G x) = G.f ((intoData G).a x) := fun x => by
    cases x with
    | aff a b => rfl
    | mid b => exact one
    | tip => exact (map_zero G.f).symm
  have rb : ∀ x, octData.b (intoPt G x) = G.f ((intoData G).b x) := fun x => by
    cases x with
    | aff a b => rfl
    | mid b => rfl
    | tip => exact one
  have rr : ∀ x, (JData.r (intoPt G x) : ℝ) = JData.r x := fun x => by cases x <;> rfl
  have e : octData.E (intoPt G x) (intoPt G y) = (intoData G).E x y := by
    unfold JData.E JData.E0
    rw [ra, ra, rb, rb, rr, rr, m1, m1, B1, B1, B1, n1, n1, n1, n1]; rfl
  have q : ∀ x, octData.q (intoPt G x) = (intoData G).q x := fun x => by
    unfold JData.q JData.q0
    rw [ra, rb, rr, n1, n1]; rfl
  unfold JData.T
  rw [e, q, q]

omit [Scalars K] in
/-- a nonzero vector and its point -/
theorem exists_point {v : Fin 3 → K} (hv : v ≠ 0) : ∃ (x : JPt K) (k : K), k ≠ 0 ∧ (intoData G).vec x = v <• k := by
  obtain ⟨x, hx⟩ := (JData.toLine_bij (intoData_ring G)).2 (line K v hv)
  obtain ⟨k, hk, e⟩ := line_eq (JData.vec_ne_zero (J := intoData G) x) hv hx
  exact ⟨x, k, hk, e⟩

end Into

/-! ### The coordinates -/

namespace Ortho.IsPlane

variable {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L}

/-- **Coordinates in which a given frame is the standard one.**  Either they lie in a real associative algebra
    (`ℝ`, `ℂ` or `ℍ`), or they are octonions, and then the points are dense in the octonion plane. -/
theorem exists_coordinates (h : O.IsPlane) {p : Point L → L → ℝ} (hp : O.IsTransition p) {a b c : Point L}
    (ab : a.1 ≤ O.perp b.1) (ac : a.1 ≤ O.perp c.1) (bc : b.1 ≤ O.perp c.1) :
    (∃ (C₀ : Type) (_ : AddCommGroup C₀) (_ : Module ℝ C₀) (_ : FiniteDimensional ℝ C₀) (J : JData ℝ C₀),
      (∀ x y z, J.mul (J.mul x y) z = J.mul x (J.mul y z)) ∧ (∀ x, x ≠ 0 → 0 < J.n x) ∧ (∀ i, J.g i = 1) ∧
      ∃ Φ : Point L → JPt C₀, (∀ x y, p x y.1 = J.T (Φ x) (Φ y)) ∧ Φ a = .aff 0 0 ∧ Φ b = .mid 0 ∧ Φ c = .tip) ∨
    ∃ Φ : Point L → JPt Oct, ((∀ x y, p x y.1 = octData.T (Φ x) (Φ y)) ∧ Φ a = .aff 0 0 ∧ Φ b = .mid 0 ∧ Φ c = .tip) ∧
      ∀ (q : JPt Oct) (ε : ℝ), 0 < ε → ∃ x, 1 - ε < octData.T (Φ x) q := by
  obtain ⟨T, hT⟩ := h.exists_table hp
  have orth : ∀ x y : Point L, T.p x y = 0 ↔ h.points.orth x y := fun x y => by
    rw [hT]; exact hp.zero_iff x y.1
  -- the probabilities of the three points add up to one
  have sum : ∀ x, T.p x a + T.p x b + T.p x c = 1 := by
    intro x
    by_contra k
    obtain ⟨le, -, ex⟩ := T.rem x [c, b, a] (T.triple ((orth _ _).2 (h.points.symm bc))
      ((orth _ _).2 (h.points.symm ac)) ((orth _ _).2 (h.points.symm ab)))
    obtain ⟨s, hs, -⟩ := ex (lt_of_le_of_ne le fun e => k (by
      simp only [Table.sum_cons, Table.sum_nil] at e; linarith))
    have sa := (orth _ _).1 (hs a (by simp))
    have sb := (orth _ _).1 (hs b (by simp))
    have sc := (orth _ _).1 (hs c (by simp))
    have nab := h.points.ne_of_orth ab
    have e1 := h.points.unique nab sa sb
    have e2 := h.points.unique nab (h.points.symm ac) (h.points.symm bc)
    rw [e1, ← e2] at sc
    exact h.points.irrefl _ sc
  have rays : ∀ {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] [FiniteDimensional ℝ K]
      (_ : LengthMul.Into (A := K) (· * ·) star 1 Oct.num), T.Rays K →
      ∃ (C₀ : Type) (_ : AddCommGroup C₀) (_ : Module ℝ C₀) (_ : FiniteDimensional ℝ C₀) (J : JData ℝ C₀),
        (∀ x y z, J.mul (J.mul x y) z = J.mul x (J.mul y z)) ∧ (∀ x, x ≠ 0 → 0 < J.n x) ∧ (∀ i, J.g i = 1) ∧
        ∃ Φ : Point L → JPt C₀, (∀ x y, p x y.1 = J.T (Φ x) (Φ y)) ∧ Φ a = .aff 0 0 ∧ Φ b = .mid 0 ∧ Φ c = .tip := by
    intro K _ _ _ _ _ G ⟨H, _, _, _, R, ψ, V⟩
    obtain ⟨v, v1, v2, v3⟩ := V.coords (a := ![a, b, c]) (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first
        | exact absurd rfl hij
        | exact (orth _ _).2 ab
        | exact (orth _ _).2 ac
        | exact (orth _ _).2 bc
        | exact (orth _ _).2 (h.points.symm ab)
        | exact (orth _ _).2 (h.points.symm ac)
        | exact (orth _ _).2 (h.points.symm bc)) (fun x => by
          rw [Fin.sum_univ_three]; exact sum x)
    have ne : ∀ x, v x ≠ 0 := fun x k => by
      have := v1 x
      rw [k] at this
      exact zero_ne_one (((std K (Fin 3)).zero_left _).symm.trans this)
    choose Ψ k hk hΨ using fun x => exists_point G (ne x)
    have gr := intoData_ring G
    have form : ∀ u w : Fin 3 → K, (JData.herm gr).form u w = (std K (Fin 3)).form u w := fun u w => by
      show ∑ i, (1 : ℝ) • (star (u i) * w i) = ∑ i, star (u i) * w i
      simp only [one_smul]
    have val : ∀ x y, p x y.1 = (intoData G).T (Ψ x) (Ψ y) := by
      intro x y
      have qv : ∀ x, (intoData G).q (Ψ x) = ‖k x‖ ^ 2 := by
        intro x
        have e1 : ((intoData G).q (Ψ x)) ^ 2 = (‖k x‖ ^ 2) ^ 2 := by
          rw [← JData.E_self, JData.E_form gr, hΨ, form, (std K (Fin 3)).smul_right, (std K (Fin 3)).smul_left]
          have e2 : (std K (Fin 3)).form (v x) (v x) = 1 := v1 x
          rw [e2, mul_one]
          show (intoAlg G).n _ = _
          rw [intoAlg_n, norm_mul, Scalars.norm_star, ← pow_two]
        have p1 : 0 ≤ (intoData G).q (Ψ x) := by
          rw [JData.q_sum]
          refine Finset.sum_nonneg fun i _ => ?_
          show 0 ≤ (1 : ℝ) * (intoAlg G).n _
          rw [intoAlg_n]; positivity
        exact (sq_eq_sq₀ p1 (by positivity)).1 e1
      have E1 : (intoData G).E (Ψ x) (Ψ y) = ‖k x‖ ^ 2 * ‖k y‖ ^ 2 * T.p x y := by
        rw [JData.E_form gr, hΨ, hΨ, form, (std K (Fin 3)).smul_right, (std K (Fin 3)).smul_left, ← v2]
        show (intoAlg G).n _ = _
        rw [intoAlg_n, norm_mul, norm_mul, Scalars.norm_star]; ring
      have n1 := norm_ne_zero_iff.2 (hk x)
      have n2 := norm_ne_zero_iff.2 (hk y)
      unfold JData.T
      rw [E1, qv, qv, ← hT]; field_simp
    -- the frame
    have co : ∀ i j, i ≠ j → (intoData G).vec (Ψ (![a, b, c] i)) j = 0 := fun i j ij => by
      rw [hΨ]; show v _ j * _ = 0; rw [v3 i j ij, zero_mul]
    have o : (intoData G).one ≠ 0 := (intoData G).one_ne
    have fa : Ψ a = .aff 0 0 := by
      have c1 := co 0 1 (by decide); have c2 := co 0 2 (by decide)
      change (intoData G).vec (Ψ a) 1 = 0 at c1; change (intoData G).vec (Ψ a) 2 = 0 at c2
      cases hh : Ψ a with
      | aff u w => rw [hh] at c1 c2; rw [show u = 0 from c1, show w = 0 from c2]
      | mid w => rw [hh] at c1; exact absurd c1 o
      | tip => rw [hh] at c2; exact absurd c2 o
    have fb : Ψ b = .mid 0 := by
      have c1 := co 1 0 (by decide); have c2 := co 1 2 (by decide)
      change (intoData G).vec (Ψ b) 0 = 0 at c1; change (intoData G).vec (Ψ b) 2 = 0 at c2
      cases hh : Ψ b with
      | aff u w => rw [hh] at c1; have c1 : (1 : ℝ) • (intoData G).one = 0 := c1; rw [one_smul] at c1; exact absurd c1 o
      | mid w => rw [hh] at c2; rw [show w = 0 from c2]
      | tip => rw [hh] at c2; exact absurd c2 o
    have fc : Ψ c = .tip := by
      have c1 := co 2 0 (by decide); have c2 := co 2 1 (by decide)
      change (intoData G).vec (Ψ c) 0 = 0 at c1; change (intoData G).vec (Ψ c) 1 = 0 at c2
      cases hh : Ψ c with
      | aff u w => rw [hh] at c1; have c1 : (1 : ℝ) • (intoData G).one = 0 := c1; rw [one_smul] at c1; exact absurd c1 o
      | mid w => rw [hh] at c2; exact absurd c2 o
      | tip => rfl
    refine ⟨K, inferInstance, inferInstance, inferInstance, intoData G, fun x y z => mul_assoc x y z, fun x hx => ?_, fun _ => rfl, Ψ, val, fa, fb, fc⟩
    show 0 < (intoAlg G).n x
    rw [intoAlg_n]; have := norm_pos_iff.2 hx; positivity
  rcases T.kinds_frame (a := b) (b := c) (c := a) ((orth _ _).2 bc) ((orth _ _).2 (h.points.symm ab)) ((orth _ _).2 (h.points.symm ac))
    with k | k | k | ⟨⟨t, α, β, n, e, ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩, dense⟩, -⟩
  · exact Or.inl (rays (LengthMul.reals Oct.num) k)
  · exact Or.inl (rays Oct.exists_complex.choose k)
  · exact Or.inl (rays Oct.quat k)
  · have ne : ∀ x, t x ≠ 0 ∨ α x ≠ 0 ∨ β x ≠ 0 := by
      intro x
      by_contra k
      push Not at k
      have := n x
      rw [k.1, k.2.1, k.2.2, norm_zero] at this; norm_num at this
    choose Φ l hl h1 h2 h3 h4 h5 _ using fun x => octData.exists_norm (t x) (α x) (β x) (ne x)
    have q1 : ∀ x, octData.q0 (t x) (α x) (β x) = 1 := fun x => by
      unfold JData.q0
      rw [octData_n, octData_n]
      show 1 * _ + 1 * _ + 1 * _ = _
      rw [one_mul, one_mul, one_mul, n]
    -- the trace form of rays
    have ray : ∀ (t s : ℝ) (α β γ δ : Oct) (h : t ^ 2 + ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (h' : s ^ 2 + ‖γ‖ ^ 2 + ‖δ‖ ^ 2 = 1),
        (OP2.ray t α β h).p (OP2.ray s γ δ h') = octData.E0 t α β s γ δ := by
      intro t s α β γ δ h h'
      rw [OP2.ray_p]
      unfold JData.E0
      rw [octData_n, octData_n, octData_n, octData_n]
      show _ = (1 * t * s) ^ 2 + 1 ^ 2 * _ + 1 ^ 2 * _ + 2 * (1 * 1 * _ * ⟪α, γ⟫_ℝ) + 2 * (1 * 1 * _ * ⟪β, δ⟫_ℝ) +
        2 * (1 * 1 * ⟪Oct.num.mul α (Oct.num.conj β), Oct.num.mul γ (Oct.num.conj δ)⟫_ℝ)
      ring
    refine Or.inr ⟨Φ, ⟨fun x y => ?_, h3 a ⟨a1, a2⟩, h4 b ⟨b1, b2⟩, h5 c ⟨c1, c2⟩⟩, fun q ε hε => ?_⟩
    · rw [octData.T_of_norm (hl x) (h1 x) (h2 x) (hl y) (h1 y) (h2 y), q1, q1, ← hT, e, ray, one_mul, div_one]
    · -- the points with a value near one are an open set
      have qp : 0 < octData.q q := by
        rw [JData.q_sum]
        have : ∀ i, 0 ≤ octData.g i * octData.n (octData.vec q i) := fun i => by
          show 0 ≤ (1 : ℝ) * _
          rw [octData_n]; positivity
        refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => this i) ?_
        rw [← JData.q_sum]; exact (octData.q_ne q).symm
      have np : 0 < √(octData.q q) := Real.sqrt_pos.2 qp
      have nn : √(octData.q q) ^ 2 = octData.q q := Real.sq_sqrt qp.le
      set k := (√(octData.q q))⁻¹ with hk
      have kk : k ^ 2 * octData.q q = 1 := by rw [hk, inv_pow, nn, inv_mul_cancel₀ qp.ne']
      have e2 : ∀ (r : ℝ) (a b : Oct), octData.q0 (k * r) (k • a) (k • b) = k ^ 2 * octData.q0 r a b := fun r a b => by
        unfold JData.q0; rw [octData.n_smul, octData.n_smul]; ring
      have nq : (k * JData.r q) ^ 2 + ‖k • octData.a q‖ ^ 2 + ‖k • octData.b q‖ ^ 2 = 1 := by
        have : octData.q0 (k * JData.r q) (k • octData.a q) (k • octData.b q) = 1 := (e2 _ _ _).trans kk
        unfold JData.q0 at this
        rw [octData_n, octData_n] at this
        change 1 * _ + 1 * _ + 1 * _ = (1 : ℝ) at this
        rwa [one_mul, one_mul, one_mul] at this
      let Q : OP2 := OP2.ray (k * JData.r q) (k • octData.a q) (k • octData.b q) nq
      have cont : Continuous fun X : OP2 => X.p Q := by
        unfold OP2.p
        have cx : Continuous fun X : OP2 => X.x := continuous_induced_dom
        exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          ((continuous_apply j).comp ((continuous_apply i).comp cx)).inner continuous_const
      have QQ : Q.p Q = 1 := by rw [← OP2.table_p]; exact OP2.table.self Q
      obtain ⟨x, hx⟩ := dense.exists_mem_open (isOpen_lt continuous_const cont) (s := {X : OP2 | 1 - ε < X.p Q}) ⟨Q, by
        show 1 - ε < Q.p Q; rw [QQ]; linarith⟩
      refine ⟨x, ?_⟩
      have hx : 1 - ε < (OP2.ray (t x) (α x) (β x) (n x)).p Q := hx
      have val : (OP2.ray (t x) (α x) (β x) (n x)).p Q = octData.T (Φ x) q := by
        rw [ray]
        have e3 : ∀ (r : ℝ) (a b : Oct) (s : ℝ) (c d : Oct), octData.E0 r a b (k * s) (k • c) (k • d) = k ^ 2 * octData.E0 r a b s c d := fun r a b s c d => by
          unfold JData.E0
          rw [octData.n_smul, octData.n_smul, octData.B_smul', octData.B_smul', octData.conj_smul, octData.smul_mul, octData.mul_smul, octData.B_smul',
            octData.B_smul']; ring
        rw [e3, h1 x]
        unfold JData.T
        have : octData.q (Φ x) = (l x)⁻¹ := by
          have := h2 x
          rw [q1] at this
          exact (eq_inv_of_mul_eq_one_right this.symm)
        rw [this]
        have k2 : k ^ 2 = (octData.q q)⁻¹ := eq_inv_of_mul_eq_one_left kk
        rw [k2]
        have := hl x; have := qp.ne'
        show _ = octData.E (Φ x) q / _
        field_simp; rfl
      rwa [val] at hx

end Ortho.IsPlane

end ChainLaw
