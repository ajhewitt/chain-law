import Geometry.Proofs.Planes.Frame

/-!
# The unit point

A point `(1, u, w)` with `u, w ≠ 0` can be taken to `(1, 1, 1)`, if the product of the composition algebra is
changed to `x ⋆ y = ((x (ū (y w̄))) w)/(n(u) n(w))`, with the unit `u` and the norm `n/n(u)`, and `Γ` to
`diag(γ₁, γ₂ n(u), γ₃ n(w))`.  This is again a composition algebra, and the numbers of the plane stay the same.
-/

set_option autoImplicit false

noncomputable section

universe u v

namespace ChainLaw

variable {F : Type u} {C : Type v} [Field F] [AddCommGroup C] [Module F C]

namespace CompAlg

variable (A : CompAlg F C) {u w : C} (hu : u ≠ 0) (hw : w ≠ 0)

/-- **The algebra with the unit `u`** -/
def isotope : CompAlg F C where
  mul := LinearMap.mk₂ F (fun x y => (A.n u * A.n w)⁻¹ • A.mul (A.mul x (A.mul (A.conj u) (A.mul y (A.conj w)))) w)
    (fun x x' y => by simp only [A.add_mul, smul_add]) (fun r x y => by simp only [A.smul_mul]; rw [smul_comm])
    (fun x y y' => by simp only [A.add_mul, A.mul_add, smul_add]) (fun r x y => by simp only [A.smul_mul, A.mul_smul]; rw [smul_comm])
  one := u
  B := (A.n u)⁻¹ • A.B
  symm x y := by show (A.n u)⁻¹ * A.B x y = (A.n u)⁻¹ * A.B y x; rw [A.symm]
  one_mul y := by
    have h1 := A.n_ne hu; have h2 := A.n_ne hw
    show (A.n u * A.n w)⁻¹ • A.mul (A.mul u (A.mul (A.conj u) (A.mul y (A.conj w)))) w = y
    rw [A.inv_left', A.smul_mul, A.inv_right', smul_smul, smul_smul, _root_.mul_assoc, inv_mul_cancel₀ (mul_ne_zero h1 h2), one_smul]
  mul_one x := by
    have h1 := A.n_ne hu; have h2 := A.n_ne hw
    show (A.n u * A.n w)⁻¹ • A.mul (A.mul x (A.mul (A.conj u) (A.mul u (A.conj w)))) w = x
    rw [A.inv_left, A.mul_smul, A.smul_mul, A.inv_right', smul_smul, smul_smul, _root_.mul_assoc, inv_mul_cancel₀ (mul_ne_zero h1 h2), one_smul]
  norm_mul x y := by
    have h1 := A.n_ne hu; have h2 := A.n_ne hw
    show (A.n u)⁻¹ * A.n ((A.n u * A.n w)⁻¹ • A.mul (A.mul x (A.mul (A.conj u) (A.mul y (A.conj w)))) w) = (A.n u)⁻¹ * A.n x * ((A.n u)⁻¹ * A.n y)
    rw [A.n_smul, A.n_mul, A.n_mul, A.n_mul, A.n_mul, A.n_conj, A.n_conj]
    field_simp
  aniso x h := A.aniso x ((mul_eq_zero.1 (h : (A.n u)⁻¹ * A.B x x = 0)).resolve_left (inv_ne_zero (A.n_ne hu)))
  one_ne := hu
  two := A.two

theorem isotope_n (x : C) : (A.isotope hu hw).n x = (A.n u)⁻¹ * A.n x := rfl

theorem isotope_B (x y : C) : (A.isotope hu hw).B x y = (A.n u)⁻¹ * A.B x y := rfl

/-- the change of the third coordinate -/
def shift (z : C) : C := (A.n u)⁻¹ • A.mul (A.mul w (A.conj ((A.isotope hu hw).conj z))) u

/-- the change back -/
def unshift (b : C) : C := (A.isotope hu hw).conj (A.conj ((A.n w)⁻¹ • A.mul (A.conj w) (A.mul b (A.conj u))))

theorem shift_unshift (b : C) : A.shift hu hw (A.unshift hu hw b) = b := by
  have h1 := A.n_ne hu; have h2 := A.n_ne hw
  unfold shift unshift
  rw [(A.isotope hu hw).conj_conj, A.conj_conj, A.mul_smul, A.inv_left', smul_smul, inv_mul_cancel₀ h2, one_smul, A.inv_right', smul_smul,
    inv_mul_cancel₀ h1, one_smul]

theorem unshift_w : A.unshift hu hw w = u := by
  have h2 := A.n_ne hw
  unfold unshift
  rw [A.inv_left, smul_smul, inv_mul_cancel₀ h2, one_smul, A.conj_conj]
  exact (A.isotope hu hw).conj_one

theorem unshift_zero : A.unshift hu hw 0 = 0 := by
  unfold unshift
  rw [A.zero_mul, A.mul_zero, smul_zero, A.conj_zero, (A.isotope hu hw).conj_zero]

theorem shift_B (x y : C) : A.B (A.shift hu hw x) (A.shift hu hw y) = A.n w * (A.isotope hu hw).B x y := by
  have h1 := A.n_ne hu
  unfold shift
  rw [A.B_smul, A.B_smul', A.B_right, A.B_left, A.conj_BB, ← (A.isotope hu hw).conj_BB x y, isotope_B]
  field_simp

/-- the product with a conjugate in the new algebra -/
theorem isotope_mul_conj (x z : C) : (A.isotope hu hw).mul x ((A.isotope hu hw).conj z) = (A.n w)⁻¹ • A.mul (A.mul x (A.conj (A.shift hu hw z))) w := by
  have e : A.conj (A.shift hu hw z) = (A.n u)⁻¹ • A.mul (A.conj u) (A.mul ((A.isotope hu hw).conj z) (A.conj w)) := by
    unfold shift; rw [A.conj_smul, A.conj_mul, A.conj_mul, A.conj_conj]
  rw [e, A.mul_smul, A.smul_mul, smul_smul]
  show (A.n u * A.n w)⁻¹ • A.mul (A.mul x (A.mul (A.conj u) (A.mul ((A.isotope hu hw).conj z) (A.conj w)))) w = _
  rw [_root_.mul_inv, mul_comm]

theorem isotope_mul_conj_B (x z x' z' : C) : (A.isotope hu hw).B ((A.isotope hu hw).mul x ((A.isotope hu hw).conj z))
    ((A.isotope hu hw).mul x' ((A.isotope hu hw).conj z')) =
      (A.n u * A.n w)⁻¹ * A.B (A.mul x (A.conj (A.shift hu hw z))) (A.mul x' (A.conj (A.shift hu hw z'))) := by
  have h1 := A.n_ne hu; have h2 := A.n_ne hw
  rw [isotope_mul_conj, isotope_mul_conj, isotope_B, A.B_smul, A.B_smul', A.B_right]
  field_simp

end CompAlg

namespace JData

variable (J : JData F C) {u w : C} (hu : u ≠ 0) (hw : w ≠ 0)

/-- **The data with the unit point `(1, u, w)`** -/
def isotope : JData F C where
  toCompAlg := J.toCompAlg.isotope hu hw
  g := ![J.g 0, J.g 1 * J.n u, J.g 2 * J.n w]
  form v h := by
    have h1 := J.n_ne hu; have h2 := J.n_ne hw
    have iu : J.n (J.inv u) = (J.n u)⁻¹ := by
      unfold CompAlg.inv; rw [J.n_smul, J.n_conj]; field_simp
    rw [Fin.sum_univ_three] at h
    have h : J.g 0 * ((J.n u)⁻¹ * J.n (v 0)) + J.g 1 * J.n u * ((J.n u)⁻¹ * J.n (v 1)) + J.g 2 * J.n w * (J.toCompAlg.isotope hu hw).B (v 2) (v 2) = 0 := h
    have := J.form ![J.mul (v 0) (J.inv u), v 1, J.toCompAlg.shift hu hw (v 2)] (by
      rw [Fin.sum_univ_three]
      show J.g 0 * J.n (J.mul (v 0) (J.inv u)) + J.g 1 * J.n (v 1) + J.g 2 * J.B (J.toCompAlg.shift hu hw (v 2)) (J.toCompAlg.shift hu hw (v 2)) = 0
      rw [J.n_mul, iu, J.shift_B, ← h]
      field_simp)
    -- the three coordinates vanish
    have e0 : J.mul (v 0) (J.inv u) = 0 := congrFun this 0
    have e1 : v 1 = 0 := congrFun this 1
    have e2 : J.toCompAlg.shift hu hw (v 2) = 0 := congrFun this 2
    have e3 : v 2 = 0 := by
      have := J.shift_B hu hw (v 2) (v 2)
      rw [e2, J.B_zero] at this
      exact (J.toCompAlg.isotope hu hw).aniso _ ((mul_eq_zero.1 this.symm).resolve_left h2)
    have e4 : v 0 = 0 := by
      by_contra k
      exact J.mul_ne k (J.inv_ne hu) e0
    funext i; fin_cases i <;> assumption

theorem isotope_g0 : (J.isotope hu hw).g 0 = J.g 0 := rfl
theorem isotope_g1 : (J.isotope hu hw).g 1 = J.g 1 * J.n u := rfl
theorem isotope_g2 : (J.isotope hu hw).g 2 = J.g 2 * J.n w := rfl

/-- **The numbers of the plane stay the same.** -/
theorem isotope_E0 (r₀ : F) (a b : C) (s : F) (c d : C) : (J.isotope hu hw).E0 r₀ a b s c d =
    J.E0 r₀ a (J.toCompAlg.shift hu hw b) s c (J.toCompAlg.shift hu hw d) := by
  have h1 := J.n_ne hu; have h2 := J.n_ne hw
  have n1 : ∀ x, (J.isotope hu hw).n x = (J.n u)⁻¹ * J.n x := fun x => rfl
  have b1 : ∀ x y, (J.isotope hu hw).B x y = (J.n u)⁻¹ * J.B x y := fun x y => rfl
  have b2 : ∀ x y, J.B (J.toCompAlg.shift hu hw x) (J.toCompAlg.shift hu hw y) = J.n w * ((J.n u)⁻¹ * J.B x y) := fun x y => J.shift_B hu hw x y
  have n2 : ∀ x, J.n (J.toCompAlg.shift hu hw x) = J.n w * ((J.n u)⁻¹ * J.n x) := fun x => J.shift_B hu hw x x
  have m : (J.isotope hu hw).B ((J.isotope hu hw).mul a ((J.isotope hu hw).conj b)) ((J.isotope hu hw).mul c ((J.isotope hu hw).conj d)) =
      (J.n u * J.n w)⁻¹ * J.B (J.mul a (J.conj (J.toCompAlg.shift hu hw b))) (J.mul c (J.conj (J.toCompAlg.shift hu hw d))) :=
    J.isotope_mul_conj_B hu hw a b c d
  unfold E0
  rw [m, n1, n1, n1, n1, b1, b1, b2, n2, n2, isotope_g0, isotope_g1, isotope_g2]
  field_simp

theorem isotope_q0 (r₀ : F) (a b : C) : (J.isotope hu hw).q0 r₀ a b = J.q0 r₀ a (J.toCompAlg.shift hu hw b) := by
  have h1 := J.n_ne hu; have h2 := J.n_ne hw
  have n1 : ∀ x, (J.isotope hu hw).n x = (J.n u)⁻¹ * J.n x := fun x => rfl
  have n2 : ∀ x, J.n (J.toCompAlg.shift hu hw x) = J.n w * ((J.n u)⁻¹ * J.n x) := fun x => J.shift_B hu hw x x
  unfold q0
  rw [n1, n1, n2, isotope_g0, isotope_g1, isotope_g2]
  field_simp

/-- **The points in the new coordinates**: the frame stays, and `(1, u, w)` becomes `(1, 1, 1)`. -/
theorem exists_isotope_points : ∃ f : JPt C → JPt C, (∀ x y, (J.isotope hu hw).T (f x) (f y) = J.T x y) ∧
    f (.aff 0 0) = .aff 0 0 ∧ f (.mid 0) = .mid 0 ∧ f .tip = .tip ∧ f (.aff u w) = .aff (J.isotope hu hw).one (J.isotope hu hw).one := by
  have ne : ∀ x : JPt C, (r x : F) ≠ 0 ∨ J.a x ≠ 0 ∨ J.toCompAlg.unshift hu hw (J.b x) ≠ 0 := by
    intro x
    cases x with
    | aff a b => exact Or.inl one_ne_zero
    | mid b => exact Or.inr (Or.inl J.one_ne)
    | tip =>
      refine Or.inr (Or.inr fun k => J.one_ne ?_)
      have := J.shift_unshift hu hw J.one
      rw [show J.toCompAlg.unshift hu hw J.one = 0 from k] at this
      rw [← this]
      unfold CompAlg.shift
      rw [(J.toCompAlg.isotope hu hw).conj_zero, J.conj_zero, J.mul_zero, J.zero_mul, smul_zero]
  choose f l hl h1 h2 h3 h4 h5 h6 using fun x => (J.isotope hu hw).exists_norm (r x) (J.a x) (J.toCompAlg.unshift hu hw (J.b x)) (ne x)
  refine ⟨f, fun x y => ?_, h3 _ ⟨rfl, J.unshift_zero hu hw⟩, h4 _ ⟨rfl, J.unshift_zero hu hw⟩, h5 _ ⟨rfl, rfl⟩, ?_⟩
  · rw [(J.isotope hu hw).T_of_norm (hl x) (h1 x) (h2 x) (hl y) (h1 y) (h2 y), isotope_E0, isotope_q0, isotope_q0, J.shift_unshift, J.shift_unshift]
    rfl
  · rw [h6 _ rfl]
    show JPt.aff u (J.toCompAlg.unshift hu hw w) = JPt.aff u u
    rw [J.unshift_w]

end JData

end ChainLaw
