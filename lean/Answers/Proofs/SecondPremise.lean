import Answers.Proofs.ImaginaryUnit
import Answers.Proofs.Plane

/-!
# From the space to Premise (2)

The amplitudes of the excursions between `a` and `b` are complex numbers, and for some they are
not real.  The order of two noes changes the amplitude to its conjugate; the order of two
excursions does not matter, because numbers commute.
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw.World.Rep

variable {A : Type*} {W : World A}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {e : H} {Qh : A → H →L[ℂ] H} (R : Rep W e Qh)
include R

/-- The number whose imaginary part tells the two orders apart. -/
noncomputable def tri (a : H) (u v : H) : ℝ := (⟪a, v⟫_ℂ * ⟪v, u⟫_ℂ * ⟪u, a⟫_ℂ).im

omit R [CompleteSpace H] in
theorem tri_smul (a u v : H) (k l : ℂ) :
    tri a (k • u) (l • v) = Complex.normSq k * Complex.normSq l * tri a u v := by
  unfold tri
  have : ⟪a, l • v⟫_ℂ * ⟪l • v, k • u⟫_ℂ * ⟪k • u, a⟫_ℂ =
      ((Complex.normSq k * Complex.normSq l : ℝ) : ℂ) * (⟪a, v⟫_ℂ * ⟪v, u⟫_ℂ * ⟪u, a⟫_ℂ) := by
    simp only [inner_smul_left, inner_smul_right, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self]
    ring
  rw [this, Complex.im_ofReal_mul]

omit R [CompleteSpace H] in
/-- The other order changes the sign. -/
theorem tri_flip (a u v : H) : tri a v u = -tri a u v := by
  unfold tri
  rw [← Complex.conj_im]
  simp only [map_mul, inner_conj_symm]
  ring_nf

/-- Two states between `a` and `b` whose noes do not commute -/
theorem exists_tri {a b : W.State} (hab : ⟪R.vec a, R.vec b⟫_ℂ = 0) :
    ∃ y, Between R.ans a b y ∧ ∃ z, Between R.ans a b z ∧ tri (R.vec a) (R.vec y) (R.vec z) ≠ 0 := by
  have hba : ⟪R.vec b, R.vec a⟫_ℂ = 0 := by rw [← inner_conj_symm, hab, map_zero]
  have cont : Continuous fun q : H × H => tri (R.vec a) q.1 q.2 := by
    unfold tri; fun_prop
  have d1 := R.dense_plane hab 1 1
  have d2 := R.dense_plane hab 1 Complex.I
  have d := Set.mk_mem_prod d1 d2
  rw [← closure_prod_eq] at d
  have o : IsOpen {q : H × H | tri (R.vec a) q.1 q.2 ≠ 0} := isOpen_ne_fun cont continuous_const
  have i : ((1 : ℂ) • R.vec a + (1 : ℂ) • R.vec b, (1 : ℂ) • R.vec a + Complex.I • R.vec b) ∈
      {q : H × H | tri (R.vec a) q.1 q.2 ≠ 0} := by
    show tri _ _ _ ≠ 0
    unfold tri
    simp only [inner_add_right, inner_add_left, inner_smul_left, inner_smul_right, R.vec_self,
      hab, hba]
    simp
  obtain ⟨⟨u, v⟩, h1, ⟨y, hy, k, hk⟩, ⟨z, hz, l, hl⟩⟩ := mem_closure_iff.1 d _ o i
  refine ⟨y, hy, z, hz, fun h0 => h1 ?_⟩
  show tri (R.vec a) u v = 0
  have hk' : u = k • R.vec y := hk
  have hl' : v = l • R.vec z := hl
  rw [hk', hl', tri_smul, h0, mul_zero]

/-- A state between `a` and `c` that is neither -/
theorem exists_mid {a c : W.State} (hac : ⟪R.vec a, R.vec c⟫_ℂ = 0) :
    ∃ x, Between R.ans a c x ∧ ⟪R.vec a, R.vec x⟫_ℂ ≠ 0 ∧ ⟪R.vec c, R.vec x⟫_ℂ ≠ 0 := by
  have hca : ⟪R.vec c, R.vec a⟫_ℂ = 0 := by rw [← inner_conj_symm, hac, map_zero]
  have cont : Continuous fun q : H => ⟪R.vec a, q⟫_ℂ * ⟪R.vec c, q⟫_ℂ := by fun_prop
  have o : IsOpen {q : H | ⟪R.vec a, q⟫_ℂ * ⟪R.vec c, q⟫_ℂ ≠ 0} :=
    isOpen_ne_fun cont continuous_const
  have i : (1 : ℂ) • R.vec a + (1 : ℂ) • R.vec c ∈
      {q : H | ⟪R.vec a, q⟫_ℂ * ⟪R.vec c, q⟫_ℂ ≠ 0} := by
    show _ * _ ≠ 0
    simp only [inner_add_right, inner_smul_right, R.vec_self, hac, hca]; simp
  obtain ⟨u, h1, x, hx, k, hk⟩ := mem_closure_iff.1 (R.dense_plane hac 1 1) _ o i
  have h2 : ⟪R.vec a, u⟫_ℂ * ⟪R.vec c, u⟫_ℂ ≠ 0 := h1
  rw [hk, inner_smul_right, inner_smul_right] at h2
  exact ⟨x, hx, fun h => h2 (by rw [h]; ring), fun h => h2 (by rw [h]; ring)⟩

/-- In a complex space the order of two noes in some round trip matters, for all `a`, `b`, `c` that exclude one
    another. -/
theorem order_matters {a b c : W.State} (hab : ⟪R.vec a, R.vec b⟫_ℂ = 0)
    (hac : ⟪R.vec a, R.vec c⟫_ℂ = 0) (hbc : ⟪R.vec b, R.vec c⟫_ℂ = 0) :
    ∃ x y z, Between R.ans a c x ∧ ⟪R.vec c, R.vec x⟫_ℂ ≠ 0 ∧ Between R.ans a b y ∧ Between R.ans a b z ∧
      Excursion R.ans a b (noes R.ans [y, z] b) ∧ Excursion R.ans a b (noes R.ans [z, y] b) ∧
      OrderMatters R.ans b x y z := by
  have hca : ⟪R.vec c, R.vec a⟫_ℂ = 0 := by rw [← inner_conj_symm, hac, map_zero]
  obtain ⟨y, hy, z, hz, hyz⟩ := R.exists_tri hab
  obtain ⟨x, hx, xa, xc⟩ := R.exists_mid hac
  have ex := R.in_plane ((R.between_iff hac).1 hx)
  have run : ∀ y z, Between R.ans a b y → Between R.ans a b z →
      tri (R.vec a) (R.vec y) (R.vec z) ≠ 0 →
      Excursion R.ans a b (noes R.ans [y, z] b) ∧ ∃ l : ℂ,
        l.im = tri (R.vec a) (R.vec y) (R.vec z) ∧
        apply Qh (noes R.ans [y, z] b) (R.vec x) =
          (l * ⟪R.vec a, R.vec x⟫_ℂ) • R.vec a + ⟪R.vec c, R.vec x⟫_ℂ • R.vec c := by
    intro y z hy hz ht
    have hb : ∀ s ∈ [y, z], Between R.ans a b s := by
      intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · exact hy
      · rwa [List.mem_singleton.1 hs]
    obtain ⟨l, la, lc⟩ := R.amplitude' hab hac hbc [y, z] hb
    have hl := R.amp hab la
    have real : ∀ u v : H, (⟪u, v⟫_ℂ * ⟪v, u⟫_ℂ).im = 0 := fun u v => by
      rw [← inner_conj_symm u v, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_im]
    have im : l.im = tri (R.vec a) (R.vec y) (R.vec z) := by
      rw [hl, Complex.add_im, Complex.sub_im, Complex.sub_im, real, real]
      unfold tri; simp
    have l0 : l ≠ 0 := by
      rintro rfl; exact ht (by rw [← im]; rfl)
    refine ⟨⟨[y, z], hb, rfl, ?_⟩, l, im, ?_⟩
    · rw [R.prob_vec, la]
      have := norm_pos_iff.2 (smul_ne_zero l0 (R.vec_ne a)); positivity
    · conv_lhs => rw [ex]
      rw [apply_add, apply_smul, apply_smul, la, lc]; module
  have flip := tri_flip (R.vec a) (R.vec y) (R.vec z)
  obtain ⟨E1, l, im1, h1⟩ := run y z hy hz hyz
  obtain ⟨E2, m, im2, h2⟩ := run z y hz hy (by rw [flip]; exact neg_ne_zero.2 hyz)
  have comp : ∀ l : ℂ, ⟪R.vec c, (l * ⟪R.vec a, R.vec x⟫_ℂ) • R.vec a +
      ⟪R.vec c, R.vec x⟫_ℂ • R.vec c⟫_ℂ = ⟪R.vec c, R.vec x⟫_ℂ ∧
      ⟪R.vec a, (l * ⟪R.vec a, R.vec x⟫_ℂ) • R.vec a +
      ⟪R.vec c, R.vec x⟫_ℂ • R.vec c⟫_ℂ = l * ⟪R.vec a, R.vec x⟫_ℂ := fun l => by
    constructor <;>
    · simp only [inner_add_right, inner_smul_right, R.vec_self, hac, hca]; ring
  have n : ∀ l : ℂ, (l * ⟪R.vec a, R.vec x⟫_ℂ) • R.vec a +
      ⟪R.vec c, R.vec x⟫_ℂ • R.vec c ≠ 0 := fun l h0 => by
    have := (comp l).1
    rw [h0, inner_zero_right] at this; exact xc this.symm
  obtain ⟨s, hs⟩ := R.leads_of (x := x) (L := noes R.ans [y, z] b) (by rw [h1]; exact n l)
  obtain ⟨t, ht⟩ := R.leads_of (x := x) (L := noes R.ans [z, y] b) (by rw [h2]; exact n m)
  refine ⟨x, y, z, hx, xc, hy, hz, E1, E2, s, t, hs, ht, ?_⟩
  rintro rfl
  obtain ⟨k, k0, hk⟩ := R.leads hs
  obtain ⟨j, j0, hj⟩ := R.leads ht
  rw [h1] at hk; rw [h2] at hj
  -- both are multiples of one vector, and their parts along `c` agree
  have c1 := (comp l).1; have c2 := (comp m).1
  have a1 := (comp l).2; have a2 := (comp m).2
  rw [hk, inner_smul_right] at c1 a1
  rw [hj, inner_smul_right] at c2 a2
  have sc : ⟪R.vec c, R.vec s⟫_ℂ ≠ 0 := by
    intro h; rw [h, mul_zero] at c1; exact xc c1.symm
  have kj : k = j := mul_right_cancel₀ sc (c1.trans c2.symm)
  have lm : l = m := mul_right_cancel₀ xa (by rw [← a1, ← a2, kj])
  have : tri (R.vec a) (R.vec y) (R.vec z) = 0 := by
    have h3 : l.im = m.im := by rw [lm]
    rw [im1, im2, flip] at h3; linarith
  exact hyz this

/-- **What a complex space has**, for all states `a`, `b`, `c` that exclude one another: a state between `a` and `c` and a round
    trip in which the order of the two noes matters, and that can be exchanged with every other. -/
theorem two_at {a b c : W.State} (ab : Excludes R.ans a b) (ac : Excludes R.ans a c) (bc : Excludes R.ans b c) :
    ∃ x y z, Between R.ans a c x ∧ (Between R.ans a b y ∧ Between R.ans a b z) ∧ OrderMatters R.ans b x y z ∧
      ∀ r, Between R.ans a b r → Exchange x (noes R.ans [y, z] b) (noes R.ans [y, r] b) := by
  have orth : ∀ {x y : W.State}, Excludes R.ans x y → ⟪R.vec x, R.vec y⟫_ℂ = 0 := fun {x y} h => by
    rw [← inner_conj_symm, (R.excludes x y).1 h, map_zero]
  obtain ⟨x, y, z, hx, xc, hy, hz, -, -, om⟩ := R.order_matters (orth ab) (orth ac) (orth bc)
  exact ⟨x, y, z, hx, ⟨hy, hz⟩, om, fun r hr => R.exchange_in (orth ab) (orth ac) (orth bc) (by simp [hy, hz]) (by simp [hy, hr]) hx xc⟩

/-- In a complex space the order of two noes can matter, and any two round trips can be exchanged, for all states
    `a`, `b`, `c` that exclude one another. -/
theorem two_all {a b c : W.State} (ab : Excludes R.ans a b) (ac : Excludes R.ans a c)
    (bc : Excludes R.ans b c) :
    OrderCanMatter R.ans a b c ∧ RoundTripsExchange R.ans a b c := by
  have orth : ∀ {x y : W.State}, Excludes R.ans x y → ⟪R.vec x, R.vec y⟫_ℂ = 0 := fun {x y} h => by
    rw [← inner_conj_symm, (R.excludes x y).1 h, map_zero]
  obtain ⟨x, y, z, hx, ⟨hy, hz⟩, om, -⟩ := R.two_at ab ac bc
  exact ⟨⟨x, y, z, hx, hy, hz, om⟩, R.exchange (orth ab) (orth ac) (orth bc)⟩

/-- **(2) holds** in a complex space of at least three dimensions. -/
theorem two (hr : 3 ≤ Module.rank ℂ H) : W.Premise2 R.ans := by
  obtain ⟨a, b, c, ab, ac, bc⟩ := R.three hr
  obtain ⟨x, y, z, hx, ⟨hy, hz⟩, om, ex⟩ := R.two_at ab ac bc
  exact ⟨a, b, c, x, y, z, ⟨ab, ac, bc⟩, hx, hy, hz, om, ex⟩

end ChainLaw.World.Rep
