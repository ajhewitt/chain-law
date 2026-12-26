import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Shared.Table.Table

/-!
# The order of two noes

What the order of two noes says of the projections `pr v` on the spaces `N_v`.  If all pairs of noes on the line
of `a` and `b` can be exchanged, but the order of some two noes matters, there is an imaginary unit `J` on `N_a`
(`exists_J`), and `N_a` is spanned by any vector `ω ≠ 0` of it and `J ω` (`two_dim`).
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw

variable {X : Type*} {T : Table X} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- What the rest of the proof uses of the changes: a real inner product space `E`, the change `nu x` at
    `x`, and for `v` that excludes `c` the projection `pr v` on the changes along `v`. -/
structure Sys (T : Table X) (c : X) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] where
  nu : X → E
  pr : X → Module.End ℝ E
  adj : ∀ {v}, T.p v c = 0 → ∀ x y, ⟪pr v x, y⟫_ℝ = ⟪x, pr v y⟫_ℝ
  idem : ∀ {v}, T.p v c = 0 → pr v * pr v = pr v
  pr_mul : ∀ {u v}, T.p u c = 0 → T.p v c = 0 → pr u * (pr v * pr u) = T.p u v • pr u
  line : ∀ {a b v}, T.p a c = 0 → T.p b c = 0 → T.p a b = 0 → T.p v a + T.p v b = 1 →
    pr v * pr a + pr v * pr b = pr v
  pr_nu : ∀ {v x}, T.p v c = 0 → T.p x c + T.p x v = 1 → T.p x c ≠ 0 → pr v (nu x) = nu x
  gen : ∀ {v}, T.p v c = 0 → ∀ g, pr v g ∈
    Submodule.span ℝ {w | ∃ x, T.p x c + T.p x v = 1 ∧ T.p x c ≠ 0 ∧ nu x = w}
  join : ∀ {a b x y}, T.p a c = 0 → T.p b c = 0 → T.p a b = 0 →
    T.p x c + T.p x a = 1 → T.p x c ≠ 0 → T.p y c + T.p y b = 1 → T.p y c ≠ 0 →
    ∃ w, T.p w a + T.p w b = 1 ∧ pr w (nu x + nu y) = nu x + nu y
  nu_ne : ∀ {a}, T.p a c = 0 → ∃ x, T.p x c + T.p x a = 1 ∧ T.p x c ≠ 0 ∧ nu x ≠ 0
  top : ∀ g, g ∈ Submodule.span ℝ {w | ∃ x, T.p x c ≠ 0 ∧ x ≠ c ∧ nu x = w}

namespace Sys

variable {c : X} (S : Sys T c E)

theorem perp_of {a b v : X} (ha : T.p a c = 0) (hb : T.p b c = 0) (hab : T.p a b = 0)
    (hv : T.p v a + T.p v b = 1) : T.p v c = 0 :=
  T.symm0 ((T.line_iff hab v).1 hv c (T.symm0 ha) (T.symm0 hb))

theorem idem' {u : X} (hu : T.p u c = 0) (A : Module.End ℝ E) :
    S.pr u * (S.pr u * A) = S.pr u * A := by rw [← mul_assoc, S.idem hu]

theorem sand {u v : X} (hu : T.p u c = 0) (hv : T.p v c = 0) (A : Module.End ℝ E) :
    S.pr u * (S.pr v * (S.pr u * A)) = T.p u v • (S.pr u * A) := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc (S.pr u), S.pr_mul hu hv, smul_mul_assoc]

/-- The projections of two states that exclude one another. -/
theorem nul {u v : X} (hu : T.p u c = 0) (hv : T.p v c = 0) (huv : T.p v u = 0) :
    S.pr u * S.pr v = 0 := by
  have h := S.pr_mul hv hu
  rw [huv, zero_smul] at h
  ext x
  show S.pr u (S.pr v x) = 0
  rw [← inner_self_eq_zero (𝕜 := ℝ), S.adj hu]
  have e : S.pr u (S.pr u (S.pr v x)) = S.pr u (S.pr v x) :=
    congrArg (fun A : Module.End ℝ E => A (S.pr v x)) (S.idem hu)
  rw [e, S.adj hv]
  have : S.pr v (S.pr u (S.pr v x)) = 0 := congrArg (fun A : Module.End ℝ E => A x) h
  rw [this, inner_zero_right]

theorem line' {a b v : X} (ha : T.p a c = 0) (hb : T.p b c = 0) (hab : T.p a b = 0)
    (hv : T.p v a + T.p v b = 1) : S.pr a * S.pr v + S.pr b * S.pr v = S.pr v := by
  have hvc := perp_of ha hb hab hv
  ext y
  refine ext_inner_left ℝ fun x => ?_
  show ⟪x, S.pr a (S.pr v y) + S.pr b (S.pr v y)⟫_ℝ = _
  have k : S.pr v (S.pr a x) + S.pr v (S.pr b x) = S.pr v x :=
    congrArg (fun A : Module.End ℝ E => A x) (S.line ha hb hab hv)
  rw [inner_add_right, ← S.adj ha, ← S.adj hb, ← S.adj hvc, ← S.adj hvc, ← inner_add_left, k,
    S.adj hvc]

/-- The part of two noes that goes by way of `b`. -/
def G (a b u v : X) : Module.End ℝ E := S.pr a * (S.pr u * (S.pr b * (S.pr v * S.pr a)))

section Lines

variable {a b : X} (ha : T.p a c = 0) (hb : T.p b c = 0) (hab : T.p a b = 0)

include ha in
theorem PG (u v : X) : S.pr a * S.G a b u v = S.G a b u v := S.idem' ha _

include ha in
theorem GP (u v : X) : S.G a b u v * S.pr a = S.G a b u v := by
  unfold G; simp only [mul_assoc, S.idem ha]

include ha hb hab in
theorem C_eq {u v : X} (hu : T.p u c = 0) (hv : T.p v a + T.p v b = 1) :
    S.pr a * (S.pr u * (S.pr v * S.pr a)) = (T.p a u * T.p a v) • S.pr a + S.G a b u v := by
  have hvc := perp_of ha hb hab hv
  have e := S.line' ha hb hab hv
  calc S.pr a * (S.pr u * (S.pr v * S.pr a))
      = S.pr a * (S.pr u * ((S.pr a * S.pr v + S.pr b * S.pr v) * S.pr a)) := by rw [e]
    _ = S.pr a * (S.pr u * (S.pr a * (S.pr v * S.pr a))) + S.G a b u v := by
        unfold G; simp only [add_mul, mul_add, mul_assoc]
    _ = _ := by rw [S.sand ha hu, S.pr_mul ha hvc, smul_smul]

include ha hb in
theorem G_sq {u v : X} (hu : T.p u c = 0) (hv : T.p v c = 0) :
    S.G a b v u * S.G a b u v = (T.p u a * T.p b u * T.p v b * T.p a v) • S.pr a := by
  unfold G
  simp only [mul_assoc, S.idem' ha, S.sand hu ha, S.sand hb hu, S.sand hv hb, S.pr_mul ha hv,
    mul_smul_comm, smul_smul]

include ha hb in
theorem G_mul {w v z : X} (hv : T.p v c = 0) :
    S.G a b w v * S.G a b v z = (T.p v a * T.p b v) • S.G a b w z := by
  unfold G
  simp only [mul_assoc, S.idem' ha, S.sand hv ha, S.sand hb hv, mul_smul_comm, smul_smul]

include ha hb in
theorem G_adj {u v : X} (hu : T.p u c = 0) (hv : T.p v c = 0) (x y : E) :
    ⟪S.G a b u v x, y⟫_ℝ = ⟪x, S.G a b v u y⟫_ℝ := by
  show ⟪S.pr a (S.pr u (S.pr b (S.pr v (S.pr a x)))), y⟫_ℝ =
    ⟪x, S.pr a (S.pr v (S.pr b (S.pr u (S.pr a y))))⟫_ℝ
  rw [S.adj ha, S.adj hu, S.adj hb, S.adj hv, S.adj ha]

include ha hb hab in
/-- The symmetric part is a number. -/
theorem G_symm {u v : X} (hu : T.p u a + T.p u b = 1) (hv : T.p v a + T.p v b = 1) :
    ∃ r : ℝ, S.G a b u v + S.G a b v u = r • S.pr a := by
  have huc := perp_of ha hb hab hu
  have hvc := perp_of ha hb hab hv
  by_cases h1 : T.p a u = 0
  · refine ⟨0, ?_⟩
    have e1 := S.nul ha huc (T.symm0 h1)
    have e2 := S.nul huc ha h1
    unfold G
    rw [e2, ← mul_assoc (S.pr a) (S.pr u), e1]; simp
  by_cases h2 : T.p a v = 0
  · refine ⟨0, ?_⟩
    have e1 := S.nul ha hvc (T.symm0 h2)
    have e2 := S.nul hvc ha h2
    unfold G
    rw [e2, ← mul_assoc (S.pr a) (S.pr v), e1]; simp
  have c1 := S.C_eq ha hb hab huc hv
  have c2 := S.C_eq ha hb hab hvc hu
  have c3 : (S.pr a * (S.pr v * (S.pr u * S.pr a))) * (S.pr a * (S.pr u * (S.pr v * S.pr a))) =
      (T.p u a * T.p v u * T.p a v) • S.pr a := by
    simp only [mul_assoc, S.idem' ha, S.sand huc ha, S.sand hvc huc, S.pr_mul ha hvc,
      mul_smul_comm, smul_smul]
  rw [c1, c2] at c3
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, S.PG ha, S.GP ha, S.idem ha,
    S.G_sq ha hb huc hvc, smul_add, smul_smul] at c3
  have hs : T.p a u * T.p a v ≠ 0 := mul_ne_zero h1 h2
  refine ⟨(T.p a u * T.p a v)⁻¹ * (T.p u a * T.p v u * T.p a v -
    T.p a u * T.p a v * (T.p a u * T.p a v) - T.p u a * T.p b u * T.p v b * T.p a v), ?_⟩
  rw [mul_smul, eq_inv_smul_iff₀ hs]
  linear_combination (norm := module) c3

end Lines

/-- The numbers on `N_a`. -/
def Num (P J A : Module.End ℝ E) : Prop := ∃ α β : ℝ, A = α • P + β • J

theorem Num.smul {P J A : Module.End ℝ E} (h : Num P J A) (r : ℝ) : Num P J (r • A) := by
  obtain ⟨α, β, rfl⟩ := h
  exact ⟨r * α, r * β, by module⟩

theorem Num.add {P J A B : Module.End ℝ E} (h : Num P J A) (h' : Num P J B) :
    Num P J (A + B) := by
  obtain ⟨α, β, rfl⟩ := h
  obtain ⟨α', β', rfl⟩ := h'
  exact ⟨α + α', β + β', by module⟩

theorem Num.self (P J : Module.End ℝ E) (r : ℝ) : Num P J (r • P) := ⟨r, 0, by module⟩

/-- If all pairs of noes on the line of `a` and `b` can be
    exchanged, but the order of some two noes matters, there is an imaginary unit on `N_a`. -/
theorem exists_J {a b : X} (ha : T.p a c = 0) (hb : T.p b c = 0) (hab : T.p a b = 0)
    (comm : ∀ u v w z, T.p u a + T.p u b = 1 → T.p v a + T.p v b = 1 →
      T.p w a + T.p w b = 1 → T.p z a + T.p z b = 1 →
      (S.pr a * (S.pr u * (S.pr v * S.pr a))) * (S.pr a * (S.pr w * (S.pr z * S.pr a))) =
      (S.pr a * (S.pr w * (S.pr z * S.pr a))) * (S.pr a * (S.pr u * (S.pr v * S.pr a))))
    (some : ∃ u v, T.p u a + T.p u b = 1 ∧ T.p v a + T.p v b = 1 ∧
      S.pr a * (S.pr u * (S.pr v * S.pr a)) ≠ S.pr a * (S.pr v * (S.pr u * S.pr a))) :
    ∃ J : Module.End ℝ E, J * J = -S.pr a ∧ S.pr a * J = J ∧ J * S.pr a = J ∧
      (∀ x y, ⟪J x, y⟫_ℝ = -⟪x, J y⟫_ℝ) ∧
      ∀ u v, T.p u a + T.p u b = 1 → T.p v a + T.p v b = 1 →
        Num (S.pr a) J (S.pr a * (S.pr u * (S.pr v * S.pr a))) := by
  obtain ⟨u, v, hu, hv, hne⟩ := some
  have huc := perp_of ha hb hab hu
  have hvc := perp_of ha hb hab hv
  set P := S.pr a with hP
  have PP : P * P = P := S.idem ha
  -- the difference between the two orders
  set K := S.G a b u v - S.G a b v u with hK
  have PK : P * K = K := by rw [hK, mul_sub, S.PG ha, S.PG ha]
  have KP : K * P = K := by rw [hK, sub_mul, S.GP ha, S.GP ha]
  have Kne : K ≠ 0 := by
    intro k
    apply hne
    rw [S.C_eq ha hb hab huc hv, S.C_eq ha hb hab hvc hu, sub_eq_zero.1 k,
      mul_comm (T.p a u)]
  have Kadj : ∀ x y, ⟪K x, y⟫_ℝ = -⟪x, K y⟫_ℝ := by
    intro x y
    show ⟪S.G a b u v x - S.G a b v u x, y⟫_ℝ = -⟪x, S.G a b u v y - S.G a b v u y⟫_ℝ
    rw [inner_sub_left, inner_sub_right, S.G_adj ha hb huc hvc, S.G_adj ha hb hvc huc]; ring
  obtain ⟨r, hr⟩ := S.G_symm ha hb hab hu hv
  have A_eq : S.G a b u v = (1 / 2 : ℝ) • (r • P + K) := by rw [← hr, hK]; module
  have B_eq : S.G a b v u = (1 / 2 : ℝ) • (r • P - K) := by rw [← hr, hK]; module
  have sq := S.G_sq ha hb huc hvc
  set n := T.p u a * T.p b u * T.p v b * T.p a v with hn
  have KK : K * K = (r * r - 4 * n) • P := by
    rw [A_eq, B_eq] at sq
    simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, PK, KP, PP, smul_add, smul_sub,
      smul_smul] at sq
    linear_combination (norm := module) (-4 : ℝ) • sq
  set k := r * r - 4 * n with hk
  have kneg : k < 0 := by
    obtain ⟨x, hx⟩ : ∃ x, K x ≠ 0 := by
      by_contra hall
      push Not at hall
      exact Kne (LinearMap.ext hall)
    have e1 : ⟪K (K x), x⟫_ℝ = -⟪K x, K x⟫_ℝ := Kadj _ _
    have e2 : K (K x) = k • P x := congrArg (fun A : Module.End ℝ E => A x) KK
    have e3 : ⟪P x, x⟫_ℝ = ⟪P x, P x⟫_ℝ := by
      rw [hP, S.adj ha, S.adj ha]
      congr 1; exact (congrArg (fun A : Module.End ℝ E => A x) PP).symm
    rw [e2, inner_smul_left, e3] at e1
    have p1 : 0 < ⟪K x, K x⟫_ℝ := real_inner_self_pos.2 hx
    have p2 : 0 ≤ ⟪P x, P x⟫_ℝ := real_inner_self_nonneg
    simp only [conj_trivial] at e1
    by_contra hk'
    push Not at hk'
    nlinarith
  have k0 : k ≠ 0 := kneg.ne
  -- the numbers with the fixed `v`
  have ncomm : ∀ w, T.p w a + T.p w b = 1 →
      (S.G a b w v - S.G a b v w) * K = K * (S.G a b w v - S.G a b v w) := by
    intro w hw
    have hwc := perp_of ha hb hab hw
    have e1 : S.G a b w v - S.G a b v w = P * (S.pr w * (S.pr v * P)) -
        P * (S.pr v * (S.pr w * P)) := by
      rw [S.C_eq ha hb hab hwc hv, S.C_eq ha hb hab hvc hw, mul_comm (T.p a v)]; abel
    have e2 : K = P * (S.pr u * (S.pr v * P)) - P * (S.pr v * (S.pr u * P)) := by
      rw [hK, S.C_eq ha hb hab huc hv, S.C_eq ha hb hab hvc hu, mul_comm (T.p a v)]; abel
    rw [e1, e2]
    simp only [mul_sub, sub_mul]
    rw [comm w v u v hw hv hu hv, comm w v v u hw hv hv hu, comm v w u v hv hw hu hv,
      comm v w v u hv hw hv hu]
    abel
  have fixed : ∀ w, T.p w a + T.p w b = 1 → ∃ α β : ℝ,
      S.G a b w v = α • P + β • K ∧ S.G a b v w = α • P - β • K := by
    intro w hw
    have hwc := perp_of ha hb hab hw
    obtain ⟨ρ, hρ⟩ := S.G_symm ha hb hab hw hv
    obtain ⟨r', hr'⟩ := S.G_symm ha hb hab hw hu
    set D := S.G a b w v - S.G a b v w with hD
    have PD : P * D = D := by rw [hD, mul_sub, S.PG ha, S.PG ha]
    have DP : D * P = D := by rw [hD, sub_mul, S.GP ha, S.GP ha]
    have a1 : S.G a b w v = (1 / 2 : ℝ) • (ρ • P + D) := by rw [← hρ, hD]; module
    have a2 : S.G a b v w = (1 / 2 : ℝ) • (ρ • P - D) := by rw [← hρ, hD]; module
    set q := T.p v a * T.p b v with hq
    have m1 : S.G a b w v * S.G a b v u + S.G a b u v * S.G a b v w = (q * r') • P := by
      rw [S.G_mul ha hb hvc, S.G_mul ha hb hvc, ← smul_add, hr', smul_smul]
    rw [a1, a2, A_eq, B_eq] at m1
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, PK, KP, PP, PD, DP, smul_add,
      smul_sub, smul_smul] at m1
    have c1 := ncomm w hw
    have DK : D * K = (ρ * r - 2 * (q * r')) • P := by
      have : D * K + D * K = (2 * (ρ * r) - 4 * (q * r')) • P := by
        nth_rewrite 2 [c1]
        linear_combination (norm := module) (-4 : ℝ) • m1
      linear_combination (norm := module) (1 / 2 : ℝ) • this
    set m := ρ * r - 2 * (q * r') with hm
    have D_eq : D = (m / k) • K := by
      have e : k • D = m • K := by
        calc k • D = D * (k • P) := by rw [mul_smul_comm, DP]
          _ = (D * K) * K := by rw [← KK, mul_assoc]
          _ = m • K := by rw [DK, smul_mul_assoc, PK]
      rw [div_eq_inv_mul, mul_smul, ← e, smul_smul, inv_mul_cancel₀ k0, one_smul]
    refine ⟨ρ / 2, m / k / 2, ?_, ?_⟩
    · rw [a1]; nth_rewrite 1 [D_eq]; module
    · rw [a2]; nth_rewrite 1 [D_eq]; module
  have q0 : T.p v a * T.p b v ≠ 0 := by
    intro h0
    apply Kne
    rcases mul_eq_zero.1 h0 with h0 | h0
    · have e1 := S.nul ha hvc h0
      have e2 := S.nul hvc ha (T.symm0 h0)
      rw [hK]; unfold G
      rw [e2, ← mul_assoc (S.pr a) (S.pr v), e1]; simp
    · have e1 := S.nul hb hvc (T.symm0 h0)
      have e2 := S.nul hvc hb h0
      rw [hK]; unfold G
      rw [← mul_assoc (S.pr b) (S.pr v), e1, ← mul_assoc (S.pr v) (S.pr b), e2]; simp
  have all : ∀ w z, T.p w a + T.p w b = 1 → T.p z a + T.p z b = 1 →
      ∃ α β : ℝ, S.G a b w z = α • P + β • K := by
    intro w z hw hz
    obtain ⟨α, β, h1, _⟩ := fixed w hw
    obtain ⟨α', β', _, h2⟩ := fixed z hz
    have e := S.G_mul ha hb (w := w) (z := z) hvc
    rw [h1, h2] at e
    simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, PK, KP, PP, KK, smul_add,
      smul_smul] at e
    set q := T.p v a * T.p b v
    refine ⟨q⁻¹ * (α * α' - β * β' * k), q⁻¹ * (β * α' - α * β'), ?_⟩
    have : S.G a b w z = q⁻¹ • (q • S.G a b w z) := by
      rw [smul_smul, inv_mul_cancel₀ q0, one_smul]
    rw [this, ← e]; module
  -- normalize
  set s := Real.sqrt (-k) with hs
  have s0 : 0 < s := Real.sqrt_pos.2 (by linarith)
  have ss : s * s = -k := Real.mul_self_sqrt (by linarith)
  refine ⟨s⁻¹ • K, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, KK, smul_smul, smul_smul]
    have : s⁻¹ * s⁻¹ * k = -1 := by
      have : k = -(s * s) := by linarith
      rw [this]; field_simp
    rw [this, neg_one_smul]
  · rw [mul_smul_comm, PK]
  · rw [smul_mul_assoc, KP]
  · intro x y
    show ⟪s⁻¹ • K x, y⟫_ℝ = -⟪x, s⁻¹ • K y⟫_ℝ
    rw [inner_smul_left, inner_smul_right, Kadj]; simp
  · intro w z hw hz
    obtain ⟨α, β, h1⟩ := all w z hw hz
    refine ⟨T.p a w * T.p a z + α, β * s, ?_⟩
    rw [S.C_eq ha hb hab (perp_of ha hb hab hw) hz, h1, smul_smul, mul_assoc,
      mul_inv_cancel₀ s0.ne', mul_one]
    module

/-- Two vectors `ω` and `J ω` with `J² = -1` span the same as any other such pair among them. -/
theorem pair_span {P J : Module.End ℝ E} (JJ : J * J = -P) {ω ω₁ : E} (h1 : P ω₁ = ω₁)
    (h0 : ω ≠ 0) (h : ω ∈ Submodule.span ℝ {ω₁, J ω₁}) {ω' : E}
    (h' : ω' ∈ Submodule.span ℝ {ω₁, J ω₁}) : ω' ∈ Submodule.span ℝ {ω, J ω} := by
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 h
  obtain ⟨α', β', rfl⟩ := Submodule.mem_span_pair.1 h'
  have JJ1 : J (J ω₁) = -ω₁ := by
    have := congrArg (fun A : Module.End ℝ E => A ω₁) JJ
    simpa [h1] using this
  have pos : α * α + β * β ≠ 0 := by
    intro k
    apply h0
    have h2 : α = 0 := by nlinarith [mul_self_nonneg α, mul_self_nonneg β]
    have h3 : β = 0 := by nlinarith [mul_self_nonneg α, mul_self_nonneg β]
    rw [h2, h3]; simp
  rw [Submodule.mem_span_pair]
  refine ⟨(α' * α + β' * β) / (α * α + β * β), (β' * α - α' * β) / (α * α + β * β), ?_⟩
  rw [map_add, map_smul, map_smul, JJ1]
  have pos' : α ^ 2 + β ^ 2 ≠ 0 := by rwa [pow_two, pow_two]
  match_scalars <;> field_simp <;> ring

/-- Everything along `b` comes from one change along `a`, by way of the states between them. -/
theorem from_one {a b : X} (ha : T.p a c = 0) (hb : T.p b c = 0) (hab : T.p a b = 0) {x : X}
    (hx : T.p x c + T.p x a = 1) (hxc : T.p x c ≠ 0) (hx0 : S.nu x ≠ 0) (η : E) :
    S.pr b η ∈ Submodule.span ℝ
      {z | ∃ w, T.p w a + T.p w b = 1 ∧ S.pr b (S.pr w (S.nu x)) = z} := by
  have fix := S.pr_nu ha hx hxc
  set ω₁ := S.nu x with hω₁
  have ab := S.nul ha hb (T.symm0 hab)
  have ba := S.nul hb ha hab
  have b1 : S.pr b ω₁ = 0 := by
    rw [← fix]; exact congrArg (fun A : Module.End ℝ E => A ω₁) ba
  refine Submodule.span_le.2 ?_ (S.gen hb η)
  rintro _ ⟨y, hy, hyc, rfl⟩
  have fixy := S.pr_nu hb hy hyc
  have a1 : S.pr a (S.nu y) = 0 := by
    rw [← fixy]; exact congrArg (fun A : Module.End ℝ E => A (S.nu y)) ab
  obtain ⟨w, hw, hwf⟩ := S.join ha hb hab hx hxc hy hyc
  have hwc := perp_of ha hb hab hw
  have k : S.pr w ω₁ = T.p w a • (ω₁ + S.nu y) := by
    have := congrArg (fun A : Module.End ℝ E => A (ω₁ + S.nu y)) (S.pr_mul hwc ha)
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at this
    rw [hwf, map_add (S.pr a), fix, a1, add_zero] at this
    exact this
  have wa : T.p w a ≠ 0 := by
    intro h
    rw [h, zero_smul] at k
    have e1 : ⟪S.pr w ω₁, ω₁ + S.nu y⟫_ℝ = ⟪ω₁, ω₁ + S.nu y⟫_ℝ := by rw [S.adj hwc, hwf]
    have e2 : ⟪ω₁, S.nu y⟫_ℝ = 0 := by
      rw [← fix, S.adj ha, a1, inner_zero_right]
    rw [k, inner_zero_left, inner_add_right, e2, add_zero] at e1
    exact hx0 (inner_self_eq_zero.1 e1.symm)
  have e : S.nu y = (T.p w a)⁻¹ • S.pr b (S.pr w ω₁) := by
    rw [k, map_smul, map_add, b1, fixy, zero_add, smul_smul, inv_mul_cancel₀ wa, one_smul]
  rw [e]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, hw, rfl⟩)

/-- So everything along `a` comes from it by way of a third state `v` and `b`. -/
theorem back {a b : X} (ha : T.p a c = 0) (hb : T.p b c = 0) (hab : T.p a b = 0) {x : X}
    (hx : T.p x c + T.p x a = 1) (hxc : T.p x c ≠ 0) (hx0 : S.nu x ≠ 0)
    {v : X} (hv : T.p v a + T.p v b = 1) (hva : T.p v a ≠ 0) (hvb : T.p v b ≠ 0)
    {η : E} (hη : S.pr a η = η) :
    η ∈ Submodule.span ℝ {z | ∃ w, T.p w a + T.p w b = 1 ∧ S.G a b v w (S.nu x) = z} := by
  have fix := S.pr_nu ha hx hxc
  have hvc := perp_of ha hb hab hv
  have e1 : S.pr a (S.pr v (S.pr b (S.pr v η))) = (T.p v b * T.p a v) • η := by
    have : S.pr a * (S.pr v * (S.pr b * (S.pr v * S.pr a))) =
        (T.p v b * T.p a v) • S.pr a := by
      simp only [S.sand hvc hb, S.pr_mul ha hvc, mul_smul_comm, smul_smul]
    have := congrArg (fun A : Module.End ℝ E => A η) this
    simp only [Module.End.mul_apply, LinearMap.smul_apply, hη] at this
    exact this
  have pos : T.p v b * T.p a v ≠ 0 := mul_ne_zero hvb fun k => hva (T.symm0 k)
  have e2 : S.pr a (S.pr v (S.pr b (S.pr v η))) ∈ Submodule.span ℝ
      {z | ∃ w, T.p w a + T.p w b = 1 ∧ S.G a b v w (S.nu x) = z} := by
    have m := S.from_one ha hb hab hx hxc hx0 (S.pr v η)
    refine Submodule.span_induction (p := fun z _ => S.pr a (S.pr v z) ∈ Submodule.span ℝ
      {z | ∃ w, T.p w a + T.p w b = 1 ∧ S.G a b v w (S.nu x) = z}) ?_ ?_ ?_ ?_ m
    · rintro _ ⟨w, hw, rfl⟩
      refine Submodule.subset_span ⟨w, hw, ?_⟩
      show S.pr a (S.pr v (S.pr b (S.pr w (S.pr a (S.nu x))))) = _
      rw [fix]
    · rw [map_zero, map_zero]; exact Submodule.zero_mem _
    · intro x y _ _ h1 h2; rw [map_add, map_add]; exact Submodule.add_mem _ h1 h2
    · intro r x _ h1; rw [map_smul, map_smul]; exact Submodule.smul_mem _ _ h1
  rw [e1] at e2
  have := Submodule.smul_mem _ (T.p v b * T.p a v)⁻¹ e2
  rwa [smul_smul, inv_mul_cancel₀ pos, one_smul] at this

/-- `N_a` is spanned by any vector `ω ≠ 0` of it and `J ω`. -/
theorem two_dim {a b : X} (ha : T.p a c = 0) (hb : T.p b c = 0) (hab : T.p a b = 0)
    {J : Module.End ℝ E} (JJ : J * J = -S.pr a)
    (num : ∀ u v, T.p u a + T.p u b = 1 → T.p v a + T.p v b = 1 →
        Num (S.pr a) J (S.pr a * (S.pr u * (S.pr v * S.pr a))))
    {ω ω' : E} (hω : S.pr a ω = ω) (h0 : ω ≠ 0) (hω' : S.pr a ω' = ω') :
    ω' ∈ Submodule.span ℝ {ω, J ω} := by
  obtain ⟨x, hx, hxc, hx0⟩ := S.nu_ne ha
  have fix := S.pr_nu ha hx hxc
  obtain ⟨v, hv, hva, hvb⟩ := T.third hab
  have hvc := perp_of ha hb hab hv
  have all : ∀ η, S.pr a η = η → η ∈ Submodule.span ℝ {S.nu x, J (S.nu x)} := by
    intro η hη
    refine Submodule.span_le.2 ?_ (S.back ha hb hab hx hxc hx0 hv hva hvb hη)
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨α, β, h1⟩ := num v w hv hw
    have h2 := S.C_eq ha hb hab hvc hw
    rw [h1] at h2
    have h3 := congrArg (fun A : Module.End ℝ E => A (S.nu x)) h2
    simp only [LinearMap.add_apply, LinearMap.smul_apply, fix] at h3
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
    refine ⟨α - T.p a v * T.p a w, β, ?_⟩
    rw [sub_smul, sub_add_eq_add_sub, h3]; abel
  exact pair_span JJ fix h0 (all ω hω) (all ω' hω')

end Sys

end ChainLaw
