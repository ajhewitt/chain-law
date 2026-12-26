import Shared.Grade.Hilbert
import Shared.Grade.Interpolate
import Shared.Grade.OneRow
import Shared.Grade.Polar

/-!
# The sum rule on a line

If the chain
constant is finite and more than one, then `g(x, a)^α + g(x, b)^α = 1` for all points `x` of the line of
an orthogonal pair `a`, `b`, with one exponent `α` for all lines.
-/

set_option autoImplicit false

noncomputable section

universe u

namespace ChainLaw

namespace PGrade

open PointPlane

variable {X : Type u} {G : PointPlane X} {g : PGrade G}

/-- **`Geometry.partner_as_origin`**: the chart at `b` is a dense part of a real Hilbert space with origin `a`, the
    partner map is the inversion `x ↦ -x/|x|²`, and `g(x, a)^2e = 1/(1 + |x|²)`. -/
theorem Mid.chart (h : g.Mid) {l a b : X} (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E) (_ : CompleteSpace E)
      (ι : g.Chart l b → E), DenseRange ι ∧ (∀ p r, ‖ι p - ι r‖ = g.rho hb p.1 r.1) ∧
      (∀ p, ι p = 0 ↔ p.1 = a) ∧
      (∀ p r : g.Chart l b, p.1 ≠ a → r.1 = G.pole p.1 l → ι r = -(1 / ‖ι p‖ ^ 2) • ι p) ∧
      ∀ p : g.Chart l b, g.g p.1 a ^ (2 * g.ex hb) * (1 + ‖ι p‖ ^ 2) = 1 := by
  have e0 := h.ex_pos hb
  have nab := G.ne_of_orth ab
  set e := g.ex hb with he
  -- the constant `k`
  obtain ⟨K, K0, bd⟩ := h.fin
  have K1 : 1 ≤ max 1 K := le_max_left _ _
  have bd' : ∀ {l b : X} (hb : G.orth b l), (g.kern hb).Bd 2 (max 1 K) := fun hb =>
    (bd hb).mono (by norm_num) (le_max_right _ _)
  obtain ⟨k₀, k0, hk⟩ := row_const (g := g) ha hb ab (δ := (max 1 K)⁻¹) (by positivity) fun hy => by
    have := h_ge K1 bd' ha hy
    rwa [inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
  -- the Hilbert space
  let _ := h.metric hb
  let o : g.Chart l b := ⟨a, ha, nab⟩
  obtain ⟨E, i1, i2, i3, ι, iso, dense, ι0⟩ := exists_hilbert (h.ptolemy hb) (h.hasInterp hb) o
  have dist_eq : ∀ p r : g.Chart l b, ‖ι p - ι r‖ = g.rho hb p.1 r.1 := fun p r => iso p r
  have inj : Function.Injective ι := fun p r k => by
    have := iso p r
    rw [k, sub_self, norm_zero] at this
    exact dist_eq_zero.1 this.symm
  have norm_eq : ∀ p : g.Chart l b, ‖ι p‖ = g.rho hb a p.1 := fun p => by
    have := dist_eq p o
    rw [ι0, sub_zero] at this
    rw [this]; exact rho_symm hb p.2.1 ha p.2.2 nab
  have ne0 : ∀ p : g.Chart l b, ι p ≠ 0 → p.1 ≠ a := fun p k k' => k (by
    rw [← ι0]; exact congrArg ι (Subtype.ext k'))
  -- the partner map
  obtain ⟨pr, hpr⟩ : ∃ pr : ∀ p : g.Chart l b, p.1 ≠ a → g.Chart l b, ∀ p k, (pr p k).1 = G.pole p.1 l :=
    ⟨fun p k => ⟨G.pole p.1 l, partner_on p.2.1, partner_neb ha hb ab p.2.1 k⟩, fun _ _ => rfl⟩
  classical
  let π' : g.Chart l b → E := fun p => if k : p.1 = a then 0 else ι (pr p k)
  have πe : ∀ (p : g.Chart l b) (k : p.1 ≠ a), Function.extend ι π' 0 (ι p) = ι (pr p k) :=
    fun p k => by
      rw [inj.extend_apply]
      show dite _ _ _ = _
      exact dif_neg k
  have pra : ∀ (p : g.Chart l b) (k : p.1 ≠ a), (pr p k).1 ≠ a := fun p k => by
    rw [hpr]; exact partner_nea ha hb ab p.2.1 p.2.2
  have ga : ∀ p : g.Chart l b, 0 < g.g p.1 a := fun p =>
    g.pos fun k => p.2.2 ((partner_unique ha p.2.1 k).trans (pole_a ha hb ab))
  have gb : ∀ p : g.Chart l b, 0 < g.D l b p.1 := fun p => g.D_pos hb p.2.1 p.2.2.symm
  have We : ∀ p : g.Chart l b, Function.extend ι (fun p : g.Chart l b => g.g p.1 a ^ (-e)) 1 (ι p) =
      g.g p.1 a ^ (-e) := fun p => inj.extend_apply _ _ _
  have Ve : ∀ p : g.Chart l b, Function.extend ι (fun p : g.Chart l b => g.D l b p.1 ^ (-e)) 1 (ι p) =
      g.D l b p.1 ^ (-e) := fun p => inj.extend_apply _ _ _
  have one_le : ∀ t : ℝ, 0 < t → t ≤ 1 → 1 ≤ t ^ (-e) := fun t t0 t1 => by
    rw [Real.rpow_neg t0.le, one_le_inv₀ (Real.rpow_pos_of_pos t0 _)]
    exact Real.rpow_le_one t0.le t1 e0.le
  have Dn : ∀ p r : X, 0 ≤ g.D l p r := fun _ _ => g.nonneg _ _
  -- the distance and the two weights
  have split : ∀ p r : g.Chart l b, g.rho hb p.1 r.1 =
      g.D l p.1 r.1 ^ e * (g.g p.1 a ^ (-e) * g.D l b r.1 ^ (-e)) := fun p r => by
    unfold rho q
    rw [D_xb ha hb ab, Real.div_rpow (Dn _ _) (mul_nonneg (g.nonneg _ _) (Dn _ _)),
      Real.mul_rpow (g.nonneg _ _) (Dn _ _), Real.rpow_neg (g.nonneg _ _),
      Real.rpow_neg (Dn _ _), div_eq_mul_inv, mul_inv]
  have D0 : ∀ p r : X, 0 ≤ g.q l b p r := fun _ _ => q_nonneg _ _ _ _
  have P : Polar (Set.range ι) (Function.extend ι π' 0) (k₀ ^ e)
      (Function.extend ι (fun p : g.Chart l b => g.g p.1 a ^ (-e)) 1)
      (Function.extend ι (fun p : g.Chart l b => g.D l b p.1 ^ (-e)) 1) :=
    { dense := dense
      zero := ⟨o, ι0⟩
      on := by
        rintro _ ⟨p, rfl⟩ p0
        have pa := ne0 p p0
        have pa' := pra p pa
        rw [πe p pa]
        refine ⟨⟨_, rfl⟩, fun k => pa' ?_, ?_⟩
        · rw [← ι0] at k; exact congrArg Subtype.val (inj k)
        · rw [πe _ pa']
          congr 1
          refine Subtype.ext ?_
          rw [hpr, hpr, partner_partner p.2.1]
      k0 := Real.rpow_pos_of_pos k0 _
      n1 := by
        rintro _ ⟨p, rfl⟩ p0
        have pa := ne0 p p0
        rw [πe p pa, eq_div_iff (norm_ne_zero_iff.2 p0), norm_eq, norm_eq, hpr]
        show g.q l b a (G.pole p.1 l) ^ e * g.q l b a p.1 ^ e = _
        rw [← Real.mul_rpow (D0 _ _) (D0 _ _), mul_comm, hk p.1 p.2.1 pa p.2.2]
      n2 := by
        rintro _ ⟨p, rfl⟩ _ ⟨r, rfl⟩ p0 r0
        have pa := ne0 p p0
        have ra := ne0 r r0
        rw [πe p pa, πe r ra, eq_div_iff (mul_ne_zero (norm_ne_zero_iff.2 p0) (norm_ne_zero_iff.2 r0)),
          dist_eq, dist_eq, norm_eq, norm_eq, hpr, hpr]
        show g.q l b (G.pole p.1 l) (G.pole r.1 l) ^ e * (g.q l b a p.1 ^ e * g.q l b a r.1 ^ e) =
          k₀ ^ e * g.q l b p.1 r.1 ^ e
        rw [← Real.mul_rpow (D0 _ _) (D0 _ _), ← Real.mul_rpow (D0 _ _) (mul_nonneg (D0 _ _) (D0 _ _)),
          ← Real.mul_rpow k0.le (D0 _ _)]
        congr 1
        have hp' := partner_on p.2.1
        have hr' := partner_on r.2.1
        have pa' := partner_nea ha hb ab p.2.1 p.2.2
        have ra' := partner_nea ha hb ab r.2.1 r.2.2
        have pb' := partner_neb ha hb ab p.2.1 pa
        have rb' := partner_neb ha hb ab r.2.1 ra
        have i1 := inversion (g := g) ha hb hp' hr' nab pa' pb' ra' rb'
        have i2 := partner_kern (g := g) ha hb ab k0 hk p.2.1 r.2.1 p.2.2 r.2.2
        have i3 := hk p.1 p.2.1 pa p.2.2
        have i4 := hk r.1 r.2.1 ra r.2.2
        rw [D_ab hb ha ab, D_ab ha hb (G.symm ab), q_symm hb hp' ha pb' nab, mul_one, mul_one] at i1
        rw [← i1]
        calc _ = g.q l a (G.pole p.1 l) (G.pole r.1 l) * (g.q l b a p.1 * g.q l b a (G.pole p.1 l)) *
              (g.q l b a r.1 * g.q l b a (G.pole r.1 l)) := by ring
          _ = k₀ * (k₀ * g.q l a (G.pole p.1 l) (G.pole r.1 l)) := by rw [i3, i4]; ring
          _ = _ := by rw [i2]
      W1 := by rintro _ ⟨p, rfl⟩; rw [We]; exact one_le _ (ga p) (g.le_one _ _)
      V1 := by rintro _ ⟨p, rfl⟩; rw [Ve]; exact one_le _ (gb p) (g.D_le _ _ _)
      W0 := by
        rw [← ι0, We]; show g.g a a ^ (-e) = 1; rw [g.self, Real.one_rpow]
      V0 := by
        rw [← ι0, Ve]; show g.D l b a ^ (-e) = 1; rw [D_ab ha hb (G.symm ab), Real.one_rpow]
      le := by
        rintro _ ⟨p, rfl⟩ _ ⟨r, rfl⟩
        rw [dist_eq, We, Ve, split]
        refine mul_le_of_le_one_left ?_ (Real.rpow_le_one (Dn _ _) (g.D_le _ _ _) e0.le)
        exact mul_nonneg (Real.rpow_nonneg (g.nonneg _ _) _) (Real.rpow_nonneg (Dn _ _) _)
      eq := by
        rintro _ ⟨p, rfl⟩ p0
        have pa := ne0 p p0
        rw [πe p pa, dist_eq, We, Ve, split, hpr, D_xx' p.2.1, Real.one_rpow, one_mul] }
  refine ⟨E, i1, i2, i3, ι, dense, dist_eq, fun p => ⟨fun k => ?_, fun k => ?_⟩, fun p r pa hr => ?_,
    fun p => ?_⟩
  · rw [← ι0] at k; exact congrArg Subtype.val (inj k)
  · rw [← ι0]; exact congrArg ι (Subtype.ext k)
  · have p0 : ι p ≠ 0 := fun k => pa (by rw [← ι0] at k; exact congrArg Subtype.val (inj k))
    have h1 := P.pi_eq ⟨p, rfl⟩ p0
    rw [πe p pa, P.k_eq ⟨p, rfl⟩ p0] at h1
    rw [← h1]
    exact congrArg ι (Subtype.ext (hr.trans (hpr p pa).symm))
  -- the rule for `W`
  · have S := P.sum_rule ⟨p, rfl⟩
    have pa := Real.rpow_pos_of_pos (ga p) e
    rw [We, Real.rpow_neg (g.nonneg _ _)] at S
    rw [← S, mul_comm 2 e, Real.rpow_mul (g.nonneg _ _), Real.rpow_two]
    field_simp

/-- **The sum rule on a line** -/
theorem Mid.binary (h : g.Mid) {l a b x : X} (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b)
    (hx : G.orth x l) : g.g x a ^ (2 * g.ex hb) + g.g x b ^ (2 * g.ex hb) = 1 := by
  have e0 := h.ex_pos hb
  have nab := G.ne_of_orth ab
  by_cases xb : x = b
  · rw [xb, g.self, (g.zero b a).2 (G.symm ab), Real.zero_rpow (by linarith), Real.one_rpow, zero_add]
  obtain ⟨E, _, _, _, ι, -, dist_eq, zero, -, S⟩ := h.chart ha hb ab
  let p : g.Chart l b := ⟨x, hx, xb⟩
  let o : g.Chart l b := ⟨a, ha, nab⟩
  have S := S p
  have ι0 : ι o = 0 := (zero o).2 rfl
  have n : ‖ι p‖ = g.rho hb x a := by
    have := dist_eq p o
    rwa [ι0, sub_zero] at this
  have r : g.rho hb x a = g.g x b ^ g.ex hb / g.g x a ^ g.ex hb := by
    unfold rho; rw [q_xa ha hb ab, Real.div_rpow (g.nonneg _ _) (g.nonneg _ _)]
  have ga : 0 < g.g x a := g.pos fun k => xb ((partner_unique ha hx k).trans (pole_a ha hb ab))
  have pa := Real.rpow_pos_of_pos ga (g.ex hb)
  rw [n, r] at S
  have two : ∀ y : X, g.g x y ^ (2 * g.ex hb) = (g.g x y ^ g.ex hb) ^ 2 := fun y => by
    rw [mul_comm, Real.rpow_mul (g.nonneg _ _), Real.rpow_two]
  have S : g.g x a ^ (2 * g.ex hb) * (1 + (g.g x b ^ g.ex hb / g.g x a ^ g.ex hb) ^ 2) = 1 := S
  rw [two] at S ⊢
  rw [two]
  field_simp at S
  exact S

/-- **Values close to one half** -/
theorem Mid.near_half (h : g.Mid) {l a b : X} (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b)
    {ε : ℝ} (hε : 0 < ε) : ∃ x, G.orth x l ∧ g.g x a ^ (2 * g.ex hb) < 1 / 2 + ε ∧
      g.g x b ^ (2 * g.ex hb) < 1 / 2 + ε := by
  obtain ⟨E, _, _, _, ι, dense, -, zero, -, S⟩ := h.chart ha hb ab
  -- a vector of length one
  obtain ⟨z, hz, za, zb⟩ := G.third l a b
  have w0 : ι ⟨z, hz, zb⟩ ≠ 0 := fun k => za ((zero _).1 k)
  set w := ι ⟨z, hz, zb⟩
  have nw := norm_pos_iff.2 w0
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ 2 * δ ≤ ε :=
    ⟨min (1 / 4) (ε / 2), by positivity, min_le_left _ _, by
      have := min_le_right (1 / 4) (ε / 2); linarith⟩
  obtain ⟨p, hp⟩ := Metric.denseRange_iff.1 dense (‖w‖⁻¹ • w) δ d0
  have n1 : ‖‖w‖⁻¹ • w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ nw.ne']
  rw [dist_eq_norm] at hp
  have h1 := abs_norm_sub_norm_le (‖w‖⁻¹ • w) (ι p)
  rw [n1] at h1
  have h2 := abs_le.1 (h1.trans hp.le)
  have Sp := S p
  have bin := h.binary ha hb ab p.2.1
  refine ⟨p.1, p.2.1, ?_⟩
  generalize g.g p.1 a ^ (2 * g.ex hb) = t at Sp bin ⊢
  generalize g.g p.1 b ^ (2 * g.ex hb) = t' at bin ⊢
  generalize ‖ι p‖ = N at h2 Sp
  have tp : 0 < 1 + N ^ 2 := by positivity
  have t_eq : t = 1 / (1 + N ^ 2) := by rw [eq_div_iff tp.ne']; exact Sp
  have lo : 2 - 2 * δ ≤ 1 + N ^ 2 := by nlinarith [sq_nonneg (N - 1)]
  have up : 1 + N ^ 2 ≤ 2 + 9 / 4 * δ := by
    have : N ^ 2 ≤ (1 + δ) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    nlinarith
  constructor
  · rw [t_eq, div_lt_iff₀ tp]
    have : (1 / 2 + 2 * δ) * (2 - 2 * δ) ≤ (1 / 2 + ε) * (1 + N ^ 2) :=
      mul_le_mul (by linarith) lo (by linarith) (by linarith)
    nlinarith
  · have k : 1 / 2 - 2 * δ < 1 / (1 + N ^ 2) := by
      rw [lt_div_iff₀ tp]
      have : (1 / 2 - 2 * δ) * (1 + N ^ 2) ≤ (1 / 2 - 2 * δ) * (2 + 9 / 4 * δ) :=
        mul_le_mul_of_nonneg_left up (by linarith)
      nlinarith
    linarith

end PGrade

end ChainLaw
