import Shared.Grade.Chart
import Shared.Grade.Kernel
import Shared.Grade.Midpoint

/-!
# The charts of the lines as metric spaces

The chain
constant is the same for all charts, and for `1 < F 2 < ∞` a power of the kernel is a metric with the
inequality of Ptolemy.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

namespace PGrade

open PointPlane

variable {X : Type*} {G : PointPlane X} (g : PGrade G)

/-- **The chart** of the line `l^⊥` at `b`: the points of the line other than `b`. -/
def Chart (_ : PGrade G) (l b : X) : Type _ := {x : X // G.orth x l ∧ x ≠ b}

/-- The chart with its kernel -/
def kern {l b : X} (hb : G.orth b l) : Kern (g.Chart l b) where
  q x y := g.q l b x.1 y.1
  nonneg _ _ := q_nonneg _ _ _ _
  zero x y := by
    constructor
    · intro h
      by_contra k
      exact (q_pos (g := g) hb x.2.1 y.2.1 x.2.2 y.2.2 fun e => k (Subtype.ext e)).ne' h
    · rintro rfl; exact q_self x.2.1
  symm x y := q_symm hb x.2.1 y.2.1 x.2.2 y.2.2
  sim u v u' v' uv uv' := by
    obtain ⟨T, h1, h2, h3, κ, κ0, e, -⟩ := g.exists_sim hb u.2.1 v.2.1 hb u'.2.1 v'.2.1 u.2.2 v.2.2
      (fun k => uv (Subtype.ext k)) u'.2.2 v'.2.2 (fun k => uv' (Subtype.ext k))
    refine ⟨fun x => ⟨T.f x.1, T.on x.2.1, fun k => x.2.2 (T.inj x.2.1 hb (k.trans h1.symm))⟩, κ, κ0,
      Subtype.ext h2, Subtype.ext h3, fun x y => e x.2.1 y.2.1 x.2.2 y.2.2⟩

variable {g}

theorem kern_q {l b : X} (hb : G.orth b l) (x y : g.Chart l b) : (g.kern hb).q x y = g.q l b x.1 y.1 := rfl

/-- two points of the chart -/
theorem exists_two {l b : X} (hb : G.orth b l) : ∃ x y : g.Chart l b, x ≠ y := by
  obtain ⟨x, hx, x1, -⟩ := G.third l b b
  obtain ⟨y, hy, y1, y2⟩ := G.third l b x
  exact ⟨⟨x, hx, x1⟩, ⟨y, hy, y1⟩, fun e => y2 (congrArg Subtype.val e).symm⟩

theorem kern_two {l b : X} (hb : G.orth b l) : (g.kern hb).Two := exists_two hb

/-- **A bound for chains holds in every chart if it holds in one.** -/
theorem bd_transfer {l b m c : X} (hb : G.orth b l) (hc : G.orth c m) {n : ℕ} (hn : 1 ≤ n) {K : ℝ}
    (h : (g.kern hb).Bd n K) : (g.kern hc).Bd n K := by
  obtain ⟨u, v, uv⟩ := exists_two (g := g) hc
  obtain ⟨u', v', uv'⟩ := exists_two (g := g) hb
  obtain ⟨T, h1, -, -, κ, κ0, e, -⟩ := g.exists_sim hc u.2.1 v.2.1 hb u'.2.1 v'.2.1 u.2.2 v.2.2
    (fun k => uv (Subtype.ext k)) u'.2.2 v'.2.2 (fun k => uv' (Subtype.ext k))
  intro x M hM
  have := h (fun i => ⟨T.f (x i).1, T.on (x i).2.1,
    fun k => (x i).2.2 (T.inj (x i).2.1 hc (k.trans h1.symm))⟩) (κ * M) fun i hi => by
      show g.q l b (T.f (x i).1) (T.f (x (i + 1)).1) ≤ _
      rw [e (x i).2.1 (x _).2.1 (x i).2.2 (x _).2.2]
      exact mul_le_mul_of_nonneg_left (hM i hi) κ0.le
  have : g.q l b (T.f (x 0).1) (T.f (x n).1) ≤ K * (κ * M) := this
  rw [e (x 0).2.1 (x n).2.1 (x 0).2.2 (x n).2.2] at this
  refine le_of_mul_le_mul_left ?_ κ0
  calc κ * (g.kern hc).q (x 0) (x n) ≤ K * (κ * M) := this
    _ = κ * (K * M) := by ring

theorem F_same {l b m c : X} (hb : G.orth b l) (hc : G.orth c m) {n : ℕ} (hn : 1 ≤ n) :
    (g.kern hb).F n = (g.kern hc).F n := by
  unfold Kern.F
  congr 1
  ext K
  exact ⟨fun h => ⟨h.1, bd_transfer hb hc hn h.2⟩, fun h => ⟨h.1, bd_transfer hc hb hn h.2⟩⟩

variable (g) in
/-- `1 < F 2 < ∞`: the chain constant is finite and more than one. -/
structure Mid : Prop where
  fin : ∃ K, 0 ≤ K ∧ ∀ {l b : X} (hb : G.orth b l), (g.kern hb).Bd 2 K
  gt : ∀ {l b : X} (hb : G.orth b l), 1 < (g.kern hb).F 2

/-- the exponent of the metric -/
def ex (g : PGrade G) {l b : X} (hb : G.orth b l) : ℝ := (g.kern hb).expo

theorem ex_same {l b m c : X} (hb : G.orth b l) (hc : G.orth c m) : g.ex hb = g.ex hc := by
  unfold ex Kern.expo; rw [F_same hb hc (by norm_num)]

theorem Mid.ex_pos (h : g.Mid) {l b : X} (hb : G.orth b l) : 0 < g.ex hb := Kern.expo_pos (h.gt hb)

/-- **The metric of a chart** -/
@[instance_reducible]
def Mid.metric (h : g.Mid) {l b : X} (hb : G.orth b l) : MetricSpace (g.Chart l b) where
  dist := (g.kern hb).rho
  dist_self x := Kern.rho_self (h.gt hb) x
  dist_comm x y := Kern.rho_symm x y
  dist_triangle x y z := by
    obtain ⟨K, h0, h1⟩ := h.fin
    exact Kern.rho_tri h0 (h1 hb) (kern_two hb) (h.gt hb) x y z
  eq_of_dist_eq_zero h' := (Kern.rho_zero (h.gt hb)).1 h'

/-- the distance -/
def rho (g : PGrade G) {l b : X} (hb : G.orth b l) (x y : X) : ℝ := g.q l b x y ^ g.ex hb

theorem Mid.dist_eq (h : g.Mid) {l b : X} (hb : G.orth b l) (x y : g.Chart l b) :
    (h.metric hb).dist x y = g.rho hb x.1 y.1 := rfl

/-- **Two charts of a line differ by an inversion.** -/
theorem inversion {l a b x y : X} (ha : G.orth a l) (hb : G.orth b l) (hx : G.orth x l)
    (hy : G.orth y l) (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) :
    g.q l a x y * (g.q l b x a * g.q l b a y * (g.D l a b * g.D l b a)) = g.q l b x y := by
  have h1 := (g.D_pos hx ha xa).ne'
  have h2 := (g.D_pos ha hy ya.symm).ne'
  have h3 := (g.D_pos hx hb xb).ne'
  have h4 := (g.D_pos hb hy yb.symm).ne'
  have h5 := (g.D_pos ha hb ab).ne'
  have h6 := (g.D_pos hb ha ab.symm).ne'
  unfold q
  field_simp

theorem rho_inversion {l a b x y : X} (ha : G.orth a l) (hb : G.orth b l) (hx : G.orth x l)
    (hy : G.orth y l) (ab : a ≠ b) (xa : x ≠ a) (xb : x ≠ b) (ya : y ≠ a) (yb : y ≠ b) :
    g.rho ha x y * (g.rho hb x a * g.rho hb a y * (g.D l a b * g.D l b a) ^ g.ex hb) =
      g.rho hb x y := by
  have D0 : 0 ≤ g.D l a b * g.D l b a := mul_nonneg (g.nonneg _ _) (g.nonneg _ _)
  have q0 := q_nonneg (g := g) l b x a
  have q1 := q_nonneg (g := g) l b a y
  have q2 := q_nonneg (g := g) l a x y
  unfold rho
  rw [ex_same ha hb, ← Real.mul_rpow q0 q1, ← Real.mul_rpow (mul_nonneg q0 q1) D0,
    ← Real.mul_rpow q2 (mul_nonneg (mul_nonneg q0 q1) D0), inversion ha hb hx hy ab xa xb ya yb]

theorem rho_symm {l b x y : X} (hb : G.orth b l) (hx : G.orth x l) (hy : G.orth y l) (xb : x ≠ b)
    (yb : y ≠ b) : g.rho hb x y = g.rho hb y x := by unfold rho; rw [q_symm hb hx hy xb yb]

theorem rho_pos {l b x y : X} (hb : G.orth b l) (hx : G.orth x l) (hy : G.orth y l) (xb : x ≠ b)
    (yb : y ≠ b) (xy : x ≠ y) : 0 < g.rho hb x y := Real.rpow_pos_of_pos (q_pos hb hx hy xb yb xy) _

/-- **The inequality of Ptolemy in a chart** is the triangle inequality in another chart. -/
theorem Mid.ptolemy (h : g.Mid) {l b : X} (hb : G.orth b l) :
    @Ptolemy _ (h.metric hb).toPseudoMetricSpace := by
  let _ := h.metric hb
  intro x y z w
  by_cases xw : x = w
  · rw [xw, dist_self, zero_mul, add_zero, mul_comm, dist_comm w y, dist_comm z w]
  by_cases yw : y = w
  · rw [yw, dist_self, mul_zero, zero_add, dist_comm z w]
  by_cases zw : z = w
  · rw [zw, dist_self, mul_zero]
    exact add_nonneg (mul_nonneg dist_nonneg dist_nonneg) (mul_nonneg dist_nonneg dist_nonneg)
  have hw : G.orth w.1 l := w.2.1
  have xw' : x.1 ≠ w.1 := fun e => xw (Subtype.ext e)
  have yw' : y.1 ≠ w.1 := fun e => yw (Subtype.ext e)
  have zw' : z.1 ≠ w.1 := fun e => zw (Subtype.ext e)
  -- the triangle inequality in the chart at `w`
  have tri := (h.metric hw).dist_triangle ⟨x.1, x.2.1, xw'⟩ ⟨z.1, z.2.1, zw'⟩ ⟨y.1, y.2.1, yw'⟩
  have tri : g.rho hw x.1 y.1 ≤ g.rho hw x.1 z.1 + g.rho hw z.1 y.1 := tri
  have e1 := rho_inversion (g := g) hw hb x.2.1 y.2.1 w.2.2 xw' x.2.2 yw' y.2.2
  have e2 := rho_inversion (g := g) hw hb x.2.1 z.2.1 w.2.2 xw' x.2.2 zw' z.2.2
  have e3 := rho_inversion (g := g) hw hb z.2.1 y.2.1 w.2.2 zw' z.2.2 yw' y.2.2
  have px := rho_pos (g := g) hb x.2.1 w.2.1 x.2.2 w.2.2 xw'
  have pz := rho_pos (g := g) hb z.2.1 w.2.1 z.2.2 w.2.2 zw'
  have py := rho_pos (g := g) hb w.2.1 y.2.1 w.2.2 y.2.2 yw'.symm
  have sz := rho_symm (g := g) hb w.2.1 z.2.1 w.2.2 z.2.2
  have pc : 0 < (g.D l w.1 b * g.D l b w.1) ^ g.ex hb :=
    Real.rpow_pos_of_pos (mul_pos (g.D_pos hw hb w.2.2) (g.D_pos hb hw w.2.2.symm)) _
  set c := (g.D l w.1 b * g.D l b w.1) ^ g.ex hb
  show g.rho hb x.1 y.1 * g.rho hb z.1 w.1 ≤ g.rho hb x.1 z.1 * g.rho hb y.1 w.1 +
    g.rho hb x.1 w.1 * g.rho hb y.1 z.1
  rw [rho_symm hb y.2.1 w.2.1 y.2.2 w.2.2, rho_symm hb y.2.1 z.2.1 y.2.2 z.2.2, ← e1, ← e2, ← e3, sz]
  set A := g.rho hb x.1 w.1
  set B := g.rho hb w.1 y.1
  set C := g.rho hb z.1 w.1
  have := mul_le_mul_of_nonneg_left tri (show 0 ≤ A * B * C * c by positivity)
  linarith

end PGrade

end ChainLaw
