import Shared.Grade.ChartKern

/-!
# One row and the chain constant

The readings from
one point along one line bound the growth of chains in every chart.
-/

set_option autoImplicit false

noncomputable section

namespace ChainLaw

/-- a bound for the chains of two steps, from one ball -/
theorem Kern.bd_of_ball {Y : Type*} (Q : Kern Y) {b c : Y} (bc : b ≠ c) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ y, Q.q b y ≤ Q.q b c → Q.q y c ≤ K * Q.q b c) : Q.Bd 2 K := by
  -- the case in which the second step is the longer one
  have key : ∀ x z y, Q.q z x ≤ Q.q z y → Q.q x y ≤ K * Q.q z y := by
    intro x z y le
    by_cases zy : z = y
    · subst zy
      rw [Q.self] at le ⊢
      have : z = x := (Q.zero z x).1 (le_antisymm le (Q.nonneg _ _))
      rw [this, Q.self, mul_zero]
    · obtain ⟨σ, κ, κ0, h1, h2, e⟩ := Q.sim z y b c zy bc
      have := h (σ x) (by rw [← h1, ← h2, e, e]; exact mul_le_mul_of_nonneg_left le κ0.le)
      rw [← h1, ← h2, e, e] at this
      refine le_of_mul_le_mul_left ?_ κ0
      linarith
  intro x M hM
  have h0 := hM 0 (by norm_num)
  have h1 := hM 1 (by norm_num)
  rw [zero_add] at h0
  rw [show 1 + 1 = 2 from rfl] at h1
  have M0 : 0 ≤ M := (Q.nonneg _ _).trans h0
  rcases le_total (Q.q (x 1) (x 0)) (Q.q (x 1) (x 2)) with k | k
  · exact (key _ _ _ k).trans (mul_le_mul_of_nonneg_left h1 hK)
  · rw [Q.symm (x 0) (x 2)]
    refine (key _ _ _ k).trans (mul_le_mul_of_nonneg_left ?_ hK)
    rw [Q.symm]; exact h0

namespace PGrade

open PointPlane

variable {X : Type*} {G : PointPlane X} (g : PGrade G)

namespace Pty

variable {g}

/-- `π T π` with the partner maps `π` -/
def conj {l m : X} (T : g.Pty l m) : g.Pty l m where
  f x := G.pole (T.f (G.pole x l)) m
  i x := G.pole (T.i (G.pole x m)) l
  on h := partner_on (T.on (partner_on h))
  oi h := partner_on (T.oi (partner_on h))
  fi {x} h := by rw [partner_partner (T.on (partner_on h)), T.fi (partner_on h), partner_partner h]
  if' {x} h := by rw [partner_partner (T.oi (partner_on h)), T.if' (partner_on h), partner_partner h]
  conf := T.conf'
  conf' := by
    obtain ⟨r, s, pos, eq⟩ := T.conf
    refine ⟨r, s, pos, fun x y hx hy => ?_⟩
    beta_reduce
    rw [partner_partner hx, partner_partner hy, partner_partner (T.on hx), partner_partner (T.on hy)]
    exact eq x y hx hy

end Pty

variable {g}

section line

variable {l a b : X} (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b)

/-- the partner of `a` is `b` -/
theorem pole_a (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) : G.pole a l = b :=
  (partner_unique ha hb (G.symm ab)).symm

theorem pole_b (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) : G.pole b l = a :=
  (partner_unique hb ha ab).symm

theorem D_ab (hb : G.orth b l) (ha : G.orth a l) (ab : G.orth a b) : g.D l a b = 1 := by
  unfold D; rw [pole_b ha hb ab, g.self]

theorem D_xb (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) (x : X) : g.D l x b = g.g x a := by
  unfold D; rw [pole_b ha hb ab]

theorem D_xa (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) (x : X) : g.D l x a = g.g x b := by
  unfold D; rw [pole_a ha hb ab]

theorem D_xx' {x : X} (hx : G.orth x l) : g.D l x (G.pole x l) = 1 := by
  rw [g.D_partner hx, g.self]

/-- the partner of a third point is a third point -/
theorem partner_nea (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) {x : X} (hx : G.orth x l)
    (xb : x ≠ b) : G.pole x l ≠ a := fun k => xb (by
  rw [← partner_partner hx, k, pole_a ha hb ab])

theorem partner_neb (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) {x : X} (hx : G.orth x l)
    (xa : x ≠ a) : G.pole x l ≠ b := partner_nea hb ha (G.symm ab) hx xa

/-- `r x = q_b(x, a) = g(x, b)/g(x, a)` -/
theorem q_xa (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) (x : X) :
    g.q l b x a = g.g x b / g.g x a := by
  unfold q
  rw [D_xa ha hb ab, D_xb ha hb ab, D_ab ha hb (G.symm ab), mul_one]

/-- and `r x = q_b(a, x) = g(a, x')/g(b, x')` -/
theorem q_ax (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) (x : X) :
    g.q l b a x = g.D l a x / g.D l b x := by
  unfold q
  rw [D_ab hb ha ab, one_mul]

/-- The returns bound the chain constant from below. -/
theorem returns (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) {K : ℝ}
    (h : (g.kern hb).Bd 2 K) {x : X} (hx : G.orth x l) (xa : x ≠ a) (xb : x ≠ b) :
    1 ≤ K * max (g.g x a * g.g a x) (g.g x b * g.g b x) := by
  set x' := G.pole x l with hx'
  have o' := partner_on hx
  have xb' := partner_neb ha hb ab hx xa
  have pa := g.pos (fun k => xb ((pole_a ha hb ab).symm.trans (partner_unique ha hx k).symm).symm)
  have pb := g.pos fun k => xa ((pole_b ha hb ab).symm.trans (partner_unique hb hx (G.symm k)).symm).symm
  have ne : ¬ G.orth x a := fun k => xb ((partner_unique ha hx k).trans (pole_a ha hb ab))
  have ne' : ¬ G.orth b x := fun k => xa ((partner_unique hb hx (G.symm k)).trans (pole_b ha hb ab))
  have p1 := g.pos ne
  have p2 := g.pos ne'
  -- the chain `x, a, x'` in the chart at `b`
  have q1 : g.q l b x a = g.g x b / g.g x a := q_xa ha hb ab x
  have q2 : g.q l b a x' = g.g a x / g.g b x := by
    rw [q_ax ha hb ab, g.D_partner hx, g.D_partner hx]
  have q3 : g.q l b x x' = 1 / (g.g x a * g.g b x) := by
    unfold q; rw [D_xx' hx, D_xb ha hb ab, g.D_partner hx]
  let c : ℕ → g.Chart l b := fun i =>
    if i = 0 then ⟨x, hx, xb⟩ else if i = 1 then ⟨a, ha, G.ne_of_orth ab⟩ else ⟨x', o', xb'⟩
  have := h c (max (g.g x b / g.g x a) (g.g a x / g.g b x)) fun i hi => by
    interval_cases i
    · show g.q l b x a ≤ _; rw [q1]; exact le_max_left _ _
    · show g.q l b a x' ≤ _; rw [q2]; exact le_max_right _ _
  have : g.q l b x x' ≤ K * _ := this
  rw [q3, div_le_iff₀ (mul_pos p1 p2)] at this
  refine this.trans (le_of_eq ?_)
  rw [mul_assoc, max_mul_of_nonneg _ _ (mul_pos p1 p2).le, max_comm]
  congr 2 <;> field_simp

/-- **the readings of the points of a line on an orthogonal pair** -/
theorem m_ge (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) {K : ℝ} (K1 : 1 ≤ K)
    (h : (g.kern hb).Bd 2 K) {x : X} (hx : G.orth x l) : 1 ≤ K * max (g.g x a) (g.g x b) := by
  by_cases xa : x = a
  · rw [xa, g.self]; exact K1.trans (le_mul_of_one_le_right (by linarith) (le_max_left _ _))
  by_cases xb : x = b
  · rw [xb, g.self]; exact K1.trans (le_mul_of_one_le_right (by linarith) (le_max_right _ _))
  refine (returns ha hb ab h hx xa xb).trans (mul_le_mul_of_nonneg_left (max_le_max ?_ ?_) (by linarith))
  · exact mul_le_of_le_one_right (g.nonneg _ _) (g.le_one _ _)
  · exact mul_le_of_le_one_right (g.nonneg _ _) (g.le_one _ _)

/-- **the returns from a point through an orthogonal pair** -/
theorem returns' {K : ℝ} (K1 : 1 ≤ K) (h : ∀ {l b : X} (hb : G.orth b l), (g.kern hb).Bd 2 K)
    (ha : G.orth a l) {y : X} (hy : G.orth y l) :
    1 ≤ K * max (g.g a y * g.g y a) (g.g a (G.pole y l) * g.g (G.pole y l) a) := by
  have hy' := partner_on hy
  have yy' := partner_orth hy
  by_cases ya : a = y
  · rw [← ya, g.self, one_mul]
    exact K1.trans (le_mul_of_one_le_right (by linarith) (le_max_left _ _))
  by_cases yb : a = G.pole y l
  · rw [← yb, g.self, one_mul]
    exact K1.trans (le_mul_of_one_le_right (by linarith) (le_max_right _ _))
  exact returns hy hy' (G.symm yy') (h hy') ha ya yb

theorem h_ge {K : ℝ} (K1 : 1 ≤ K) (h : ∀ {l b : X} (hb : G.orth b l), (g.kern hb).Bd 2 K)
    (ha : G.orth a l) {y : X} (hy : G.orth y l) :
    1 ≤ K * max (g.g a y) (g.g a (G.pole y l)) := by
  refine (returns' K1 h ha hy).trans (mul_le_mul_of_nonneg_left (max_le_max ?_ ?_) (by linarith))
  · exact mul_le_of_le_one_right (g.nonneg _ _) (g.le_one _ _)
  · exact mul_le_of_le_one_right (g.nonneg _ _) (g.le_one _ _)

/-- `g(a, x') ≤ r x` -/
theorem radius (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) {x : X} (hx : G.orth x l)
    (xb : x ≠ b) : g.D l a x ≤ g.q l b a x := by
  rw [q_ax ha hb ab]
  have p := g.D_pos hb hx xb.symm
  rw [le_div_iff₀ p]
  exact mul_le_of_le_one_right (g.nonneg _ _) (g.D_le _ _ _)

/-- the projectivities that fix `a` and `b` keep `r x · r x'` -/
theorem conj_const (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) {δ : ℝ} (δ0 : 0 < δ)
    (hδ : ∀ {y}, G.orth y l → δ ≤ max (g.g a y) (g.g a (G.pole y l))) {T : g.Pty l l}
    (Ta : T.f a = a) (Tb : T.f b = b) {κ κ' : ℝ} (κ0 : 0 < κ) (κ0' : 0 < κ')
    (e : ∀ {x y}, G.orth x l → G.orth y l → x ≠ b → y ≠ b → g.q l b (T.f x) (T.f y) = κ * g.q l b x y)
    (e' : ∀ {x y}, G.orth x l → G.orth y l → x ≠ b → y ≠ b →
      g.q l b (T.conj.f x) (T.conj.f y) = κ' * g.q l b x y) : κ * κ' = 1 := by
  have nab := G.ne_of_orth ab
  have pa := pole_a ha hb ab
  have pb := pole_b ha hb ab
  have Ca : T.conj.f a = a := by
    show G.pole (T.f (G.pole a l)) l = a
    rw [pa, Tb, pb]
  have Cb : T.conj.f b = b := by
    show G.pole (T.f (G.pole b l)) l = b
    rw [pb, Ta, pa]
  -- a family of points along which both numbers tend to zero
  have shrink : ∀ c : ℝ, 0 < c → c < 1 → (∀ z, G.orth z l → z ≠ a → z ≠ b → ∃ z1, G.orth z1 l ∧ z1 ≠ a ∧
      z1 ≠ b ∧ g.q l b a z1 = c * g.q l b a z ∧
      g.q l b a (G.pole z1 l) = c * g.q l b a (G.pole z l)) → False := by
    intro c c0 c1 step
    obtain ⟨z, hz, za, zb⟩ := G.third l a b
    have seq : ∀ n : ℕ, ∃ z1, G.orth z1 l ∧ z1 ≠ a ∧ z1 ≠ b ∧ g.q l b a z1 = c ^ n * g.q l b a z ∧
        g.q l b a (G.pole z1 l) = c ^ n * g.q l b a (G.pole z l) := by
      intro n
      induction n with
      | zero => exact ⟨z, hz, za, zb, by rw [pow_zero, one_mul], by rw [pow_zero, one_mul]⟩
      | succ n ih =>
        obtain ⟨z1, h1, h2, h3, h4, h5⟩ := ih
        obtain ⟨z2, k1, k2, k3, k4, k5⟩ := step z1 h1 h2 h3
        exact ⟨z2, k1, k2, k3, by rw [k4, h4]; ring, by rw [k5, h5]; ring⟩
    set M := max (g.q l b a z) (g.q l b a (G.pole z l)) with hM
    have M0 : 0 ≤ M := (q_nonneg _ _ _ _).trans (le_max_left _ _)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < δ / (M + 1) by positivity) c1
    rw [lt_div_iff₀ (by positivity)] at hn
    obtain ⟨z1, h1, h2, h3, h4, h5⟩ := seq n
    have cn : 0 < c ^ n := pow_pos c0 n
    have r1 := radius (g := g) ha hb ab h1 h3
    have r2 := radius (g := g) ha hb ab (partner_on h1) (partner_neb ha hb ab h1 h2)
    rw [g.D_partner h1, h5] at r2
    rw [h4] at r1
    have b1 : c ^ n * g.q l b a z ≤ c ^ n * M := mul_le_mul_of_nonneg_left (le_max_left _ _) cn.le
    have b2 : c ^ n * g.q l b a (G.pole z l) ≤ c ^ n * M :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) cn.le
    have b3 : c ^ n * M < δ := by nlinarith
    have := hδ h1
    rcases le_max_iff.1 this with k | k
    · linarith
    · have : g.g a (G.pole z1 l) ≤ c ^ n * g.q l b a z := r1
      linarith
  -- the action of `S = T T*` on points and on partners
  have mult : ∀ z, G.orth z l → z ≠ b → g.q l b a (T.f z) = κ * g.q l b a z := fun z hz zb => by
    have := e ha hz nab zb; rwa [Ta] at this
  have mult' : ∀ z, G.orth z l → z ≠ b → g.q l b a (T.conj.f z) = κ' * g.q l b a z := fun z hz zb => by
    have := e' ha hz nab zb; rwa [Ca] at this
  have nb : ∀ {S : g.Pty l l}, S.f b = b → ∀ {z}, G.orth z l → z ≠ b → S.f z ≠ b :=
    fun hS _ hz zb k => zb (Pty.inj _ hz hb (k.trans hS.symm))
  have na : ∀ {S : g.Pty l l}, S.f a = a → ∀ {z}, G.orth z l → z ≠ a → S.f z ≠ a :=
    fun hS _ hz za k => za (Pty.inj _ hz ha (k.trans hS.symm))
  have part : ∀ z, G.orth z l → G.pole (T.f (T.conj.f z)) l = T.conj.f (T.f (G.pole z l)) := by
    intro z hz
    show G.pole (T.f (G.pole (T.f (G.pole z l)) l)) l = G.pole (T.f (G.pole (T.f (G.pole z l)) l)) l
    rfl
  have S1 : ∀ z, G.orth z l → z ≠ a → z ≠ b → g.q l b a (T.f (T.conj.f z)) = κ * κ' * g.q l b a z ∧
      g.q l b a (G.pole (T.f (T.conj.f z)) l) = κ * κ' * g.q l b a (G.pole z l) := by
    intro z hz za zb
    have hz' := partner_on hz
    have zb' := partner_neb ha hb ab hz za
    constructor
    · rw [mult _ (T.conj.on hz) (nb Cb hz zb), mult' z hz zb]; ring
    · rw [part z hz, mult' _ (T.on hz') (nb Tb hz' zb'), mult _ hz' zb']; ring
  rcases lt_trichotomy (κ * κ') 1 with k | k | k
  · exact (shrink _ (mul_pos κ0 κ0') k fun z hz za zb => ⟨T.f (T.conj.f z), T.on (T.conj.on hz),
      na Ta (T.conj.on hz) (na Ca hz za), nb Tb (T.conj.on hz) (nb Cb hz zb), S1 z hz za zb⟩).elim
  · exact k
  · refine (shrink (κ * κ')⁻¹ (inv_pos.2 (mul_pos κ0 κ0')) (inv_lt_one_of_one_lt₀ k)
      fun z hz za zb => ?_).elim
    -- the inverse
    have w1 : G.orth (T.conj.i (T.i z)) l := T.conj.oi (T.oi hz)
    have w2 : T.f (T.conj.f (T.conj.i (T.i z))) = z := by rw [T.conj.if' (T.oi hz), T.if' hz]
    have w3 : T.conj.i (T.i z) ≠ a := fun k => za (by rw [← w2, k, Ca, Ta])
    have w4 : T.conj.i (T.i z) ≠ b := fun k => zb (by rw [← w2, k, Cb, Tb])
    have := S1 _ w1 w3 w4
    rw [w2] at this
    have p := (mul_pos κ0 κ0').ne'
    exact ⟨_, w1, w3, w4, by rw [this.1, inv_mul_cancel_left₀ p], by rw [this.2, inv_mul_cancel_left₀ p]⟩

/-- `r x · r x' = k`. -/
theorem row_const (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) {δ : ℝ} (δ0 : 0 < δ)
    (hδ : ∀ {y}, G.orth y l → δ ≤ max (g.g a y) (g.g a (G.pole y l))) :
    ∃ k, 0 < k ∧ ∀ x, G.orth x l → x ≠ a → x ≠ b → g.q l b a x * g.q l b a (G.pole x l) = k := by
  have nab := G.ne_of_orth ab
  obtain ⟨z, hz, za, zb⟩ := G.third l a b
  refine ⟨g.q l b a z * g.q l b a (G.pole z l), mul_pos (q_pos hb ha hz nab zb za.symm)
    (q_pos hb ha (partner_on hz) nab (partner_neb ha hb ab hz za) (partner_nea ha hb ab hz zb).symm),
    fun x hx xa xb => ?_⟩
  obtain ⟨T, Tb, Ta, Tz⟩ := g.exists_fix hb ha hz ha hx nab zb nab xb za.symm xa.symm
  obtain ⟨κ, κ0, e⟩ := T.sim hb
  obtain ⟨κ', κ0', e'⟩ := T.conj.sim hb
  have Cb : T.conj.f b = b := by
    show G.pole (T.f (G.pole b l)) l = b
    rw [pole_b ha hb ab, Ta, pole_a ha hb ab]
  have Ca : T.conj.f a = a := by
    show G.pole (T.f (G.pole a l)) l = a
    rw [pole_a ha hb ab, Tb, pole_b ha hb ab]
  rw [Tb] at e
  rw [Cb] at e'
  have one := conj_const ha hb ab δ0 hδ Ta Tb κ0 κ0' e e'
  have h1 := e ha hz nab zb
  have h2 := e' ha (partner_on hz) nab (partner_neb ha hb ab hz za)
  have h3 : T.conj.f (G.pole z l) = G.pole x l := by
    show G.pole (T.f (G.pole (G.pole z l) l)) l = _
    rw [partner_partner hz, Tz]
  rw [Ta, Tz] at h1
  rw [Ca, h3] at h2
  rw [h1, h2]
  linear_combination (g.q l b a z * g.q l b a (G.pole z l)) * one

/-- One row with `h(a, l) > 0` bounds all chains. -/
theorem onerow (ha : G.orth a l) {δ : ℝ} (δ0 : 0 < δ)
    (hδ : ∀ {y}, G.orth y l → δ ≤ max (g.g a y) (g.g a (G.pole y l))) :
    ∃ K, 0 ≤ K ∧ ∀ {m c : X} (hc : G.orth c m), (g.kern hc).Bd 2 K := by
  set b := G.pole a l with hbdef
  have hb : G.orth b l := partner_on ha
  have ab : G.orth a b := G.symm (partner_orth ha)
  have nab := G.ne_of_orth ab
  suffices h : ∃ (c : X) (hc : G.orth c l) (K : ℝ), 0 ≤ K ∧ (g.kern hc).Bd 2 K by
    obtain ⟨c, hc, K, h0, h1⟩ := h
    exact ⟨K, h0, fun hc' => bd_transfer hc hc' (by norm_num) h1⟩
  obtain ⟨k, k0, hk⟩ := row_const ha hb ab δ0 hδ
  by_cases big : ∃ c, G.orth c l ∧ c ≠ a ∧ c ≠ b ∧ k / δ < g.q l b a c
  · -- a ball in the chart at `a`
    obtain ⟨c, hc, ca, cb, lt⟩ := big
    have qab : ∀ y, G.orth y l → y ≠ a → y ≠ b → g.q l a b y * g.q l b a y = 1 := by
      intro y hy ya yb
      rw [q_ax ha hb ab, q_ax hb ha (G.symm ab)]
      have p1 := (g.D_pos ha hy ya.symm).ne'
      have p2 := (g.D_pos hb hy yb.symm).ne'
      field_simp
    have rc := q_pos (g := g) hb ha hc nab cb ca.symm
    have rc' := q_pos (g := g) ha hb hc nab.symm ca cb.symm
    have dca := g.D_pos hc ha ca
    refine ⟨a, ha, (g.D l c a * δ * g.q l a b c)⁻¹, by positivity, ?_⟩
    refine (g.kern ha).bd_of_ball (b := ⟨b, hb, nab.symm⟩) (c := ⟨c, hc, ca⟩)
      (fun k => cb (congrArg Subtype.val k).symm) (by positivity) ?_
    rintro ⟨y, hy, ya⟩ hyc
    have hyc : g.q l a b y ≤ g.q l a b c := hyc
    show g.q l a y c ≤ _ * g.q l a b c
    have e1 : (g.D l c a * δ * g.q l a b c)⁻¹ * g.q l a b c = 1 / (g.D l c a * δ) := by field_simp
    rw [e1, q_symm ha hy hc ya ca]
    unfold q
    have low : δ ≤ g.D l a y := by
      by_cases yb : y = b
      · rw [yb, D_ab hb ha ab]
        have := hδ ha
        rw [g.self, ← hbdef, (g.zero a b).2 ab, max_eq_left zero_le_one] at this
        exact this
      have h1 := qab y hy ya yb
      have h2 := qab c hc ca cb
      have ry := q_pos (g := g) hb ha hy nab yb ya.symm
      have ry' := q_pos (g := g) ha hb hy nab.symm ya (Ne.symm yb)
      -- `r y ≥ r c`
      have h3 : g.q l b a c ≤ g.q l b a y := by
        have : g.q l a b y * g.q l b a c ≤ g.q l a b y * g.q l b a y := by
          rw [h1, ← h2]; exact mul_le_mul_of_nonneg_right hyc rc.le
        exact le_of_mul_le_mul_left this ry'
      have h4 := hk y hy ya yb
      have h5 := radius (g := g) ha hb ab (partner_on hy) (partner_neb ha hb ab hy ya)
      rw [g.D_partner hy] at h5
      have h6 : g.q l b a (G.pole y l) < δ := by
        have h7 : k < g.q l b a y * δ := by
          have := (div_lt_iff₀ δ0).1 (lt.trans_le h3)
          exact this
        rw [← h4] at h7
        exact lt_of_mul_lt_mul_left h7 ry.le
      rcases le_max_iff.1 (hδ hy) with h7 | h7
      · linarith
      · exact h7
    refine div_le_div₀ zero_le_one (g.D_le _ _ _) (by positivity) ?_
    exact mul_le_mul_of_nonneg_left low dca.le
  · -- the numbers `r` are bounded, so they are constant
    push Not at big
    have one : ∀ {T : g.Pty l l}, T.f a = a → T.f b = b → ∀ {κ : ℝ}, 0 < κ →
        (∀ {x y}, G.orth x l → G.orth y l → x ≠ b → y ≠ b →
          g.q l b (T.f x) (T.f y) = κ * g.q l b x y) → κ ≤ 1 := by
      intro T Ta Tb κ κ0 e
      by_contra gt
      push Not at gt
      obtain ⟨z, hz, za, zb⟩ := G.third l a b
      have rz := q_pos (g := g) hb ha hz nab zb za.symm
      have seq : ∀ n : ℕ, ∃ z1, G.orth z1 l ∧ z1 ≠ a ∧ z1 ≠ b ∧ g.q l b a z1 = κ ^ n * g.q l b a z := by
        intro n
        induction n with
        | zero => exact ⟨z, hz, za, zb, by rw [pow_zero, one_mul]⟩
        | succ n ih =>
          obtain ⟨z1, h1, h2, h3, h4⟩ := ih
          have := e ha h1 nab h3
          rw [Ta, h4] at this
          exact ⟨T.f z1, T.on h1, fun k => h2 (T.inj h1 ha (k.trans Ta.symm)),
            fun k => h3 (T.inj h1 hb (k.trans Tb.symm)), by rw [this]; ring⟩
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (k / δ / g.q l b a z) gt
      obtain ⟨z1, h1, h2, h3, h4⟩ := seq n
      have := big z1 h1 h2 h3
      rw [h4, ← le_div_iff₀ rz] at this
      linarith
    have const : ∀ x y, G.orth x l → G.orth y l → x ≠ a → x ≠ b → y ≠ a → y ≠ b →
        g.q l b a y ≤ g.q l b a x := by
      intro x y hx hy xa xb ya yb
      obtain ⟨T, Tb, Ta, Tx⟩ := g.exists_fix hb ha hx ha hy nab xb nab yb xa.symm ya.symm
      obtain ⟨κ, κ0, e⟩ := T.sim hb
      rw [Tb] at e
      have h1 := one Ta Tb κ0 e
      have h2 := e ha hx nab xb
      rw [Ta, Tx] at h2
      rw [h2]
      exact mul_le_of_le_one_left (q_nonneg _ _ _ _) h1
    obtain ⟨z, hz, za, zb⟩ := G.third l a b
    have qa : ∀ y, G.orth y l → y ≠ a → y ≠ b → g.q l b a y = g.q l b a z := fun y hy ya yb =>
      le_antisymm (const z y hz hy za zb ya yb) (const y z hy hz ya yb za zb)
    have all : ∀ x y, G.orth x l → G.orth y l → x ≠ b → y ≠ b → x ≠ y → g.q l b x y = g.q l b a z := by
      intro x y hx hy xb yb xy
      by_cases xa : x = a
      · rw [xa]; exact qa y hy (fun k => xy (xa.trans k.symm)) yb
      -- exchange `a` and `x`
      obtain ⟨T, Tb, Ta, Tx⟩ := g.exists_fix hb ha hx hx ha nab xb xb nab (Ne.symm xa) xa
      obtain ⟨κ, κ0, e⟩ := T.sim hb
      rw [Tb] at e
      have h1 := e ha hx nab xb
      rw [Ta, Tx, q_symm hb hx ha xb nab] at h1
      have k1 : κ = 1 :=
        (mul_eq_right₀ (q_pos (g := g) hb ha hx nab xb (Ne.symm xa)).ne').1 h1.symm
      have w1 := T.oi hy
      have w2 : T.f (T.i y) = y := T.if' hy
      have w3 : T.i y ≠ b := fun k => yb (by rw [← w2, k, Tb])
      have w4 : T.i y ≠ a := fun k => xy (by rw [← w2, k, Ta])
      have h2 := e ha w1 nab w3
      rw [Ta, w2, k1, one_mul] at h2
      rw [h2, qa _ w1 w4 w3]
    refine ⟨b, hb, 1, zero_le_one, fun x M hM => ?_⟩
    have h0 := hM 0 (by norm_num)
    have h1 := hM 1 (by norm_num)
    have M0 : 0 ≤ M := ((g.kern hb).nonneg _ _).trans h0
    rw [one_mul]
    by_cases x02 : x 0 = x 2
    · rw [x02, Kern.self]; exact M0
    have e : (g.kern hb).q (x 0) (x 2) = g.q l b a z :=
      all _ _ (x 0).2.1 (x 2).2.1 (x 0).2.2 (x 2).2.2 fun k => x02 (Subtype.ext k)
    rw [e]
    by_cases x01 : x 0 = x 1
    · have e : (g.kern hb).q (x 1) (x 2) = g.q l b a z :=
        all _ _ (x 1).2.1 (x 2).2.1 (x 1).2.2 (x 2).2.2 fun k => x02 (x01.trans (Subtype.ext k))
      rw [← e]; exact h1
    · have e : (g.kern hb).q (x 0) (x 1) = g.q l b a z :=
        all _ _ (x 0).2.1 (x 1).2.1 (x 0).2.2 (x 1).2.2 fun k => x01 (Subtype.ext k)
      rw [← e]; exact h0

/-- A positive comparison of one orthogonal pair bounds all chains. -/
theorem incoming (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) {μ : ℝ} (μ0 : 0 < μ)
    (hμ : ∀ {y}, G.orth y l → μ ≤ max (g.g y a) (g.g y b)) :
    ∃ K, 0 ≤ K ∧ ∀ {m c : X} (hc : G.orth c m), (g.kern hc).Bd 2 K := by
  have nab := G.ne_of_orth ab
  obtain ⟨c, hc, ca, cb⟩ := G.third l a b
  have rc := q_pos (g := g) hb ha hc nab cb ca.symm
  have dbc := g.D_pos hb hc cb.symm
  set R := max 1 (g.q l b a c) with hR
  have R1 : 1 ≤ R := le_max_left _ _
  have R0 : 0 < R := by linarith
  refine ⟨R / (μ * g.D l b c * g.q l b a c), by positivity,
    fun hc' => bd_transfer hb hc' (by norm_num) ?_⟩
  refine (g.kern hb).bd_of_ball (b := ⟨a, ha, nab⟩) (c := ⟨c, hc, cb⟩)
    (fun k => ca (congrArg Subtype.val k).symm) (by positivity) ?_
  rintro ⟨y, hy, yb⟩ hyc
  have hyc : g.q l b a y ≤ g.q l b a c := hyc
  show g.q l b y c ≤ _ * g.q l b a c
  have e1 : R / (μ * g.D l b c * g.q l b a c) * g.q l b a c = 1 / (μ / R * g.D l b c) := by field_simp
  rw [e1]
  unfold q
  have ya0 : 0 < g.g y a := g.pos fun k => yb ((partner_unique ha hy k).trans (pole_a ha hb ab))
  have low : μ / R ≤ g.D l y b := by
    rw [D_xb ha hb ab, div_le_iff₀ R0]
    rw [q_symm hb ha hy nab yb, q_xa ha hb ab, div_le_iff₀ ya0] at hyc
    refine (hμ hy).trans (max_le ?_ ?_)
    · exact le_mul_of_one_le_right (g.nonneg _ _) R1
    · refine hyc.trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (g.nonneg _ _)
  refine div_le_div₀ zero_le_one (g.D_le _ _ _) (by positivity) ?_
  exact mul_le_mul_of_nonneg_right low dbc.le

/-- `q_a(x', y') = q_b(x, y)/k` for the constant `k` of `row_const`. -/
theorem partner_kern (ha : G.orth a l) (hb : G.orth b l) (ab : G.orth a b) {k : ℝ} (k0 : 0 < k)
    (hk : ∀ x, G.orth x l → x ≠ a → x ≠ b → g.q l b a x * g.q l b a (G.pole x l) = k)
    {x y : X} (hx : G.orth x l) (hy : G.orth y l) (xb : x ≠ b) (yb : y ≠ b) :
    k * g.q l a (G.pole x l) (G.pole y l) = g.q l b x y := by
  have nab := G.ne_of_orth ab
  have pa := pole_a ha hb ab
  have pb := pole_b ha hb ab
  by_cases xy : x = y
  · subst xy; rw [q_self (partner_on hx), q_self hx, mul_zero]
  -- pairs that contain `a`
  have one : ∀ z, G.orth z l → z ≠ b → z ≠ a →
      k * g.q l a (G.pole a l) (G.pole z l) = g.q l b a z := by
    intro z hz zb za
    rw [pa]
    have hz' := partner_on hz
    have za' := partner_nea ha hb ab hz zb
    have zb' := partner_neb ha hb ab hz za
    have h1 := hk z hz za zb
    have h2 : g.q l a b (G.pole z l) * g.q l b a (G.pole z l) = 1 := by
      rw [q_ax ha hb ab, q_ax hb ha (G.symm ab)]
      have p1 := (g.D_pos ha hz' za'.symm).ne'
      have p2 := (g.D_pos hb hz' zb'.symm).ne'
      field_simp
    rw [← h1]
    linear_combination (g.q l b a z) * h2
  have one' : ∀ z, G.orth z l → z ≠ b → z ≠ a →
      k * g.q l a (G.pole z l) (G.pole a l) = g.q l b z a := by
    intro z hz zb za
    rw [q_symm hb hz ha zb nab, ← one z hz zb za, q_symm ha (partner_on hz) (partner_on ha)
      (partner_nea ha hb ab hz zb) (by rw [pa]; exact nab.symm)]
  by_cases xa : x = a
  · subst xa; exact one y hy yb (Ne.symm xy)
  by_cases ya : y = a
  · subst ya; exact one' x hx xb xa
  -- a projectivity that takes `a` to `x` and fixes `b`
  obtain ⟨T, Tb, Ta, Tx⟩ := g.exists_fix hb ha hx hx hy nab xb xb yb (Ne.symm xa) xy
  obtain ⟨κ, κ0, e⟩ := T.sim hb
  obtain ⟨κ', κ0', e'⟩ := T.conj.sim ha
  have Ca : T.conj.f a = a := by
    show G.pole (T.f (G.pole a l)) l = a
    rw [pa, Tb, pb]
  rw [Tb] at e
  rw [Ca] at e'
  have conjf : ∀ z, G.orth z l → T.conj.f (G.pole z l) = G.pole (T.f z) l := fun z hz => by
    show G.pole (T.f (G.pole (G.pole z l) l)) l = _
    rw [partner_partner hz]
  -- the point that goes to `a`
  set z := T.i a with hz
  have oz : G.orth z l := T.oi ha
  have Tz : T.f z = a := T.if' ha
  have za : z ≠ a := fun k => xa (Ta.symm.trans ((congrArg T.f k.symm).trans Tz))
  have zb : z ≠ b := fun k => nab (by rw [← Tz, k]; exact Tb)
  have h1 := e ha oz nab zb
  have h2 := e' (partner_on ha) (partner_on oz) (by rw [pa]; exact nab.symm)
    (partner_nea ha hb ab oz zb)
  rw [conjf a ha, conjf z oz, Ta, Tz] at h2
  rw [Ta, Tz] at h1
  have h3 := one z oz zb za
  have h4 := one' x hx xb xa
  have kk : κ' = κ := by
    have p := (q_pos (g := g) hb ha oz nab zb za.symm).ne'
    have : κ' * g.q l b a z = κ * g.q l b a z := by
      rw [← h1, ← h4, h2, ← h3]; ring
    exact mul_right_cancel₀ p this
  have h5 := e ha hx nab xb
  have h6 := e' (partner_on ha) (partner_on hx) (by rw [pa]; exact nab.symm)
    (partner_nea ha hb ab hx xb)
  rw [conjf a ha, conjf x hx, Ta, Tx] at h6
  rw [Ta, Tx] at h5
  rw [h5, h6, kk, ← one x hx xb xa]; ring

end line

end PGrade

end ChainLaw
