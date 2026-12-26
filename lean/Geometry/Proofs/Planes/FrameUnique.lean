import Shared.Grade.PlaneCases

/-!
# A transition probability is determined by its values at one frame

Two transition probabilities on an orthocomplemented projective plane that agree at three mutually orthogonal
points, from there to all points, are equal.  So the octonion plane has only one (`Geometry.octonion_plane`).
-/

set_option autoImplicit false

universe u

namespace ChainLaw

namespace PointPlane

variable {X : Type u} (G : PointPlane X)

/-- what a symmetric transition probability is on the points -/
structure Prob (p : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ p x y
  symm : ∀ x y, p x y = p y x
  self : ∀ x, p x x = 1
  lt : ∀ {x y}, x ≠ y → p x y < 1
  zero : ∀ x y, p x y = 0 ↔ G.orth x y
  chain : ∀ {x c y}, x ≠ c → G.orth y c → p x y = (1 - p x c) * p (G.foot c x) y

variable {G} {p p' : X → X → ℝ} (P : G.Prob p) (P' : G.Prob p')

/-- the partner of `x` on the line of `e` and `x` -/
theorem partner_props {e x : X} (ex : e ≠ x) (n : ¬ G.orth x e) : let q := G.pole e x; let c := G.foot x e
    G.orth c x ∧ G.orth c q ∧ c ≠ e ∧ G.foot c e = x ∧ G.foot x e = c := by
  intro q c
  have qe : G.orth q e := G.left ex
  have qx : G.orth q x := G.right ex
  have qx' : q ≠ x := G.ne_of_orth qx
  have cq : G.orth c q := G.left qx'
  have cx : G.orth c x := G.right qx'
  have ce : c ≠ e := fun k => n (G.symm (by rw [← k]; exact cx))
  refine ⟨cx, cq, ce, ?_, rfl⟩
  have e1 : G.pole e c = q := (G.unique ce.symm qe (G.symm cq)).symm
  show G.pole (G.pole e c) c = x
  rw [e1]
  exact (G.unique (G.ne_of_orth (G.symm cq)) (G.symm qx) (G.symm cx)).symm

include P P' in
/-- if the two agree at `e`, they agree at `x` off the line of `e` and `x` -/
theorem agree_off {e x : X} (ex : e ≠ x) (n : ¬ G.orth x e) (h : ∀ z, p e z = p' e z) {y : X} (hy : ¬ G.orth y (G.pole e x)) :
    p x y = p' x y := by
  obtain ⟨cx, cq, ce, f1, -⟩ := partner_props ex n
  set q := G.pole e x with hq
  set c := G.foot x e with hc
  have qx : G.orth q x := G.right ex
  -- the values from `x` on the line `c^⊥` and from `c` on the line `x^⊥`
  have a1 : ∀ w, G.orth w c → p x w = p' x w := by
    intro w hw
    have h1 := P.chain ce.symm hw
    have h2 := P'.chain ce.symm hw
    rw [f1] at h1 h2
    rw [h, h c, h2] at h1
    have : 1 - p' e c ≠ 0 := by have := P'.lt ce.symm; linarith
    exact (mul_left_cancel₀ this h1).symm
  have a2 : ∀ w, G.orth w x → p c w = p' c w := by
    intro w hw
    have h1 := P.chain ex hw
    have h2 := P'.chain ex hw
    rw [h, h x, h2] at h1
    have : 1 - p' e x ≠ 0 := by have := P'.lt ex; linarith
    exact (mul_left_cancel₀ this h1).symm
  have yx : y ≠ x := fun k => hy (by rw [k]; exact G.symm qx)
  have yc : y ≠ c := fun k => hy (by rw [k]; exact cq)
  have fc : G.orth (G.foot c y) c := G.right (G.ne_of_orth (G.right yc))
  have fx : G.orth (G.foot x y) x := G.right (G.ne_of_orth (G.right yx))
  have e1 := P.chain yc (G.symm cx)
  have e2 := P.chain yx cx
  have e1' := P'.chain yc (G.symm cx)
  have e2' := P'.chain yx cx
  have m : p (G.foot c y) x = p' (G.foot c y) x := by rw [P.symm, P'.symm, a1 _ fc]
  have k : p (G.foot x y) c = p' (G.foot x y) c := by rw [P.symm, P'.symm, a2 _ fx]
  rw [← m] at e1'
  rw [← k] at e2'
  -- the projection of `y` is not `x`
  have ne : G.foot c y ≠ x := by
    intro z
    have h1 : G.orth x (G.pole y c) := by rw [← z]; exact G.left (G.ne_of_orth (G.right yc))
    have xc : x ≠ c := (G.ne_of_orth cx).symm
    have h2 : G.pole y c = G.pole x c := G.unique xc (G.symm h1) (G.right yc)
    have h3 : q = G.pole x c := G.unique xc qx (G.symm cq)
    exact hy (by rw [h3, ← h2]; exact G.symm (G.left yc))
  have m1 := P.lt ne
  have k1 : p (G.foot x y) c ≤ 1 := by
    by_cases z : G.foot x y = c
    · rw [z, P.self]
    · exact (P.lt z).le
  have m0 := P.nonneg (G.foot c y) x
  have k0 := P.nonneg (G.foot x y) c
  rw [P.symm x y, P'.symm x y]
  have key : (p y x - p' y x) * (1 - p (G.foot c y) x * p (G.foot x y) c) = 0 := by
    have r1 : p y x = (1 - (1 - p y x) * p (G.foot x y) c) * p (G.foot c y) x := by rw [← e2]; exact e1
    have r2 : p' y x = (1 - (1 - p' y x) * p (G.foot x y) c) * p (G.foot c y) x := by rw [← e2']; exact e1'
    linear_combination r1 - r2
  rcases mul_eq_zero.1 key with z | z
  · linarith
  · exfalso; nlinarith

include P P' in
/-- **Two transition probabilities that agree from three mutually orthogonal points are equal.** -/
theorem agree_of_frame {a b c : X} (ab : G.orth a b) (ac : G.orth a c) (bc : G.orth b c) (ha : ∀ z, p a z = p' a z) (hb : ∀ z, p b z = p' b z)
    (hc : ∀ z, p c z = p' c z) (x y : X) : p x y = p' x y := by
  have uniq : ∀ {u v w z : X}, G.orth u v → G.orth u w → G.orth v w → G.orth z u → G.orth z v → z = w := fun uv uw vw h1 h2 =>
    (G.unique (G.ne_of_orth uv) h1 h2).trans (G.unique (G.ne_of_orth uv) (G.symm uw) (G.symm vw)).symm
  -- a point that is not orthogonal to any of the three
  have generic : ∀ {x : X}, ¬ G.orth x a → ¬ G.orth x b → ¬ G.orth x c → ∀ y, p x y = p' x y := by
    intro x na nb nc y
    by_cases xa : a = x
    · rw [← xa]; exact ha y
    by_cases xb : b = x
    · rw [← xb]; exact hb y
    by_cases h1 : G.orth y (G.pole a x)
    · by_cases h2 : G.orth y (G.pole b x)
      · -- then `y = x`
        have ne : G.pole a x ≠ G.pole b x := by
          intro k
          have : G.pole a x = c := uniq ab ac bc (G.left xa) (by rw [k]; exact G.left xb)
          exact nc (by rw [← this]; exact G.symm (G.right xa))
        have : y = x := (G.unique ne h1 h2).trans (G.unique ne (G.symm (G.right xa)) (G.symm (G.right xb))).symm
        rw [this, P.self, P'.self]
      · exact agree_off P P' xb nb hb h2
    · exact agree_off P P' xa na ha h1
  -- a point on the line `c^⊥`
  have onLine : ∀ {a b c : X}, G.orth a b → G.orth a c → G.orth b c → (∀ z, p a z = p' a z) → (∀ z, p b z = p' b z) → (∀ z, p c z = p' c z) →
      (∀ {x : X}, ¬ G.orth x a → ¬ G.orth x b → ¬ G.orth x c → ∀ y, p x y = p' x y) → ∀ {x : X}, G.orth x c → ∀ y, p x y = p' x y := by
    intro a b c ab ac bc ha hb hc gen x xc y
    by_cases xa : a = x
    · rw [← xa]; exact ha y
    by_cases xb : b = x
    · rw [← xb]; exact hb y
    have na : ¬ G.orth x a := fun k => xb ((uniq ac ab (G.symm bc) k xc).symm)
    have nb : ¬ G.orth x b := fun k => xa ((uniq bc (G.symm ab) (G.symm ac) k xc).symm)
    have q : G.pole a x = c := (G.unique xa (G.symm ac) (G.symm xc)).symm
    by_cases yc : G.orth y c
    · -- both on the line: pass through a point `w` above `x`
      obtain ⟨w, hw, wx, wc⟩ := G.third (G.pole x c) x c
      have xc' : x ≠ c := G.ne_of_orth xc
      have fw : G.foot c w = x := by
        have h1 : G.pole w c = G.pole x c := (G.unique wc (G.symm hw) (G.right xc')).symm
        show G.pole (G.pole w c) c = x
        rw [h1]
        exact (G.unique (G.ne_of_orth (G.right xc')) (G.symm (G.left xc')) xc).symm
      have nc : ¬ G.orth w c := fun k => wx ((G.unique (G.ne_of_orth (G.right xc')) hw k).trans
        (G.unique (G.ne_of_orth (G.right xc')) (G.symm (G.left xc')) xc).symm)
      have lt := P.lt wc
      have val : ∀ {z}, G.orth z c → p w z = (1 - p w c) * p x z := fun {z} hz => by have := P.chain wc hz; rwa [fw] at this
      have val' : ∀ {z}, G.orth z c → p' w z = (1 - p' w c) * p' x z := fun {z} hz => by have := P'.chain wc hz; rwa [fw] at this
      have pos : 1 - p w c ≠ 0 := by linarith
      have wa : ¬ G.orth w a := fun k => by
        have := (P.zero w a).2 k
        rw [val ac] at this
        rcases mul_eq_zero.1 this with z | z
        · exact pos z
        · exact na ((P.zero x a).1 z)
      have wb : ¬ G.orth w b := fun k => by
        have := (P.zero w b).2 k
        rw [val bc] at this
        rcases mul_eq_zero.1 this with z | z
        · exact pos z
        · exact nb ((P.zero x b).1 z)
      have h1 := gen wa wb nc y
      have h2 := gen wa wb nc c
      rw [val yc, val' yc, ← h2] at h1
      exact mul_left_cancel₀ pos h1
    · exact agree_off P P' xa na ha (by rw [q]; exact yc)
  by_cases h3 : G.orth x c
  · exact onLine ab ac bc ha hb hc generic h3 y
  by_cases h1 : G.orth x a
  · exact onLine (G.symm bc) (G.symm ac) (G.symm ab) hc hb ha (fun k1 k2 k3 => generic k3 k2 k1) h1 y
  by_cases h2 : G.orth x b
  · exact onLine ac ab (G.symm bc) ha hc hb (fun k1 k2 k3 => generic k1 k3 k2) h2 y
  exact generic h1 h2 h3 y

end PointPlane

/-- a transition probability on the points of a plane -/
theorem Ortho.IsPlane.toProb {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (h : O.IsPlane) {p : Point L → L → ℝ} (hp : O.IsTransition p) :
    h.points.Prob fun x y => p x y.1 where
  nonneg x y := hp.nonneg x y.1
  symm x y := h.symm hp x y
  self x := (hp.one_iff x x.1).2 le_rfl
  lt {x y} xy := lt_of_le_of_ne (hp.le_one x y.1) fun k => xy (point_le ((hp.one_iff x y.1).1 k))
  zero x y := hp.zero_iff x y.1
  chain {x c y} xc hy := by
    have nx : ¬ x.1 ≤ O.perp (O.perp c.1) := fun k => xc (point_le (by rwa [O.invol] at k))
    have := hp.chain x (O.perp c.1) y.1 hy nx _ (h.foot_points xc)
    rw [this]
    congr 1
    linarith [hp.add x c.1]

/-- **A transition probability on a plane is determined by its values from one frame.** -/
theorem Ortho.IsPlane.eq_of_frame {L : Type u} [Lattice L] [BoundedOrder L] {O : Ortho L} (h : O.IsPlane) {p p' : Point L → L → ℝ}
    (hp : O.IsTransition p) (hp' : O.IsTransition p') {a b c : Point L} (ab : a.1 ≤ O.perp b.1) (ac : a.1 ≤ O.perp c.1) (bc : b.1 ≤ O.perp c.1)
    (ha : ∀ z : Point L, p a z.1 = p' a z.1) (hb : ∀ z : Point L, p b z.1 = p' b z.1) (hc : ∀ z : Point L, p c z.1 = p' c z.1) : p = p' := by
  funext x P
  exact h.prob_ext hp hp' (fun x y => PointPlane.agree_of_frame (h.toProb hp) (h.toProb hp') ab ac bc ha hb hc x y) x P

end ChainLaw
