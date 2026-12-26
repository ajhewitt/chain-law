import Shared.Plane.TableOf

/-!
# Orthogonal joins

The end of the proof of `Geometry.three_cases_high`: in an orthomodular lattice in which the Sasaki projection
of a point is a point, the values of a grade at `P`, `Q` and `P ∨ Q` for orthogonal `P`, `Q` are, up to one
factor, the values at two orthogonal points of a line.
-/

set_option autoImplicit false

namespace ChainLaw

namespace Ortho

variable {L : Type*} [Lattice L] [BoundedOrder L] {O : Ortho L}

/-- `b = a ∨ (b ∧ a^⊥)` for `a ≤ b` -/
theorem Modular.split (m : O.Modular) {a b : L} (h : a ≤ b) : a ⊔ (b ⊓ O.perp a) = b := by
  have := m a (O.perp b) (O.perp_le_perp.2 h)
  apply O.perp_inj
  rw [O.perp_sup, O.perp_inf, O.invol, inf_comm, sup_comm]; exact this

theorem Modular.cancel (m : O.Modular) {a b : L} (h : b ≤ a) : (O.perp a ⊔ b) ⊓ a = b := by
  have := m (O.perp a) b (by rw [O.invol]; exact h)
  rwa [O.invol] at this

variable (O) in
/-- What is used of the lattice: it is orthomodular, and the Sasaki projection of a point is a point. -/
structure Feet : Prop where
  mod : O.Modular
  atom : ∀ (x : Point L) (P : L), ¬ x.1 ≤ O.perp P → IsAtom (O.foot x.1 P)

theorem Modular.foot_of_le (m : O.Modular) {x P : L} (h : x ≤ P) : O.foot x P = x := by
  unfold foot; rw [sup_comm]; exact m.cancel h

namespace IsGrade

variable {g : Point L → L → ℝ} (hg : O.IsGrade g)

include hg

/-- `g(x, P) = 1` for `x ≤ P` -/
theorem of_le (m : O.Modular) {x : Point L} {P : L} (h : x.1 ≤ P) : g x P = 1 := by
  have nx : ¬ x.1 ≤ O.perp P := fun k => x.2.1 (le_bot_iff.1 ((le_inf h k).trans (O.disj P).le))
  have := hg.chain x P P le_rfl nx x (m.foot_of_le h).symm
  have ne : g x P ≠ 0 := fun k => nx ((hg.zero_iff x P).1 k)
  exact (mul_eq_left₀ ne).1 this.symm

/-- `g(x, x_P) = g(x, P)` -/
theorem foot (m : O.Modular) {x y : Point L} {P : L} (h : ¬ x.1 ≤ O.perp P) (hy : y.1 = O.foot x.1 P) :
    g x y.1 = g x P := by
  have := hg.chain x P y.1 (by rw [hy]; exact inf_le_right) h y hy
  rw [this, hg.of_le m le_rfl, mul_one]

/-- **The values at an orthogonal join** -/
theorem split (F : O.Feet) (x : Point L) {P Q : L} (h : P ≤ O.perp Q) :
    ∃ s t, g x P = g x (P ⊔ Q) * s ∧ g x Q = g x (P ⊔ Q) * t ∧
      ((s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) ∨
        ∃ z u v : Point L, u.1 ≤ O.perp v.1 ∧ z.1 ≤ u.1 ⊔ v.1 ∧ s = g z u.1 ∧ t = g z v.1) := by
  have m := F.mod
  set U := P ⊔ Q with hU
  have PU : P ≤ U := le_sup_left
  have QU : Q ≤ U := le_sup_right
  have h' : Q ≤ O.perp P := O.perp_le.1 h
  by_cases xU : x.1 ≤ O.perp U
  · refine ⟨1, 0, ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
    · rw [(hg.zero_iff x P).2 (xU.trans (O.perp_le_perp.2 PU)), (hg.zero_iff x U).2 xU, zero_mul]
    · rw [(hg.zero_iff x Q).2 (xU.trans (O.perp_le_perp.2 QU)), mul_zero]
  obtain ⟨z, hz⟩ : ∃ z : Point L, z.1 = O.foot x.1 U := ⟨⟨_, F.atom x U xU⟩, rfl⟩
  have zU : z.1 ≤ U := by rw [hz]; exact inf_le_right
  refine ⟨g z P, g z Q, hg.chain x U P PU xU z hz, hg.chain x U Q QU xU z hz, ?_⟩
  by_cases zP : z.1 ≤ P
  · exact Or.inl ⟨hg.of_le m zP, (hg.zero_iff z Q).2 (zP.trans h)⟩
  by_cases zQ : z.1 ≤ Q
  · exact Or.inr (Or.inl ⟨(hg.zero_iff z P).2 (zQ.trans h'), hg.of_le m zQ⟩)
  -- `z` is not orthogonal to `P` or `Q`
  have eQ : U ⊓ O.perp P = Q := m P Q h'
  have eP : U ⊓ O.perp Q = P := by rw [hU, sup_comm]; exact m Q P h
  have nP : ¬ z.1 ≤ O.perp P := fun k => zQ (by rw [← eQ]; exact le_inf zU k)
  have nQ : ¬ z.1 ≤ O.perp Q := fun k => zP (by rw [← eP]; exact le_inf zU k)
  obtain ⟨u, hu⟩ : ∃ u : Point L, u.1 = O.foot z.1 P := ⟨⟨_, F.atom z P nP⟩, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Point L, v.1 = O.foot z.1 Q := ⟨⟨_, F.atom z Q nQ⟩, rfl⟩
  have uP : u.1 ≤ P := by rw [hu]; exact inf_le_right
  have vQ : v.1 ≤ Q := by rw [hv]; exact inf_le_right
  refine Or.inr (Or.inr ⟨z, u, v, uP.trans (h.trans (O.perp_le_perp.2 vQ)), ?_,
    (hg.foot m nP hu).symm, (hg.foot m nQ hv).symm⟩)
  -- `z ≤ u ∨ Q`
  have z1 : z.1 ≤ u.1 ⊔ Q := by
    have e1 : u.1 ⊔ O.perp P = z.1 ⊔ O.perp P := by
      have := m.split (a := O.perp P) (b := z.1 ⊔ O.perp P) le_sup_right
      rw [O.invol] at this
      rw [sup_comm u.1, hu]; exact this
    have e2 : O.perp U ⊔ Q = O.perp P := by
      have := m.split (a := O.perp U) (b := O.perp P) (O.perp_le_perp.2 PU)
      rwa [O.invol, inf_comm, eQ] at this
    have e3 := m.cancel (a := U) (b := u.1 ⊔ Q) (sup_le (uP.trans PU) QU)
    rw [← e3]
    refine le_inf ?_ zU
    calc z.1 ≤ z.1 ⊔ O.perp P := le_sup_left
      _ = u.1 ⊔ O.perp P := e1.symm
      _ = u.1 ⊔ (O.perp U ⊔ Q) := by rw [e2]
      _ = O.perp U ⊔ (u.1 ⊔ Q) := by rw [sup_left_comm]
  -- the partner of `u` on the line of `z` and `u` is below `v`
  have w1 := m.split (a := u.1) (b := z.1 ⊔ u.1) le_sup_right
  have w2 : (z.1 ⊔ u.1) ⊓ O.perp u.1 ≤ v.1 := by
    have h1 : (z.1 ⊔ u.1) ⊓ O.perp u.1 ≤ Q := by
      refine (inf_le_inf_right _ (sup_le z1 le_sup_left)).trans ?_
      rw [m u.1 Q (h'.trans (O.perp_le_perp.2 uP))]
    rw [hv]
    refine le_inf (inf_le_left.trans (sup_le le_sup_left ?_)) h1
    exact uP.trans (h.trans le_sup_right)
  calc z.1 ≤ z.1 ⊔ u.1 := le_sup_left
    _ = u.1 ⊔ (z.1 ⊔ u.1) ⊓ O.perp u.1 := w1.symm
    _ ≤ u.1 ⊔ v.1 := sup_le_sup_left w2 _

end IsGrade

/-! ### Planes -/

variable (h : O.IsPlane)

include h

/-- a plane is orthomodular -/
theorem IsPlane.modular : O.Modular := by
  intro P Q hQ
  have low : Q ≤ (P ⊔ Q) ⊓ O.perp P := le_inf le_sup_right hQ
  rcases h.cases P with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
  · rw [bot_sup_eq, O.perp_bot, inf_top_eq]
  · rcases h.cases Q with rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩ | rfl
    · rw [sup_bot_eq, O.disj]
    · have ab : a ≠ b := fun e => O.point_ne (x := b) (by rw [← e] at hQ ⊢; exact hQ)
      have : IsAtom ((a.1 ⊔ b.1) ⊓ O.perp a.1) := by
        refine h.meet _ _ (h.join _ _ a.2 b.2 fun e => ab (Subtype.ext e)) (O.perp_atom a.2) fun e => ?_
        exact O.point_ne (x := a) (by rw [← e]; exact le_sup_left)
      exact ((this.le_iff.1 low).resolve_left b.2.1).symm
    · have ab : a = b := point_le (O.perp_le_perp.1 hQ)
      rw [ab, O.sup_perp, top_inf_eq]
    · exact absurd (top_le_iff.1 hQ) (O.perp_ne_top a)
  · rw [O.invol] at hQ ⊢
    rcases a.2.le_iff.1 hQ with e | e
    · rw [e, sup_bot_eq, inf_comm, O.disj]
    · rw [e, sup_comm, O.sup_perp, top_inf_eq]
  · rw [O.perp_top] at hQ ⊢
    rw [inf_bot_eq, le_bot_iff.1 hQ]

theorem IsPlane.feet : O.Feet := by
  refine ⟨h.modular, fun x P hx => ?_⟩
  rcases h.cases P with rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | rfl
  · exact absurd (by rw [O.perp_bot]; exact le_top) hx
  · have : O.foot x.1 a.1 = a.1 := by
      unfold foot
      have c := (O.perp_atom a.2).2 _ (lt_of_le_of_ne (b := x.1 ⊔ O.perp a.1) le_sup_right fun e =>
        hx (by rw [e]; exact le_sup_left))
      rw [c, top_inf_eq]
    rw [this]; exact a.2
  · exact h.foot_atom x a fun e => hx (by rw [O.invol, e])
  · have : O.foot x.1 ⊤ = x.1 := by unfold foot; rw [O.perp_top, sup_bot_eq, inf_top_eq]
    rw [this]; exact x.2

end Ortho

end ChainLaw
