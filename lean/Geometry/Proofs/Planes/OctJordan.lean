import Geometry.Proofs.Planes.OctModel
import Geometry.Words.Jordan

/-!
# `H₃(𝕆)` is a Euclidean Jordan algebra

With `X ∘ Y = (X Y + Y X)/2` and `⟨X, Y⟩ = tr(X ∘ Y)`.  The Jordan identity comes from the spectral theorem: the
multiplications by orthogonal points commute.  This is read off from the formula for the product of two points,
with no calculation with octonions.
-/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace ChainLaw

/-- the foot of a point on the line orthogonal to `e` -/
def ofoot {x e : OPt} (h : x ≠ e) : OPt := ⟨_, OL_feet.atom x (OL.perp e.1) fun k => h (point_le (by rwa [OL.invol] at k))⟩

theorem ofoot_perp {x e : OPt} (h : x ≠ e) : (ofoot h).1 ≤ OL.perp e.1 := inf_le_right

theorem perp_symm {x y : OPt} (h : x.1 ≤ OL.perp y.1) : y.1 ≤ OL.perp x.1 := OL_plane.points.symm h

theorem inner_perp {x y : OPt} (h : x.1 ≤ OL.perp y.1) : ⟪EO x.1, EO y.1⟫_ℝ = 0 := (OL_transition.zero_iff x y.1).2 h

/-- `⟨x, u⟩ = (1 - ⟨x, e⟩) ⟨x', u⟩` for a point `u` orthogonal to `e` and the foot `x'` of `x` -/
theorem inner_ofoot {x e : OPt} (h : x ≠ e) {u : OPt} (hu : u.1 ≤ OL.perp e.1) : ⟪EO x.1, EO u.1⟫_ℝ = (1 - ⟪EO x.1, EO e.1⟫_ℝ) * ⟪EO (ofoot h).1, EO u.1⟫_ℝ := by
  have c := OL_transition.chain x (OL.perp e.1) u.1 hu (fun k => h (point_le (by rwa [OL.invol] at k))) (ofoot h) rfl
  have a := OL_transition.add x e.1
  beta_reduce at c a
  rw [c]; congr 1; linarith

/-! ### The product with a point -/

/-- what is left of `x` in the product with `e`: `e ∘ x = (x + ⟨x, e⟩ e - q)/2` -/
def oq (e x : OPt) : HO := EO x.1 + ⟪EO x.1, EO e.1⟫_ℝ • EO e.1 - (2 : ℝ) • jo (EO e.1) (EO x.1)

theorem jo_oq (e x : OPt) : jo (EO e.1) (EO x.1) = (1 / 2 : ℝ) • (EO x.1 + ⟪EO x.1, EO e.1⟫_ℝ • EO e.1 - oq e x) := by unfold oq; module

theorem oq_self (e : OPt) : oq e e = 0 := by unfold oq; rw [jo_self, EO_self]; module

theorem oq_ne {e x : OPt} (h : x ≠ e) : oq e x = (1 - ⟪EO x.1, EO e.1⟫_ℝ) • EO (ofoot h).1 := by
  unfold oq; rw [jo_pt h (z := ofoot h) rfl]; module

theorem oq_inner (e x y : OPt) : ⟪oq e x, EO y.1⟫_ℝ = ⟪EO x.1, oq e y⟫_ℝ := by
  have zero : ∀ y : OPt, ⟪EO e.1, oq e y⟫_ℝ = 0 := fun y => by
    by_cases h : y = e
    · rw [h, oq_self, inner_zero_right]
    · rw [oq_ne h, inner_smul_right, inner_perp (perp_symm (ofoot_perp h)), mul_zero]
  by_cases hx : x = e
  · rw [hx, oq_self, inner_zero_left, zero]
  by_cases hy : y = e
  · rw [hy, oq_self, inner_zero_right, real_inner_comm, zero]
  rw [oq_ne hx, oq_ne hy, real_inner_smul_left, inner_smul_right, real_inner_comm (EO y.1) (EO (ofoot hx).1), inner_ofoot hy (ofoot_perp hx), inner_ofoot hx (ofoot_perp hy),
    real_inner_comm (EO (ofoot hy).1) (EO (ofoot hx).1)]
  ring

/-- the multiplication by a point is symmetric -/
theorem jo_point_symm (e : OPt) (Y Z : HO) : ⟪jo (EO e.1) Y, Z⟫_ℝ = ⟪Y, jo (EO e.1) Z⟫_ℝ := by
  have key : (innerₗ HO) ∘ₗ Lo (EO e.1) = (innerₗ HO).compl₂ (Lo (EO e.1)) := by
    refine octSpectral.ext_lin fun x => octSpectral.ext_lin fun y => ?_
    show ⟪jo (EO e.1) (EO x.1), EO y.1⟫_ℝ = ⟪EO x.1, jo (EO e.1) (EO y.1)⟫_ℝ
    rw [jo_oq, jo_oq, real_inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, oq_inner,
      real_inner_comm (EO e.1) (EO y.1)]
    ring
  exact congrArg (fun T : HO →ₗ[ℝ] HO →ₗ[ℝ] ℝ => T Y Z) key

/-- **the multiplications by orthogonal points commute** -/
theorem jo_commute {e f : OPt} (h : e.1 ≤ OL.perp f.1) (B : HO) : jo (EO e.1) (jo (EO f.1) B) = jo (EO f.1) (jo (EO e.1) B) := by
  have ne : ∀ {e f : OPt}, e.1 ≤ OL.perp f.1 → e ≠ f := fun h k => by have := inner_perp h; rw [k, EO_self] at this; exact one_ne_zero this
  -- the product of `e` and what is left of `x` in the product with `f`
  have step : ∀ {e f : OPt} (_ : e.1 ≤ OL.perp f.1) (x : OPt), jo (EO e.1) (oq f x) =
      (1 / 2 : ℝ) • (oq f x + ⟪EO x.1, EO e.1⟫_ℝ • EO e.1 - ⟪EO x.1, EO (OL_plane.points.pole e f).1⟫_ℝ • EO (OL_plane.points.pole e f).1) := by
    intro e f h x
    set g := OL_plane.points.pole e f with hg
    have ge : g.1 ≤ OL.perp e.1 := OL_plane.points.left (ne h)
    have gf : g.1 ≤ OL.perp f.1 := OL_plane.points.right (ne h)
    have sum : ∀ x : OPt, ⟪EO x.1, EO e.1⟫_ℝ + ⟪EO x.1, EO f.1⟫_ℝ + ⟪EO x.1, EO g.1⟫_ℝ = 1 := fun x => by
      rw [← inner_add_right, ← inner_add_right, frame_sum h (perp_symm ge) (perp_symm gf)]
      exact (OL_transition.one_iff x ⊤).2 le_top
    by_cases hx : x = f
    · have z1 : ⟪EO x.1, EO e.1⟫_ℝ = 0 := by rw [hx]; exact inner_perp (perp_symm h)
      have z2 : ⟪EO x.1, EO g.1⟫_ℝ = 0 := by rw [hx]; exact inner_perp (perp_symm gf)
      have z3 : jo (EO e.1) 0 = 0 := by have := jo_smul 0 (EO e.1) 0; rwa [zero_smul, zero_smul] at this
      rw [z1, z2, hx, oq_self, z3]; module
    set z := ofoot hx with hz
    have zf : z.1 ≤ OL.perp f.1 := ofoot_perp hx
    have c1 := inner_ofoot hx h
    rw [← hz] at c1
    have s := sum x
    have sz := sum z
    rw [inner_perp zf, add_zero] at sz
    -- what is left of `z` in the product with `e` is a multiple of `g`
    have q : (1 - ⟪EO x.1, EO f.1⟫_ℝ) • oq e z = ⟪EO x.1, EO g.1⟫_ℝ • EO g.1 := by
      by_cases ze : z = e
      · have : ⟪EO x.1, EO g.1⟫_ℝ = 0 := by
          rw [ze, EO_self] at c1; linarith
        rw [ze, oq_self, this, smul_zero, zero_smul]
      · have fg : ofoot ze = g := by
          have le : (ofoot ze).1 ≤ OL.perp f.1 := by
            refine inf_le_left.trans (sup_le zf ?_)
            rw [OL.invol]; exact h
          exact OL_plane.points.unique (ne h) (ofoot_perp ze) le
        rw [oq_ne ze, fg, smul_smul]
        congr 1
        linarith
    rw [oq_ne hx, ← hz, jo_smul, jo_oq, smul_smul, mul_comm, ← smul_smul, smul_sub, smul_add, q, smul_smul, ← c1]
  have key : Lo (EO e.1) ∘ₗ Lo (EO f.1) = Lo (EO f.1) ∘ₗ Lo (EO e.1) := by
    refine octSpectral.ext_lin fun x => ?_
    show jo (EO e.1) (jo (EO f.1) (EO x.1)) = jo (EO f.1) (jo (EO e.1) (EO x.1))
    have sub : ∀ Y Z W : HO, jo Y (Z - W) = jo Y Z - jo Y W := fun Y Z W => (Lo Y).map_sub Z W
    have pc : OL_plane.points.pole f e = OL_plane.points.pole e f := OL_plane.points.pole_comm (ne h).symm
    rw [jo_oq f x, jo_oq e x, jo_smul, jo_smul, sub, sub, jo_add, jo_add, jo_smul, jo_smul, jo_orth h, jo_orth (perp_symm h), step h, step (perp_symm h), jo_oq e x, jo_oq f x, pc]
    module
  exact congrArg (fun T : HO →ₗ[ℝ] HO => T B) key

/-- **the trace form is associative** -/
theorem jo_symm (X Y Z : HO) : ⟪jo X Y, Z⟫_ℝ = ⟪Y, jo X Z⟫_ℝ := by
  obtain ⟨x, y, z, a, b, c, -, -, -, rfl⟩ := spectral X
  simp only [add_jo, smul_jo, inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right, jo_point_symm]

/-- **`H₃(𝕆)` is a Euclidean Jordan algebra.** -/
def octJordan : EuclideanJordan HO where
  mul := LinearMap.mk₂ ℝ jo add_jo smul_jo jo_add jo_smul
  one := EO ⊤
  comm := jo_comm
  one_mul := jo_top
  jordan X B := by
    show jo X (jo (jo X X) B) = jo (jo X X) (jo X B)
    obtain ⟨x, y, z, a, b, c, o1, o2, o3, rfl⟩ := spectral X
    rw [jo_frame o1 o2 o3]
    simp only [add_jo, smul_jo, jo_add, jo_smul]
    rw [jo_commute (perp_symm o1), jo_commute (perp_symm o2), jo_commute (perp_symm o3)]
    module
  assoc := jo_symm
  trace C hC C0 min := by
    have hC : jo C C = C := hC
    show ⟪C, EO ⊤⟫_ℝ = 1
    -- one of the points of the spectral theorem has the coefficient one
    obtain ⟨n, x, c, o, -, e⟩ := octSpectral.spec C
    have mul : ∀ i, jo C (EO (x i).1) = c i • EO (x i).1 := fun i => by
      rw [jo_comm]
      show Lo (EO (x i).1) C = _
      rw [e, map_sum, Finset.sum_eq_single i]
      · rw [map_smul]; show c i • jo (EO (x i).1) (EO (x i).1) = _; rw [jo_self]
      · intro j _ ji; rw [map_smul]; show c j • jo (EO (x i).1) (EO (x j).1) = 0; rw [jo_orth (o i j ji.symm), smul_zero]
      · intro k; exact absurd (Finset.mem_univ i) k
    obtain ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra k
      push Not at k
      exact C0 (by rw [e]; exact Finset.sum_eq_zero fun i _ => by rw [k i, zero_smul])
    -- the coefficient is an idempotent number
    have ci : c i = 1 := by
      have s : ⟪jo C C, EO (x i).1⟫_ℝ = c i * ⟪C, EO (x i).1⟫_ℝ := by rw [jo_symm, mul, inner_smul_right]
      have v : ⟪C, EO (x i).1⟫_ℝ = c i := by
        rw [e, sum_inner, Finset.sum_eq_single i]
        · rw [real_inner_smul_left]; show c i * ⟪EO (x i).1, EO (x i).1⟫_ℝ = c i; rw [EO_self, mul_one]
        · intro j _ ji; rw [real_inner_smul_left]; show c j * ⟪EO (x j).1, EO (x i).1⟫_ℝ = 0; rw [inner_perp (o j i ji), mul_zero]
        · intro k; exact absurd (Finset.mem_univ i) k
      rw [hC, v] at s
      exact mul_left_cancel₀ hi (by linarith)
    rcases min (EO (x i).1) (jo_self _) ((mul i).trans (by rw [ci, one_smul])) with k | k
    · have := EO_self (x i); rw [k, inner_zero_left] at this; exact absurd this zero_ne_one
    · rw [← k]; exact (OL_transition.one_iff (x i) ⊤).2 le_top

end ChainLaw
