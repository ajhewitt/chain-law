import Shared.Table.Model
import Shared.Table.Planes
import Shared.Table.Turns

/-!
# Two round trips that share a state

Let `a`, `b` and `c` exclude one another.  A round trip between `a` and `b` changes what is between `a` and `c`, and so does one between `c`
and `b`.  The changes are the same whether they are seen from `c` or from `a` (`cross`).  For `v` between `a` and `b` and `u` between `c` and
`b` there is one change between `a` and `c` that comes from both (`swap`).  At such a change the two kinds of round trips can be exchanged
(`over_turn`).
-/

set_option autoImplicit false

open scoped InnerProductSpace

namespace ChainLaw.Table.Three

variable {X : Type*} {T : Table X} (h : T.Three)
include h

theorem no_fix {b t : X} (tb : T.p t b = 0) : h.no b (T.f t) = T.f t := by
  rw [h.no_f, tb, T.lv_of_perp tb, sub_zero, one_smul]

/-- A change is zero at what excludes `c`. -/
theorem perp_zero {c y : X} (hy : T.p y c = 0) {g : T.F} (hg : g ∈ h.N c) : (g : X → ℝ) y = 0 := by
  rw [h.N_eq] at hg
  refine Submodule.span_induction (M := T.F) (p := fun (g : T.F) _ => (g : X → ℝ) y = 0) ?_ rfl ?_ ?_ hg
  · rintro _ ⟨x, _, rfl⟩; exact h.nu_apply_perp x hy
  · intro a b _ _ ha hb
    show (a : X → ℝ) y + (b : X → ℝ) y = 0
    rw [ha, hb, add_zero]
  · intro r a _ ha
    show r * (a : X → ℝ) y = 0
    rw [ha, mul_zero]

/-! ### Noes and projections -/

/-- The change at `x` along `c`, in units of one -/
def dch (c x : X) : h.Ch c := ⟨h.D c (T.f x), ⟨T.f x, rfl⟩⟩

theorem dch_val (c x : X) : (h.dch c x).val = h.D c (T.f x) := rfl

theorem D_self (c : X) : h.D c (T.f c) = 0 := by
  rw [h.D_apply, h.no_f_self, f_apply, T.self, one_smul, sub_zero, sub_self]

/-- The change at a state between `c` and `v` is along `v`. -/
theorem dch_fix {c v x : X} (vc : T.p v c = 0) (hx : T.p x c + T.p x v = 1) : (h.sys c).pr v (h.dch c x) = h.dch c x := by
  apply Ch.ext
  show (h.proj c v (h.dch c x)).val = _
  have e : h.no v (h.D c (T.f x)) = 0 := by
    rw [← h.D_no vc, h.no_f, map_smul]
    by_cases xv : x = v
    · subst xv; rw [T.self, sub_self, zero_smul]
    · rw [T.lv_line (T.symm0 vc) (by linarith) xv, h.D_self, smul_zero]
  rw [h.proj_val vc, h.dch_val, e, sub_zero]

theorem idem_ap {c v : X} (vc : T.p v c = 0) (g : h.Ch c) : (h.sys c).pr v ((h.sys c).pr v g) = (h.sys c).pr v g :=
  congrArg (fun A : Module.End ℝ (h.Ch c) => A g) ((h.sys c).idem vc)

/-- What the no to `b` leaves of a change along `v`, for `v` between `a` and `b`, is its part along `a`. -/
theorem no_rest {c a b v : X} (ac : T.p a c = 0) (bc : T.p b c = 0) (ab : T.p a b = 0) (hv : T.p v a + T.p v b = 1) {g : h.Ch c}
    (hg : (h.sys c).pr v g = g) : h.no b g.val = ((h.sys c).pr a g).val := by
  have e := congrArg (fun A : Module.End ℝ (h.Ch c) => A g) ((h.sys c).line' ac bc ab hv)
  have e1 : (h.sys c).pr a ((h.sys c).pr v g) + (h.sys c).pr b ((h.sys c).pr v g) = (h.sys c).pr v g := e
  rw [hg] at e1
  have e2 : ((h.sys c).pr b g).val = g.val - h.no b g.val := h.proj_val bc g
  have e3 := congrArg Ch.val e1
  rw [map_add, e2] at e3
  have e4 : h.no b g.val = ((h.sys c).pr a g).val - (((h.sys c).pr a g).val + (g.val - h.no b g.val)) + g.val := by abel
  rw [e4, e3]; abel

section
variable {c a b v y w z : X} (Ry : T.Round c a b v y) (Rz : T.Round c a b w z)
include Ry

/-- the noes to `y` and to `b`, on a change along `b` -/
theorem val_two {g : h.Ch c} (hg : (h.sys c).pr b g = g) : h.no b (h.no y g.val) = ((h.sys c).pr a ((h.sys c).pr v g)).val := by
  have vc := T.symm0 Ry.cv
  have on := (Ry.on b).2 (by rw [T.self, T.symm0 Ry.ut, zero_add])
  have von := (Ry.on v).1 (by rw [T.self, Ry.vv, add_zero])
  rw [h.no_rest vc (T.symm0 Ry.cv') Ry.vv on hg, h.no_rest (T.symm0 Ry.cu) (T.symm0 Ry.ct) Ry.ut von (h.idem_ap vc g)]

include Rz in
/-- a round trip, on a change along `a` -/
theorem val_trip {g : h.Ch c} (hg : (h.sys c).pr a g = g) :
    h.no b (h.no z (h.no y g.val)) = ((h.sys c).pr a ((h.sys c).pr w ((h.sys c).pr v ((h.sys c).pr a g)))).val := by
  have vc := T.symm0 Ry.cv
  have wc := T.symm0 Rz.cv
  have on := (Ry.on a).2 (by rw [T.self, Ry.ut, add_zero])
  have von := (Rz.on v).2 ((Ry.on v).1 (by rw [T.self, Ry.vv, add_zero]))
  have won := (Rz.on w).1 (by rw [T.self, Rz.vv, add_zero])
  rw [hg, h.no_rest vc (T.symm0 Ry.cv') Ry.vv on hg, h.no_rest wc (T.symm0 Rz.cv') Rz.vv von (h.idem_ap vc g),
    h.no_rest (T.symm0 Ry.cu) (T.symm0 Ry.ct) Ry.ut won (h.idem_ap wc _)]

end

/-! ### The change that comes from two states -/

/-- For a state between `c` and `a` the change is the same, seen from `c` and seen from `a`. -/
theorem D_eq {a c x : X} (ac : T.p a c = 0) (hx : T.p x c + T.p x a = 1) : h.D c (T.f x) = h.D a (T.f x) := by
  have key : ∀ {a c : X}, T.p a c = 0 → T.p x c + T.p x a = 1 → h.no c (T.f x) = T.p x a • T.f a := by
    intro a c ac hx
    rw [h.no_f]
    by_cases xc : x = c
    · subst xc; rw [T.self, sub_self, T.symm0 ac, zero_smul, zero_smul]
    · rw [T.lv_line ac hx xc, show 1 - T.p x c = T.p x a by linarith]
  rw [h.D_apply, h.D_apply, key ac hx, key (T.symm0 ac) (by linarith)]
  show T.f x - T.p x a • T.f a - T.p x c • T.f c = T.f x - T.p x c • T.f c - T.p x a • T.f a
  abel

/-- half of `swap` -/
theorem half_swap {c a b v y u w : X} (R : T.Round c a b v y) (won : T.p w c + T.p w v = 1) {r : ℝ} (e : h.no a (T.f w) = r • T.f u) :
    r • h.no b (h.no y (h.D c (T.f u))) = T.p v b • h.no b (h.D c (T.f w)) := by
  have ac := T.symm0 R.cu
  have bc := T.symm0 R.ct
  have vc := T.symm0 R.cv
  have von := (R.on v).1 (by rw [T.self, R.vv, add_zero])
  have G := h.dch_fix vc won
  have e1 : r • h.D c (T.f u) = ((h.sys c).pr b (h.dch c w)).val := by
    rw [← h.no_rest bc ac (T.symm0 R.ut) (by linarith) G, h.dch_val, ← h.D_no ac, e, map_smul]
  have e2 : (h.sys c).pr a ((h.sys c).pr v ((h.sys c).pr b (h.dch c w))) = T.p v b • (h.sys c).pr a (h.dch c w) := by
    have := congrArg (fun A : Module.End ℝ (h.Ch c) => (h.sys c).pr a (A (h.dch c w))) ((h.sys c).pr_mul vc bc)
    simp only [Module.End.mul_apply, LinearMap.smul_apply, G, map_smul] at this
    exact this
  rw [← map_smul, ← map_smul, e1, h.val_two R (h.idem_ap bc _), e2, map_smul, ← h.no_rest ac bc R.ut von G, h.dch_val]

omit h in
/-- In the plane of `a`, `b` and `c` there is a state that excludes `y` and `s`. -/
theorem exists_off {c a b v y u s : X} (Ry : T.Round c a b v y) (Rs : T.Round a c b u s) (yb : y ≠ b) :
    ∃ w, T.On3 c a b w ∧ T.p w y = 0 ∧ T.p w s = 0 := by
  have yon := (Ry.on y).1 (by rw [T.symm0 Ry.vv, T.self, zero_add])
  refine Ry.tri.meet Ry.on3_v' (by have := Rs.on3_v'; unfold On3 at *; linarith) ?_
  rintro rfl
  exact yb (T.eq_of_one (by have := T.symm0 Rs.cv'; linarith))

omit h in
/-- **A third state between `a` and `c`** exists if there is one between `a` and `b`, and one between `b` and `c`. -/
theorem exists_between {c a b v y u s : X} (Ry : T.Round c a b v y) (Rs : T.Round a c b u s) (ya : y ≠ a) (yb : y ≠ b) (sb : s ≠ b)
    (sc : s ≠ c) : ∃ x, T.p x c + T.p x a = 1 ∧ x ≠ a ∧ x ≠ c := by
  have ac := T.symm0 Ry.cu
  have bc := T.symm0 Ry.ct
  have ba := T.symm0 Ry.ut
  have yon := (Ry.on y).1 (by rw [T.symm0 Ry.vv, T.self, zero_add])
  have von := (Ry.on v).1 (by rw [T.self, Ry.vv, add_zero])
  have son := (Rs.on s).1 (by rw [T.symm0 Rs.vv, T.self, zero_add])
  have uon := (Rs.on u).1 (by rw [T.self, Rs.vv, add_zero])
  have va : T.p v b ≠ 0 := fun k => yb (T.eq_of_one (by
    have := Ry.vv; rw [T.eq_of_one (show T.p v a = 1 by linarith)] at this; linarith [T.symm0 this]))
  have uc : T.p u b ≠ 0 := fun k => sb (T.eq_of_one (by
    have := Rs.vv; rw [T.eq_of_one (show T.p u c = 1 by linarith)] at this; linarith [T.symm0 this]))
  have bs : T.p b s ≠ 0 := fun k => sc (T.eq_of_one (by linarith [T.symm0 k]))
  have by' : T.p b y ≠ 0 := fun k => ya (T.eq_of_one (by linarith [T.symm0 k]))
  obtain ⟨w, w3, wy, ws⟩ := exists_off Ry Rs yb
  have wb : w ≠ b := fun e => by' (e ▸ wy)
  have wv : T.p w c + T.p w v = 1 := Tri.on_line ((Ry.on3 w).2 w3) wy
  have wu : T.p w a + T.p w u = 1 := Tri.on_line ((Rs.on3 w).2 (by unfold On3 at *; linarith)) ws
  have b3 : T.On3 c a b b := by unfold On3; rw [T.self, bc, ba]; norm_num
  refine ⟨T.lv b w, Tri.on_line (Ry.tri.lv_on3 w3 b3 wb) (T.lv_perp wb), fun e => ?_, fun e => ?_⟩
  · -- otherwise `w` is the opposite of `y`
    have wc : T.p w c = 0 := by rw [T.no_eq (T.symm0 bc), e, ac, mul_zero]
    have m := T.on_mul ba von (T.symm0 Rs.cv')
    rw [← T.eq_of_one (show T.p w v = 1 by linarith), ws, T.eq_of_one (show T.p w v = 1 by linarith)] at m
    exact (mul_ne_zero va bs) m.symm
  · have wa : T.p w a = 0 := by rw [T.no_eq Ry.ut, e, T.symm0 ac, mul_zero]
    have m := T.on_mul bc uon (T.symm0 Ry.cv')
    rw [← T.eq_of_one (show T.p w u = 1 by linarith), wy, T.eq_of_one (show T.p w u = 1 by linarith)] at m
    exact (mul_ne_zero uc by') m.symm

/-- **The change between `a` and `c` that comes from `v` and `u`** is the same from both sides: `v` is between `a` and `b`, and `u` between `c`
    and `b`. -/
theorem swap {c a b v y u s : X} (Ry : T.Round c a b v y) (Rs : T.Round a c b u s) :
    h.no b (h.no y (h.D c (T.f u))) = h.no b (h.no s (h.D a (T.f v))) := by
  have ac := T.symm0 Ry.cu
  have bc := T.symm0 Ry.ct
  have ab := Ry.ut
  have ba := T.symm0 ab
  have yon := (Ry.on y).1 (by rw [T.symm0 Ry.vv, T.self, zero_add])
  have von := (Ry.on v).1 (by rw [T.self, Ry.vv, add_zero])
  have son := (Rs.on s).1 (by rw [T.symm0 Rs.vv, T.self, zero_add])
  have uon := (Rs.on u).1 (by rw [T.self, Rs.vv, add_zero])
  -- a change between `b` and the other end does not survive the no to `b`
  have gone : ∀ {c u : X}, T.p b c = 0 → T.p u c + T.p u b = 1 → h.no b (h.D c (T.f u)) = 0 := by
    intro c u bc hu
    rw [← h.D_no bc, h.no_f, map_smul]
    by_cases ub : u = b
    · subst ub; rw [T.self, sub_self, zero_smul]
    · rw [T.lv_line (T.symm0 bc) (by linarith) ub, h.D_self, smul_zero]
  by_cases yb : y = b
  · have va : v = a := T.eq_of_one (by have := T.symm0 Ry.vv; rw [yb] at this; linarith [T.symm0 this])
    rw [yb, h.no_no, gone bc uon, va, h.D_self, map_zero, map_zero]
  by_cases sb : s = b
  · have uc : u = c := T.eq_of_one (by have := T.symm0 Rs.vv; rw [sb] at this; linarith [T.symm0 this])
    rw [sb, h.no_no, gone ba von, uc, h.D_self, map_zero, map_zero]
  have H := Ry.tri
  obtain ⟨w, w3, wy, ws⟩ := exists_off Ry Rs yb
  have wv : T.p w c + T.p w v = 1 := Tri.on_line ((Ry.on3 w).2 w3) wy
  have wu : T.p w a + T.p w u = 1 := Tri.on_line ((Rs.on3 w).2 (by unfold On3 at *; linarith)) ws
  have wa : w ≠ a := by
    rintro rfl
    exact yb (T.eq_of_one (by have := T.symm0 wy; linarith))
  have wc : w ≠ c := by
    rintro rfl
    exact sb (T.eq_of_one (by have := T.symm0 ws; linarith))
  have ua := T.symm0 Rs.cv
  have vc := T.symm0 Ry.cv
  have e1 := h.half_swap Ry wv (u := u) (r := T.p w u) (by rw [h.no_f, T.lv_line ua wu wa]; congr 1; linarith)
  have e2 := h.half_swap Rs wu (u := v) (r := T.p w v) (by rw [h.no_f, T.lv_line vc wv wc]; congr 1; linarith)
  -- what the no to `b` leaves of `w` is between `a` and `c`
  have same : h.no b (h.D c (T.f w)) = h.no b (h.D a (T.f w)) := by
    rw [← h.D_no bc, ← h.D_no ba, h.no_f, map_smul, map_smul]
    by_cases wb : w = b
    · subst wb; rw [T.self, sub_self, zero_smul, zero_smul]
    · have b3 : T.On3 c a b b := by unfold On3; rw [T.self, bc, ba]; norm_num
      rw [h.D_eq ac (Tri.on_line (H.lv_on3 w3 b3 wb) (T.lv_perp wb))]
  have b1 := T.on_mul vc wv bc
  have b2 := T.on_mul ua wu ba
  have n1 : T.p w u ≠ 0 := fun k => wa (T.eq_of_one (by linarith))
  have n2 : T.p w v ≠ 0 := fun k => wc (T.eq_of_one (by linarith))
  have k : (T.p w v * T.p w u) • h.no b (h.no y (h.D c (T.f u))) = (T.p w v * T.p w u) • h.no b (h.no s (h.D a (T.f v))) := by
    rw [mul_smul, e1, smul_smul, ← b1, same, mul_comm (T.p w v), mul_smul, e2, smul_smul, ← b2]
  exact smul_right_injective _ (mul_ne_zero n2 n1) k

/-! ### From one side to the other -/

theorem mem_cross {a c : X} (ac : T.p a c = 0) (g : h.Ch c) : ((h.sys c).pr a g).val ∈ h.N a := by
  have e : ((h.sys c).pr a g).val = g.val - h.no a g.val := h.proj_val ac g
  exact h.mem_N.2 ⟨by rw [e, map_sub, h.no_no, sub_self], h.perp_zero ac (Ch.mem _)⟩

/-- **The part along `a` of a change seen from `c`, as it is seen from `a`** -/
noncomputable def cross {a c : X} (ac : T.p a c = 0) : h.Ch c →ₗ[ℝ] h.Ch a where
  toFun g := ⟨((h.sys c).pr a g).val, h.mem_cross ac g⟩
  map_add' g g' := Ch.ext (by
    show ((h.sys c).pr a (g + g')).val = ((h.sys c).pr a g).val + ((h.sys c).pr a g').val
    rw [map_add, map_add])
  map_smul' r g := Ch.ext (by
    show ((h.sys c).pr a (r • g)).val = r • ((h.sys c).pr a g).val
    rw [map_smul, map_smul])

variable {a c : X} (ac : T.p a c = 0)

theorem cross_val (g : h.Ch c) : (h.cross ac g).val = ((h.sys c).pr a g).val := rfl

theorem cross_fix (g : h.Ch c) : (h.sys a).pr c (h.cross ac g) = h.cross ac g := by
  apply Ch.ext
  have e : ((h.sys a).pr c (h.cross ac g)).val = (h.cross ac g).val - h.no c (h.cross ac g).val := h.proj_val (T.symm0 ac) _
  rw [e, h.cross_val ac, (h.mem_N.1 (Ch.mem _)).1, sub_zero]

theorem cross_cross (g : h.Ch c) : h.cross (T.symm0 ac) (h.cross ac g) = (h.sys c).pr a g := Ch.ext (by
  rw [h.cross_val, h.cross_fix ac, h.cross_val])

/-- a map of the changes seen from `a`, on those seen from `c` -/
noncomputable def over (B : Module.End ℝ (h.Ch a)) : Module.End ℝ (h.Ch c) := h.cross (T.symm0 ac) ∘ₗ B ∘ₗ h.cross ac

theorem over_apply (B : Module.End ℝ (h.Ch a)) (g : h.Ch c) : h.over ac B g = h.cross (T.symm0 ac) (B (h.cross ac g)) := rfl

theorem over_left (B : Module.End ℝ (h.Ch a)) : (h.sys c).pr a * h.over ac B = h.over ac B := by
  ext g; exact h.cross_fix (T.symm0 ac) _

theorem over_skew {B : Module.End ℝ (h.Ch a)} (PB : (h.sys a).pr c * B = B) (sk : ∀ x y, ⟪B x, y⟫_ℝ = -⟪x, B y⟫_ℝ) (g g' : h.Ch c) :
    ⟪h.over ac B g, g'⟫_ℝ = -⟪g, h.over ac B g'⟫_ℝ := by
  have key : ∀ g g' : h.Ch c, ⟪h.over ac B g, g'⟫_ℝ = ⟪B (h.cross ac g), h.cross ac g'⟫_ℝ := by
    intro g g'
    have e1 : (h.sys c).pr a (h.over ac B g) = h.over ac B g := h.cross_fix (T.symm0 ac) _
    have e2 : (h.sys a).pr c (B (h.cross ac g)) = B (h.cross ac g) := congrArg (fun A : Module.End ℝ (h.Ch a) => A (h.cross ac g)) PB
    rw [← e1, (h.sys c).adj ac, h.inner_eq, h.inner_eq, h.over_apply, h.cross_val, e2, h.cross_val]
  rw [key, sk, real_inner_comm, ← key, real_inner_comm]

theorem over_sq {B : Module.End ℝ (h.Ch a)} {κ : ℝ} (PB : (h.sys a).pr c * B = B) (sq : B * B = κ • (h.sys a).pr c) :
    h.over ac B * h.over ac B = κ • (h.sys c).pr a := by
  ext g
  have e2 : (h.sys a).pr c (B (h.cross ac g)) = B (h.cross ac g) := congrArg (fun A : Module.End ℝ (h.Ch a) => A (h.cross ac g)) PB
  have e3 : B (B (h.cross ac g)) = κ • (h.sys a).pr c (h.cross ac g) := congrArg (fun A : Module.End ℝ (h.Ch a) => A (h.cross ac g)) sq
  show h.cross (T.symm0 ac) (B (h.cross ac (h.cross (T.symm0 ac) (B (h.cross ac g))))) = κ • (h.sys c).pr a g
  rw [h.cross_cross (T.symm0 ac), e2, e3, map_smul, h.cross_fix, h.cross_cross]

/-! ### Two round trips that share `b` -/

section
variable {b v y u s w q t : X}

theorem cross_swap (Ry : T.Round c a b v y) (Rs : T.Round a c b u s) :
    h.cross ac ((h.sys c).pr a ((h.sys c).pr v (h.dch c u))) = (h.sys a).pr c ((h.sys a).pr u (h.dch a v)) := by
  have von := (Ry.on v).1 (by rw [T.self, Ry.vv, add_zero])
  have uon := (Rs.on u).1 (by rw [T.self, Rs.vv, add_zero])
  apply Ch.ext
  rw [h.cross_val, h.idem_ap ac, ← h.val_two Ry (h.dch_fix (T.symm0 Ry.ct) uon), ← h.val_two Rs (h.dch_fix (T.symm0 Ry.ut) von),
    h.dch_val, h.dch_val, h.swap Ry Rs]

/-- **At the change that comes from `v` and `u` the two kinds of round trips can be exchanged.** -/
theorem over_turn (Ry : T.Round c a b v y) (Rs : T.Round a c b u s) (Rt : T.Round a c b q t) (hw : T.p w a + T.p w b = 1) :
    h.over ac ((h.sys a).turn c q u) ((h.sys c).turn a w v ((h.sys c).pr a ((h.sys c).pr v (h.dch c u)))) =
      (h.sys c).turn a w v (h.over ac ((h.sys a).turn c q u) ((h.sys c).pr a ((h.sys c).pr v (h.dch c u)))) := by
  have ca := T.symm0 ac
  have bc := T.symm0 Ry.ct
  have ab := Ry.ut
  have ba := T.symm0 ab
  have cb := Rs.ut
  have von := (Ry.on v).1 (by rw [T.self, Ry.vv, add_zero])
  have uon := (Rs.on u).1 (by rw [T.self, Rs.vv, add_zero])
  have qon := (Rt.on q).1 (by rw [T.self, Rt.vv, add_zero])
  obtain ⟨r, Rw⟩ := Round.of ca Ry.ct ab hw
  -- the change that comes from `v'` and `q'`
  set μ : X → X → h.Ch c := fun v' q' => (h.sys c).pr a ((h.sys c).pr v' (h.dch c q')) with hμ
  have Pμ : ∀ v' q', (h.sys c).pr a (μ v' q') = μ v' q' := fun v' q' => h.idem_ap ac _
  obtain ⟨ρ, hA⟩ := (h.sys c).trip_eq ac bc ab hw von
  obtain ⟨ρ', hB⟩ := (h.sys a).trip_eq ca ba cb qon uon
  set A := (h.sys c).pr a * ((h.sys c).pr w * ((h.sys c).pr v * (h.sys c).pr a)) with hA'
  set B := (h.sys a).pr c * ((h.sys a).pr q * ((h.sys a).pr u * (h.sys a).pr c)) with hB'
  have F1 : ∀ q', T.p q' c + T.p q' b = 1 → A (μ v q') = T.p v a • (T.p a w • μ v q' + T.p b v • μ w q') := fun q' hq' =>
    (h.sys c).trip_on ac bc ab von hw (h.dch_fix bc hq')
  have F2 : ∀ {v' y'}, T.Round c a b v' y' → h.over ac B (μ v' u) = T.p u c • (T.p c q • μ v' u + T.p b u • μ v' q) := by
    intro v' y' R'
    have v'on := (R'.on v').1 (by rw [T.self, R'.vv, add_zero])
    have back : ∀ {u' s'}, T.Round a c b u' s' → h.cross ca ((h.sys a).pr c ((h.sys a).pr u' (h.dch a v'))) = μ v' u' := fun Ru => by
      rw [← h.cross_swap ac R' Ru, h.cross_cross]; exact Pμ _ _
    rw [h.over_apply, h.cross_swap ac R' Rs]
    have := (h.sys a).trip_on ca ba cb uon qon (h.dch_fix ba v'on)
    rw [show B ((h.sys a).pr c ((h.sys a).pr u (h.dch a v'))) = _ from this, map_smul, map_add, map_smul, map_smul, back Rs, back Rt]
  have AA : (h.sys c).turn a w v = (2 : ℝ) • A - (2 * ρ) • (h.sys c).pr a := by rw [hA]; module
  have BB : ∀ g, h.over ac ((h.sys a).turn c q u) g = (2 : ℝ) • h.over ac B g - (2 * ρ') • (h.sys c).pr a g := fun g => by
    have e : (h.sys a).turn c q u = (2 : ℝ) • B - (2 * ρ') • (h.sys a).pr c := by rw [hB]; module
    rw [e, h.over_apply]
    show h.cross ca ((2 : ℝ) • B (h.cross ac g) - (2 * ρ') • (h.sys a).pr c (h.cross ac g)) = _
    rw [map_sub, map_smul, map_smul, h.cross_fix, h.cross_cross]; rfl
  have AA' : ∀ g, (h.sys c).turn a w v g = (2 : ℝ) • A g - (2 * ρ) • (h.sys c).pr a g := fun g => by rw [AA]; rfl
  show h.over ac ((h.sys a).turn c q u) ((h.sys c).turn a w v (μ v u)) = (h.sys c).turn a w v (h.over ac ((h.sys a).turn c q u) (μ v u))
  rw [AA', BB, BB, AA']
  simp only [map_sub, map_smul, map_add, F1 u uon, F1 q qon, F2 Ry, F2 Rw, Pμ]
  module

end

/-! ### What the second trip makes of the order in the one before -/

/-- Noes to the states of a list, one after the other.  The value of `h.noes L (f t)` at `x` is the probability of these noes and of `t`
    after them, in the state `x`. -/
def noes (h : T.Three) : List X → T.F →ₗ[ℝ] T.F
  | [] => LinearMap.id
  | b :: L => h.no b ∘ₗ h.noes L

omit ac in
theorem noes_fix {t : X} {L : List X} (hL : ∀ m ∈ L, T.p t m = 0) : h.noes L (T.f t) = T.f t := by
  induction L with
  | nil => rfl
  | cons b L ih =>
    show h.no b (h.noes L (T.f t)) = _
    rw [ih fun m hm => hL m (by simp [hm]), h.no_fix (hL b (by simp))]

include ac

/-- what is seen from `a` and along `c` is tested by no state that excludes `a`, also after noes to such states -/
theorem pair_noes {L : List X} (hL : ∀ m ∈ L, T.p m a = 0) {g : T.F} (hg : g ∈ h.N a) : h.pair g (h.noes L (T.f c)) = 0 := by
  induction L generalizing g with
  | nil =>
    show h.pair g (T.f c) = 0
    rw [h.pair_f', h.perp_zero (T.symm0 ac) hg, zero_div]
  | cons b L ih =>
    show h.pair g (h.no b (h.noes L (T.f c))) = 0
    rw [← h.pair_no]
    exact ih (fun m hm => hL m (by simp [hm])) (h.no_mem (hL b (by simp)) hg)

omit ac in
/-- A round trip and the same trip the other way round are equally likely in the state from which they start. -/
theorem trip_own {a b y z : X} (ab : T.p a b = 0) (hy : T.p y a + T.p y b = 1) (hz : T.p z a + T.p z b = 1) :
    h.no b (h.no z (h.no y (T.f a))) = h.no b (h.no y (h.no z (T.f a))) := by
  have on : ∀ {x w : X}, T.p x a + T.p x b = 1 → T.p w a + T.p w b = 1 → x ≠ w → T.p (T.lv w x) a + T.p (T.lv w x) b = 1 := by
    intro x w hx hw hne
    refine (T.line_iff ab _).2 fun s sa sb => ?_
    exact T.symm0 (T.perp_lv hne ((T.line_iff ab w).1 hw s sa sb) (T.symm0 ((T.line_iff ab x).1 hx s sa sb)))
  have step : ∀ {t w : X}, T.p t a + T.p t b = 1 → T.p w a + T.p w b = 1 →
      ∃ (r : ℝ) (t' : X), T.p t' a + T.p t' b = 1 ∧ h.no w (T.f t) = r • T.f t' := by
    intro t w ht hw
    by_cases e : t = w
    · subst e; exact ⟨0, t, ht, by rw [h.no_f, T.self, sub_self, zero_smul, zero_smul]⟩
    · exact ⟨1 - T.p t w, T.lv w t, on ht hw e, h.no_f w t⟩
  have fin : ∀ {t : X}, T.p t a + T.p t b = 1 → ∃ r : ℝ, h.no b (T.f t) = r • T.f a := by
    intro t ht
    by_cases e : t = b
    · subst e; exact ⟨0, by rw [h.no_f, T.self, sub_self, zero_smul, zero_smul]⟩
    · exact ⟨1 - T.p t b, by rw [h.no_f, T.lv_line ab (by linarith) e]⟩
  have a0 : T.p a a + T.p a b = 1 := by rw [T.self, ab, add_zero]
  have num : ∀ {y z : X}, T.p y a + T.p y b = 1 → T.p z a + T.p z b = 1 →
      ∃ q : ℝ, h.no b (h.no z (h.no y (T.f a))) = q • T.f a := by
    intro y z hy hz
    obtain ⟨r1, t1, h1, e1⟩ := step a0 hy
    obtain ⟨r2, t2, h2, e2⟩ := step h1 hz
    obtain ⟨r3, e3⟩ := fin h2
    exact ⟨r1 * (r2 * r3), by rw [e1, map_smul, e2, map_smul, map_smul, e3, smul_smul, smul_smul, ← mul_assoc]⟩
  obtain ⟨q, e⟩ := num hy hz
  obtain ⟨q', e'⟩ := num hz hy
  have at_ : ∀ g : T.F, (h.no b g : X → ℝ) a = 2 * h.pair (T.f a) g := fun g => by
    rw [h.no_apply, ab, T.lv_of_perp ab, h.pair_f]; ring
  have k := congrArg (fun g : T.F => (g : X → ℝ) a) e
  have k' := congrArg (fun g : T.F => (g : X → ℝ) a) e'
  simp only [at_] at k k'
  have v : ∀ q : ℝ, ((q • T.f a : T.F) : X → ℝ) a = q := fun q => by
    show q * T.p a a = q; rw [T.self, mul_one]
  rw [v, ← h.pair_no] at k k'
  rw [e, e', ← k, ← k', h.pair_symm]

/-- **What noes to states that exclude `a` make of the order in a round trip before them**, in a state `x` between `c` and `a`: the
    difference between the probabilities of finding `x` again -/
theorem gain {b v y w z x : X} (Ry : T.Round c a b v y) (Rz : T.Round c a b w z) (hx : T.p x c + T.p x a = 1)
    (hxc : T.p x c ≠ 0) {L : List X} (hL : ∀ m ∈ L, T.p m a = 0) :
    (h.no y (h.no z (h.no b (h.noes L (T.f x)))) : X → ℝ) x - (h.no z (h.no y (h.no b (h.noes L (T.f x)))) : X → ℝ) x =
      2 * T.p x c ^ 2 * h.pair ((h.sys c).turn a w v (h.ch c x)).val (h.noes L (h.ch c x).val) := by
  have bc := T.symm0 Ry.ct
  have yc := T.symm0 Ry.cv'
  have zc := T.symm0 Rz.cv'
  have ab := Ry.ut
  have line : ∀ {s s'}, T.Round c a b s s' → T.p s' a + T.p s' b = 1 := fun R =>
    (R.on _).1 (by rw [T.symm0 R.vv, T.self, zero_add])
  have val : ∀ g : T.F, (g : X → ℝ) x = 2 * h.pair (T.f x) g := fun g => by rw [h.pair_f]; ring
  have fix : (h.sys c).pr a (h.ch c x) = h.ch c x := (h.sys c).pr_nu ac hx hxc
  set p := T.p x c with hp
  -- the state is a change and two parts that the trip does not tell apart
  have split : T.f x = p • h.nu c x + (1 - p) • T.f a + p • T.f c := by
    have e : p • h.nu c x = h.D c (T.f x) := by unfold nu; rw [smul_smul, mul_inv_cancel₀ hxc, one_smul]
    have e2 : h.no c (T.f x) = (1 - p) • T.f a := by
      rw [h.no_f]
      by_cases xc : x = c
      · subst xc; rw [hp, T.self, sub_self, zero_smul, zero_smul]
      · rw [T.lv_line ac hx xc]
    rw [e, h.D_apply, e2]
    show _ = T.f x - (1 - p) • T.f a - p • T.f c + _ + _
    abel
  have fixc : ∀ {s s' : X}, T.p s c = 0 → T.p s' c = 0 → h.no b (h.no s (h.no s' (T.f c))) = T.f c := fun hs hs' => by
    rw [h.no_fix (T.symm0 hs'), h.no_fix (T.symm0 hs), h.no_fix Ry.ct]
  have own := h.trip_own ab (line Ry) (line Rz)
  set δ := (h.sys c).turn a w v (h.ch c x) with hδ
  have dval : δ.val = h.no b (h.no z (h.no y (h.nu c x))) - h.no b (h.no y (h.no z (h.nu c x))) := by
    show ((h.sys c).pr a ((h.sys c).pr w ((h.sys c).pr v ((h.sys c).pr a (h.ch c x)))) -
      (h.sys c).pr a ((h.sys c).pr v ((h.sys c).pr w ((h.sys c).pr a (h.ch c x))))).val = _
    rw [map_sub, ← h.val_trip Ry Rz fix, ← h.val_trip Rz Ry fix, h.ch_val]
  have diff : h.no b (h.no z (h.no y (T.f x))) - h.no b (h.no y (h.no z (T.f x))) = p • δ.val := by
    rw [dval, split]
    simp only [map_add, map_smul]
    rw [fixc zc yc, fixc yc zc, own, smul_sub]; abel
  have pa : h.pair δ.val (T.f a) = 0 := by rw [h.pair_f', h.perp_zero ac (Ch.mem _), zero_div]
  have pc : h.pair δ.val (h.noes L (T.f c)) = 0 := by
    have e : (h.sys c).pr a δ = δ := congrArg (fun A : Module.End ℝ (h.Ch c) => A (h.ch c x)) ((h.sys c).turn_left ac w v)
    rw [← e]
    exact h.pair_noes ac hL (h.mem_cross ac δ)
  rw [val, val, ← mul_sub]
  simp only [← h.pair_no]
  rw [← LinearMap.sub_apply, ← map_sub, diff, h.ch_val]
  conv_lhs => rw [split]
  simp only [map_add, map_smul, LinearMap.smul_apply, h.noes_fix fun m hm => T.symm0 (hL m hm), pa, pc, smul_eq_mul]
  ring

omit ac in
/-- The changes along `v` form an additive group. -/
noncomputable def lineGroup {c v : X} (vc : T.p v c = 0) : AddSubgroup (h.Ch c) where
  carrier := {g | ∃ x, T.p x c + T.p x v = 1 ∧ T.p x c ≠ 0 ∧ h.ch c x = g}
  zero_mem' := ⟨c, by rw [T.self, T.symm0 vc, add_zero], by rw [T.self]; exact one_ne_zero,
    Ch.ext (by rw [h.ch_val, h.nu_self, map_zero])⟩
  neg_mem' := by
    rintro _ ⟨y, hy, hyc, rfl⟩
    obtain ⟨w, h1, h2, h3⟩ := h.neg_line vc hy hyc
    exact ⟨w, h1, h2, Ch.ext (by rw [h.ch_val, h3, map_neg, h.ch_val])⟩
  add_mem' := by
    rintro _ _ ⟨y, hy, hyc, rfl⟩ ⟨z, hz, hzc, rfl⟩
    obtain ⟨w, h1, h2, h3⟩ := h.add_line vc hy hyc hz hzc
    exact ⟨w, h1, h2, Ch.ext (by rw [h.ch_val, h3, map_add, h.ch_val, h.ch_val])⟩

section
variable {b v y w z u s q t : X}

omit h ac in
theorem opp_on {c a b v y : X} (R : T.Round c a b v y) : T.p v a + T.p v b = 1 := (R.on _).1 (by rw [T.self, R.vv, add_zero])

/-- If the turn is not zero, `y` is not at an end. -/
theorem not_end (Ry : T.Round c a b v y) (hU : (h.sys c).turn a w v ≠ 0) : y ≠ a ∧ y ≠ b := by
  have e := (h.sys c).turn_end ac (T.symm0 Ry.ct) Ry.ut w (opp_on Ry)
  exact ⟨fun k => hU (e (.inl (k ▸ Ry.vv))), fun k => hU (e (.inr (T.symm0 (k ▸ Ry.vv))))⟩

/-- **The gain as a form**: the trip `y' z' b'` or `z' y' b'` between `a` and `b` is followed by the trip `s' t' b'` between `c` and
    `b`.  The difference between the probabilities of finding `x` again is a form in the change at `x`. -/
theorem gain_form (Ry : T.Round c a b v y) (Rz : T.Round c a b w z) (Rs : T.Round a c b u s) (Rt : T.Round a c b q t) {x : X}
    (hx : T.p x c + T.p x a = 1) (hxc : T.p x c ≠ 0) :
    (h.no y (h.no z (h.no b (h.noes [s, t, b] (T.f x)))) : X → ℝ) x - (h.no z (h.no y (h.no b (h.noes [s, t, b] (T.f x)))) : X → ℝ) x =
      -(T.p x c ^ 2 * ⟪(h.sys c).turn a w v (h.ch c x), h.over ac ((h.sys a).turn c q u) (h.ch c x)⟫_ℝ) := by
  have ca := T.symm0 ac
  have bc := T.symm0 Ry.ct
  have ab := Ry.ut
  have ba := T.symm0 ab
  have cb := Rs.ut
  have von := opp_on Ry; have won := opp_on Rz; have uon := opp_on Rs; have qon := opp_on Rt
  set U := (h.sys c).turn a w v with hU
  set H' := (h.sys a).turn c q u with hH'
  set H := h.over ac H' with hH
  have PU : ∀ g, (h.sys c).pr a (U g) = U g := fun g =>
    congrArg (fun A : Module.End ℝ (h.Ch c) => A g) ((h.sys c).turn_left ac w v)
  have skU := (h.sys c).turn_skew ab ac bc won von
  have skH := h.over_skew ac ((h.sys a).turn_left ca q u) ((h.sys a).turn_skew cb ca ba qon uon)
  have self0 : ⟪U (h.ch c x), h.ch c x⟫_ℝ = 0 := by
    have := skU (h.ch c x) (h.ch c x); rw [real_inner_comm (U (h.ch c x)) (h.ch c x)] at this; linarith
  -- the second trip, as a form on the changes
  have e : 2 * h.pair (U (h.ch c x)).val (h.noes [s, t, b] (h.ch c x).val) = ⟪H (U (h.ch c x)), h.ch c x⟫_ℝ := by
    obtain ⟨ρ, hB⟩ := (h.sys a).trip_eq ca ba cb qon uon
    set g := U (h.ch c x) with hg'
    have hg : (h.sys c).pr a g = g := PU _
    set B := (h.sys a).pr c * ((h.sys a).pr q * ((h.sys a).pr u * (h.sys a).pr c)) with hB'
    have PB : (h.sys a).pr c (B (h.cross ac g)) = B (h.cross ac g) := h.idem_ap ca _
    have e1 : ⟪h.over ac B g, h.ch c x⟫_ℝ = h.pair g.val (h.noes [s, t, b] (h.ch c x).val) := by
      rw [h.inner_eq, h.over_apply, h.cross_val, PB,
        show B (h.cross ac g) = (h.sys a).pr c ((h.sys a).pr q ((h.sys a).pr u ((h.sys a).pr c (h.cross ac g)))) from rfl,
        ← h.val_trip Rs Rt (h.cross_fix ac g), h.cross_val, hg, h.pair_no, h.pair_no, h.pair_no]
      rfl
    have e2 : h.over ac B g = ρ • g + (1 / 2 : ℝ) • H g := by
      rw [h.over_apply, hB]
      show h.cross ca (ρ • (h.sys a).pr c (h.cross ac g) + (1 / 2 : ℝ) • H' (h.cross ac g)) = _
      rw [map_add, map_smul, map_smul, h.cross_fix, h.cross_cross, hg]; rfl
    rw [← e1, e2, inner_add_left, inner_smul_left, inner_smul_left, self0]
    simp only [conj_trivial]; ring
  have sk : ⟪H (U (h.ch c x)), h.ch c x⟫_ℝ = -⟪U (h.ch c x), H (h.ch c x)⟫_ℝ := skH _ _
  have e0 := h.gain ac Ry Rz hx hxc (L := [s, t, b]) (by
    have sa := T.symm0 Rs.cv'; have ta := T.symm0 Rt.cv'
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact sa
    · exact ta
    · exact ba)
  change _ = 2 * T.p x c ^ 2 * h.pair (U (h.ch c x)).val (h.noes [s, t, b] (h.ch c x).val) at e0
  rw [e0]
  linear_combination (T.p x c ^ 2) * e + (T.p x c ^ 2) * sk

/-- If the form is not positive at the changes of the states between `a` and `c`, it is not positive at any change along `a`. -/
theorem form_neg (U H : Module.End ℝ (h.Ch c))
    (neg : ∀ x, T.p x c + T.p x a = 1 → T.p x c ≠ 0 → ⟪U (h.ch c x), H (h.ch c x)⟫_ℝ ≤ 0) (g : h.Ch c) (hg : (h.sys c).pr a g = g) :
    ⟪U g, H g⟫_ℝ ≤ 0 := by
  let B' : h.Ch c →ₗ[ℝ] h.Ch c →ₗ[ℝ] ℝ := -((innerₗ (h.Ch c)).compl₁₂ U H)
  have m := (h.sys c).gen ac g
  rw [hg] at m
  have k : 0 ≤ B' g g := span_nonneg B' (h.lineGroup ac) (by
    rintro _ ⟨x, hx, hxc, rfl⟩
    exact neg_nonneg.2 (neg x hx hxc)) m
  exact neg_nonneg.1 k

/-- The change that comes from `v` and `u` is not zero, if the two turns are not. -/
theorem from_both (Ry : T.Round c a b v y) (Rs : T.Round a c b u s) (hU : (h.sys c).turn a w v ≠ 0) (hH : (h.sys a).turn c q u ≠ 0) :
    (h.sys c).pr a ((h.sys c).pr v (h.dch c u)) ≠ 0 := by
  intro k
  have ca := T.symm0 ac
  have bc := T.symm0 Ry.ct
  have ab := Ry.ut
  have cb := Rs.ut
  have von := opp_on Ry; have uon := opp_on Rs
  have v1 : T.p v a ≠ 0 ∧ T.p b v ≠ 0 :=
    ⟨fun k => hU ((h.sys c).turn_end ac bc ab w von (.inl k)), fun k => hU ((h.sys c).turn_end ac bc ab w von (.inr k))⟩
  have u1 : T.p u c ≠ 0 ∧ T.p b u ≠ 0 := ⟨fun k => hH ((h.sys a).turn_end ca (T.symm0 ab) cb q uon (.inl k)),
    fun k => hH ((h.sys a).turn_end ca (T.symm0 ab) cb q uon (.inr k))⟩
  have vc := T.symm0 Ry.cv
  have G := h.dch_fix bc (x := u) uon
  have at_ : ∀ {A B : Module.End ℝ (h.Ch c)}, A = B → ∀ g, A g = B g := fun e g => by rw [e]
  have len : ⟪(h.sys c).pr a ((h.sys c).pr v (h.dch c u)), (h.sys c).pr a ((h.sys c).pr v (h.dch c u))⟫_ℝ =
      T.p v a * (T.p b v * ⟪h.dch c u, h.dch c u⟫_ℝ) := by
    have s1 : (h.sys c).pr v ((h.sys c).pr a ((h.sys c).pr v (h.dch c u))) = T.p v a • (h.sys c).pr v (h.dch c u) :=
      at_ ((h.sys c).pr_mul vc ac) _
    have s2 : (h.sys c).pr b ((h.sys c).pr v ((h.sys c).pr b (h.dch c u))) = T.p b v • (h.sys c).pr b (h.dch c u) :=
      at_ ((h.sys c).pr_mul bc vc) _
    rw [(h.sys c).adj ac, h.idem_ap ac, (h.sys c).adj vc, s1, inner_smul_right]
    congr 1
    conv_lhs => rw [← G]
    rw [(h.sys c).adj bc, s2, inner_smul_right, G]
  rw [k, inner_zero_left] at len
  have G0 : h.dch c u = 0 := by
    have := (mul_eq_zero.1 len.symm).resolve_left v1.1
    exact inner_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left v1.2)
  have nu0 : h.nu c u = 0 := by
    have : h.D c (T.f u) = 0 := congrArg Ch.val G0
    rw [nu, this, smul_zero]
  have h1 := h.pair_nu_self u1.1
  rw [nu0, map_zero] at h1
  have uc : T.p u c = 1 := by
    have h2 : (T.p u c)⁻¹ = 1 := by linarith
    exact inv_eq_one.1 h2
  rw [← T.eq_of_one uc] at cb
  exact u1.2 (T.symm0 cb)

/-- **From states that agree to the turns.**  If in no state between `c` and `a` the one trip is worse than the other for finding the state again, and
    in one it is better, then all turns with the same state are multiples of one. -/
theorem agree (Ry : T.Round c a b v y) (Rz : T.Round c a b w z) (Rs : T.Round a c b u s) (Rt : T.Round a c b q t)
    (pos : ∀ x, T.p x c + T.p x a = 1 → T.p x c ≠ 0 → (h.no z (h.no y (h.no b (h.noes [s, t, b] (T.f x)))) : X → ℝ) x ≤
      (h.no y (h.no z (h.no b (h.noes [s, t, b] (T.f x)))) : X → ℝ) x)
    (some : ∃ x, T.p x c + T.p x a = 1 ∧ T.p x c ≠ 0 ∧ (h.no z (h.no y (h.no b (h.noes [s, t, b] (T.f x)))) : X → ℝ) x <
      (h.no y (h.no z (h.no b (h.noes [s, t, b] (T.f x)))) : X → ℝ) x) :
    (∃ k : ℝ, k < 0 ∧ (h.sys c).turn a w v * (h.sys c).turn a w v = k • (h.sys c).pr a) ∧
      ∀ r, T.p r a + T.p r b = 1 → ∃ l : ℝ, (h.sys c).turn a r v = l • (h.sys c).turn a w v := by
  have ca := T.symm0 ac
  have bc := T.symm0 Ry.ct
  have ab := Ry.ut
  have ba := T.symm0 ab
  have cb := Rs.ut
  have von := opp_on Ry; have won := opp_on Rz; have uon := opp_on Rs; have qon := opp_on Rt
  have PH' := (h.sys a).turn_left ca q u
  have sq : ∀ {x}, T.p x c ≠ 0 → 0 < T.p x c ^ 2 := fun hxc => by positivity
  have neg := h.form_neg ac ((h.sys c).turn a w v) (h.over ac ((h.sys a).turn c q u)) fun x hx hxc => by
    have h1 := h.gain_form ac Ry Rz Rs Rt hx hxc
    have h2 := pos x hx hxc
    have h3 := sq hxc
    by_contra k
    push Not at k
    nlinarith
  obtain ⟨x₀, h0, h0c, lt⟩ := some
  have lt' : ⟪(h.sys c).turn a w v (h.ch c x₀), h.over ac ((h.sys a).turn c q u) (h.ch c x₀)⟫_ℝ < 0 := by
    have h1 := h.gain_form ac Ry Rz Rs Rt h0 h0c
    have h3 := sq h0c
    by_contra k
    push Not at k
    nlinarith
  obtain ⟨κ, hκ⟩ := (h.sys a).turn_sq ca ba cb qon uon
  refine (h.sys c).turn_multiple ac bc ab won von (h.over_left ac _) (h.over_skew ac PH' ((h.sys a).turn_skew cb ca ba qon uon))
    (h.over_sq ac PH' hκ) (h.idem_ap ac _) (h.from_both (w := w) (q := q) ac Ry Rs (fun k => ?_) fun k => ?_) (fun r hr => h.over_turn ac Ry Rs Rt hr) neg lt'
  · rw [k] at lt'; simp at lt'
  · rw [k, h.over_apply] at lt'; simp at lt'

/-- **Some state can tell** which way two trips went, if their turns are not zero.  Whether another state disagrees is left open. -/
theorem some_state (Ry : T.Round c a b v y) (Rs : T.Round a c b u s) (Rt : T.Round a c b q t) (won : T.p w a + T.p w b = 1)
    (hU : (h.sys c).turn a w v ≠ 0) (hH : (h.sys a).turn c q u ≠ 0) : ∃ x, T.p x c + T.p x a = 1 ∧ T.p x c ≠ 0 ∧
      ⟪(h.sys c).turn a w v (h.ch c x), h.over ac ((h.sys a).turn c q u) (h.ch c x)⟫_ℝ ≠ 0 := by
  by_contra no
  push Not at no
  have ca := T.symm0 ac
  have bc := T.symm0 Ry.ct
  have ab := Ry.ut
  have ba := T.symm0 ab
  have cb := Rs.ut
  have von := opp_on Ry; have uon := opp_on Rs; have qon := opp_on Rt
  have PH' := (h.sys a).turn_left ca q u
  have skU := (h.sys c).turn_skew ab ac bc won von
  have skH := h.over_skew ac PH' ((h.sys a).turn_skew cb ca ba qon uon)
  have e0 := h.from_both ac Ry Rs hU hH
  have com := h.over_turn ac Ry Rs Rt won
  obtain ⟨k, hk⟩ := (h.sys c).turn_sq ac bc ab won von
  obtain ⟨κ, hκ⟩ := (h.sys a).turn_sq ca ba cb qon uon
  have hκ' := h.over_sq ac PH' hκ
  have he := h.idem_ap ac ((h.sys c).pr v (h.dch c u))
  set e := (h.sys c).pr a ((h.sys c).pr v (h.dch c u))
  have PU : ∀ g, (h.sys c).pr a ((h.sys c).turn a w v g) = (h.sys c).turn a w v g := fun g =>
    congrArg (fun A : Module.End ℝ (h.Ch c) => A g) ((h.sys c).turn_left ac w v)
  have k0 : k ≠ 0 := fun k0 => hU (((h.sys c).skew_sq skU hk he e0).2 k0)
  have H0 : h.over ac ((h.sys a).turn c q u) ≠ 0 := by
    intro H0
    refine hH (LinearMap.ext fun g => ?_)
    have r := (h.sys a).turn_right ca q u
    have e1 : h.over ac ((h.sys a).turn c q u) (h.cross ca g) = 0 := by rw [H0]; rfl
    have e2 := congrArg (h.cross ac) e1
    rw [h.over_apply, h.cross_cross ca, h.cross_cross ca, map_zero] at e2
    have at_ : ∀ {A B : Module.End ℝ (h.Ch a)}, A = B → ∀ g, A g = B g := fun e g => by rw [e]
    have e3 : (h.sys a).pr c ((h.sys a).turn c q u ((h.sys a).pr c g)) = (h.sys a).turn c q u g :=
      (at_ PH' _).trans (at_ r g)
    rw [← e3]; exact e2
  have κ0 : κ ≠ 0 := fun κ0 => H0 (((h.sys c).skew_sq skH hκ' he e0).2 κ0)
  set U := (h.sys c).turn a w v
  set H := h.over ac ((h.sys a).turn c q u)
  have zero : ∀ g, (h.sys c).pr a g = g → ⟪U g, H g⟫_ℝ = 0 := fun g hg => by
    have h1 := h.form_neg ac U H (fun x h1 h2 => (no x h1 h2).le) g hg
    have h2 := h.form_neg ac (-U) H (fun x h1 h2 => by rw [LinearMap.neg_apply, inner_neg_left, no x h1 h2, neg_zero]) g hg
    rw [LinearMap.neg_apply, inner_neg_left] at h2; linarith
  -- at `e` the two turns can be exchanged, so what they do one after the other is zero there
  have he' : (h.sys c).pr a e = e := he
  have z : U (H e) = 0 := by
    have h1 := zero (e + U (H e)) (by rw [map_add, he', PU])
    have h2 := zero e he'
    have h3 := zero (U (H e)) (PU _)
    have h4 : ⟪U e, H (U (H e))⟫_ℝ = -⟪U (H e), U (H e)⟫_ℝ := by
      have := skH (U e) (U (H e)); rw [com] at this; linarith
    have h5 : ⟪U (U (H e)), H e⟫_ℝ = -⟪U (H e), U (H e)⟫_ℝ := skU _ _
    rw [map_add, map_add, inner_add_left, inner_add_right, inner_add_right, h2, h3, h4, h5] at h1
    have h6 : ⟪U (H e), U (H e)⟫_ℝ = 0 := by linarith
    exact inner_self_eq_zero.1 h6
  have at_ : ∀ {A B : Module.End ℝ (h.Ch c)}, A = B → ∀ g, A g = B g := fun e g => by rw [e]
  have z2 : H e = 0 := by
    have : U (U (H e)) = k • (h.sys c).pr a (H e) := at_ hk _
    rw [z, map_zero, show (h.sys c).pr a (H e) = H e from at_ (h.over_left ac _) e] at this
    exact (smul_eq_zero.1 this.symm).resolve_left k0
  have : H (H e) = κ • (h.sys c).pr a e := at_ hκ' e
  rw [z2, map_zero, he'] at this
  exact e0 ((smul_eq_zero.1 this.symm).resolve_left κ0)

end

end ChainLaw.Table.Three
