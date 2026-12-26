import Shared.Space.Rays
import Shared.Space.Real

/-!
# Sets of rays that are closed under exclusion

The geometric part of the proof of `Rankings.hilbert_space`.  Let `S` be a set
of vectors of a space over `K` that contains with a vector its multiples, and with `v` and `u ≠ 0` what the
exclusion of `u` leaves of `v`.  For a unit vector `e` of `S` let `W` be the set of the `w ⊥ e` with
`e + w ∈ S`.  Then `W` is closed under addition, and the numbers `l` with `w l ∈ W` form a division ring that
does not depend on `w`.  So the coordinatization of orthogeometries is not needed.
-/

set_option autoImplicit false

noncomputable section

open scoped RightActions

namespace ChainLaw.Herm

/-! ### Two orthogonal vectors -/

section plane

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module Kᵐᵒᵖ V]

/-- `v = p a + q b` -/
def Sp (p q v : V) : Prop := ∃ a b : K, v = p <• a + q <• b

theorem Sp.sub {p q v u : V} (hv : Sp (K := K) p q v) (hu : Sp (K := K) p q u) (k : K) : Sp (K := K) p q (v - u <• k) := by
  obtain ⟨a, b, rfl⟩ := hv
  obtain ⟨c, d, rfl⟩ := hu
  refine ⟨a - c * k, b - d * k, ?_⟩
  rw [smul_add, ← smul_mul, ← smul_mul, MulOpposite.op_sub, sub_smul, MulOpposite.op_sub, sub_smul]; abel

theorem Sp.left (p q : V) : Sp (K := K) p q p := ⟨1, 0, by rw [smul_one', smul_zero', add_zero]⟩

theorem Sp.right (p q : V) : Sp (K := K) p q q := ⟨0, 1, by rw [smul_one', smul_zero', zero_add]⟩

theorem Sp.swap {p q v : V} (h : Sp (K := K) p q v) : Sp (K := K) q p v := by
  obtain ⟨a, b, rfl⟩ := h; exact ⟨b, a, add_comm _ _⟩

variable [StarRing K] {H : Herm K V}

/-- **in a plane, what is orthogonal to a vector is one ray** -/
theorem Sp.unique {p q n v r : V} (q0 : q ≠ 0) (p0 : p ≠ 0) (pq : H.form p q = 0) (n0 : n ≠ 0)
    (hn : Sp (K := K) p q n) (hv : Sp (K := K) p q v) (hr : Sp (K := K) p q r) (nv : H.form n v = 0) (nr : H.form n r = 0) (r0 : r ≠ 0) :
    ∃ k : K, v = r <• k := by
  have qp := H.symm0 pq
  have key : ∀ {p q n v r : V}, q ≠ 0 → p ≠ 0 → H.form p q = 0 → H.form q p = 0 → ∀ {c d : K}, d ≠ 0 → n = p <• c + q <• d →
      Sp (K := K) p q v → Sp (K := K) p q r → H.form n v = 0 → H.form n r = 0 → r ≠ 0 → ∃ k : K, v = r <• k := by
    rintro p q n v r q0 p0 pq qp c d d0 rfl ⟨a, b, rfl⟩ ⟨a', b', rfl⟩ nv nr r0
    have e : ∀ a b : K, H.form (p <• c + q <• d) (p <• a + q <• b) = star c * H.q p * a + star d * H.q q * b := by
      intro a b
      rw [H.add_left, H.add_right, H.add_right, H.smul_left, H.smul_left, H.smul_left, H.smul_left, H.smul_right,
        H.smul_right, H.smul_right, H.smul_right, pq, qp]
      simp only [zero_mul, mul_zero, add_zero, zero_add]
      unfold Herm.q; simp only [mul_assoc]
    rw [e] at nv nr
    set u := star d * H.q q with hu
    have u0 : u ≠ 0 := mul_ne_zero (star_ne_zero.2 d0) (H.q_ne q0)
    set κ := -(u⁻¹ * (star c * H.q p)) with hκ
    have sol : ∀ {a b : K}, star c * H.q p * a + u * b = 0 → b = κ * a := by
      intro a b h
      have h1 : u * b = -(star c * H.q p * a) := eq_neg_of_add_eq_zero_right h
      have h2 : b = u⁻¹ * (u * b) := by rw [inv_mul_cancel_left₀ u0]
      rw [h2, h1, hκ]; simp only [neg_mul, mul_neg, mul_assoc]
    have eb := sol nv
    have eb' := sol nr
    have a0 : a' ≠ 0 := by
      rintro rfl
      rw [mul_zero] at eb'
      rw [eb', smul_zero', smul_zero', add_zero] at r0; exact r0 rfl
    refine ⟨a'⁻¹ * a, ?_⟩
    rw [smul_add, ← smul_mul, ← smul_mul, mul_inv_cancel_left₀ a0, eb, eb', mul_assoc, mul_inv_cancel_left₀ a0]
  obtain ⟨c, d, e⟩ := hn
  by_cases d0 : d = 0
  · have c0 : c ≠ 0 := by
      rintro rfl; rw [d0, smul_zero', smul_zero', add_zero] at e; exact n0 e
    exact key p0 q0 qp pq c0 (by rw [e, add_comm]) hv.swap hr.swap nv nr r0
  · exact key q0 p0 pq qp d0 e hv hr nv nr r0

/-- a vector of the plane is the sum of its parts on two orthogonal ones -/
theorem Sp.two {p q y y' : V} (q0 : q ≠ 0) (p0 : p ≠ 0) (pq : H.form p q = 0) (y0 : y ≠ 0) (y0' : y' ≠ 0)
    (sy : Sp (K := K) p q y) (sy' : Sp (K := K) p q y') (yy : H.form y y' = 0) :
    p = y <• H.co y p + y' <• H.co y' p := by
  set r := H.rest y' (H.rest y p) with hr
  have sr : Sp (K := K) p q r := ((Sp.left p q).sub sy _).sub sy' _
  have r1 : H.form y' r = 0 := H.form_rest y0' _
  have r2 : H.form y r = 0 := by
    rw [hr]; unfold Herm.rest; rw [H.sub_right, H.smul_right, yy, zero_mul, sub_zero]; exact H.form_rest y0 _
  have r0 : r = 0 := by
    obtain ⟨k, hk⟩ := Sp.unique q0 p0 pq y0 sy sr sy' r2 yy y0'
    have := r1
    rw [hk, H.smul_right] at this
    rw [hk, (mul_eq_zero.1 this).resolve_left (H.q_ne y0'), smul_zero']
  have c2 : H.co y' (H.rest y p) = H.co y' p := by
    unfold co; rw [form_rest_of (H.symm0 yy)]
  have h3 : p - y <• H.co y p - y' <• H.co y' p = 0 := by
    have := r0; rw [hr] at this; unfold Herm.rest at this
    rw [show H.co y' (p - y <• H.co y p) = H.co y' p from c2] at this; exact this
  rw [sub_sub, sub_eq_zero] at h3; exact h3

end plane

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
  [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V}

/-! ### Closed sets of rays -/

variable (H) in
omit [Scalars K] [NormedAlgebra ℝ K] in
/-- **closed under multiples and under exclusion** -/
structure Rayed (S : Set V) : Prop where
  smul : ∀ v ∈ S, ∀ q : K, v <• q ∈ S
  rest : ∀ v ∈ S, ∀ u ∈ S, u ≠ 0 → H.rest u v ∈ S

namespace Rayed

variable {S : Set V} (R : H.Rayed S)

include R

omit [Scalars K] [NormedAlgebra ℝ K] in
theorem zero {v : V} (hv : v ∈ S) : (0 : V) ∈ S := by
  have := R.smul v hv 0; rwa [smul_zero'] at this

omit [Scalars K] [NormedAlgebra ℝ K] in
/-- **the partner on a line** -/
theorem partner {p q n v : V} (hp : p ∈ S) (hq : q ∈ S) (hn : n ∈ S) (p0 : p ≠ 0) (q0 : q ≠ 0) (n0 : n ≠ 0)
    (pq : H.form p q = 0) (sn : Sp (K := K) p q n) (sv : Sp (K := K) p q v) (nv : H.form n v = 0) : v ∈ S := by
  -- something is left of `p` or of `q`
  have : ∃ x ∈ S, Sp (K := K) p q x ∧ H.rest n x ≠ 0 := by
    by_contra k
    push Not at k
    have e1 : p = n <• H.co n p := sub_eq_zero.1 (k p hp (Sp.left p q))
    have e2 : q = n <• H.co n q := sub_eq_zero.1 (k q hq (Sp.right p q))
    rw [e1, e2, H.smul_left, H.smul_right] at pq
    have c1 : H.co n p ≠ 0 := fun k => p0 (by rw [e1, k, smul_zero'])
    have c2 : H.co n q ≠ 0 := fun k => q0 (by rw [e2, k, smul_zero'])
    exact mul_ne_zero (star_ne_zero.2 c1) (mul_ne_zero (H.q_ne n0) c2) pq
  obtain ⟨x, hx, sx, r0⟩ := this
  obtain ⟨k, rfl⟩ := Sp.unique q0 p0 pq n0 sn sv (sx.sub sn _) nv (H.form_rest n0 x) r0
  exact R.smul _ (R.rest x hx n hn n0) k

omit R [Scalars K] [NormedAlgebra ℝ K] in
/-- what the exclusion of a vector of a plane leaves of a vector with a third component -/
theorem rest_three {p q r m f x : V} (p0 : p ≠ 0) (q0 : q ≠ 0) (pq : H.form p q = 0) (pr : H.form p r = 0)
    (qr : H.form q r = 0) (m0 : m ≠ 0) (f0 : f ≠ 0) (sm : Sp (K := K) p q m) (sf : Sp (K := K) p q f)
    (mf : H.form m f = 0) {a b c : K} (hx : x = p <• a + q <• b + r <• c) :
    ∃ k : K, H.rest m x = f <• k + r <• c := by
  have mr : H.form m r = 0 := by
    obtain ⟨c, d, rfl⟩ := sm
    rw [H.add_left, H.smul_left, H.smul_left, pr, qr, mul_zero, mul_zero, add_zero]
  set y := p <• a + q <• b with hy
  have o : H.form m (H.rest m x) = 0 := H.form_rest m0 x
  have e : H.rest m x = (y - m <• H.co m x) + r <• c := by unfold Herm.rest; rw [hx]; abel
  rw [e, H.add_right, H.smul_right, mr, zero_mul, add_zero] at o
  obtain ⟨k, hk⟩ := Sp.unique q0 p0 pq m0 sm (Sp.sub ⟨a, b, hy⟩ sm (H.co m x)) sf o mf f0
  exact ⟨k, by rw [e, hk]⟩

omit R [Scalars K] [NormedAlgebra ℝ K] in
/-- the exclusion of one of three orthogonal vectors takes its component away -/
theorem rest_comp {p q r : V} (q0 : q ≠ 0) (qp : H.form q p = 0) (qr : H.form q r = 0) (a b c : K) :
    H.rest q (p <• a + q <• b + r <• c) = p <• a + r <• c := by
  have : H.co q (p <• a + q <• b + r <• c) = b := by
    apply H.co_of q0
    rw [H.sub_right, H.add_right, H.add_right, H.smul_right, H.smul_right, H.smul_right, qp, qr]
    simp
  unfold Herm.rest; rw [this]; abel

/-! ### The coordinates -/

variable (S) in
omit R [Scalars K] [NormedAlgebra ℝ K] in
/-- the vectors `w ⊥ e` with `e + w` in the set -/
def W (_ : H.Rayed S) (e : V) : Set V := {w | H.form e w = 0 ∧ e + w ∈ S}

variable (I : H.Inner) {e : V} (ee : H.form e e = 1) (he : e ∈ S)

include he in
omit [Scalars K] [NormedAlgebra ℝ K] in
theorem W_zero : (0 : V) ∈ R.W S e := ⟨H.zero_right e, by rw [add_zero]; exact he⟩

include ee he in
omit [Scalars K] [NormedAlgebra ℝ K] in
/-- the vectors of `W` are in the set -/
theorem W_mem {w : V} (hw : w ∈ R.W S e) : w ∈ S := by
  have e0 : e ≠ 0 := fun k => by rw [k, H.zero_right] at ee; exact zero_ne_one ee
  have := R.rest _ hw.2 _ he e0
  have h : H.rest e (e + w) = w := by
    have := rest_comp (H := H) (p := w) (q := e) (r := (0 : V)) e0 hw.1 (H.zero_right e) 1 1 0
    rw [smul_one', smul_one', smul_zero', add_zero, add_zero] at this
    rw [add_comm]; exact this
  rwa [h] at this

include I ee he in
/-- **(M1)**: orthogonal vectors of `W` can be added. -/
theorem W_orth {w w' : V} (hw : w ∈ R.W S e) (hw' : w' ∈ R.W S e) (o : H.form w w' = 0) : w + w' ∈ R.W S e := by
  by_cases w0 : w = 0
  · rw [w0, zero_add]; exact hw'
  by_cases w0' : w' = 0
  · rw [w0', add_zero]; exact hw
  have o' := H.symm0 o
  have e0 : e ≠ 0 := fun k => by rw [k, H.zero_right] at ee; exact zero_ne_one ee
  have ew := hw.1
  have ew' := hw'.1
  have we := H.symm0 ew
  have we' := H.symm0 ew'
  have mw := R.W_mem ee he hw
  have mw' := R.W_mem ee he hw'
  set s := H.len w ^ 2
  set t := H.len w' ^ 2
  have qs : H.form w w = rk s := q_eq I w
  have qt : H.form w' w' = rk t := q_eq I w'
  refine ⟨by rw [H.add_right, ew, ew', add_zero], ?_⟩
  set f := e + w with hf
  have f0 : f ≠ 0 := fun k => by
    have : H.form e f = 1 := by rw [hf, H.add_right, ee, ew, add_zero]
    rw [k, H.zero_right] at this; exact zero_ne_one this
  have f0' : e + w' ≠ 0 := fun k => by
    have : H.form e (e + w') = 1 := by rw [H.add_right, ee, ew', add_zero]
    rw [k, H.zero_right] at this; exact zero_ne_one this
  -- the partners of `e + w` and of `e + w'`
  set m := e <• (rk s : K) + w <• (-1 : K) with hm
  set n := e <• (rk t : K) + w' <• (-1 : K) with hn
  have sf : Sp (K := K) e w f := ⟨1, 1, by rw [smul_one', smul_one']⟩
  have sm : Sp (K := K) e w m := ⟨_, _, rfl⟩
  have fm : H.form f m = 0 := by
    rw [hf, hm, H.add_left, H.add_right, H.add_right, H.smul_right, H.smul_right, H.smul_right, H.smul_right,
      ee, ew, we, qs]; simp
  have hmS : m ∈ S := R.partner he mw hw.2 e0 w0 f0 ew sf sm fm
  have hnS : n ∈ S := by
    refine R.partner he mw' hw'.2 e0 w0' f0' ew' ⟨1, 1, by rw [smul_one', smul_one']⟩ ⟨_, _, rfl⟩ ?_
    rw [H.add_left, H.add_right, H.add_right, H.smul_right, H.smul_right, H.smul_right, H.smul_right,
      ee, ew', we', qt]; simp
  have m0 : m ≠ 0 := fun k => by
    have : H.form w m = -rk s := by
      rw [hm, H.add_right, H.smul_right, H.smul_right, we, qs]; simp
    rw [k, H.zero_right] at this
    exact H.q_ne w0 (qs.trans (neg_eq_zero.1 this.symm))
  -- what the exclusion of `m` leaves of `n`
  obtain ⟨k, hk⟩ := rest_three (H := H) (x := n) (a := rk t) (b := 0) (c := -1) e0 w0 ew ew' o m0 f0 sm sf (H.symm0 fm)
    (by rw [hn, smul_zero', add_zero])
  have hr := R.rest n hnS m hmS m0
  rw [hk] at hr
  have fw' : H.form f w' = 0 := by rw [hf, H.add_left, ew', o, add_zero]
  have n0 : f <• k + w' <• (-1 : K) ≠ 0 := fun j => by
    have : H.form w' (f <• k + w' <• (-1 : K)) = -rk t := by
      rw [H.add_right, H.smul_right, H.smul_right, H.symm0 fw', qt]; simp
    rw [j, H.zero_right] at this
    exact H.q_ne w0' (qt.trans (neg_eq_zero.1 this.symm))
  -- it is orthogonal to `f + w'`
  have v1 : H.form (f <• k + w' <• (-1 : K)) (f + w') = 0 := by
    have h1 : H.form m (f + w') = 0 := by
      rw [H.add_right, H.symm0 fm, zero_add, hm, H.add_left, H.smul_left, H.smul_left, ew', o]; simp
    have h2 : H.form n (f + w') = 0 := by
      rw [hn, hf, H.add_left, H.smul_left, H.smul_left, H.add_right, H.add_right, H.add_right, H.add_right,
        ee, ew, ew', we', o', qt]
      rw [star_rk]; simp
    rw [← hk]; unfold Herm.rest
    rw [H.sub_left, h2, H.smul_left, h1, mul_zero, sub_zero]
  have := R.partner hw.2 mw' hr f0 w0' n0 fw' ⟨_, _, rfl⟩ ⟨1, 1, by rw [smul_one', smul_one']⟩ v1
  rw [← add_assoc]; exact this

include I ee he in
/-- **(M2)**: a multiple of one vector of `W` gives one of every orthogonal one. -/
theorem W_move {w₁ w₂ : V} (h1 : w₁ ∈ R.W S e) (h2 : w₂ ∈ R.W S e) (o : H.form w₁ w₂ = 0) (n1 : w₁ ≠ 0) (n2 : w₂ ≠ 0)
    {l : K} (hl : w₁ <• l ∈ R.W S e) : w₂ <• (-l) ∈ R.W S e := by
  by_cases l0 : l = 0
  · rw [l0, neg_zero, smul_zero']; exact R.W_zero he
  have o' := H.symm0 o
  have e0 : e ≠ 0 := fun k => by rw [k, H.zero_right] at ee; exact zero_ne_one ee
  have ew := h1.1
  have ew' := h2.1
  have we := H.symm0 ew
  have we' := H.symm0 ew'
  have mw := R.W_mem ee he h1
  have mw' := R.W_mem ee he h2
  set s := H.len w₁ ^ 2
  set t := H.len w₂ ^ 2
  have qs : H.form w₁ w₁ = rk s := q_eq I w₁
  have qt : H.form w₂ w₂ = rk t := q_eq I w₂
  have s0 : s ≠ 0 := fun k => H.q_ne n1 (qs.trans (by rw [k]; exact map_zero _))
  have t0 : t ≠ 0 := fun k => H.q_ne n2 (qt.trans (by rw [k]; exact map_zero _))
  refine ⟨by rw [H.smul_right, ew', zero_mul], ?_⟩
  -- `A = e + w₁ l`, its partner `A'`, and `B = w₁ + w₂`
  set A := e + w₁ <• l with hA
  have A0 : A ≠ 0 := fun k => by
    have : H.form e A = 1 := by rw [hA, H.add_right, H.smul_right, ee, ew, zero_mul, add_zero]
    rw [k, H.zero_right] at this; exact zero_ne_one this
  have sA : Sp (K := K) e w₁ A := ⟨1, l, by rw [smul_one']⟩
  set A' := e <• (rk s * star l) + w₁ <• (-1 : K) with hA'
  have sA' : Sp (K := K) e w₁ A' := ⟨_, _, rfl⟩
  have AA' : H.form A A' = 0 := by
    rw [hA, hA', H.add_left, H.add_right, H.add_right, H.smul_left, H.smul_left, H.smul_right, H.smul_right,
      H.smul_right, H.smul_right, ee, ew, we, qs]
    rw [rk_comm]; simp
  have hAS' : A' ∈ S := R.partner he mw hl.2 e0 n1 A0 ew sA sA' AA'
  have A0' : A' ≠ 0 := fun k => by
    have : H.form w₁ A' = -rk s := by rw [hA', H.add_right, H.smul_right, H.smul_right, we, qs]; simp
    rw [k, H.zero_right] at this
    exact H.q_ne n1 (qs.trans (neg_eq_zero.1 this.symm))
  have Aw : H.form A w₂ = 0 := by rw [hA, H.add_left, H.smul_left, ew', o]; simp
  have Aw' : H.form A' w₂ = 0 := by rw [hA', H.add_left, H.smul_left, H.smul_left, ew', o]; simp
  have hB : w₁ + w₂ ∈ S := R.W_mem ee he (R.W_orth I ee he h1 h2 o)
  obtain ⟨k, hk⟩ := rest_three (H := H) (x := w₁ + w₂) (a := 0) (b := 1) (c := 1) e0 n1 ew ew' o A0 A0' sA sA' AA'
    (by rw [smul_zero', smul_one', smul_one', zero_add])
  have hr := R.rest _ hB A hl.2 A0
  rw [hk] at hr
  have nr : A' <• k + w₂ <• (1 : K) ≠ 0 := fun j => by
    have : H.form w₂ (A' <• k + w₂ <• (1 : K)) = rk t := by
      rw [H.add_right, H.smul_right, H.smul_right, H.symm0 Aw', qt]; simp
    rw [j, H.zero_right] at this
    exact H.q_ne n2 (qt.trans this.symm)
  -- the vector that is orthogonal to `A` and to `B`
  set N := A' + w₂ <• (rk (s / t) : K) with hN
  have AN : H.form A N = 0 := by rw [hN, H.add_right, AA', H.smul_right, Aw, zero_mul, add_zero]
  have BN : H.form (w₁ + w₂) N = 0 := by
    have c1 : H.form w₁ A' = -rk s := by rw [hA', H.add_right, H.smul_right, H.smul_right, we, qs]; simp
    have c2 : H.form w₁ N = -rk s := by rw [hN, H.add_right, c1, H.smul_right, o, zero_mul, add_zero]
    have c3 : H.form w₂ N = rk s := by
      rw [hN, H.add_right, H.symm0 Aw', H.smul_right, qt, ← rk_mul, mul_div_cancel₀ _ t0, zero_add]
    rw [H.add_left, c2, c3, neg_add_cancel]
  have rN : H.form (A' <• k + w₂ <• (1 : K)) N = 0 := by
    rw [← hk]; unfold Herm.rest; rw [H.sub_left, BN, H.smul_left, AN, mul_zero, sub_zero]
  have hNS : N ∈ S := R.partner hAS' mw' hr A0' n2 nr Aw' ⟨_, _, rfl⟩ ⟨1, _, by rw [smul_one']⟩ rN
  -- without the component along `w₁`
  have eN : N = e <• (rk s * star l) + w₁ <• (-1 : K) + w₂ <• (rk (s / t) : K) := by rw [hN, hA']
  have hN₁ := R.rest N hNS w₁ mw n1
  rw [eN, rest_comp n1 we o] at hN₁
  have nN : e <• (rk s * star l) + w₂ <• (rk (s / t) : K) ≠ 0 := fun j => by
    have : H.form w₂ (e <• (rk s * star l) + w₂ <• (rk (s / t) : K)) = rk s := by
      rw [H.add_right, H.smul_right, H.smul_right, we', qt, ← rk_mul, mul_div_cancel₀ _ t0, zero_mul, zero_add]
    rw [j, H.zero_right] at this
    exact rk_ne s0 this.symm
  refine R.partner he mw' hN₁ e0 n2 nN ew' ⟨_, _, rfl⟩ ⟨1, -l, by rw [smul_one']⟩ ?_
  rw [H.add_left, H.add_right, H.add_right, H.smul_left, H.smul_left, H.smul_left, H.smul_left, H.smul_right,
    H.smul_right, ee, ew', we', qt, star_mul, star_star, star_rk, star_rk]
  simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]
  rw [← mul_assoc, ← rk_mul, div_mul_cancel₀ _ t0, ← rk_comm, mul_neg, add_neg_cancel]

include I ee he in
/-- **(M3)**: multiples of a vector of `W` can be added, if there is an orthogonal vector in `W`. -/
theorem W_mult_add {w₁ w₂ : V} (h1 : w₁ ∈ R.W S e) (h2 : w₂ ∈ R.W S e) (o : H.form w₁ w₂ = 0) (n1 : w₁ ≠ 0)
    (n2 : w₂ ≠ 0) (neg : w₂ <• (-1 : K) ∈ R.W S e) {l m : K} (hl : w₁ <• l ∈ R.W S e) (hm : w₁ <• m ∈ R.W S e) :
    w₁ <• (l + m) ∈ R.W S e := by
  by_cases ν0 : l + m = 0
  · rw [ν0, smul_zero']; exact R.W_zero he
  set ν := l + m with hν
  have o' := H.symm0 o
  have e0 : e ≠ 0 := fun k => by rw [k, H.zero_right] at ee; exact zero_ne_one ee
  have ew := h1.1
  have ew' := h2.1
  have we := H.symm0 ew
  have we' := H.symm0 ew'
  have mw := R.W_mem ee he h1
  have mw' := R.W_mem ee he h2
  set s := H.len w₁ ^ 2
  set t := H.len w₂ ^ 2
  have qs : H.form w₁ w₁ = rk s := q_eq I w₁
  have qt : H.form w₂ w₂ = rk t := q_eq I w₂
  have s0 : s ≠ 0 := fun k => H.q_ne n1 (qs.trans (by rw [k]; exact map_zero _))
  have t0 : t ≠ 0 := fun k => H.q_ne n2 (qt.trans (by rw [k]; exact map_zero _))
  refine ⟨by rw [H.smul_right, ew, zero_mul], ?_⟩
  -- `B = w₁ m - w₂` and its partner `B'`
  set B := w₁ <• m + w₂ <• (-1 : K) with hB
  have hBS : B ∈ S := R.W_mem ee he (R.W_orth I ee he hm neg (by
    rw [H.smul_left, H.smul_right, o, zero_mul, mul_zero]))
  have B0 : B ≠ 0 := fun k => by
    have : H.form w₂ B = -rk t := by rw [hB, H.add_right, H.smul_right, H.smul_right, o', qt]; simp
    rw [k, H.zero_right] at this
    exact H.q_ne n2 (qt.trans (neg_eq_zero.1 this.symm))
  set B' := w₁ <• (1 : K) + w₂ <• (rk (s / t) * star m) with hB'
  have c1 : H.form w₁ B' = rk s := by rw [hB', H.add_right, H.smul_right, H.smul_right, o, qs]; simp
  have c2 : H.form w₂ B' = rk s * star m := by
    rw [hB', H.add_right, H.smul_right, H.smul_right, o', qt, ← mul_assoc, ← rk_mul, mul_div_cancel₀ _ t0]; simp
  have BB' : H.form B B' = 0 := by
    rw [hB, H.add_left, H.smul_left, H.smul_left, c1, c2, rk_comm]; simp
  have sB : Sp (K := K) w₁ w₂ B := ⟨_, _, rfl⟩
  have sB' : Sp (K := K) w₁ w₂ B' := ⟨_, _, rfl⟩
  have hBS' : B' ∈ S := R.partner mw mw' hBS n1 n2 B0 o sB sB' BB'
  have B0' : B' ≠ 0 := fun k => by
    rw [k, H.zero_right] at c1; exact rk_ne s0 c1.symm
  have Be : H.form B e = 0 := by rw [hB, H.add_left, H.smul_left, H.smul_left, we, we']; simp
  have Be' : H.form B' e = 0 := by rw [hB', H.add_left, H.smul_left, H.smul_left, we, we']; simp
  -- `A = e + w₁ l + w₂`
  have hA : e + (w₁ <• l + w₂) ∈ S := (R.W_orth I ee he hl h2 (by rw [H.smul_left, o, mul_zero])).2
  obtain ⟨k, hk⟩ := rest_three (H := H) (x := e + (w₁ <• l + w₂)) (a := l) (b := 1) (c := 1) n1 n2 o we we' B0 B0' sB sB' BB'
    (by rw [smul_one', smul_one']; abel)
  have hr := R.rest _ hA B hBS B0
  rw [hk] at hr
  have nr : B' <• k + e <• (1 : K) ≠ 0 := fun j => by
    have : H.form e (B' <• k + e <• (1 : K)) = 1 := by
      rw [H.add_right, H.smul_right, H.smul_right, H.symm0 Be', ee]; simp
    rw [j, H.zero_right] at this
    exact zero_ne_one this
  -- the vector that is orthogonal to `A` and to `B`
  set N := B' + e <• (-(rk s * star ν)) with hN
  have BN : H.form B N = 0 := by rw [hN, H.add_right, BB', H.smul_right, Be, zero_mul, add_zero]
  have AN : H.form (e + (w₁ <• l + w₂)) N = 0 := by
    have d1 : H.form e N = -(rk s * star ν) := by
      rw [hN, H.add_right, H.symm0 Be', H.smul_right, ee, one_mul, zero_add]
    have d2 : H.form w₁ N = rk s := by rw [hN, H.add_right, c1, H.smul_right, we, zero_mul, add_zero]
    have d3 : H.form w₂ N = rk s * star m := by rw [hN, H.add_right, c2, H.smul_right, we', zero_mul, add_zero]
    rw [H.add_left, H.add_left, H.smul_left, d1, d2, d3, ← rk_comm, ← mul_add, hν, star_add]
    exact neg_add_cancel _
  have rN : H.form (B' <• k + e <• (1 : K)) N = 0 := by
    rw [← hk]; unfold Herm.rest; rw [H.sub_left, AN, H.smul_left, BN, mul_zero, sub_zero]
  have hNS : N ∈ S := R.partner hBS' he hr B0' e0 nr Be' ⟨_, _, rfl⟩ ⟨1, _, by rw [smul_one']⟩ rN
  -- without the component along `w₂`
  have eN : N = w₁ <• (1 : K) + w₂ <• (rk (s / t) * star m) + e <• (-(rk s * star ν)) := by rw [hN, hB']
  have hN₁ := R.rest N hNS w₂ mw' n2
  rw [eN, rest_comp n2 o' we'] at hN₁
  have nN : w₁ <• (1 : K) + e <• (-(rk s * star ν)) ≠ 0 := fun j => by
    have : H.form w₁ (w₁ <• (1 : K) + e <• (-(rk s * star ν))) = rk s := by
      rw [H.add_right, H.smul_right, H.smul_right, we, qs]; simp
    rw [j, H.zero_right] at this
    exact rk_ne s0 this.symm
  refine R.partner mw he hN₁ n1 e0 nN we ⟨_, _, rfl⟩ ⟨ν, 1, by rw [smul_one', add_comm]⟩ ?_
  rw [H.add_left, H.add_right, H.add_right, H.smul_left, H.smul_left, H.smul_left, H.smul_left, H.smul_right,
    H.smul_right, ee, ew, we, qs, star_neg, star_mul, star_star, star_rk, star_one]
  simp only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
  rw [rk_comm, add_neg_cancel]

end Rayed

end ChainLaw.Herm
