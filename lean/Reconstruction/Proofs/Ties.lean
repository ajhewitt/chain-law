import Rankings.Proofs.Order
import Rankings.Proofs.ToRules

/-!
# Equal products tie

A ranking of sequences of states is given by the products of the numbers of a table, except that sequences with equal products and
different ends could still be ranked in some way.  The rule `reverse` leaves no such way.

Let `y` and `s` be the ends.  There are three states `x₀`, `x₁`, `x₂` and two triples of states that exclude one another, `(y, b, c)`
and `(s, a, e)`.  In `x₀` the numbers of `y` and `s` agree, and the noes to `y` and `s` leave `b` and `a`.  In `x₁` those of `a` and `b`
agree, and the noes leave `e` and `c`.  In `x₂` those of `c` and `e` agree, and the noes leave `y` and `s`.  So the rule turns "`y`
before `s`" into "`a` before `b`", then into "`c` before `e`", and then into "`s` before `y`".
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped RightActions

namespace ChainLaw.Excl

open Herm

/-- what is known of a ranking before the ties: the table, the round trips, and `reverse` -/
structure Nearly {X : Type u} {E : Excl X} {a : X} (R : E.Ranking a) (T : Table X) : Prop where
  conn : ∀ x y, Nonempty (E.Seq x y)
  total : R.Total
  r4 : R.R4
  zero : ∀ x y, T.p x y = 0 ↔ E.perp x y
  symm : ∀ x y, T.p x y = T.p y x
  ret : ∀ U V : E.Seq a a, R.ge U.fr V.fr ↔ V.val T.p ≤ U.val T.p
  rev : ∀ {x y s : X} (P : E.Seq a x) (xy : ¬ E.perp x y) (xs : ¬ E.perp x s) (xy' : ¬ E.perp x (T.lv y x))
    (xs' : ¬ E.perp x (T.lv s x)), x ≠ y → x ≠ s → R.ge (P.app (Seq.step xy)).fr (P.app (Seq.step xs)).fr →
      R.ge (P.app (Seq.step xs')).fr (P.app (Seq.step xy')).fr

namespace Nearly

variable {X : Type u} {E : Excl X} {a : X} {R : E.Ranking a} {T : Table X} (N : Nearly R T)
include N

theorem pos {x y : X} (h : ¬ E.perp x y) : 0 < T.p x y :=
  lt_of_le_of_ne (T.nonneg x y) fun e => h ((N.zero x y).1 e.symm)

theorem val_pos {x y : X} (U : E.Seq x y) : 0 < U.val T.p := U.val_pos N.pos

/-- sequences with the same ends are ranked by their products -/
theorem same_end {x : X} (U V : E.Seq a x) : R.ge U.fr V.fr ↔ V.val T.p ≤ U.val T.p := by
  obtain ⟨G⟩ := N.conn x a
  rw [N.r4.1 U V G, N.ret, Seq.val_app, Seq.val_app]
  exact mul_le_mul_iff_right₀ (N.val_pos G)

variable (R T) in
omit N in
/-- `y` comes before `s`: of two sequences that lead there and have equal products, the one to `y` is not the less plausible -/
def Before (y s : X) : Prop := ∃ (U : E.Seq a y) (V : E.Seq a s), U.val T.p = V.val T.p ∧ R.ge U.fr V.fr

/-- this does not depend on the sequences -/
theorem Before.all {y s : X} (h : Before R T y s) (U' : E.Seq a y) (V' : E.Seq a s) (e' : U'.val T.p = V'.val T.p) :
    R.ge U'.fr V'.fr := by
  obtain ⟨U, V, e, h⟩ := h
  obtain ⟨G⟩ := N.conn y a
  have h1 : R.ge ((U.app G).app U').fr ((U'.app G).app U).fr := (N.same_end _ _).2 (le_of_eq (by simp only [Seq.val_app]; ring))
  have h2 : R.ge ((U'.app G).app U).fr ((U'.app G).app V).fr := (N.r4.2 (U'.app G) U.fr V.fr).1 h
  have h3 : R.ge ((U'.app G).app V).fr ((U.app G).app V').fr :=
    (N.same_end _ _).2 (le_of_eq (by simp only [Seq.val_app]; rw [e, e']; ring))
  exact (N.r4.2 (U.app G) U'.fr V'.fr).2 (R.trans h1 (R.trans h2 h3))

/-- **`reverse`**: if the numbers of `y` and `s` agree in `x`, then "`y` before `s`" becomes "what the no to `s` leaves before what the
    no to `y` leaves" -/
theorem Before.reverse {x y s : X} (h : Before R T y s) (xy : ¬ E.perp x y) (ny : x ≠ y) (ns : x ≠ s) (e : T.p x y = T.p x s) :
    Before R T (T.lv s x) (T.lv y x) := by
  obtain ⟨P⟩ := N.conn a x
  have xs : ¬ E.perp x s := fun k => xy ((N.zero _ _).1 (e.trans ((N.zero _ _).2 k)))
  have left : ∀ {b : X}, x ≠ b → ¬ E.perp x (T.lv b x) := fun {b} nb k => by
    have h1 := (N.zero _ _).2 k
    rw [T.p_lv nb] at h1
    have := T.lt_one nb; linarith
  have h1 := Before.all N h (P.app (Seq.step xy)) (P.app (Seq.step xs)) (by
    rw [Seq.val_app, Seq.val_app, Seq.val_step _ _ T.self, Seq.val_step _ _ T.self, e])
  refine ⟨_, _, ?_, N.rev P xy xs (left ny) (left ns) ny ns h1⟩
  rw [Seq.val_app, Seq.val_app, Seq.val_step _ _ T.self, Seq.val_step _ _ T.self, T.p_lv ny, T.p_lv ns, e]

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V]
  {H : Herm K V} {C : Subfield K} {H₀ : AddSubgroup V} {φ : X → V} (M : E.IsSpace H C H₀ φ)
  (wte : ∀ x y, H.wt (φ x) (φ y) = T.p x y)

omit N in
variable (φ) in
/-- the vector `h` is on the ray of the state `x` -/
def On (x : X) (h : V) : Prop := ∃ c : K, c ≠ 0 ∧ h = φ x <• c

omit N [NormedAlgebra ℝ K] [Scalars K] [StarRing K] in
theorem On.ne {x : X} {h : V} (k : On (K := K) φ x h) (n : φ x ≠ 0) : h ≠ 0 := by
  obtain ⟨c, c0, rfl⟩ := k; exact smul_ne n c0

include M

omit N [Scalars K] in
theorem exists_on {h : V} (hh : h ∈ H₀) (h0 : h ≠ 0) : ∃ x, On (K := K) φ x h := by
  obtain ⟨x, c, -, e⟩ := M.ray h hh h0
  exact ⟨x, c, fun k => h0 (by rw [e, k, smul_zero']), e⟩

include wte in
omit N M in
theorem p_on {x y : X} {h k : V} (hx : On (K := K) φ x h) (hy : On (K := K) φ y k) : T.p x y = H.wt h k := by
  obtain ⟨c, c0, rfl⟩ := hx
  obtain ⟨d, d0, rfl⟩ := hy
  rw [wt_smul c0 d0, wte]

omit N in
theorem sq (v : V) : H.form v v = rk (H.len v ^ 2) := q_eq M.inner v

omit N in
theorem q_norm (v : V) : ‖H.q v‖ = H.len v ^ 2 := by
  rw [q_eq M.inner, rk_norm, abs_of_nonneg (sq_nonneg _)]

include wte in
omit N in
theorem on_unique {x y : X} {h : V} (hx : On (K := K) φ x h) (hy : On (K := K) φ y h) : x = y := by
  apply T.eq_of_one
  have h0 := hx.ne (M.mem x).2
  have l := len_pos M.inner h0
  rw [p_on wte hx hy]
  unfold Herm.wt
  rw [show H.form h h = H.q h from rfl, q_norm M]
  field_simp

include wte in
omit N in
/-- **what the no to `Y` leaves of `X`** is on the ray of `X - Y`, if `Y` is the projection of `X` -/
theorem on_rest {x y y' : X} {P Q : V} (hx : On (K := K) φ x P) (hy : On (K := K) φ y Q) (hy' : On (K := K) φ y' (P - Q))
    (e : H.form Q P = H.form Q Q) : T.p x y = H.len Q ^ 2 / H.len P ^ 2 ∧ x ≠ y ∧ T.lv y x = y' := by
  have I := M.inner
  have lP := len_pos I (hx.ne (M.mem x).2)
  have lQ := len_pos I (hy.ne (M.mem y).2)
  have lD := len_pos I (hy'.ne (M.mem y').2)
  have e' : H.form P Q = rk (H.len Q ^ 2) := by rw [H.symm Q P, e, sq M, star_rk]
  rw [sq M] at e
  have ed : H.form P (P - Q) = rk (H.len P ^ 2 - H.len Q ^ 2) := by
    rw [H.sub_right, sq M, e']; exact (map_sub (algebraMap ℝ K) _ _).symm
  have l : H.len (P - Q) ^ 2 = H.len P ^ 2 - H.len Q ^ 2 := by
    apply rk_inj (K := K)
    rw [← sq M, H.sub_left, ed, H.sub_right, e, sq M, sub_self, sub_zero]
  have p1 : T.p x y = H.len Q ^ 2 / H.len P ^ 2 := by
    rw [p_on wte hx hy]; unfold Herm.wt
    rw [q_norm M, q_norm M, e', rk_norm, sq_abs]; field_simp
  have p2 : T.p x y' = 1 - T.p x y := by
    rw [p1, p_on wte hx hy']; unfold Herm.wt
    rw [q_norm M, q_norm M, ed, rk_norm, sq_abs, ← l]
    field_simp; linarith
  have p3 : T.p y' y = 0 := by
    rw [p_on wte hy' hy]; unfold Herm.wt
    rw [H.sub_left, e', sq M, sub_self, norm_zero]; simp
  have pd : 0 < T.p x y' := by
    rw [p_on wte hx hy']; unfold Herm.wt
    rw [q_norm M, q_norm M, ed, ← l, rk_norm, sq_abs]; positivity
  have ne : x ≠ y := fun k => by rw [k, T.symm0 p3] at pd; exact lt_irrefl _ pd
  refine ⟨p1, ne, ?_⟩
  have := T.no_eq (x := x) p3
  rw [p2] at this pd
  exact T.eq_of_one (mul_left_cancel₀ pd.ne' ((mul_one _).trans this)).symm

include wte in
/-- **one of the three steps**: `u` and `u₁` are orthogonal to `d`, and `⟨u, u₁⟩ = |l|² |d|²` with `l + l* = 1` -/
theorem move {u u₁ d : V} (hu : u ∈ H₀) (hu₁ : u₁ ∈ H₀) {l : K} (l0 : l ≠ 0) (d0 : d ≠ 0) (du : H.form d u = 0)
    (du₁ : H.form d u₁ = 0) (hl : l + star l = 1) (e : H.form u u₁ = rk (‖l‖ ^ 2 * H.len d ^ 2)) {y s y₁ s₁ : X}
    (hy : On (K := K) φ y (u + d <• l)) (hs : On (K := K) φ s (u - d <• star l)) (hy₁ : On (K := K) φ y₁ (u₁ + d <• star l))
    (hs₁ : On (K := K) φ s₁ (u₁ - d <• l)) (h : Before R T y s) : Before R T y₁ s₁ := by
  have I := M.inner
  have ud := H.symm0 du
  have u₁d := H.symm0 du₁
  have u₁u : H.form u₁ u = rk (‖l‖ ^ 2 * H.len d ^ 2) := by rw [H.symm u u₁, e, star_rk]
  have r1 : star l * (H.form d d * l) = rk (‖l‖ ^ 2 * H.len d ^ 2) := by
    rw [sq M, rk_comm, ← mul_assoc, star_mul_self, ← rk_mul]
  have r2 : l * (H.form d d * star l) = rk (‖l‖ ^ 2 * H.len d ^ 2) := by
    rw [sq M, rk_comm, ← mul_assoc, mul_star_self, ← rk_mul]
  have pos : 0 < ‖l‖ ^ 2 * H.len d ^ 2 := by
    have := len_pos I d0
    have := norm_pos_iff.2 l0
    positivity
  have x0 : u + u₁ ≠ 0 := fun k => by
    have h1 : H.form u (u + u₁) = rk (H.len u ^ 2 + ‖l‖ ^ 2 * H.len d ^ 2) := by
      rw [H.add_right, sq M, e]; exact (map_add (algebraMap ℝ K) _ _).symm
    rw [k, H.zero_right] at h1
    have := rk_zero.1 h1.symm
    have := sq_nonneg (H.len u); linarith
  obtain ⟨x, hx⟩ := exists_on M (add_mem hu hu₁) x0
  -- the projections of `u + u₁`
  have c1 : H.form (u + d <• l) (u + u₁) = H.form (u + d <• l) (u + d <• l) := by
    simp only [H.add_left, H.add_right, H.smul_left, H.smul_right, du, ud, du₁, e, mul_zero, zero_mul, add_zero, zero_add, r1]
  have c2 : H.form (u - d <• star l) (u + u₁) = H.form (u - d <• star l) (u - d <• star l) := by
    simp only [H.sub_left, H.sub_right, H.add_right, H.smul_left, H.smul_right, du, ud, du₁, e, mul_zero, zero_mul, add_zero,
      sub_zero, zero_sub, star_star, r2, sub_neg_eq_add]
  have v1 : u + u₁ - (u + d <• l) = u₁ - d <• l := by abel
  have v2 : u + u₁ - (u - d <• star l) = u₁ + d <• star l := by abel
  obtain ⟨p1, n1, l1⟩ := on_rest M wte hx hy (by rw [v1]; exact hs₁) c1
  obtain ⟨p2, n2, l2⟩ := on_rest M wte hx hs (by rw [v2]; exact hy₁) c2
  have len_eq : H.len (u + d <• l) ^ 2 = H.len (u - d <• star l) ^ 2 := by
    apply rk_inj (K := K)
    rw [← sq M, ← sq M]
    simp only [H.sub_left, H.sub_right, H.add_left, H.add_right, H.smul_left, H.smul_right, du, ud, mul_zero, zero_mul, add_zero,
      sub_zero, zero_sub, zero_add, star_star, r1, r2, sub_neg_eq_add]
  have pe : T.p x y = T.p x s := by rw [p1, p2, len_eq]
  have xy : ¬ E.perp x y := fun k => by
    have h1 := (N.zero _ _).2 k
    have := len_pos I (hy.ne (M.mem y).2)
    have := len_pos I (hx.ne (M.mem x).2)
    rw [p1] at h1
    have : 0 < H.len (u + d <• l) ^ 2 / H.len (u + u₁) ^ 2 := by positivity
    linarith
  have := Before.reverse N h xy n1 n2 pe
  rwa [l1, l2] at this

omit N in
theorem on_self (x : X) : On (K := K) φ x (φ x) := ⟨1, one_ne_zero, (smul_one' _).symm⟩

include wte in
omit N in
/-- **the vector of a sequence**: the product is the square of its length -/
theorem exists_vec {x y : X} (U : E.Seq x y) {v : V} (hv : v ∈ H₀) (hx : On (K := K) φ x v) :
    ∃ h ∈ H₀, On (K := K) φ y h ∧ H.len h ^ 2 = U.val T.p * H.len v ^ 2 := by
  have I := M.inner
  induction U generalizing v with
  | nil x => exact ⟨v, hv, hx, (one_mul _).symm⟩
  | cons x ne hp S ih =>
    rename_i z _
    have mz := M.mem z
    have v0 := hx.ne (M.mem x).2
    have lz := len_pos I mz.2
    have lv := len_pos I v0
    have f0 : H.form (φ z) v ≠ 0 := by
      obtain ⟨c, c0, rfl⟩ := hx
      rw [H.smul_right]
      exact mul_ne_zero (fun k => hp ((M.perp _ _).2 (H.symm0 k))) c0
    have c0 : H.co (φ z) v ≠ 0 := mul_ne_zero (inv_ne_zero (H.q_ne mz.2)) f0
    obtain ⟨h, hh, on, l⟩ := ih (M.smul_mem _ mz.1 _ (M.co_mem mz.1 hv)) ⟨_, c0, rfl⟩
    refine ⟨h, hh, on, ?_⟩
    show _ = (S.val T.p * T.p x z) * _
    rw [l, mul_assoc]; congr 1
    rw [p_on wte hx (on_self M z), len_smul I]; unfold Herm.wt Herm.co
    rw [q_norm M, q_norm M, norm_mul, norm_inv, q_norm M, H.symm (φ z) v, Herm.norm_star]
    field_simp

include wte in
/-- **No tie is broken**: if `y` comes before `s`, then `s` comes before `y`. -/
theorem before_symm {y s : X} (ne : y ≠ s) (third : ∃ w, E.perp w y ∧ E.perp w s) (h : Before R T y s) : Before R T s y := by
  have I := M.inner
  obtain ⟨U, W, e, -⟩ := id h
  obtain ⟨p, hp, oy, l1⟩ := exists_vec M wte U (M.mem a).1 (on_self M a)
  obtain ⟨k, hk, os, l2⟩ := exists_vec M wte W (M.mem a).1 (on_self M a)
  have len_eq : H.len p ^ 2 = H.len k ^ 2 := by rw [l1, l2, e]
  -- `p = u + d l` and `k = u - d l*`
  obtain ⟨d, hd⟩ : ∃ d, d = p - k := ⟨_, rfl⟩
  have dm : d ∈ H₀ := by rw [hd]; exact sub_mem hp hk
  have d0 : d ≠ 0 := fun h0 => ne (on_unique M wte oy (by rw [sub_eq_zero.1 (hd.symm.trans h0)]; exact os))
  obtain ⟨l, hl⟩ : ∃ l, l = H.co d p := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = H.rest d p := ⟨_, rfl⟩
  have um : u ∈ H₀ := by rw [hu]; exact M.rest_mem dm hp
  have lm : l ∈ C := by rw [hl]; exact M.co_mem dm hp
  have du : H.form d u = 0 := by rw [hu]; exact H.form_rest d0 p
  have pe : p = u + d <• l := by rw [hu, hl]; unfold Herm.rest; rw [sub_add_cancel]
  have Dn := len_pos I d0
  have hl1 : l + star l = 1 := by
    have h1 : H.form d p + H.form p d = H.form d d := by
      have h2 : H.form k k = H.form p p := by rw [sq M, sq M, len_eq]
      have h3 : k = p - d := by rw [hd]; abel
      have h4 : H.form (p - d) (p - d) = H.form p p - H.form p d - H.form d p + H.form d d := by
        rw [H.sub_left, H.sub_right, H.sub_right]; abel
      rw [← h3, h2] at h4
      have h5 : H.form d d - (H.form d p + H.form p d) = 0 := by
        have : H.form d d - (H.form d p + H.form p d) = (H.form p p - H.form p d - H.form d p + H.form d d) - H.form p p := by
          abel
        rw [this, ← h4, sub_self]
      exact (sub_eq_zero.1 h5).symm
    have h2 : star l = (H.q d)⁻¹ * H.form p d := by
      rw [hl]; unfold Herm.co
      have : (H.q d)⁻¹ = rk (H.len d ^ 2)⁻¹ := by rw [q_eq I]; exact (map_inv₀ (algebraMap ℝ K) _).symm
      rw [this, star_mul, star_rk, ← H.symm d p, rk_comm]
    rw [h2, hl]; unfold Herm.co
    rw [← mul_add, h1]; exact inv_mul_cancel₀ (H.q_ne d0)
  have l0 : l ≠ 0 := fun k => by rw [k, star_zero, add_zero] at hl1; exact zero_ne_one hl1
  have ke : k = u - d <• star l := by
    have h1 : k = p - d := by rw [hd]; abel
    have h2 : star l = 1 - l := by rw [← hl1]; abel
    rw [h1, pe, h2, MulOpposite.op_sub, sub_smul, MulOpposite.op_one, one_smul]; abel
  have u0 : u ≠ 0 := fun h0 => by
    obtain ⟨x, c, c0, hc⟩ := exists_on M dm d0
    rw [h0, zero_add] at pe
    rw [h0, zero_sub] at ke
    have h1 : On (K := K) φ x p := ⟨c * l, mul_ne_zero c0 l0, by rw [pe, hc, ← smul_mul]⟩
    have h2 : On (K := K) φ x k := ⟨c * (-star l), mul_ne_zero c0 (neg_ne_zero.2 (star_ne_zero.2 l0)), by
      rw [ke, hc, ← smul_mul, mul_neg, MulOpposite.op_neg, neg_smul]⟩
    exact ne ((on_unique M wte oy h1).trans (on_unique M wte h2 os))
  -- a vector orthogonal to both
  obtain ⟨z, zy, zs⟩ := third
  set w := φ z with hw
  have wm := (M.mem z).1
  have w0 := (M.mem z).2
  have wp : H.form w p = 0 := by
    obtain ⟨c, -, hc⟩ := oy; rw [hc, H.smul_right, (M.perp _ _).1 zy, zero_mul]
  have wk : H.form w k = 0 := by
    obtain ⟨c, -, hc⟩ := os; rw [hc, H.smul_right, (M.perp _ _).1 zs, zero_mul]
  have wd : H.form w d = 0 := by rw [hd, H.sub_right, wp, wk, sub_zero]
  have dw := H.symm0 wd
  have wu : H.form w u = 0 := by
    have h1 : u = p - d <• l := by rw [pe]; abel
    rw [h1, H.sub_right, H.smul_right, wp, wd, zero_mul, sub_zero]
  have uw := H.symm0 wu
  have ud := H.symm0 du
  -- the numbers
  have Un := len_pos I u0
  have Wn := len_pos I w0
  have Ln := norm_pos_iff.2 l0
  set δ := ‖l‖ ^ 2 * H.len d ^ 2 with hδ
  have δ0 : 0 < δ := by positivity
  set α := δ / H.len u ^ 2 with hα
  set β := (δ + δ ^ 2 / H.len u ^ 2) / H.len w ^ 2 with hβ
  have mδ : (rk δ : K) ∈ C := by
    have : (rk δ : K) = star l * (H.form d d * l) := by
      rw [sq M, rk_comm, ← mul_assoc, star_mul_self, ← rk_mul]
    rw [this]; exact mul_mem (M.star_mem _ lm) (mul_mem (M.form_mem _ dm _ dm) lm)
  have mu : (rk (H.len u ^ 2) : K) ∈ C := by rw [← sq M]; exact M.form_mem _ um _ um
  have mw : (rk (H.len w ^ 2) : K) ∈ C := by rw [← sq M]; exact M.form_mem _ wm _ wm
  have rd : ∀ a b : ℝ, (rk (a / b) : K) = rk a * (rk b)⁻¹ := fun a b => by
    rw [← div_eq_mul_inv]; exact map_div₀ (algebraMap ℝ K) _ _
  have mα : (rk α : K) ∈ C := by rw [hα, rd]; exact mul_mem mδ (inv_mem mu)
  have mβ : (rk β : K) ∈ C := by
    have : (rk (δ + δ ^ 2 / H.len u ^ 2) : K) = rk δ + rk δ * rk δ * (rk (H.len u ^ 2))⁻¹ := by
      rw [← rk_mul, ← pow_two, ← rd]; exact map_add (algebraMap ℝ K) _ _
    rw [hβ, rd, this]
    exact mul_mem (add_mem mδ (mul_mem (mul_mem mδ mδ) (inv_mem mu))) (inv_mem mw)
  -- the two vectors in between
  set f := u <• (rk α : K) + w with hf
  set g := w <• (rk β : K) - u <• (rk α : K) with hg
  have fm : f ∈ H₀ := add_mem (M.smul_mem _ um _ mα) wm
  have gm : g ∈ H₀ := sub_mem (M.smul_mem _ wm _ mβ) (M.smul_mem _ um _ mα)
  have df : H.form d f = 0 := by rw [hf, H.add_right, H.smul_right, du, dw, zero_mul, add_zero]
  have dg : H.form d g = 0 := by rw [hg, H.sub_right, H.smul_right, H.smul_right, du, dw, zero_mul, zero_mul, sub_zero]
  have e1 : H.form u f = rk δ := by
    rw [hf, H.add_right, H.smul_right, uw, add_zero, sq M, ← rk_mul, hα]; congr 1; field_simp
  have e2 : H.form f g = rk δ := by
    have h1 : H.form f g = rk (H.len w ^ 2 * β) - rk (α * (H.len u ^ 2 * α)) := by
      simp only [hf, hg, H.add_left, H.sub_right, H.smul_left, H.smul_right, uw, wu, star_rk, sq M, zero_mul, mul_zero, zero_sub,
        sub_zero, rk_mul]
      abel
    have a1 : H.len w ^ 2 * β = δ + δ ^ 2 / H.len u ^ 2 := by rw [hβ]; exact mul_div_cancel₀ _ (by positivity)
    have a2 : α * (H.len u ^ 2 * α) = δ ^ 2 / H.len u ^ 2 := by
      have : H.len u ^ 2 * α = δ := by rw [hα]; exact mul_div_cancel₀ _ (by positivity)
      rw [this, hα]; ring
    have h2 : H.len w ^ 2 * β - α * (H.len u ^ 2 * α) = δ := by rw [a1, a2]; ring
    rw [h1, ← h2]; exact (map_sub (algebraMap ℝ K) _ _).symm
  have e3 : H.form g (-u) = rk δ := by
    rw [H.neg_right, hg, H.sub_left, H.smul_left, H.smul_left, wu, mul_zero, zero_sub, neg_neg, star_rk, sq M, ← rk_mul, hα]
    congr 1; field_simp
  have δn : (rk δ : K) ≠ 0 := rk_ne δ0.ne'
  have un0 : ∀ {v : V} (r : V), H.form r v = rk δ → v ≠ 0 := fun r h k => δn (by rw [← h, k, H.zero_right])
  have on : ∀ {v r : V}, v ∈ H₀ → H.form r v = rk δ → H.form r d = 0 → ∀ c ∈ C,
      (∃ x, On (K := K) φ x (v + d <• c)) ∧ ∃ x, On (K := K) φ x (v - d <• c) := fun {v r} hv h hr c hc => by
    have dc := M.smul_mem _ dm _ hc
    exact ⟨exists_on M (add_mem hv dc) (un0 r (by rw [H.add_right, H.smul_right, hr, zero_mul, add_zero, h])),
      exists_on M (sub_mem hv dc) (un0 r (by rw [H.sub_right, H.smul_right, hr, zero_mul, sub_zero, h]))⟩
  have ls := M.star_mem _ lm
  obtain ⟨y₁, oy₁⟩ := (on fm e1 ud _ ls).1
  obtain ⟨s₁, os₁⟩ := (on fm e1 ud _ lm).2
  have e3' : H.form (-u) g = rk δ := by rw [H.symm g (-u), e3, star_rk]
  have ud' : H.form (-u) d = 0 := by rw [H.neg_left, ud, neg_zero]
  obtain ⟨y₂, oy₂⟩ := (on gm e3' ud' _ lm).1
  obtain ⟨s₂, os₂⟩ := (on gm e3' ud' _ ls).2
  have n' : ‖star l‖ ^ 2 * H.len d ^ 2 = δ := by rw [Herm.norm_star]
  have h1 := N.move M wte um fm l0 d0 du df hl1 e1 (by rw [← pe]; exact oy) (by rw [← ke]; exact os) oy₁ os₁ h
  have h2 := N.move M wte fm gm (l := star l) (star_ne_zero.2 l0) d0 df dg (by rw [star_star, add_comm]; exact hl1)
    (by rw [n']; exact e2) oy₁ (by rw [star_star]; exact os₁) (by rw [star_star]; exact oy₂) os₂ h1
  have neg : ∀ {x : X} {v : V}, On (K := K) φ x v → On (K := K) φ x (-v) := fun {x v} ⟨c, c0, hc⟩ =>
    ⟨-c, neg_ne_zero.2 c0, by rw [hc, MulOpposite.op_neg, neg_smul]⟩
  refine N.move M wte gm (neg_mem um) l0 d0 dg (by rw [H.neg_right, du, neg_zero]) hl1 e3 oy₂ os₂ ?_ ?_ h2
  · have : -u + d <• star l = -k := by rw [ke]; abel
    rw [this]; exact neg os
  · have : -u - d <• l = -p := by rw [pe]; abel
    rw [this]; exact neg oy

include wte in
/-- **Equal products tie, and the ranking is the order of the products.** -/
theorem order (third : ∀ y s, y ≠ s → ∃ w, E.perp w y ∧ E.perp w s)
    (gt : ∀ U W : E.From a, W.2.val T.p < U.2.val T.p → R.gt U W) (U W : E.From a) : R.ge U W ↔ W.2.val T.p ≤ U.2.val T.p := by
  constructor
  · intro h
    by_contra k
    push Not at k
    exact (gt W U k).2 h
  · intro h
    rcases h.lt_or_eq with k | k
    · exact (gt U W k).1
    · obtain ⟨y, U⟩ := U
      obtain ⟨s, W⟩ := W
      by_cases ys : y = s
      · subst ys; exact (N.same_end U W).2 h
      rcases N.total ⟨y, U⟩ ⟨s, W⟩ with j | j
      · exact j
      · obtain ⟨w, wy, ws⟩ := third y s ys
        exact Before.all N (N.before_symm M wte (Ne.symm ys) ⟨w, ws, wy⟩ ⟨W, U, k, j⟩) U W k.symm

end Nearly

end ChainLaw.Excl
