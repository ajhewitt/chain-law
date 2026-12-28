import Rankings.Proofs.Extension
import Rankings.Proofs.Frames
import Shared.Space.TableSpace

/-!
# The isometry that fixes every state

The end of the proof of `Rankings.unique`, before the scalars are named.
-/

set_option autoImplicit false

noncomputable section

universe u

open scoped RightActions

namespace ChainLaw.Excl

open Herm RightMul

variable {X : Type u} {E : Excl X}

section one

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} {C : Subfield K} {H₀ : AddSubgroup V} {φ : X → V}
  (M : E.IsSpace H C H₀ φ) (rich : E.Rich) {a : X}

include M rich in
/-- the rays of the states, a closed set -/
theorem IsSpace.ry (a : X) : H.Rayed (Table.raySet K (nv H φ)) := (M.table rich a).rayed M.inner M.nv_one M.nv_num

theorem IsSpace.he (_ : E.IsSpace H C H₀ φ) (a : X) : nv H φ a ∈ Table.raySet K (nv H φ) := Table.raySet_mem a

theorem nv_ray (I : H.Inner) (x : X) (h : φ x ≠ 0) : ∃ q : K, q ≠ 0 ∧ φ x = nv H φ x <• q := by
  have l0 := len_pos I h
  refine ⟨rk (H.len (φ x)), fun k => l0.ne' ((map_eq_zero (algebraMap ℝ K)).1 k), ?_⟩
  unfold nv
  rw [← smul_mul]
  have : (rk (H.len (φ x))⁻¹ : K) * rk (H.len (φ x)) = 1 := by
    show algebraMap ℝ K _ * algebraMap ℝ K _ = 1
    rw [← map_mul, inv_mul_cancel₀ l0.ne', map_one]
  rw [this, smul_one']

theorem IsSpace.third (a : X) : ∀ x ∈ Table.raySet K (nv H φ), x ≠ 0 → H.form (nv H φ a) x = 0 →
    ∃ k : K, k ≠ 0 ∧ x <• k ∈ (M.ry rich a).W (Table.raySet K (nv H φ)) (nv H φ a) :=
  Table.third_vec (T := M.table rich a) M.bw_comm a M.inner M.nv_one M.nv_num

theorem IsSpace.big (a : X) : ∀ u ∈ (M.ry rich a).W (Table.raySet K (nv H φ)) (nv H φ a),
    ∀ v ∈ (M.ry rich a).W (Table.raySet K (nv H φ)) (nv H φ a),
      ∃ w ∈ (M.ry rich a).W (Table.raySet K (nv H φ)) (nv H φ a), w ≠ 0 ∧ H.form u w = 0 ∧ H.form v w = 0 := by
  obtain ⟨b, c, d, e, bc, bd, be, cd, ce, de⟩ := rich.four
  have z := fun x y => (M.table_zero rich a x y).2
  exact Table.big_vec (T := M.table rich a) M.bw_comm a M.inner M.nv_one M.nv_num (z _ _ bc) (z _ _ bd) (z _ _ be) (z _ _ cd)
    (z _ _ ce) (z _ _ de)

theorem IsSpace.orth (a : X) : ∀ u ∈ (M.ry rich a).W (Table.raySet K (nv H φ)) (nv H φ a),
    ∃ w ∈ (M.ry rich a).W (Table.raySet K (nv H φ)) (nv H φ a), w ≠ 0 ∧ H.form u w = 0 := fun u hu => by
  obtain ⟨w, h, n, o, -⟩ := M.big rich a u hu u hu; exact ⟨w, h, n, o⟩

include M rich in
theorem IsSpace.ray_dense : ∀ v, ∀ ε > 0, ∃ u ∈ Table.raySet K (nv H φ), H.len (v - u) < ε := by
  intro v ε hε
  obtain ⟨h, hh, l⟩ := M.dense v ε hε
  by_cases h0 : h = 0
  · obtain ⟨x, -⟩ := rich.four
    exact ⟨0, ⟨x, 0, (smul_zero' _).symm⟩, by rw [← h0]; exact l⟩
  · obtain ⟨x, c, -, rfl⟩ := M.ray h hh h0
    obtain ⟨q, -, e⟩ := nv_ray M.inner x (M.mem x).2
    exact ⟨_, ⟨x, q * c, by rw [smul_mul, ← e]⟩, l⟩

variable {w : X → V} (F : Frame (E := E) H φ a (nv H φ a) w)

include F

theorem IsSpace.w_iff {v : V} : v ∈ (M.ry rich a).W (Table.raySet K (nv H φ)) (nv H φ a) ↔ ∃ x, ¬ E.perp a x ∧ v = w x := by
  constructor
  · rintro ⟨h1, x, q, e⟩
    have f1 : H.form (nv H φ a) (nv H φ a + v) = 1 := by rw [H.add_right, F.unit, h1, add_zero]
    have ax : ¬ E.perp a x := fun k => by
      have o : H.form (nv H φ a) (nv H φ x) = 0 := by
        unfold nv; rw [H.smul_left, H.smul_right, (M.perp a x).1 k, zero_mul, mul_zero]
      rw [e, H.smul_right, o, zero_mul] at f1; exact zero_ne_one f1
    refine ⟨x, ax, ?_⟩
    obtain ⟨r, r0, e2⟩ := F.on ax
    obtain ⟨s, s0, e3⟩ := nv_ray M.inner x (M.mem x).2
    have q0 : q ≠ 0 := fun k => by rw [e, k, smul_zero', H.zero_right] at f1; exact zero_ne_one f1
    have e4 : nv H φ a + w x = (nv H φ a + v) <• (q⁻¹ * (s * r)) := by
      rw [e2, e, ← smul_mul, mul_inv_cancel_left₀ q0, smul_mul, ← e3]
    have f2 : H.form (nv H φ a) (nv H φ a + w x) = 1 := by rw [H.add_right, F.unit, F.orth ax, add_zero]
    rw [e4, H.smul_right, f1, one_mul] at f2
    rw [f2, smul_one'] at e4
    exact (add_left_cancel e4).symm
  · rintro ⟨x, ax, rfl⟩
    refine ⟨F.orth ax, ?_⟩
    obtain ⟨r, r0, e2⟩ := F.on ax
    obtain ⟨s, s0, e3⟩ := nv_ray M.inner x (M.mem x).2
    exact ⟨x, s * r, by rw [e2, smul_mul, ← e3]⟩

include M

theorem IsSpace.w_inj {x y : X} (hx : ¬ E.perp a x) (hy : ¬ E.perp a y) (h : w x = w y) : x = y := by
  obtain ⟨q, q0, e1⟩ := F.on hx
  obtain ⟨r, r0, e2⟩ := F.on hy
  rw [h, e2] at e1
  refine M.inj x y (r * q⁻¹) ?_
  rw [smul_mul, e1, ← smul_mul, mul_inv_cancel₀ q0, smul_one']

/-- vectors on one ray belong to the same direction -/
theorem IsSpace.same_dir {x z s s' : X} (hx : ¬ E.perp a x) (hz : ¬ E.perp a z) (xa : x ≠ a) (za : z ≠ a) {k : K}
    (e : w z = w x <• k) (h : E.Leaves x a s) (h' : E.Leaves z a s') : s = s' := by
  obtain ⟨q, q0, e1⟩ := M.dir F xa hx h
  obtain ⟨r, r0, e2⟩ := M.dir F za hz h'
  rw [e1, e2] at e
  refine (M.inj s' s (q * k * r⁻¹) ?_).symm
  rw [smul_mul, smul_mul, ← e, ← smul_mul, mul_inv_cancel₀ r0, smul_one']

/-- and vectors of the same direction are on one ray -/
theorem IsSpace.dir_same {x z s : X} (hx : ¬ E.perp a x) (hz : ¬ E.perp a z) (xa : x ≠ a) (za : z ≠ a)
    (h : E.Leaves x a s) (h' : E.Leaves z a s) : ∃ k : K, w z = w x <• k := by
  obtain ⟨q, q0, e1⟩ := M.dir F xa hx h
  obtain ⟨r, r0, e2⟩ := M.dir F za hz h'
  refine ⟨q⁻¹ * r, ?_⟩
  rw [e1, e2, ← smul_mul, mul_inv_cancel_left₀ q0]

/-- the inner product of two vectors in terms of their directions -/
theorem IsSpace.norm_dir {x y s t : X} (hx : ¬ E.perp a x) (hy : ¬ E.perp a y) (xa : x ≠ a) (ya : y ≠ a)
    (hs : E.Leaves x a s) (ht : E.Leaves y a t) :
    ‖H.form (w x) (w y)‖ ^ 2 = bw H φ s t * (H.len (w x) ^ 2 * H.len (w y) ^ 2) := by
  obtain ⟨q, q0, e1⟩ := M.dir F xa hx hs
  obtain ⟨r, r0, e2⟩ := M.dir F ya hy ht
  have wx : w x ≠ 0 := fun k => xa ((M.w_zero F hx).1 k)
  have wy : w y ≠ 0 := fun k => ya ((M.w_zero F hy).1 k)
  have h1 : bw H φ s t = H.wt (w x) (w y) := by rw [e1, e2]; exact (wt_smul q0 r0).symm
  have l1 := len_pos M.inner wx
  have l2 := len_pos M.inner wy
  rw [h1]; unfold wt
  rw [q_eq M.inner, q_eq M.inner, rk_norm, rk_norm, abs_of_pos (by positivity), abs_of_pos (by positivity)]
  field_simp

end one

/-! ### Two spaces -/

variable {K V : Type*} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K]
  [Scalars K] [AddCommGroup V] [Module Kᵐᵒᵖ V] {H : Herm K V} {C : Subfield K} {H₀ : AddSubgroup V} {φ : X → V}
  (M : E.IsSpace H C H₀ φ)
variable {K' V' : Type*} [NormedDivisionRing K'] [NormedAlgebra ℝ K'] [StarRing K']
  [Scalars K'] [AddCommGroup V'] [Module K'ᵐᵒᵖ V'] {H' : Herm K' V'} {C' : Subfield K'} {H₀' : AddSubgroup V'} {φ' : X → V'}
  (M' : E.IsSpace H' C' H₀' φ')

section two

variable (rich : E.Rich) {a : X} (same : ∀ x y, bw H φ x y = bw H' φ' x y)
  {w : X → V} (F : Frame (E := E) H φ a (nv H φ a) w) {w' : X → V'} (F' : Frame (E := E) H' φ' a (nv H' φ' a) w')

include M M' rich same F F'

theorem same_len {x : X} (hx : ¬ E.perp a x) : H'.len (w' x) = H.len (w x) := by
  have h1 := M.len_w F hx
  have h2 := M'.len_w F' hx
  rw [← same, h1, inv_inj] at h2
  exact ((sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).1 (by linarith)).symm

theorem same_norm {x y : X} (hx : ¬ E.perp a x) (hy : ¬ E.perp a y) : ‖H'.form (w' x) (w' y)‖ = ‖H.form (w x) (w y)‖ := by
  by_cases xa : x = a
  · rw [(M.w_zero F hx).2 xa, (M'.w_zero F' hx).2 xa, H.zero_left, H'.zero_left, norm_zero, norm_zero]
  by_cases ya : y = a
  · rw [(M.w_zero F hy).2 ya, (M'.w_zero F' hy).2 ya, H.zero_right, H'.zero_right, norm_zero, norm_zero]
  obtain ⟨s, hs⟩ := rich.leaves xa
  obtain ⟨t, ht⟩ := rich.leaves ya
  have h1 := M.norm_dir F hx hy xa ya hs ht
  have h2 := M'.norm_dir F' hx hy xa ya hs ht
  rw [← same, same_len M M' rich same F F' hx, same_len M M' rich same F F' hy, ← h1] at h2
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

theorem same_rip {x y : X} (hx : ¬ E.perp a x) (hy : ¬ E.perp a y) : H'.rip (w' x) (w' y) = H.rip (w x) (w y) := by
  have h1 := M.form_w F hx hy
  have h2 := M'.form_w F' hx hy
  rw [← same, same_len M M' rich same F F' hx, same_len M M' rich same F F' hy, ← h1] at h2
  unfold rip dot
  rw [h2, same_norm M M' rich same F F' hx hy, norm_one, norm_one]

/-- **sums correspond** -/
theorem same_sum {x y z : X} (hx : ¬ E.perp a x) (hy : ¬ E.perp a y) (hz : ¬ E.perp a z) (e : w z = w x + w y) :
    w' z = w' x + w' y := by
  have r := fun {x y} => same_rip M M' rich same F F' (x := x) (y := y)
  apply sub_eq_zero.1
  apply H'.len_sq_zero M'.inner
  have h0 : H.rip (w z - (w x + w y)) (w z - (w x + w y)) = 0 := by
    rw [e, sub_self]; unfold rip dot; rw [H.zero_right, add_zero, norm_zero]; ring
  rw [H.rip_sub_left, H.rip_sub_right, H.rip_sub_right, H.rip_add_left, H.rip_add_left, H.rip_add_right,
    H.rip_add_right, H.rip_add_right] at h0
  rw [H'.rip_sub_left, H'.rip_sub_right, H'.rip_sub_right, H'.rip_add_left, H'.rip_add_left, H'.rip_add_right,
    H'.rip_add_right, H'.rip_add_right, r hz hz, r hz hx, r hz hy, r hx hz, r hy hz, r hx hx, r hx hy, r hy hx, r hy hy]
  exact h0

/-- **multiples correspond to multiples** -/
theorem same_ray {x z : X} (hx : ¬ E.perp a x) (hz : ¬ E.perp a z) {k : K} (e : w z = w x <• k) :
    ∃ k' : K', w' z = w' x <• k' := by
  by_cases za : z = a
  · exact ⟨0, by rw [(M'.w_zero F' hz).2 za, smul_zero']⟩
  have xa : x ≠ a := fun h => za ((M.w_zero F hz).1 (by rw [e, (M.w_zero F hx).2 h, smul_zero]))
  obtain ⟨s, hs⟩ := rich.leaves xa
  obtain ⟨t, ht⟩ := rich.leaves za
  have := M.same_dir F hx hz xa za e hs ht
  subst this
  exact M'.dir_same F' hx hz xa za hs ht

end two

include M M' in
/-- **Two spaces with the same Born weights are isometric**, by a map that fixes every state. -/
theorem exists_isometry (rich : E.Rich) (same : ∀ x y, bw H φ x y = bw H' φ' x y) :
    ∃ (θ : K → K') (U : V → V'), (∀ p q, θ (p + q) = θ p + θ q) ∧ (∀ p q, θ (p * q) = θ p * θ q) ∧ θ 1 = 1 ∧
      (∀ q, θ (star q) = star (θ q)) ∧ (∀ q, ‖θ q‖ = ‖q‖) ∧ Function.Surjective θ ∧
      (∀ u v, U (u + v) = U u + U v) ∧ (∀ v q, U (v <• q) = U v <• θ q) ∧
      (∀ u v, H'.form (U u) (U v) = θ (H.form u v)) ∧ Function.Surjective U ∧ ∀ x, ∃ q : K', U (φ x) = φ' x <• q := by
  classical
  have I := M.inner
  have I' := M'.inner
  obtain ⟨a, -⟩ := rich.four
  obtain ⟨w, F⟩ := M.exists_frame a
  obtain ⟨w', F'⟩ := M'.exists_frame a
  set e := nv H φ a with he
  set e' := nv H' φ' a with he'
  have ee : H.form e e = 1 := M.nv_one a
  have ee' : H'.form e' e' = 1 := M'.nv_one a
  set R := M.ry rich a
  set R' := M'.ry rich a
  have mem := fun {v} => M.w_iff rich F (v := v)
  have mem' := fun {v} => M'.w_iff rich F' (v := v)
  have hea := M.he a
  have hea' := M'.he a
  have two := M.big rich a
  have big := M.orth rich a
  have big' := M'.orth rich a
  -- one direction
  obtain ⟨w₀, h0, n0, -⟩ := big 0 (R.W_zero hea)
  obtain ⟨x₀, hx₀, e0⟩ := mem.1 h0
  have xa₀ : x₀ ≠ a := fun k => n0 (by rw [e0]; exact (M.w_zero F hx₀).2 k)
  have n0' : w' x₀ ≠ 0 := fun k => xa₀ ((M'.w_zero F' hx₀).1 k)
  have h0' := mem'.2 ⟨x₀, hx₀, rfl⟩
  set D := R.C I ee hea big h0 n0 with hD
  set D' := R'.C I' ee' hea' big' h0' n0' with hD'
  have sum := fun {x y z} => same_sum M M' rich same F F' (x := x) (y := y) (z := z)
  have ray := fun {x z} => same_ray M M' rich same F F' (x := x) (z := z)
  have nrm := fun {x y} => same_norm M M' rich same F F' (x := x) (y := y)
  have lens := fun {x} => same_len M M' rich same F F' (x := x)
  -- closure in terms of states
  have clA : ∀ {x y}, ¬ E.perp a x → ¬ E.perp a y → ∃ z, ¬ E.perp a z ∧ w z = w x + w y := fun {x y} hx hy => by
    obtain ⟨z, hz, h⟩ := mem.1 (R.W_add I ee hea big (mem.2 ⟨x, hx, rfl⟩) (mem.2 ⟨y, hy, rfl⟩))
    exact ⟨z, hz, h.symm⟩
  have clM : ∀ {x}, ¬ E.perp a x → ∀ {c}, c ∈ D → ∃ z, ¬ E.perp a z ∧ w z = w x <• c := fun {x} hx {c} hc => by
    obtain ⟨z, hz, h⟩ := mem.1 (R.C_smul I ee hea big h0 n0 hc (mem.2 ⟨x, hx, rfl⟩))
    exact ⟨z, hz, h.symm⟩
  -- the map of the scalars
  have ext : ∀ c, ∃ t : K', c ∈ D → ∀ z, ¬ E.perp a z → w z = w x₀ <• c → w' z = w' x₀ <• t := by
    intro c
    by_cases hc : c ∈ D
    · obtain ⟨z, hz, h⟩ := clM hx₀ hc
      obtain ⟨t, ht⟩ := ray hx₀ hz h
      exact ⟨t, fun _ z' hz' h' => by rw [M.w_inj F hz' hz (h'.trans h.symm)]; exact ht⟩
    · exact ⟨0, fun h => absurd h hc⟩
  choose t ht using ext
  -- the scalar does not depend on the direction
  have move : ∀ {x y}, ¬ E.perp a x → ¬ E.perp a y → w' x ≠ 0 → w' y ≠ 0 → H.form (w x) (w y) = 0 →
      (∀ c ∈ D, ∀ z, ¬ E.perp a z → w z = w x <• c → w' z = w' x <• t c) →
      ∀ c ∈ D, ∀ z, ¬ E.perp a z → w z = w y <• c → w' z = w' y <• t c := by
    intro x y hx hy nx ny o P c hc z hz h
    obtain ⟨s, hs, e1⟩ := clA hx hy
    obtain ⟨z₁, hz₁, e2⟩ := clM hx hc
    obtain ⟨z₂, hz₂, e3⟩ := clM hs hc
    have e4 : w z₂ = w z₁ + w z := by rw [e3, e1, e2, h, smul_add]
    have p1 := sum hx hy hs e1
    have p2 := sum hz₁ hz hz₂ e4
    have p3 := P c hc z₁ hz₁ e2
    obtain ⟨k, p4⟩ := ray hs hz₂ e3
    obtain ⟨l, p5⟩ := ray hy hz h
    have o' : H'.form (w' x) (w' y) = 0 := by
      have := nrm hx hy; rw [o, norm_zero, norm_eq_zero] at this; exact this
    have p6 : w' x <• k + w' y <• k = w' x <• t c + w' y <• l := by rw [← smul_add, ← p1, ← p4, p2, p3, p5]
    have q1 := congrArg (H'.form (w' x)) p6
    have q2 := congrArg (H'.form (w' y)) p6
    rw [H'.add_right, H'.add_right, H'.smul_right, H'.smul_right, H'.smul_right, H'.smul_right, o', zero_mul, zero_mul,
      add_zero, add_zero] at q1
    rw [H'.add_right, H'.add_right, H'.smul_right, H'.smul_right, H'.smul_right, H'.smul_right, H'.symm0 o', zero_mul,
      zero_mul, zero_add, zero_add] at q2
    have k1 := mul_left_cancel₀ (H'.q_ne nx) q1
    have k2 := mul_left_cancel₀ (H'.q_ne ny) q2
    rw [p5, ← k2, k1]
  have P₀ : ∀ c ∈ D, ∀ z, ¬ E.perp a z → w z = w x₀ <• c → w' z = w' x₀ <• t c := fun c hc z hz h => ht c hc z hz h
  have nz : ∀ {x}, ¬ E.perp a x → (w' x ≠ 0 ↔ w x ≠ 0) := fun {x} hx => by
    rw [Ne, Ne, M'.w_zero F' hx, M.w_zero F hx]
  have P : ∀ {x}, ¬ E.perp a x → ∀ c ∈ D, ∀ z, ¬ E.perp a z → w z = w x <• c → w' z = w' x <• t c := by
    intro x hx c hc z hz h
    by_cases x0 : w x = 0
    · have xa := (M.w_zero F hx).1 x0
      have za := (M.w_zero F hz).1 (by rw [h, x0, smul_zero])
      rw [(M'.w_zero F' hz).2 za, (M'.w_zero F' hx).2 xa, smul_zero]
    obtain ⟨v, hv, v0, o1, o2⟩ := two _ (mem.2 ⟨x₀, hx₀, rfl⟩) _ (mem.2 ⟨x, hx, rfl⟩)
    obtain ⟨y, hy, rfl⟩ := mem.1 hv
    exact move hy hx ((nz hy).2 v0) ((nz hx).2 x0) (H.symm0 o2) (move hx₀ hy n0' ((nz hy).2 v0) o1 P₀) c hc z hz h
  have cancel : ∀ {p q : K'}, w' x₀ <• p = w' x₀ <• q → p = q := fun {p q} h => by
    have := congrArg (H'.form (w' x₀)) h
    rw [H'.smul_right, H'.smul_right] at this
    exact mul_left_cancel₀ (H'.q_ne n0') this
  have tadd : ∀ c ∈ D, ∀ d ∈ D, t (c + d) = t c + t d := by
    intro c hc d hd
    obtain ⟨z₁, hz₁, e1⟩ := clM hx₀ hc
    obtain ⟨z₂, hz₂, e2⟩ := clM hx₀ hd
    obtain ⟨z₃, hz₃, e3⟩ := clM hx₀ (add_mem hc hd)
    have e4 : w z₃ = w z₁ + w z₂ := by rw [e3, e1, e2, MulOpposite.op_add, add_smul]
    have := sum hz₁ hz₂ hz₃ e4
    rw [P₀ _ hc z₁ hz₁ e1, P₀ _ hd z₂ hz₂ e2, P₀ _ (add_mem hc hd) z₃ hz₃ e3] at this
    apply cancel; rw [this, MulOpposite.op_add, add_smul]
  have tmul : ∀ c ∈ D, ∀ d ∈ D, t (c * d) = t c * t d := by
    intro c hc d hd
    obtain ⟨z₁, hz₁, e1⟩ := clM hx₀ hc
    obtain ⟨z₂, hz₂, e2⟩ := clM hz₁ hd
    have e3 : w z₂ = w x₀ <• (c * d) := by rw [e2, e1, smul_mul]
    have h1 := P hz₁ d hd z₂ hz₂ e2
    rw [P₀ _ hc z₁ hz₁ e1, P₀ _ (mul_mem hc hd) z₂ hz₂ e3] at h1
    apply cancel; rw [h1, smul_mul]
  have tneg : ∀ c ∈ D, t (-c) = -t c := by
    intro c hc
    have h0 : t 0 = 0 := by have := tadd 0 (zero_mem _) 0 (zero_mem _); rw [add_zero] at this; exact left_eq_add.1 this
    have := tadd c hc (-c) (neg_mem hc)
    rw [add_neg_cancel, h0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have tnorm : ∀ c ∈ D, ‖t c‖ = ‖c‖ := by
    intro c hc
    obtain ⟨z, hz, e1⟩ := clM hx₀ hc
    have h1 := lens hz
    rw [P₀ _ hc z hz e1, e1, len_smul I', len_smul I, lens hx₀] at h1
    exact mul_left_cancel₀ (len_pos I (by rw [← e0]; exact n0)).ne' h1
  -- it is onto `D'`
  have tsur : ∀ c' ∈ D', ∃ c ∈ D, t c = c' := by
    intro c' hc'
    obtain ⟨z, hz, h⟩ := mem'.1 (R'.C_smul I' ee' hea' big' h0' n0' hc' h0')
    obtain ⟨k, hk⟩ := same_ray M' M rich (fun x y => (same x y).symm) F' F hx₀ hz h.symm
    have kD : k ∈ D := R.C_of I ee hea big h0 n0 h0 n0 (by rw [e0, ← hk]; exact mem.2 ⟨z, hz, rfl⟩)
    exact ⟨k, kD, cancel (by rw [← P₀ k kD z hz hk, h])⟩
  -- the relation
  let Q : V → V' → Prop := fun v v' => ∃ c ∈ D, ∃ x, ¬ E.perp a x ∧ v = e <• c + w x ∧ v' = e' <• t c + w' x
  have third := M.third rich a
  have third' := M'.third rich a
  obtain ⟨U, Uadd, Unorm, UQ, Usur⟩ := extend I I' M.complete M'.complete (Q := Q)
    (by
      rintro _ _ _ _ ⟨c, hc, x, hx, rfl, rfl⟩ ⟨d, hd, y, hy, rfl, rfl⟩
      obtain ⟨z, hz, h⟩ := clA hx hy
      refine ⟨c + d, add_mem hc hd, z, hz, ?_, ?_⟩
      · rw [h, MulOpposite.op_add, add_smul]; abel
      · rw [sum hx hy hz h, tadd c hc d hd, MulOpposite.op_add, add_smul]; abel)
    (by
      rintro _ _ ⟨c, hc, x, hx, rfl, rfl⟩
      obtain ⟨z, hz, h⟩ := clM hx (neg_mem (one_mem D))
      have t1 : t 1 = 1 := by
        apply cancel; rw [smul_one']; exact (P₀ 1 (one_mem _) x₀ hx₀ (smul_one' _).symm).symm
      refine ⟨-c, neg_mem hc, z, hz, ?_, ?_⟩
      · rw [h, MulOpposite.op_neg, neg_smul, MulOpposite.op_neg, neg_smul, MulOpposite.op_one, one_smul]; abel
      · rw [P hx _ (neg_mem (one_mem D)) z hz h, tneg c hc, tneg 1 (one_mem _), t1, MulOpposite.op_neg, neg_smul,
          MulOpposite.op_neg, neg_smul, MulOpposite.op_one, one_smul]; abel)
    (by
      rintro _ _ ⟨c, hc, x, hx, rfl, rfl⟩
      have h1 : H.len (e <• c + w x) ^ 2 = ‖c‖ ^ 2 + H.len (w x) ^ 2 := by
        apply rk_inj (K := K)
        rw [← q_eq I, H.q_add (by rw [H.smul_left, F.orth hx, mul_zero]), q_eq I, q_eq I, len_smul I, len_eq_one I ee, one_mul]
        exact (map_add (algebraMap ℝ K) _ _).symm
      have h2 : H'.len (e' <• t c + w' x) ^ 2 = ‖t c‖ ^ 2 + H'.len (w' x) ^ 2 := by
        apply rk_inj (K := K')
        rw [← q_eq I', H'.q_add (by rw [H'.smul_left, F'.orth hx, mul_zero]), q_eq I', q_eq I', len_smul I',
          len_eq_one I' ee', one_mul]
        exact (map_add (algebraMap ℝ K') _ _).symm
      rw [tnorm c hc, lens hx, ← h1] at h2
      exact (sq_eq_sq₀ (len_nonneg _) (len_nonneg _)).1 h2)
    (by
      intro v ε hε
      obtain ⟨h, ⟨c, hc, u, hu, rfl⟩, l⟩ := R.space_dense I ee hea big h0 n0 third (M.ray_dense rich) v hε
      obtain ⟨x, hx, rfl⟩ := mem.1 hu
      exact ⟨_, _, ⟨c, hc, x, hx, rfl, rfl⟩, l⟩)
    (by
      intro v' ε hε
      obtain ⟨h, ⟨c', hc', u, hu, rfl⟩, l⟩ := R'.space_dense I' ee' hea' big' h0' n0' third' (M'.ray_dense rich) v' hε
      obtain ⟨x, hx, rfl⟩ := mem'.1 hu
      obtain ⟨c, hc, rfl⟩ := tsur c' hc'
      exact ⟨_, _, ⟨c, hc, x, hx, rfl, rfl⟩, l⟩)
  have t1 : t 1 = 1 := by apply cancel; rw [smul_one']; exact (P₀ 1 (one_mem _) x₀ hx₀ (smul_one' _).symm).symm
  have t0 : t 0 = 0 := by have := tadd 0 (zero_mem _) 0 (zero_mem _); rw [add_zero] at this; exact left_eq_add.1 this
  have aa : ¬ E.perp a a := E.irrefl a
  have wa : w a = 0 := (M.w_zero F aa).2 rfl
  have wa' : w' a = 0 := (M'.w_zero F' aa).2 rfl
  have Ue : U e = e' := UQ _ _ ⟨1, one_mem _, a, aa, by rw [smul_one', wa, add_zero], by rw [t1, smul_one', wa', add_zero]⟩
  have Uneg : ∀ v, U (-v) = -U v := fun v => by
    have h0 : U 0 = 0 := by have := Uadd 0 0; rw [add_zero] at this; exact left_eq_add.1 this
    have := Uadd v (-v)
    rw [add_neg_cancel, h0] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
  have Usub : ∀ u v, U (u - v) = U u - U v := fun u v => by rw [sub_eq_add_neg, Uadd, Uneg, sub_eq_add_neg]
  -- semilinear over `D`
  have lin : ∀ v, ∀ c ∈ (D : Set K), U (v <• c) = U v <• t c := by
    intro v c hc
    refine eq_of_len I' fun ε hε => ?_
    obtain ⟨h, ⟨d, hd, u, hu, rfl⟩, l⟩ := R.space_dense I ee hea big h0 n0 third (M.ray_dense rich) v
      (ε := ε / (2 * (‖c‖ + 1))) (by positivity)
    obtain ⟨x, hx, rfl⟩ := mem.1 hu
    set h := e <• d + w x with hh
    obtain ⟨z, hz, e1⟩ := clM hx hc
    have u1 : U h = e' <• t d + w' x := UQ _ _ ⟨d, hd, x, hx, rfl, rfl⟩
    have u2 : U (h <• c) = U h <• t c := by
      rw [u1, UQ (h <• c) (e' <• t (d * c) + w' z) ⟨d * c, mul_mem hd hc, z, hz, by rw [hh, smul_add, smul_mul, e1], rfl⟩,
        smul_add, tmul d hd c hc, smul_mul, P hx c hc z hz e1]
    have b1 : H'.len (U (v <• c) - U (h <• c)) = H.len (v - h) * ‖c‖ := by
      rw [← Usub, Unorm, ← smul_sub, len_smul I]
    have b2 : H'.len (U h <• t c - U v <• t c) = H.len (v - h) * ‖c‖ := by
      rw [← smul_sub, len_smul I', ← Usub, Unorm, tnorm c hc, len_sub_swap I]
    have b3 := len_sub_le I' (U (v <• c)) (U (h <• c)) (U v <• t c)
    rw [b1, u2, b2] at b3
    rw [lt_div_iff₀ (by positivity)] at l
    have := len_nonneg (H := H) (v - h)
    have := norm_nonneg c
    nlinarith
  obtain ⟨θ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := semilinear I I' ee ee' Uadd Unorm Usur Ue (C := (D : Set K)) (t := t)
    (fun z ε hε => R.C_dense I ee hea big h0 n0 (M.ray_dense rich) z hε)
    (fun z ε hε => by
      obtain ⟨c', hc', l⟩ := R'.C_dense I' ee' hea' big' h0' n0' (M'.ray_dense rich) z hε
      obtain ⟨c, hc, rfl⟩ := tsur c' hc'
      exact ⟨c, hc, l⟩) lin
  refine ⟨θ, U, h1, h2, h3, h4, h5, h6, Uadd, h7, h8, Usur, fun x => ?_⟩
  -- the states are fixed
  have fix : ∀ {x}, ¬ E.perp a x → ∃ q : K', U (φ x) = φ' x <• q := by
    intro x hx
    obtain ⟨q, q0, e1⟩ := F.on hx
    obtain ⟨r, r0, e2⟩ := F'.on hx
    have u1 : U (e + w x) = e' + w' x := UQ _ _ ⟨1, one_mem _, x, hx, by rw [smul_one'], by rw [t1, smul_one']⟩
    rw [e1, e2, h7] at u1
    have q1 : θ q ≠ 0 := fun k => q0 (norm_eq_zero.1 (by rw [← h5, k, norm_zero]))
    exact ⟨r * (θ q)⁻¹, by rw [smul_mul, ← u1, ← smul_mul, mul_inv_cancel₀ q1, smul_one']⟩
  by_cases hx : E.perp a x
  swap
  · exact fix hx
  -- a state that excludes `a` is a direction
  obtain ⟨y, hy, ne, -⟩ := M.exists_state hx (one_mem C)
  have ay : y ≠ a := (ne one_ne_zero).symm
  obtain ⟨s, hs⟩ := rich.leaves ay
  obtain ⟨k, k0, h9⟩ := third (nv H φ x) (Table.raySet_mem x) (Table.vec_ne M.nv_one x) (by
    show H.form (nv H φ a) (nv H φ x) = 0
    unfold nv; rw [H.smul_left, H.smul_right, (M.perp a x).1 hx, zero_mul, mul_zero])
  obtain ⟨z, hz, e1⟩ := mem.1 h9
  have za : z ≠ a := fun k' => by
    have := (M.w_zero F hz).2 k'
    rw [← e1] at this
    exact smul_ne (Table.vec_ne M.nv_one x) k0 this
  obtain ⟨s', hs'⟩ := rich.leaves za
  obtain ⟨q, q0, d1⟩ := M.dir F za hz hs'
  obtain ⟨r, r0, d2⟩ := M'.dir F' za hz hs'
  have xs : x = s' := by
    refine M.inj x s' (q * k⁻¹ * rk (H.len (φ x))) ?_
    have l0 := len_pos I (M.mem x).2
    have : φ x = nv H φ x <• (rk (H.len (φ x)) : K) := by
      unfold nv
      rw [← smul_mul, ← rk_mul, inv_mul_cancel₀ l0.ne', rk_one, smul_one']
    rw [mul_assoc, smul_mul, ← d1, ← e1, ← smul_mul, mul_inv_cancel_left₀ k0]; exact this
  subst xs
  have u1 : U (w z) = w' z := by
    have := UQ (w z) (w' z) ⟨0, zero_mem _, z, hz, by rw [smul_zero', zero_add], by rw [t0, smul_zero', zero_add]⟩
    exact this
  rw [d1, d2, h7] at u1
  have q1 : θ q ≠ 0 := fun k => q0 (norm_eq_zero.1 (by rw [← h5, k, norm_zero]))
  exact ⟨r * (θ q)⁻¹, by rw [smul_mul, ← u1, ← smul_mul, mul_inv_cancel₀ q1, smul_one']⟩

end ChainLaw.Excl
