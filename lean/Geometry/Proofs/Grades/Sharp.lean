import Mathlib.Analysis.Complex.Cardinality
import Geometry.Proofs.Grades.Free
import Geometry.Words.Moufang
import Shared.Grade.PlaneCases

/-!
# A plane that contains every classical plane

`Geometry.not_classical`: the free completion
of the disjoint union of all standard planes, with all powers of their standard weights, and of a
configuration that no Moufang plane contains.
-/

set_option autoImplicit false

noncomputable section

open Cardinal
open scoped Quaternion

namespace ChainLaw

namespace CG

/-! ### Disjoint unions -/

section sum

variable {ι : Type} (V : ι → Type) (G : ∀ i, CG (V i))

/-- adjacency in a disjoint union -/
def sadj (x y : Σ i, V i) : Prop := ∃ h : x.1 = y.1, (G y.1).adj (h ▸ x.2) y.2

open Classical in
def sD (x y : Σ i, V i) : ℝ := if h : x.1 = y.1 then (G y.1).D (h ▸ x.2) y.2 else 2

open Classical in
def sA (x y : Σ i, V i) : ℝ := if h : x.1 = y.1 then (G y.1).A (h ▸ x.2) y.2 else 1

variable {V G}

theorem sadj_mk {i : ι} {a b : V i} : sadj V G ⟨i, a⟩ ⟨i, b⟩ ↔ (G i).adj a b :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨rfl, h⟩⟩

theorem sD_mk {i : ι} {a b : V i} : sD V G ⟨i, a⟩ ⟨i, b⟩ = (G i).D a b := dif_pos rfl
theorem sA_mk {i : ι} {a b : V i} : sA V G ⟨i, a⟩ ⟨i, b⟩ = (G i).A a b := dif_pos rfl
theorem sD_ne {x y : Σ i, V i} (h : x.1 ≠ y.1) : sD V G x y = 2 := dif_neg h
theorem sA_ne {x y : Σ i, V i} (h : x.1 ≠ y.1) : sA V G x y = 1 := dif_neg h

variable (V G)

/-- **The disjoint union**, with the cost `2` between different parts -/
def sum : CG (Σ i, V i) where
  adj := sadj V G
  symm {x y} h := by
    rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩
    obtain ⟨e, h⟩ := h
    dsimp at e; subst e
    exact sadj_mk.2 ((G i).symm h)
  irr x h := by
    rcases x with ⟨i, a⟩
    exact (G i).irr a (sadj_mk.1 h)
  no4 {x y i j} xy h1 h2 h3 h4 := by
    rcases x with ⟨k, x⟩; rcases y with ⟨k1, y⟩; rcases i with ⟨k2, i⟩; rcases j with ⟨k3, j⟩
    obtain ⟨e1, h1⟩ := h1
    dsimp at e1; subst e1
    obtain ⟨e2, h2⟩ := h2
    dsimp at e2; subst e2
    obtain ⟨e3, h3⟩ := h3
    dsimp at e3; subst e3
    exact congrArg (fun t => (⟨_, t⟩ : Σ i, V i)) ((G _).no4 (x := x) (y := y) (i := i) (j := j)
      (fun e => xy (by rw [e])) h1 h2 h3 (sadj_mk.1 h4))
  D := sD V G
  A := sA V G
  Ds x y := by
    rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩
    by_cases e : i = j
    · subst e; rw [sD_mk, sD_mk, (G i).Ds]
    · rw [sD_ne (V := V) e, sD_ne (V := V) (Ne.symm e)]
  As x y := by
    rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩
    by_cases e : i = j
    · subst e; rw [sA_mk, sA_mk, (G i).As]
    · rw [sA_ne (V := V) e, sA_ne (V := V) (Ne.symm e)]
  D0 x := by rcases x with ⟨i, a⟩; rw [sD_mk, (G i).D0]
  Dp {x y} xy h := by
    rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩
    by_cases e : i = j
    · subst e; rw [sD_mk]; exact (G i).Dp (fun e => xy (by rw [e])) fun k => h (sadj_mk.2 k)
    · rw [sD_ne (V := V) e]; norm_num
  Aa {x y} h := by
    rcases x with ⟨i, a⟩; rcases y with ⟨j, b⟩
    obtain ⟨e, h⟩ := h
    dsimp at e; subst e
    rw [sA_mk]; exact (G i).Aa h
  Ap {x y i} xy h h1 h2 := by
    rcases x with ⟨k, x⟩; rcases y with ⟨k1, y⟩; rcases i with ⟨k2, i⟩
    obtain ⟨e1, h1⟩ := h1
    dsimp at e1; subst e1
    obtain ⟨e2, h2⟩ := h2
    dsimp at e2; subst e2
    rw [sA_mk]
    exact (G _).Ap (fun e => xy (by rw [e])) (fun k => h (sadj_mk.2 k)) h1 h2
  walk {x i j y} h1 h2 h3 xj iy := by
    rcases x with ⟨k, x⟩; rcases i with ⟨k1, i⟩; rcases j with ⟨k2, j⟩; rcases y with ⟨k3, y⟩
    obtain ⟨e1, h1⟩ := h1
    dsimp at e1; subst e1
    obtain ⟨e2, h2⟩ := h2
    dsimp at e2; subst e2
    obtain ⟨e3, h3⟩ := h3
    dsimp at e3; subst e3
    rw [sD_mk, sA_mk, sA_mk]
    exact (G _).walk h1 h2 h3 (fun e => xj (by rw [e])) fun e => iy (by rw [e])
  far {a b} ab h := by
    rcases a with ⟨i, a⟩; rcases b with ⟨j, b⟩
    by_cases e : i = j
    · subst e
      obtain ⟨ε, e0, h1⟩ := (G i).far (a := a) (b := b) (fun e => ab (by rw [e]))
        fun k k1 k2 => h ⟨i, k⟩ (sadj_mk.2 k1) (sadj_mk.2 k2)
      refine ⟨ε, e0, fun x hx xb => ?_⟩
      rcases x with ⟨k, x⟩
      obtain ⟨e, hx⟩ := hx
      dsimp at e; subst e
      rw [sD_mk]; exact h1 x hx fun e => xb (by rw [e])
    · refine ⟨2, by norm_num, fun x hx _ => ?_⟩
      obtain ⟨e', -⟩ := hx
      rw [sD_ne (V := V) (show x.1 ≠ j from fun k => e (e'.symm.trans k))]

end sum

/-! ### The graph of a plane -/

section plane

variable {L : Type} [Lattice L] [BoundedOrder L] {O : Ortho L} (h : O.IsPlane) {p : Point L → L → ℝ}
  (hp : O.IsTransition p)

include h hp

/-- the chain law along a walk -/
theorem plane_walk {x i j y : Point L} (h1 : h.points.orth x i) (h2 : h.points.orth i j)
    (h3 : h.points.orth j y) (xj : x ≠ j) (iy : i ≠ y) :
    p x y.1 = p x (O.perp j.1) * p y (O.perp i.1) := by
  have ij := h.points.ne_of_orth h2
  have step : ∀ {x i j y : Point L}, h.points.orth x i → h.points.orth i j → h.points.orth j y → x ≠ j →
      p x y.1 = p x (O.perp j.1) * p (h.points.pole i j) y.1 := by
    intro x i j y h1 h2 h3 xj
    have pi : h.points.pole x j = i := (h.points.unique xj (h.points.symm h1) h2).symm
    have f : h.points.foot j x = h.points.pole i j := by
      show h.points.pole (h.points.pole x j) j = _
      rw [pi]
    have e := h.foot_points xj
    rw [f] at e
    exact hp.chain x (O.perp j.1) y.1 (h.points.symm h3)
      (fun k => xj (point_le (by rwa [O.invol] at k))) _ e
  rw [step h1 h2 h3 xj]
  congr 1
  rw [h.symm hp, step (h.points.symm h3) (h.points.symm h2) (h.points.symm (h.points.left ij)) iy.symm,
    h.points.pole_comm ij.symm, (hp.one_iff _ _).2 le_rfl, mul_one]

/-- **The orthogonality graph of a plane, with the costs of the power `γ` of its transition
    probability** -/
def ofPlane {γ : ℝ} (γ0 : 0 < γ) : CG (Point L) :=
  have pos : ∀ {x y : Point L}, ¬ h.points.orth x y → 0 < p x y.1 := fun k =>
    lt_of_le_of_ne (hp.nonneg _ _) fun e => k ((hp.zero_iff _ _).1 e.symm)
  have lt : ∀ {x y : Point L}, x ≠ y → p x y.1 < 1 := fun k =>
    lt_of_le_of_ne (hp.le_one _ _) fun e => k (point_le ((hp.one_iff _ _).1 e))
  { adj := h.points.orth
    symm := h.points.symm
    irr := h.points.irrefl
    no4 := fun xy h1 h2 h3 h4 => (h.points.unique xy h1 h2).trans (h.points.unique xy h3 h4).symm
    D := fun x y => -γ * Real.logb 2 (p x y.1)
    A := fun x j => -γ * Real.logb 2 (p x (O.perp j.1))
    Ds := fun x y => by rw [h.symm hp]
    As := fun x y => by rw [h.line_eq hp, h.line_eq hp, h.symm hp]
    D0 := fun x => by rw [(hp.one_iff _ _).2 le_rfl, Real.logb_one, mul_zero]
    Dp := fun {x y} xy k => by
      have := Real.logb_neg (b := 2) (by norm_num) (pos k) (lt xy)
      nlinarith
    Aa := fun {x y} k => by rw [(hp.one_iff _ _).2 k, Real.logb_one, mul_zero]
    Ap := fun {x y i} xy k _ _ => by
      have h1 := pos k
      have h2 := lt xy
      have : 0 < p x (O.perp y.1) := by rw [h.line_eq hp]; linarith
      have h3 : p x (O.perp y.1) < 1 := by rw [h.line_eq hp]; linarith
      have := Real.logb_neg (b := 2) (by norm_num) this h3
      nlinarith
    walk := fun {x i j y} h1 h2 h3 xj iy => by
      have e := plane_walk h hp h1 h2 h3 xj iy
      have n1 : p x (O.perp j.1) ≠ 0 := by
        have := lt xj; rw [h.line_eq hp]; exact (sub_pos.2 this).ne'
      have n2 : p y (O.perp i.1) ≠ 0 := by
        have := lt iy.symm; rw [h.line_eq hp]; exact (sub_pos.2 this).ne'
      rw [e, Real.logb_mul n1 n2, h.line_eq hp i y, h.line_eq hp y i, h.symm hp i y]; ring
    far := fun {a b} ab k => absurd (h.points.right ab) (k _ (h.points.left ab)) }

theorem ofPlane_quad {γ : ℝ} (γ0 : 0 < γ) : (ofPlane h hp γ0).Quad := by
  obtain ⟨a, b, c, d, ab, ac, bc, h1, h2, h3, h4⟩ := h.points.quad
  exact ⟨a, b, c, d, _, _, _, ab, ac, bc, h.points.left ab, h.points.right ab, h.points.left ac,
    h.points.right ac, h.points.left bc, h.points.right bc, h1, h2, h3, h4⟩

end plane

theorem sum_quad {ι : Type} (V : ι → Type) (G : ∀ i, CG (V i)) (i : ι) (h : (G i).Quad) :
    (sum V G).Quad := by
  obtain ⟨a, b, c, d, p, q, s, ab, ac, bc, pa, pb, qa, qc, sb, sc, cp, dp, dq, ds⟩ := h
  have ne : ∀ {x y : V i}, x ≠ y → (⟨i, x⟩ : Σ i, V i) ≠ ⟨i, y⟩ := fun k e =>
    k (eq_of_heq (Sigma.mk.inj e).2)
  exact ⟨⟨i, a⟩, ⟨i, b⟩, ⟨i, c⟩, ⟨i, d⟩, ⟨i, p⟩, ⟨i, q⟩, ⟨i, s⟩, ne ab, ne ac, ne bc, sadj_mk.2 pa, sadj_mk.2 pb,
    sadj_mk.2 qa, sadj_mk.2 qc, sadj_mk.2 sb, sadj_mk.2 sc, fun k => cp (sadj_mk.1 k),
    fun k => dp (sadj_mk.1 k), fun k => dq (sadj_mk.1 k), fun k => ds (sadj_mk.1 k)⟩

/-! ### The obstruction -/

/-- the neighbours of `k, m₁, m₂, m₃, n₁₂, n₁₃, n₂₃, n'₁₂, n'₁₃, n'₂₃` among
    `c, t₁, t₂, t₃, t₄, a₁, a₂, a₃, b₁, b₂, b₃` -/
def nb : Fin 10 → List (Fin 11) :=
  ![[0, 1, 2, 3, 4], [0, 5, 8], [0, 6, 9], [0, 7, 10], [1, 5, 6], [2, 5, 7], [3, 6, 7], [1, 8, 9],
    [2, 8, 10], [4, 9, 10]]

theorem nb_no4 : ∀ r r' : Fin 10, ∀ l l' : Fin 11, l ∈ nb r → l' ∈ nb r → l ∈ nb r' → l' ∈ nb r' →
    r = r' ∨ l = l' := by decide +kernel

/-- adjacency in the configuration -/
def oadj : Fin 11 ⊕ Fin 10 → Fin 11 ⊕ Fin 10 → Prop
  | .inl l, .inr r => l ∈ nb r
  | .inr r, .inl l => l ∈ nb r
  | .inl _, .inl _ => False
  | .inr _, .inr _ => False

theorem oadj_symm {x y : Fin 11 ⊕ Fin 10} (h : oadj x y) : oadj y x := by
  rcases x with a | a <;> rcases y with b | b <;> exact h

open Classical in
/-- **The configuration**, with the costs `D = 2` and `A = 1` -/
def omega : CG (Fin 11 ⊕ Fin 10) where
  adj := oadj
  symm := oadj_symm
  irr x := by rcases x with a | a <;> exact id
  no4 {x y i j} xy h1 h2 h3 h4 := by
    rcases x with x | x <;> rcases y with y | y <;> rcases i with i | i <;> rcases j with j | j <;>
      first
        | exact absurd h1 id
        | exact absurd h2 id
        | exact absurd h3 id
        | exact absurd h4 id
        | skip
    · rcases nb_no4 i j x y h1 h2 h3 h4 with e | e
      · rw [e]
      · exact absurd (by rw [e]) xy
    · rcases nb_no4 x y i j h1 h3 h2 h4 with e | e
      · exact absurd (by rw [e]) xy
      · rw [e]
  D x y := if x = y then 0 else 2
  A x y := if oadj x y then 0 else 1
  Ds x y := by
    by_cases h : x = y
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  As x y := by
    by_cases h : oadj x y
    · rw [if_pos h, if_pos (oadj_symm h)]
    · rw [if_neg h, if_neg fun k => h (oadj_symm k)]
  D0 x := if_pos rfl
  Dp {x y} xy _ := by rw [if_neg xy]; norm_num
  Aa h := if_pos h
  Ap {x y i} _ h _ _ := by rw [if_neg h]; exact one_pos
  walk {x i j y} h1 h2 h3 _ _ := by
    have n1 : ¬ oadj x j := by
      rcases x with x | x <;> rcases i with i | i <;> rcases j with j | j <;>
        first
          | exact absurd h1 id
          | exact absurd h2 id
          | exact id
    have n2 : ¬ oadj i y := by
      rcases y with y | y <;> rcases i with i | i <;> rcases j with j | j <;>
        first
          | exact absurd h2 id
          | exact absurd h3 id
          | exact id
    have xy : x ≠ y := by
      rintro rfl; exact n1 (oadj_symm h3)
    rw [if_neg n1, if_neg n2, if_neg xy]; norm_num
  far {a b} _ _ := ⟨2, by norm_num, fun x _ xb => by rw [if_neg xb]⟩

/-- **No Moufang plane contains the configuration.** -/
theorem obstruction {X : Type*} (P : PointPlane X) (e : Fin 11 ⊕ Fin 10 → X)
    (inj : Function.Injective e) (ad : ∀ x y, P.orth (e x) (e y) ↔ oadj x y) : ¬ IsMoufang P.Lat := by
  intro M
  -- joins and meets of the named points and lines
  have join : ∀ (l l' : Fin 11) (r : Fin 10), l ≠ l' → l ∈ nb r → l' ∈ nb r →
      (.pt (e (.inl l)) ⊔ .pt (e (.inl l')) : P.Lat) = .ln (e (.inr r)) := by
    intro l l' r ne h1 h2
    have ne' : e (.inl l) ≠ e (.inl l') := fun k => ne (Sum.inl_injective (inj k))
    rw [P.sup_pt ne', ← P.unique ne' ((ad (.inr r) (.inl l)).2 h1) ((ad (.inr r) (.inl l')).2 h2)]
  have meet : ∀ (r r' : Fin 10) (l : Fin 11), r ≠ r' → l ∈ nb r → l ∈ nb r' →
      (.ln (e (.inr r)) ⊓ .ln (e (.inr r')) : P.Lat) = .pt (e (.inl l)) := by
    intro r r' l ne h1 h2
    have ne' : e (.inr r) ≠ e (.inr r') := fun k => ne (Sum.inr_injective (inj k))
    rw [P.inf_ln ne', ← P.unique ne' ((ad (.inl l) (.inr r)).2 h1) ((ad (.inl l) (.inr r')).2 h2)]
  let pt : Fin 11 → Point P.Lat := fun l => ⟨.pt (e (.inl l)), P.isAtom_pt _⟩
  have inc : ∀ (l : Fin 11) (r : Fin 10), (pt l).1 ≤ (.ln (e (.inr r)) : P.Lat) ↔ l ∈ nb r := fun l r =>
    ad (.inl l) (.inr r)
  obtain ⟨σ, E, h1⟩ := M (.ln (e (.inr 0))) (P.isCoatom_iff.2 ⟨_, rfl⟩) (pt 0) (pt 5) (pt 8)
    ((inc 0 0).2 (by decide)) (fun k => absurd ((inc 5 0).1 k) (by decide))
    (fun k => absurd ((inc 8 0).1 k) (by decide)) (by
      show _ ≤ (.pt (e (.inl 5)) ⊔ .pt (e (.inl 0)) : P.Lat)
      rw [join 5 0 1 (by decide) (by decide) (by decide)]
      exact (inc 8 1).2 (by decide))
  have t : ∀ l : Fin 11, l ∈ nb 0 → σ (.pt (e (.inl l))) = .pt (e (.inl l)) := fun l hl =>
    E.axis (pt l) ((inc l 0).2 hl)
  have m : ∀ r : Fin 10, 0 ∈ nb r → σ (.ln (e (.inr r))) = .ln (e (.inr r)) := fun r hr =>
    E.centre _ (P.isCoatom_iff.2 ⟨_, rfl⟩) ((inc 0 r).2 hr)
  have h1 : σ (.pt (e (.inl 5))) = .pt (e (.inl 8)) := h1
  have n12 : σ (.ln (e (.inr 4))) = .ln (e (.inr 7)) := by
    rw [← join 1 5 4 (by decide) (by decide) (by decide), map_sup, t 1 (by decide), h1,
      join 1 8 7 (by decide) (by decide) (by decide)]
  have n13 : σ (.ln (e (.inr 5))) = .ln (e (.inr 8)) := by
    rw [← join 2 5 5 (by decide) (by decide) (by decide), map_sup, t 2 (by decide), h1,
      join 2 8 8 (by decide) (by decide) (by decide)]
  have a2 : σ (.pt (e (.inl 6))) = .pt (e (.inl 9)) := by
    rw [← meet 4 2 6 (by decide) (by decide) (by decide), map_inf, n12, m 2 (by decide),
      meet 7 2 9 (by decide) (by decide) (by decide)]
  have a3 : σ (.pt (e (.inl 7))) = .pt (e (.inl 10)) := by
    rw [← meet 5 3 7 (by decide) (by decide) (by decide), map_inf, n13, m 3 (by decide),
      meet 8 3 10 (by decide) (by decide) (by decide)]
  have n23 : σ (.ln (e (.inr 6))) = .ln (e (.inr 9)) := by
    rw [← join 6 7 6 (by decide) (by decide) (by decide), map_sup, a2, a3,
      join 9 10 9 (by decide) (by decide) (by decide)]
  -- the point `t₃` would lie on the image of its line
  have t3 := σ.monotone ((inc 3 6).2 (by decide))
  rw [n23] at t3
  have : σ (pt 3).1 = (pt 3).1 := t 3 (by decide)
  rw [this] at t3
  exact absurd ((inc 3 9).1 t3) (by decide)

/-! ### Cardinalities -/

/-- at most as many elements as real numbers -/
def Small (X : Type) : Prop := ∃ f : X → ℝ, Function.Injective f

theorem Small.of_inj {X Y : Type} (h : Small Y) (f : X → Y) (hf : Function.Injective f) : Small X := by
  obtain ⟨g, hg⟩ := h; exact ⟨fun x => g (f x), hg.comp hf⟩

theorem Small.of_surj {X Y : Type} (h : Small X) (f : X → Y) (hf : Function.Surjective f) : Small Y :=
  h.of_inj _ (Function.injective_surjInv hf)

theorem small_two : Small (ℝ × ℝ) := by
  have : #(ℝ × ℝ) ≤ #ℝ := by rw [← Cardinal.mul_def, mk_real, continuum_mul_self]
  obtain ⟨f⟩ := this
  exact ⟨f, f.injective⟩

theorem Small.sigma {ι : Type} {V : ι → Type} (h : Small ι) (hV : ∀ i, Small (V i)) : Small (Σ i, V i) := by
  obtain ⟨f, hf⟩ := h
  choose g hg using hV
  refine small_two.of_inj (fun x => (f x.1, g x.1 x.2)) ?_
  rintro ⟨i, a⟩ ⟨j, b⟩ e
  have e1 : i = j := hf (congrArg Prod.fst e)
  subst e1
  have e2 : a = b := hg i (congrArg Prod.snd e)
  rw [e2]

theorem Small.prod {X Y : Type} (h : Small X) (h' : Small Y) : Small (X × Y) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  exact small_two.of_inj (fun x => (f x.1, g x.2)) fun x y e =>
    Prod.ext (hf (congrArg Prod.fst e)) (hg (congrArg Prod.snd e))

theorem Small.sumType {X Y : Type} (h : Small X) (h' : Small Y) : Small (X ⊕ Y) := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg⟩ := h'
  refine small_two.of_inj (Sum.elim (fun x => (0, f x)) fun y => (1, g y)) ?_
  rintro (a | a) (b | b) e
  · exact congrArg Sum.inl (hf (congrArg Prod.snd e))
  · exact absurd (congrArg Prod.fst e) zero_ne_one
  · exact absurd (congrArg Prod.fst e) one_ne_zero
  · exact congrArg Sum.inr (hg (congrArg Prod.snd e))

theorem small_nat : Small ℕ := ⟨fun n => n, Nat.cast_injective⟩

theorem small_fin (n : ℕ) : Small (Fin n) := small_nat.of_inj _ Fin.val_injective

theorem Small.fin3 {X : Type} (h : Small X) : Small (Fin 3 → X) :=
  (h.prod (h.prod h)).of_inj (fun f => (f 0, f 1, f 2)) fun f g e => by
    funext i
    have e0 := congrArg Prod.fst e
    have e1 := congrArg Prod.fst (congrArg Prod.snd e)
    have e2 := congrArg Prod.snd (congrArg Prod.snd e)
    fin_cases i
    · exact e0
    · exact e1
    · exact e2

theorem small_real : Small ℝ := ⟨id, Function.injective_id⟩
theorem small_complex : Small ℂ := (small_real.prod small_real).of_inj (fun z => (z.re, z.im)) fun z w e =>
  Complex.ext (congrArg Prod.fst e) (congrArg Prod.snd e)
theorem small_quat : Small ℍ := by
  refine ((small_real.prod small_real).prod (small_real.prod small_real)).of_inj
    (fun q => ((q.re, q.imI), (q.imJ, q.imK))) fun q w e => ?_
  exact Quaternion.ext _ _ (congrArg Prod.fst (congrArg Prod.fst e)) (congrArg Prod.snd (congrArg Prod.fst e))
    (congrArg Prod.fst (congrArg Prod.snd e)) (congrArg Prod.snd (congrArg Prod.snd e))
theorem small_oct : Small Oct := (small_quat.prod small_quat).of_inj (fun x => (x.fst, x.snd)) fun _ _ e =>
  Oct.ext (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem small_sub {K : Type} [NormedDivisionRing K] [NormedAlgebra ℝ K] [StarRing K] [Scalars K]
    (h : Small K) : Small (Point (Submodule Kᵐᵒᵖ (Fin 3 → K))) := by
  have : Small {v : Fin 3 → K // v ≠ 0} := h.fin3.of_inj _ Subtype.val_injective
  exact this.of_surj (fun v => line K v.1 v.2) fun x => by
    obtain ⟨v, hv, e⟩ := exists_line x; exact ⟨⟨v, hv⟩, e.symm⟩

theorem small_op2 : Small (Point OP2.plane.Lat) := by
  have : Small OP2 := small_oct.fin3.fin3.of_inj (fun X => X.x) fun X Y e => OP2.ext' fun i j =>
    congrFun (congrFun e i) j
  exact this.of_surj _ OP2.plane.pointEquiv.surjective

theorem small_W {V : Type} (G : CG V) (h : Small V) : Small G.W := by
  have pr : ∀ {V : Type} (G : CG V), Small V → Small G.Pr := by
    intro V G h
    have : Small (Sym2 V) := (h.prod h).of_surj _ Sym2.mk_surjective
    exact this.of_inj _ Subtype.val_injective
  have vn : ∀ n, Small (G.Vn n) := by
    intro n
    induction n with
    | zero => exact h
    | succ n ih => exact ih.sumType (pr _ ih)
  exact h.sumType (small_nat.sigma fun n => pr _ (vn n))

theorem Small.le {X : Type} (h : Small X) : #X ≤ 𝔠 := by
  obtain ⟨f, hf⟩ := h
  rw [← mk_real]; exact mk_le_of_injective hf

end CG

end ChainLaw
